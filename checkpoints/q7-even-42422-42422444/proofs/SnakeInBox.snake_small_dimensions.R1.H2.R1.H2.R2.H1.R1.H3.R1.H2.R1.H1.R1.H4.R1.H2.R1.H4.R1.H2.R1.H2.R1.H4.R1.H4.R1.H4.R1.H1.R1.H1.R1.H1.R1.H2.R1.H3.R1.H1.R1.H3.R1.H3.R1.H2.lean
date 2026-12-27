import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s31945 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408231) (lf 7305793446681575456800) (lf 90117)) (node (lf 29140078338083) (lf 14630469672) (lf 29140078338083) (lf 29140078338083)) (node (lf 927853687049044106) (lf 1026937269984591926) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 15906676941) (lf 828744803935240200) (lf 15906676941) (lf 15906676941))) (node (node (lf 79791760533807327459983364) (lf 1035911486239457304) (lf 909831590682116158) (lf 79791760533807327459983364)) (node (lf 97318390292645) (lf 126457528238156) (lf 97318390292645) (lf 97318390292645)) (node (lf 1728659) (lf 9150593983432754987092) (lf 1728659) (lf 1728659)) (node (lf 2040055) (lf 101164197412872) (lf 2040055) (lf 2040055))) (node (node (lf 1204243) (lf 9329000488) (lf 1204243) (lf 1204243)) (node (lf 12819341467) (lf 918844280247222312) (lf 12819341467) (lf 12819341467)) (node (lf 120410684874907) (lf 134702523645972) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178761) (lf 7453376395475658784780) (lf 3178761) (lf 3178761))) (node (node (lf 1270064574955216906) (lf 1035953267949748324) (lf 1270064574955216906) (lf 1270064574955216906)) (node (lf 8338874188302428700867) (lf 954857686116761644) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731139018789) (lf 855780694478536752) (lf 57731139018789) (lf 57731139018789)) (node (lf 3506485) (lf 738672809240461334) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1138823) (lf 3309935) (lf 891813892295540772) (lf 1138823)) (node (lf 125355399856260) (lf 126455380754476) (lf 125355399856260) (lf 125355399856260)) (node (lf 13758980237) (lf 8265096213702441074752) (lf 13758980237) (lf 13758980237)) (node (lf 139654017630414) (lf 693629116385280008) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 1400971) (lf 12886007872) (lf 999906876395864132) (lf 1400971)) (node (lf 3288719399) (lf 125359358771296) (lf 3288719399) (lf 3288719399)) (node (lf 14295802005) (lf 9150612001129799385178) (lf 14295802005) (lf 14295802005)) (node (lf 1007709) (lf 1071931485487693832) (lf 1007709) (lf 1007709))) (node (node (lf 1220629) (lf 116553870114827) (lf 1220629) (lf 1220629)) (node (lf 35738356211759) (lf 116555346772008) (lf 35738356211759) (lf 35738356211759)) (node (lf 15101305045) (lf 134702523695130) (lf 15101305045) (lf 15101305045)) (node (lf 3326223) (lf 7453205263087864905748) (lf 3326223) (lf 3326223))) (node (node (lf 6375858207) (lf 116558433779736) (lf 6375858207) (lf 6375858207)) (node (lf 117111747322053) (lf 139646432886836) (lf 117111747322053) (lf 117111747322053)) (node (lf 61029808136231) (lf 1103503967247908926) (lf 61029808136231) (lf 61029808136231)) (node (lf 3162439) (lf 8781442895090918227990) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1409392645) (lf 3219847) (lf 891813892429758502) (lf 1409392645)) (node (lf 15436406918) (lf 12885426230) (lf 15436406918) (lf 15436406918)) (node (lf 1695947) (lf 8412670170690432434248) (lf 1695947) (lf 1695947)) (node (lf 811059) (lf 828752500516749320) (lf 811059) (lf 811059))) (node (node (lf 647185) (lf 15033524320) (lf 647185) (lf 647185)) (node (lf 11215908654132681310224) (lf 94561624227880) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1745097) (lf 16442679400) (lf 1745097) (lf 1745097)) (node (lf 14093884496544902529118) (lf 5903633720499123699724) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1237015) (lf 900825487650652224) (lf 1237015) (lf 1237015)) (node (lf 175926222913568) (lf 1117019159478976552) (lf 175926222913568) (lf 175926222913568)) (node (lf 17114587355) (lf 1103489671851704356) (lf 17114587355) (lf 17114587355)) (node (lf 3326235) (lf 891813891221798932) (lf 3326235) (lf 3326235))) (node (node (lf 10625612834976808763408) (lf 774702702415675416) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 56630151028807) (lf 1026932871938015284) (lf 56630151028807) (lf 56630151028807)) (node (lf 9076870067985174806694) (lf 134705073422430) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3490125) (lf 8781541974282720559126) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1105927) (lf 116557292929035) (lf 101166479114282) (lf 1105927)) (node (lf 25841543503907) (lf 126456722931776) (lf 25841543503907) (lf 25841543503907)) (node (lf 1843401) (lf 8412697194487219961932) (lf 1843401) (lf 1843401)) (node (lf 958565) (lf 7231889363602151653384) (lf 958565) (lf 958565))) (node (node (lf 1140957193) (lf 9060122664) (lf 1140957193) (lf 1140957193)) (node (lf 1387172460461588500) (lf 123151745187880) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1794139) (lf 134699302060040) (lf 1794139) (lf 1794139)) (node (lf 2105569) (lf 6493992581253686394892) (lf 2105569) (lf 2105569))) (node (node (lf 101715094462613) (lf 1117002667811340360) (lf 101715094462613) (lf 101715094462613)) (node (lf 9445602264933595480224) (lf 981879282806997036) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15101304993) (lf 134701315325990) (lf 15101304993) (lf 15101304993)) (node (lf 3244331) (lf 8191048005539336503318) (lf 3244331) (lf 3244331))) (node (node (lf 3422855203) (lf 7822338305145354944536) (lf 3422855203) (lf 3422855203)) (node (lf 13490512069) (lf 125351439925300) (lf 13490512069) (lf 13490512069)) (node (lf 61030076604459) (lf 5682263782215928414216) (lf 61030076604459) (lf 61030076604459)) (node (lf 3277151) (lf 7305649331493499338784) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 155659) (lf 3342697) (lf 909815092638990368) (lf 155659)) (node (lf 29139809902597) (lf 868392) (lf 29139809902597) (lf 29139809902597)) (node (lf 1679437) (lf 1144030862041055286) (lf 1679437) (lf 1679437)) (node (lf 69826438324327) (lf 7453160220494521352200) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 684626317392527492) (lf 1105960) (lf 1071964475802632260) (lf 684626317392527492)) (node (lf 97318390243469) (lf 119860995244116) (lf 97318390243469) (lf 97318390243469)) (node (lf 51132995625029) (lf 9150611997831264501844) (lf 51132995625029) (lf 51132995625029)) (node (lf 2039929) (lf 7305793433487435923464) (lf 2039929) (lf 2039929))) (node (node (lf 5570207763) (lf 900814492802809900) (lf 5570207763) (lf 5570207763)) (node (lf 12819259547) (lf 1117002666804314152) (lf 12819259547) (lf 12819259547)) (node (lf 990912328639266970) (lf 1103469879702585366) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3293449) (lf 6051207677487115059220) (lf 3293449) (lf 3293449))) (node (node (lf 14698111123) (lf 126453166194790) (lf 14698111123) (lf 14698111123)) (node (lf 55530236715075) (lf 981879283881033772) (lf 55530236715075) (lf 55530236715075)) (node (lf 107598678076771388835266596) (lf 1103503966308384816) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3424567) (lf 8191102048734865047574) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1204363) (lf 3391859) (lf 882795693897973796) (lf 1204363)) (node (lf 30239321546787) (lf 442420) (lf 30239321546787) (lf 30239321546787)) (node (lf 15906480325) (lf 9150539929242110165056) (lf 15906480325) (lf 15906480325)) (node (lf 1958065) (lf 6493974564656153624584) (lf 1958065) (lf 1958065))) (node (node (lf 9887797105876965343236) (lf 13422911560) (lf 8781560015069509140550) (lf 9887797105876965343236)) (node (lf 4228243499) (lf 139653010145376) (lf 4228243499) (lf 4228243499)) (node (lf 1728663) (lf 9372063002007264231514) (lf 1728663) (lf 1728663)) (node (lf 2105581) (lf 6051198665889813790732) (lf 2105581) (lf 2105581))) (node (node (lf 46732801122309) (lf 126452897726516) (lf 46732801122309) (lf 46732801122309)) (node (lf 11732696719620923834398) (lf 119853881704488) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 1826911) (lf 101165808132128) (lf 1826911) (lf 1826911)) (node (lf 3162391) (lf 6493992585651732906004) (lf 3162391) (lf 3162391))) (node (node (lf 14966595743) (lf 126454038577176) (lf 14966595743) (lf 14966595743)) (node (lf 125908377247941) (lf 1008911876090232884) (lf 125908377247941) (lf 125908377247941)) (node (lf 131407143526599) (lf 1103503967650562116) (lf 131407143526599) (lf 131407143526599)) (node (lf 3293511) (lf 999900282413105174) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4630683653) (lf 3441021) (lf 1071957877524906022) (lf 4630683653)) (node (lf 57727112241189) (lf 14630469686) (lf 57727112241189) (lf 57727112241189)) (node (lf 13893198023) (lf 9150566955237920948296) (lf 13893198023) (lf 13893198023)) (node (lf 2007267) (lf 6272640657369000624136) (lf 2007267) (lf 2007267))) (node (node (lf 81605370723245044590002182) (lf 15436144742) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879686289) (lf 954857684640038952) (lf 11879686289) (lf 11879686289)) (node (lf 2040033) (lf 720650715021967368) (lf 2040033) (lf 2040033)) (node (lf 140203773386943) (lf 6493929530858903093260) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10256632915856606773254) (lf 1116998270033264704) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 106115691389089) (lf 1144050653250650152) (lf 106115691389089) (lf 106115691389089)) (node (lf 17114587295) (lf 134701181108260) (lf 17114587295) (lf 17114587295)) (node (lf 3277089) (lf 7305793440084505690132) (lf 3277089) (lf 3277089))) (node (node (lf 123708011454623) (lf 1008889885857595416) (lf 123708011454623) (lf 123708011454623)) (node (lf 12027736546106405347334) (lf 1008922871206674484) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 66527500755017) (lf 5682227753418909384712) (lf 66527500755017) (lf 66527500755017)) (node (lf 3424597) (lf 999881587628425238) (lf 3424597) (lf 3424597)))) (node (node (node (lf 581639) (lf 10201686040) (lf 8781541985277836836906) (lf 581639)) (node (lf 11611234467) (lf 112163608428616) (lf 11611234467) (lf 11611234467)) (node (lf 1728595) (lf 1026932872340865100) (lf 1728595) (lf 1728595)) (node (lf 2007269) (lf 828759097586614280) (lf 2007269) (lf 2007269))) (node (node (lf 3288473609) (lf 109960223064104) (lf 3288473609) (lf 3288473609)) (node (lf 11437512784544503578646) (lf 116553870131240) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52232909840411) (lf 1103469879031496716) (lf 52232909840411) (lf 52232909840411)) (node (lf 3187075) (lf 7305658327697637818380) (lf 3187075) (lf 3187075))) (node (node (lf 101715094462601) (lf 1026932871938015243) (lf 101715094462601) (lf 101715094462601)) (node (lf 5033730115) (lf 7822320301741961707564) (lf 5033730115) (lf 5033730115)) (node (lf 1859683) (lf 792727001160351786) (lf 1859683) (lf 1859683)) (node (lf 3391789) (lf 828750302432985110) (lf 3391789) (lf 3391789))) (node (node (lf 3422904355) (lf 9150566928849641881624) (lf 3422904355) (lf 3422904355)) (node (lf 1646789) (lf 136347495776308) (lf 1646789) (lf 1646789)) (node (lf 109412288167125515646877738) (lf 6493920521460625080328) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3408225) (lf 7305658338692754096160) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 548883) (lf 3457387) (lf 747687705076613156) (lf 548883)) (node (lf 55528894275589) (lf 11543167020) (lf 55528894275589) (lf 55528894275589)) (node (lf 12249124504285601153092) (lf 125351439925302) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 69826438291535) (lf 5903651732698609958920) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 900803498022609030) (lf 11543085067) (lf 111063023288394) (lf 900803498022609030)) (node (lf 130303739076749) (lf 14227947604) (lf 130303739076749) (lf 130303739076749)) (node (lf 12544308438262509879364) (lf 1117009263874359380) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 206716307144808) (lf 8781532959386884407304) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 12013707411) (lf 1035922481624170540) (lf 12013707411) (lf 12013707411)) (node (lf 104466222563482) (lf 1008918473160097832) (lf 104466222563482) (lf 104466222563482)) (node (lf 6241869909) (lf 134702523662358) (lf 6241869909) (lf 6241869909)) (node (lf 3244301) (lf 828744804740546580) (lf 3244301) (lf 3244301))) (node (node (lf 2214846487) (lf 1144050654123114616) (lf 2214846487) (lf 2214846487)) (node (lf 55531042054213) (lf 9371954890327439704108) (lf 55531042054213) (lf 55531042054213)) (node (lf 1099008066820260004) (lf 134703329247300) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3277119) (lf 828755799991205910) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1597587) (lf 3375481) (lf 999889284209819684) (lf 1597587)) (node (lf 56628540137507) (lf 14227767348) (lf 56628540137507) (lf 56628540137507)) (node (lf 8707854107422429315212) (lf 9150611986836148224064) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1007735) (lf 7305631303900850290696) (lf 1007735) (lf 1007735))) (node (node (lf 774698310208405636) (lf 14228185172) (lf 1071967769371410506) (lf 774698310208405636)) (node (lf 7449600047) (lf 139653278580836) (lf 7449600047) (lf 7449600047)) (node (lf 2023623) (lf 9150621011627589025888) (lf 2023623) (lf 2023623)) (node (lf 2007261) (lf 828743704692031500) (lf 2007261) (lf 2007261))) (node (node (lf 117108257235091) (lf 109960223064118) (lf 117108257235091) (lf 117108257235091)) (node (lf 140200686117023) (lf 1035951066443415592) (lf 140200686117023) (lf 140200686117023)) (node (lf 69825498701855) (lf 1103490771094913056) (lf 69825498701855) (lf 69825498701855)) (node (lf 3293463) (lf 828753600833699860) (lf 3293463) (lf 3293463))) (node (node (lf 12819095703) (lf 774702701744554008) (lf 12819095703) (lf 12819095703)) (node (lf 8412670172896167502018) (lf 954873077803057204) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 135805726941351) (lf 1103492972668338246) (lf 135805726941351) (lf 135805726941351)) (node (lf 3195211) (lf 855766399552307222) (lf 3195211) (lf 3195211)))) (node (node (node (lf 11074084997) (lf 3359103) (lf 891803992664358950) (lf 11074084997)) (node (lf 26940786647049) (lf 868406) (lf 26940786647049) (lf 26940786647049)) (node (lf 16040714439) (lf 9150611991234194735176) (lf 16040714439) (lf 16040714439)) (node (lf 2023635) (lf 7231871349203642138632) (lf 2023635) (lf 2023635))) (node (node (lf 1695889) (lf 868363) (lf 1695889) (lf 1695889)) (node (lf 3691421747) (lf 1116987273641295912) (lf 3691421747) (lf 3691421747)) (node (lf 2039961) (lf 1103473177297993736) (lf 2039961) (lf 2039961)) (node (lf 1153061708313116862) (lf 675616916899020812) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 10671546515) (lf 954873081494143048) (lf 10671546515) (lf 10671546515)) (node (lf 106115557171377) (lf 918828887084269612) (lf 106115557171377) (lf 106115557171377)) (node (lf 193520556818524) (lf 1103478676869480486) (lf 193520556818524) (lf 193520556818524)) (node (lf 3260711) (lf 891794097059708948) (lf 3260711) (lf 3260711))) (node (node (lf 1008894837821472912) (lf 7822284261949826400280) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 15503843527) (lf 1144030862041055284) (lf 15503843527) (lf 15503843527)) (node (lf 66527500738601) (lf 6272523563778688778248) (lf 66527500738601) (lf 66527500738601)) (node (lf 3359067) (lf 7305703371390492999706) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1630343) (lf 83571943850008) (lf 101166881767472) (lf 1630343)) (node (lf 26941055131661) (lf 126457259802696) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107586579) (lf 1117004865827848268) (lf 6107586579) (lf 6107586579)) (node (lf 8121147495) (lf 7453277314084833198088) (lf 8121147495) (lf 8121147495))) (node (node (lf 11879456909) (lf 116557561364520) (lf 11879456909) (lf 11879456909)) (node (lf 12886417560) (lf 7113981992) (lf 12886417560) (lf 12886417560)) (node (lf 104576584825608357357895706) (lf 134702523580428) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3260675) (lf 7231916387398939181068) (lf 3260675) (lf 3260675))) (node (node (lf 10268876937) (lf 1026937269984591883) (lf 10268876937) (lf 10268876937)) (node (lf 13624713411) (lf 9371846803936382615596) (lf 13624713411) (lf 13624713411)) (node (lf 106993846205060452603936802) (lf 1103489672254357546) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3178801) (lf 8191075027137100775446) (lf 3178801) (lf 3178801))) (node (node (lf 15235063971) (lf 1116976278525526040) (lf 15235063971) (lf 15235063971)) (node (lf 1663051) (lf 918844280247222326) (lf 1663051) (lf 1663051)) (node (lf 7315742797) (lf 7453151213295266594824) (lf 7315742797) (lf 7315742797)) (node (lf 3539297) (lf 7305703374689027883040) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1138821) (lf 3211631) (lf 7231916400593078714404) (lf 1138821)) (node (lf 125905692565637) (lf 116559775957036) (lf 125905692565637) (lf 125905692565637)) (node (lf 12249124504285601103884) (lf 900825485704495168) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 13503584176538181550126) (lf 828747002958528520) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 352267) (lf 442375) (lf 7453376426261984362564) (lf 352267)) (node (lf 8707709976289488486540) (lf 125358956118106) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12544308438262509764628) (lf 1008926170412744794) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1040507) (lf 8781541966586139164680) (lf 1040507) (lf 1040507))) (node (node (lf 14161207443) (lf 1144008872681259052) (lf 14161207443) (lf 14161207443)) (node (lf 1581245) (lf 1117004865827602472) (lf 1581245) (lf 1581245)) (node (lf 6241820749) (lf 134700241584150) (lf 6241820749) (lf 6241820749)) (node (lf 3211535) (lf 675621314945531924) (lf 3211535) (lf 3211535))) (node (node (lf 4228112411) (lf 10200989720) (lf 4228112411) (lf 4228112411)) (node (lf 125907571876035) (lf 1116987273641803820) (lf 125907571876035) (lf 125907571876035)) (node (lf 61029942616135) (lf 16443179112) (lf 61029942616135) (lf 61029942616135)) (node (lf 3440961) (lf 7231916392896497319958) (lf 3440961) (lf 3440961)))) (node (node (node (lf 872488965) (lf 3473785) (lf 7305703377987562766374) (lf 872488965)) (node (lf 88859811120685952419553286) (lf 15435874356) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7449731147) (lf 8486421118188385828936) (lf 7449731147) (lf 7449731147)) (node (lf 1007715) (lf 8781370829800298774536) (lf 1007715) (lf 1007715))) (node (node (lf 918828891447050372) (lf 14630469643) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 35737416605737) (lf 16643981418) (lf 35737416605737) (lf 35737416605737)) (node (lf 16577716423) (lf 9371981942711529554020) (lf 16577716423) (lf 16577716423)) (node (lf 1810621) (lf 7453151215494289850380) (lf 1810621) (lf 1810621))) (node (node (lf 116558434312338) (lf 126452897726518) (lf 116558434312338) (lf 116558434312338)) (node (lf 35738356162593) (lf 125351439925288) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101321435) (lf 1103475378200330276) (lf 15101321435) (lf 15101321435)) (node (lf 3195163) (lf 765693307493105684) (lf 3195163) (lf 3195163))) (node (node (lf 1318945) (lf 1008889885857480728) (lf 1318945) (lf 1318945)) (node (lf 8412670172895966150788) (lf 109958276907060) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1108016365720846502) (lf 1103512763877933126) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3342667) (lf 8781532967083465801750) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13221601413) (lf 83571943604235) (lf 8781559997477323096102) (lf 13221601413)) (node (lf 10920940892388331929636) (lf 112163071557696) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1843407) (lf 9372062992111659581512) (lf 1843407) (lf 1843407)) (node (lf 1728691) (lf 747672311913824264) (lf 1728691) (lf 1728691))) (node (node (lf 1695879) (lf 16644137080) (lf 1695879) (lf 1695879)) (node (lf 1466515) (lf 109955995041832) (lf 1466515) (lf 1466515)) (node (lf 16711852185) (lf 1103486371437723656) (lf 16711852185) (lf 16711852185)) (node (lf 17249067233) (lf 828750301761896460) (lf 17249067233) (lf 17249067233))) (node (node (lf 13745439023113) (lf 1035937874518523976) (lf 13745439023113) (lf 13745439023113)) (node (lf 141300197695665) (lf 94565113954348) (lf 141300197695665) (lf 141300197695665)) (node (lf 1843423) (lf 101166210834470) (lf 1843423) (lf 1843423)) (node (lf 3457321) (lf 1071938082557460500) (lf 3457321) (lf 3457321))) (node (node (lf 1008911880453030032) (lf 8043681219631762702360) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 40136939708425) (lf 1035951066443415604) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282196222757367775272) (lf 7305541231908302716936) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3490139) (lf 7305793443383040573466) (lf 3490139) (lf 3490139)))) (node (node (node (lf 22541666230281) (lf 954846692946640920) (lf 7453376415266868084784) (lf 22541666230281)) (node (lf 11068262641749675245580) (lf 116561923440716) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14295916739) (lf 9150566961834990714964) (lf 14295916739) (lf 14295916739)) (node (lf 7986798647) (lf 882806691161735176) (lf 7986798647) (lf 7986798647))) (node (node (lf 1187977) (lf 125351036780555) (lf 1187977) (lf 1187977)) (node (lf 136352328261784) (lf 1026926274868150312) (lf 136352328261784) (lf 136352328261784)) (node (lf 121510733439179) (lf 1103492968776024076) (lf 121510733439179) (lf 121510733439179)) (node (lf 3449251) (lf 101164465848332) (lf 3449251) (lf 3449251))) (node (node (lf 12416393353) (lf 1026943869403299936) (lf 12416393353) (lf 12416393353)) (node (lf 14161600707) (lf 9150503889449974857772) (lf 14161600707) (lf 14161600707)) (node (lf 15504007363) (lf 101166881873968) (lf 15504007363) (lf 15504007363)) (node (lf 3375413) (lf 6493992586751244533782) (lf 3375413) (lf 3375413))) (node (node (lf 12013887651) (lf 12885426216) (lf 12013887651) (lf 12013887651)) (node (lf 99740291233317385788735498) (lf 1117002666804314166) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315497005) (lf 5903633718300100444168) (lf 7315497005) (lf 7315497005)) (node (lf 3424613) (lf 891813892027105312) (lf 3424613) (lf 3424613)))))) (node (node (node (node (node (lf 155653) (lf 3457383) (lf 882793494874718240) (lf 155653)) (node (lf 55528894275619) (lf 15033172008) (lf 55528894275619) (lf 55528894275619)) (node (lf 981897982156300426) (lf 1035944469373550646) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 15906676909) (lf 7010438362724686807048) (lf 15906676909) (lf 15906676909))) (node (node (lf 79791760605864921497911300) (lf 83571944275992) (lf 104465953521726) (lf 79791760605864921497911300)) (node (lf 97318390292621) (lf 13691076684) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698569923) (lf 9371954912317672259668) (lf 14698569923) (lf 14698569923)) (node (lf 17114783975) (lf 7231979435594699227144) (lf 17114783975) (lf 17114783975))) (node (node (lf 1543675923) (lf 136348502523944) (lf 1543675923) (lf 1543675923)) (node (lf 12685041819) (lf 954873077803057192) (lf 12685041819) (lf 12685041819)) (node (lf 999920078253867210) (lf 1103489670777962516) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3211529) (lf 891789699013197836) (lf 3211529) (lf 3211529))) (node (node (lf 10404368998033136959498) (lf 125351439925259) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1613893) (lf 9371900847131911159852) (lf 1613893) (lf 1613893)) (node (lf 107598678076773038304280644) (lf 1103489672657010736) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3522869) (lf 6494001593950499291158) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1204359) (lf 3342703) (lf 101166076461092) (lf 1204359)) (node (lf 1026915284114751620) (lf 11543593004) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 112713566560397) (lf 8412670166292385923136) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040960177) (lf 6051252706886319079432) (lf 16040960177) (lf 16040960177))) (node (node (lf 1663115) (lf 12885426187) (lf 1071964470836527172) (lf 1663115)) (node (lf 4228259887) (lf 126458870415456) (lf 4228259887) (lf 4228259887)) (node (lf 121510330671253) (lf 9371972930014716657754) (lf 121510330671253) (lf 121510330671253)) (node (lf 893021) (lf 5534689831825006821388) (lf 893021) (lf 893021))) (node (node (lf 29138736029715) (lf 119852807651339) (lf 29138736029715) (lf 29138736029715)) (node (lf 69823350956087) (lf 1144030862041055272) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101305037) (lf 1103489671180615706) (lf 15101305037) (lf 15101305037)) (node (lf 3178773) (lf 8191075026037589147668) (lf 3178773) (lf 3178773))) (node (node (lf 10805829787) (lf 119856968712216) (lf 10805829787) (lf 10805829787)) (node (lf 125907840344261) (lf 900825483422728244) (lf 125907840344261) (lf 125907840344261)) (node (lf 108203214782563847118798886) (lf 134702925938750) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3211591) (lf 855785094336987158) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2483134469) (lf 3375485) (lf 909828290939273254) (lf 2483134469)) (node (lf 126455045701766) (lf 13422362678) (lf 126455045701766) (lf 126455045701766)) (node (lf 1695943) (lf 954873079279550536) (lf 1695943) (lf 1695943)) (node (lf 679987) (lf 7305649318299359805448) (lf 679987) (lf 679987))) (node (node (lf 385055) (lf 15301927012) (lf 385055) (lf 385055)) (node (lf 11215908654132547092496) (lf 864785690750451752) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 2040021) (lf 1103458883646619656) (lf 2040021) (lf 2040021)) (node (lf 14093884496544902529086) (lf 6051207673089068548108) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 84022336846697872777953286) (lf 1026926277217255488) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 106115691421881) (lf 1144040757645852712) (lf 106115691421881) (lf 106115691421881)) (node (lf 14967070879) (lf 1103490771363348516) (lf 14967070879) (lf 14967070879)) (node (lf 3178785) (lf 101165002719252) (lf 3178785) (lf 3178785))) (node (node (lf 10625756950164884619280) (lf 8412490000317058220056) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 12027628456416746422278) (lf 112157300195380) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 66527500755045) (lf 134706147213416) (lf 66527500755045) (lf 66527500755045)) (node (lf 3277139) (lf 8191264178321450680342) (lf 3277139) (lf 3277139)))) (node (node (node (lf 73735) (lf 123154362793995) (lf 7305766430581369323562) (lf 73735)) (node (lf 10994466657705893576714) (lf 12885770304) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1646737) (lf 9150566957436944203852) (lf 1646737) (lf 1646737)) (node (lf 958549) (lf 7305676339897124077576) (lf 958549) (lf 958549))) (node (node (lf 2214731789) (lf 9328558120) (lf 2214731789) (lf 2214731789)) (node (lf 34638307581975) (lf 125351036878888) (lf 34638307581975) (lf 34638307581975)) (node (lf 51133398278219) (lf 1103463281961631756) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105537) (lf 7453223273088327909388) (lf 2105537) (lf 2105537))) (node (node (lf 10268893333) (lf 1117002668079775816) (lf 10268893333) (lf 10268893333)) (node (lf 9445602263833815416992) (lf 1026915279751790636) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 2105569) (lf 1103512761730449446) (lf 2105569) (lf 2105569)) (node (lf 3260715) (lf 6125039690877872898070) (lf 3260715) (lf 3260715))) (node (node (lf 2886000675) (lf 9150503878454858579992) (lf 2886000675) (lf 2886000675)) (node (lf 13490512069) (lf 1117018059967332404) (lf 13490512069) (lf 13490512069)) (node (lf 109412288176133265261609034) (lf 5903624711100845686792) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3318163) (lf 738678306798600224) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 286731) (lf 3359083) (lf 6494001601647080685604) (lf 286731)) (node (lf 55528894308389) (lf 16643981352) (lf 55528894308389) (lf 55528894308389)) (node (lf 42336231399437) (lf 119853881704502) (lf 42336231399437) (lf 42336231399437)) (node (lf 61030076833839) (lf 8191029983444245594120) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 7379382255801213173892) (lf 327691) (lf 909835988728627270) (lf 7379382255801213173892)) (node (lf 103915728511117) (lf 123159530176596) (lf 103915728511117) (lf 103915728511117)) (node (lf 51132995624981) (lf 9371972926716181774420) (lf 51132995624981) (lf 51132995624981)) (node (lf 1693419988264583272) (lf 7453367386077380771848) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1812127763) (lf 918828887084204043) (lf 1812127763) (lf 1812127763)) (node (lf 12819194011) (lf 1144024264971190312) (lf 12819194011) (lf 12819194011)) (node (lf 999919527894007962) (lf 738672810515529750) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3326217) (lf 6124994653782087483412) (lf 3326217) (lf 3326217))) (node (node (lf 981871590588432522) (lf 1117019160485757030) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 46734412128323) (lf 9371927868729675431980) (lf 46734412128323) (lf 46734412128323)) (node (lf 107598678076773038304034852) (lf 134701986414640) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3522871) (lf 747680008495218710) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1335435) (lf 3424627) (lf 7453376408669798318116) (lf 1335435)) (node (lf 30239724216359) (lf 12885426228) (lf 30239724216359) (lf 30239724216359)) (node (lf 13758931085) (lf 9371900858127027437632) (lf 13758931085) (lf 13758931085)) (node (lf 1941681) (lf 828750301493461000) (lf 1941681) (lf 1941681))) (node (node (lf 81000834017446539126980612) (lf 13691314252) (lf 999907975907491910) (lf 81000834017446539126980612)) (node (lf 7449468971) (lf 126459138850916) (lf 7449468971) (lf 7449468971)) (node (lf 1827015) (lf 8486529217773582450784) (lf 1827015) (lf 1827015)) (node (lf 2105565) (lf 6124985642184786214924) (lf 2105565) (lf 2105565))) (node (node (lf 10182836929063844724740) (lf 126453166161972) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11732696719070564040734) (lf 1117012562409111592) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 53332690034767) (lf 134702523744288) (lf 53332690034767) (lf 53332690034767)) (node (lf 3211543) (lf 7231862348601457147924) (lf 3211543) (lf 3211543))) (node (node (lf 10671579287) (lf 10201415704) (lf 10671579287) (lf 10671579287)) (node (lf 117111747289221) (lf 1026926274868150324) (lf 117111747289221) (lf 117111747289221)) (node (lf 131407143526567) (lf 107759992111172) (lf 131407143526567) (lf 131407143526567)) (node (lf 3342663) (lf 101165136936982) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4630814725) (lf 3473789) (lf 7305793449980110340134) (lf 4630814725)) (node (lf 26940786663433) (lf 15033172022) (lf 26940786663433) (lf 26940786663433)) (node (lf 14966972619) (lf 1008916274808094792) (lf 14966972619) (lf 14966972619)) (node (lf 2007251) (lf 6494001586253917896712) (lf 2007251) (lf 2007251))) (node (node (lf 1187979) (lf 15435874315) (lf 1187979) (lf 1187979)) (node (lf 12953460881) (lf 1008900880973791272) (lf 12953460881) (lf 12953460881)) (node (lf 1843353) (lf 1103469878763061256) (lf 1843353) (lf 1843353)) (node (lf 1153061708850118878) (lf 828744804203675660) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 87421443301523) (lf 918844284206678088) (lf 87421443301523) (lf 87421443301523)) (node (lf 141300197744825) (lf 94561624293420) (lf 141300197744825) (lf 141300197744825)) (node (lf 9371954918371161129118) (lf 90168208719908) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3195173) (lf 882786897804951572) (lf 3195173) (lf 3195173))) (node (node (lf 106113677861009) (lf 83569997692952) (lf 106113677861009) (lf 106113677861009)) (node (lf 12027736546106338197510) (lf 1026937269984591924) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 66527500754985) (lf 5903588682303826657288) (lf 66527500754985) (lf 66527500754985)) (node (lf 3473749) (lf 1071939182069088278) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1122439) (lf 83571943735320) (lf 909820590197129258) (lf 1122439)) (node (lf 94569476931722) (lf 116561655005256) (lf 94569476931722) (lf 94569476931722)) (node (lf 6107603027) (lf 9150611993433217990732) (lf 6107603027) (lf 6107603027)) (node (lf 2007253) (lf 7010555456314998652936) (lf 2007253) (lf 2007253))) (node (node (lf 3288604689) (lf 109960491499560) (lf 3288604689) (lf 3288604689)) (node (lf 11437512780695877238806) (lf 123151745204264) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 50033349713947) (lf 1103472078054785036) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195139) (lf 7453232280287582666764) (lf 3195139) (lf 3195139))) (node (node (lf 10268893321) (lf 112157300195339) (lf 10268893321) (lf 10268893321)) (node (lf 5570601027) (lf 8412616112101741101100) (lf 5570601027) (lf 5570601027)) (node (lf 6913040483) (lf 134702523826218) (lf 6913040483) (lf 6913040483)) (node (lf 3457325) (lf 7010483406417541988374) (lf 3457325) (lf 3457325))) (node (node (lf 11208532131) (lf 9150593950447406153752) (lf 11208532131) (lf 11208532131)) (node (lf 13490495625) (lf 139646433312820) (lf 13490495625) (lf 13490495625)) (node (lf 109412288176132714901618730) (lf 828743704423596040) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3440993) (lf 747685506053357600) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 548899) (lf 3506539) (lf 8781397866791225835556) (lf 548899)) (node (lf 88255274378863047984037892) (lf 105564659515436) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12249052438445024641036) (lf 1144039658134208566) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 69826438291503) (lf 6125012661583527231496) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1138699) (lf 1105972) (lf 130854232637544) (lf 1138699)) (node (lf 6936768500368374268044) (lf 136353669906516) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12544308438262509879316) (lf 1144030862041235540) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16712130745) (lf 7453376393276635529224) (lf 16712130745) (lf 16712130745))) (node (node (lf 14161191059) (lf 94565113888779) (lf 14161191059) (lf 14161191059)) (node (lf 104466222497946) (lf 1026932871938015272) (lf 104466222497946) (lf 104466222497946)) (node (lf 6241869901) (lf 1103489670912180246) (lf 6241869901) (lf 6241869901)) (node (lf 3260685) (lf 7305586274501646270484) (lf 3260685) (lf 3260685))) (node (node (lf 4228128799) (lf 10200875032) (lf 4228128799) (lf 4228128799)) (node (lf 55531042086981) (lf 1026915280154820652) (lf 55531042086981) (lf 55531042086981)) (node (lf 9003074083391570215076) (lf 134703463465030) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3309887) (lf 7305676347593705472022) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1597603) (lf 3408249) (lf 1071946878650482724) (lf 1597603)) (node (lf 56628540203047) (lf 14630469684) (lf 56628540203047) (lf 56628540203047)) (node (lf 1695823) (lf 9371972915721065496640) (lf 1695823) (lf 1695823)) (node (lf 974947) (lf 7453205256490795139080) (lf 974947) (lf 974947))) (node (node (lf 918813498284261508) (lf 14227767307) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1450033) (lf 15435907174) (lf 1450033) (lf 1450033)) (node (lf 1630359) (lf 1144037459111002208) (lf 1630359) (lf 1630359)) (node (lf 2007229) (lf 7010429357724455305228) (lf 2007229) (lf 2007229))) (node (node (lf 117108257235077) (lf 109960491499574) (lf 117108257235077) (lf 117108257235077)) (node (lf 17114325151) (lf 123152416636968) (lf 17114325151) (lf 17114325151)) (node (lf 69825364451359) (lf 1103503965234642976) (lf 69825364451359) (lf 69825364451359)) (node (lf 3326231) (lf 7305658332095684329492) (lf 3326231) (lf 3326231))) (node (node (lf 14966579351) (lf 83566373699608) (lf 14966579351) (lf 14966579351)) (node (lf 7822338331541218279556) (lf 981894675969933364) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 131407143297191) (lf 1103503967784779846) (lf 131407143297191) (lf 131407143297191)) (node (lf 3244363) (lf 7305793441184017317910) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13221568645) (lf 3383707) (lf 8781541983078813581350) (lf 13221568645)) (node (lf 57727649128485) (lf 16643981366) (lf 57727649128485) (lf 57727649128485)) (node (lf 16040845519) (lf 9150620998433449492552) (lf 16040845519) (lf 16040845519)) (node (lf 2023603) (lf 7305658325498614562824) (lf 2023603) (lf 2023603))) (node (node (lf 1302667) (lf 1138794) (lf 1302667) (lf 1302667)) (node (lf 3557187619) (lf 1144008871808172072) (lf 3557187619) (lf 3557187619)) (node (lf 16711950549) (lf 1103475376321282056) (lf 16711950549) (lf 16711950549)) (node (lf 1148553160883421374) (lf 7453178237092054122508) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 711652314142883974) (lf 1008916276754251848) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 106115557171361) (lf 1008900880973856812) (lf 106115557171361) (lf 106115557171361)) (node (lf 1585320401457348640) (lf 792724802137096230) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3309863) (lf 8781541973183208931348) (lf 3309863) (lf 3309863))) (node (node (lf 1008911880453079192) (lf 8265006119719660945432) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 8486430125394151096454) (lf 1008926169741606964) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 57731139051561) (lf 6493884492663606050824) (lf 57731139051561) (lf 57731139051561)) (node (lf 3391835) (lf 8781442897289941483546) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1122313) (lf 864774700399067160) (lf 1071957878195994672) (lf 1122313)) (node (lf 24741897609229) (lf 13422641224) (lf 24741897609229) (lf 24741897609229)) (node (lf 12470404363979179180050) (lf 9372062994310682837068) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 8121147447) (lf 8191147077034557440008) (lf 8121147447) (lf 8121147447))) (node (node (lf 1187981) (lf 119856096297000) (lf 1187981) (lf 1187981)) (node (lf 16644571321) (lf 136347495350312) (lf 16644571321) (lf 16644571321)) (node (lf 104576584816600607743361050) (lf 1103486371706159116) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3293443) (lf 7305703363693911605260) (lf 3293443) (lf 3293443))) (node (node (lf 12416393365) (lf 1035944471588290644) (lf 12416393365) (lf 12416393365)) (node (lf 14161584323) (lf 7822338316140471222316) (lf 14161584323) (lf 14161584323)) (node (lf 15504023779) (lf 1103490771766001706) (lf 15504023779) (lf 15504023779)) (node (lf 3211569) (lf 720658410730946582) (lf 3211569) (lf 3211569))) (node (node (lf 11476983971) (lf 11543085096) (lf 11476983971) (lf 11476983971)) (node (lf 58829979623499) (lf 954873077803057206) (lf 58829979623499) (lf 58829979623499)) (node (lf 7315742765) (lf 8191020976244990836744) (lf 7315742765) (lf 7315742765)) (node (lf 3162467) (lf 792721502327144480) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1204357) (lf 3244399) (lf 7305703376888051138596) (lf 1204357)) (node (lf 94569074278532) (lf 119858310889516) (lf 94569074278532) (lf 94569074278532)) (node (lf 13758980293) (lf 9150485886046581620800) (lf 13758980293) (lf 13758980293)) (node (lf 17114718439) (lf 7010456377123196321800) (lf 17114718439) (lf 17114718439))) (node (node (lf 614411) (lf 1105974) (lf 8191246189211708604484) (lf 614411)) (node (lf 8707709974640019669132) (lf 14630600794) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14295916741) (lf 9150593986731289870426) (lf 14295916741) (lf 14295916741)) (node (lf 1007723) (lf 8191264170624869285896) (lf 1007723) (lf 1007723))) (node (node (lf 12013756563) (lf 109960223064116) (lf 12013756563) (lf 12013756563)) (node (lf 1548461) (lf 1008922871206674472) (lf 1548461) (lf 1548461)) (node (lf 15101305051) (lf 738675009538785306) (lf 15101305051) (lf 15101305051)) (node (lf 3244303) (lf 6125039689778361270292) (lf 3244303) (lf 3244303))) (node (node (lf 6375596059) (lf 105563317338136) (lf 6375596059) (lf 6375596059)) (node (lf 117111747289283) (lf 1144008871808679980) (lf 117111747289283) (lf 117111747289283)) (node (lf 61029942616103) (lf 130854232744046) (lf 61029942616103) (lf 61029942616103)) (node (lf 3522881) (lf 7305703369191469744150) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1409359877) (lf 3506553) (lf 792724800862027814) (lf 1409359877)) (node (lf 88859811120685952352403462) (lf 868404) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6375989319) (lf 918844282260521032) (lf 6375989319) (lf 6375989319)) (node (lf 1007699) (lf 6125057697579801018376) (lf 1007699) (lf 1007699))) (node (node (lf 139275) (lf 14630871130) (lf 139275) (lf 139275)) (node (lf 35737416605713) (lf 17046683754) (lf 35737416605713) (lf 35737416605713)) (node (lf 14966907031) (lf 1117018059967381604) (lf 14966907031) (lf 14966907031)) (node (lf 1153055660864929980) (lf 8191020978444014092300) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 954846693886673028) (lf 126453166161974) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 175926223028272) (lf 1117018059967332392) (lf 175926223028272) (lf 175926223028272)) (node (lf 140202833862875) (lf 134702523777060) (lf 140202833862875) (lf 140202833862875)) (node (lf 3244315) (lf 7231916391796985692180) (lf 3244315) (lf 3244315))) (node (node (lf 53330676293663) (lf 1026904284635398168) (lf 53330676293663) (lf 53330676293663)) (node (lf 8412670172896167501956) (lf 1144024264971190324) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1071983720075411622) (lf 1103503968053215306) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3375437) (lf 7453376400973216923670) (lf 3375437) (lf 3375437)))) (node (node (node (lf 11074183301) (lf 1105931) (lf 828759099868315690) (lf 11074183301)) (node (lf 10920940892388331929608) (lf 116561118134336) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 1679561) (lf 8412670172889455689804) (lf 1679561) (lf 1679561)) (node (lf 1108019663920054450) (lf 8781397851398063046664) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1695903) (lf 17046683659) (lf 1695903) (lf 1695903)) (node (lf 1387172460461703204) (lf 112155286732840) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 16711950489) (lf 1103489669972656136) (lf 16711950489) (lf 16711950489)) (node (lf 17249067201) (lf 7305631306099873546252) (lf 17249067201) (lf 17249067201))) (node (node (lf 18143619768329) (lf 1035937874786959432) (lf 18143619768329) (lf 18143619768329)) (node (lf 141300197630113) (lf 1116987273641361452) (lf 141300197630113) (lf 141300197630113)) (node (lf 15101321377) (lf 1103489671985922086) (lf 15101321377) (lf 15101321377)) (node (lf 3522857) (lf 5903651740395191353366) (lf 3522857) (lf 3522857))) (node (node (lf 1335331) (lf 8265042148516679974936) (lf 1335331) (lf 1335331)) (node (lf 57729259986953) (lf 1117015860944044084) (lf 57729259986953) (lf 57729259986953)) (node (lf 13282196222757233557544) (lf 7453115184498247565320) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3162463) (lf 7453376403172240179226) (lf 3162463) (lf 3162463)))) (node (node (node (lf 40133852274697) (lf 981868290710913048) (lf 891809490222497840) (lf 40133852274697)) (node (lf 11068532859376786292772) (lf 119860458373196) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14295916691) (lf 9371927890719907987540) (lf 14295916691) (lf 14295916691)) (node (lf 13798732086666477748278) (lf 891813890416492552) (lf 13798732086666477748278) (lf 13798732086666477748278))) (node (node (lf 11879587985) (lf 126452897726504) (lf 11879587985) (lf 11879587985)) (node (lf 136352328261784) (lf 1035933474257109032) (lf 136352328261784) (lf 136352328261784)) (node (lf 121510733373595) (lf 1103503963892465676) (lf 121510733373595) (lf 121510733373595)) (node (lf 3514795) (lf 7305766414088694906892) (lf 3514795) (lf 3514795))) (node (node (lf 6789122479188201341064) (lf 1035951068658057312) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 15235342531) (lf 9371864818334892130348) (lf 15235342531) (lf 15235342531)) (node (lf 15504007331) (lf 134702523875376) (lf 15504007331) (lf 15504007331)) (node (lf 3391797) (lf 828752501456273430) (lf 3391797) (lf 3391797))) (node (node (lf 15235113123) (lf 13422362664) (lf 15235113123) (lf 15235113123)) (node (lf 120410416455883) (lf 1144024264971190326) (lf 120410416455883) (lf 120410416455883)) (node (lf 1941733) (lf 6051207670890045292552) (lf 1941733) (lf 1941733)) (node (lf 3457381) (lf 909828290536620064) (lf 3457381) (lf 3457381)))))) (node (node (node (node (node (lf 286725) (lf 3506535) (lf 7453376406470775062560) (lf 286725)) (node (lf 29140078370853) (lf 15301640232) (lf 29140078370853) (lf 29140078370853)) (node (lf 981896882577490058) (lf 116555346772022) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 15906480301) (lf 7231799291609604079624) (lf 15906480301) (lf 15906480301))) (node (node (lf 79791760605869319544422404) (lf 1116976279532273688) (lf 891820490707484740) (lf 79791760605869319544422404)) (node (lf 95119232770189) (lf 136353133035596) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698569875) (lf 8486529211176512684116) (lf 14698569875) (lf 14698569875)) (node (lf 2089207) (lf 7453340364479616499720) (lf 2089207) (lf 2089207))) (node (node (lf 1812111379) (lf 136348770959400) (lf 1812111379) (lf 1812111379)) (node (lf 12684976283) (lf 1026930672914726952) (lf 12684976283) (lf 12684976283)) (node (lf 999920078253867162) (lf 882786899080019988) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3227913) (lf 8781541968785162420236) (lf 3227913) (lf 3227913))) (node (node (lf 10671579283) (lf 1117018061242564708) (lf 10671579283) (lf 10671579283)) (node (lf 42336097181763) (lf 8265123224305089069100) (lf 42336097181763) (lf 42336097181763)) (node (lf 107598678076773038304280612) (lf 1103490772168654896) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3359031) (lf 828753600967917590) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1335431) (lf 3482023) (lf 7305766427282834440228) (lf 1335431)) (node (lf 125355869642884) (lf 136350985551916) (lf 125355869642884) (lf 125355869642884)) (node (lf 121509793849485) (lf 8486457142587358347328) (lf 121509793849485) (lf 121509793849485)) (node (lf 2105583) (lf 6125039683181291503624) (lf 2105583) (lf 2105583))) (node (node (lf 1155085) (lf 13422878792) (lf 8191264204709729747014) (lf 1155085)) (node (lf 7449485359) (lf 15033253984) (lf 7449485359) (lf 7449485359)) (node (lf 9003002017000365523092) (lf 1117012562409242714) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1711434936395595868) (lf 5682263784414951669772) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 46732801122323) (lf 123154362794036) (lf 46732801122323) (lf 46732801122323)) (node (lf 69823216672815) (lf 1008926169741606952) (lf 69823216672815) (lf 69823216672815)) (node (lf 14832804045) (lf 1103472079396962336) (lf 14832804045) (lf 14832804045)) (node (lf 3195157) (lf 720657311219318804) (lf 3195157) (lf 3195157))) (node (node (lf 10805829783) (lf 123155503644696) (lf 10805829783) (lf 10805829783)) (node (lf 125908377215173) (lf 954868679756480564) (lf 125908377215173) (lf 125908377215173)) (node (lf 108202919607636519910162470) (lf 1103490773510832196) (lf 108202919607636519910162470) (lf 108202919607636519910162470)) (node (lf 3227975) (lf 882806692101259286) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4630618117) (lf 3391869) (lf 999900283486847014) (lf 4630618117)) (node (lf 26940786663461) (lf 13690830902) (lf 26940786663461) (lf 26940786663461)) (node (lf 1827023) (lf 9150539933640156676168) (lf 1827023) (lf 1827023)) (node (lf 111830139851395718072385586) (lf 7453223270889304653832) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 647199) (lf 15301640203) (lf 647199) (lf 647199)) (node (lf 106114751766673) (lf 900814488306286632) (lf 106114751766673) (lf 106114751766673)) (node (lf 1745049) (lf 1103463281693196296) (lf 1745049) (lf 1745049)) (node (lf 14093884496544902398014) (lf 6124994649384040972300) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10256524826167014998022) (lf 1035933476472012864) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 106115691421873) (lf 136347495776296) (lf 106115691421873) (lf 106115691421873)) (node (lf 140202699612367) (lf 1103492970386636836) (lf 140202699612367) (lf 140202699612367)) (node (lf 3211553) (lf 8191210134026410508308) (lf 3211553) (lf 3211553))) (node (node (lf 87046201075363972919787536) (lf 1026904284635496472) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 98531217785703672605851654) (lf 1117004865827602484) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731273498697) (lf 5460866824533992112136) (lf 57731273498697) (lf 57731273498697)) (node (lf 3375445) (lf 909809595080851478) (lf 3375445) (lf 3375445)))) (node (node (node (lf 188423) (lf 10201653272) (lf 882798992432857130) (lf 188423)) (node (lf 90068884478223274941366282) (lf 136352327729216) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1843345) (lf 8412724216084984234060) (lf 1843345) (lf 1843345)) (node (lf 958517) (lf 7453250292487068925960) (lf 958517) (lf 958517))) (node (node (lf 3288473613) (lf 9060139048) (lf 3288473613) (lf 3288473613)) (node (lf 11437260579116744491030) (lf 136347495333928) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 51133398212635) (lf 1103464381473275916) (lf 51133398212635) (lf 51133398212635)) (node (lf 17248821441) (lf 738667311682322444) (lf 17248821441) (lf 17248821441))) (node (node (lf 101715631349911) (lf 954875280248963148) (lf 101715631349911) (lf 101715631349911)) (node (lf 1597507) (lf 7527136367765052981292) (lf 1597507) (lf 1597507)) (node (lf 1843361) (lf 1071947979034574886) (lf 1843361) (lf 1843361)) (node (lf 3309867) (lf 6272613643467817746454) (lf 3309867) (lf 3309867))) (node (node (lf 3422871587) (lf 9371900836136794882072) (lf 3422871587) (lf 3422871587)) (node (lf 1646791) (lf 1144039658134208564) (lf 1646791) (lf 1646791)) (node (lf 109412288176133265261609002) (lf 6051198663690790535176) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3342687) (lf 6494001599448057430048) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 548875) (lf 3391851) (lf 828753601907441700) (lf 548875)) (node (lf 29140078338053) (lf 17046683688) (lf 29140078338053) (lf 29140078338053)) (node (lf 51132458688525) (lf 1026943867054456886) (lf 51132458688525) (lf 51132458688525)) (node (lf 69826438324303) (lf 675614717875765256) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 900799099506311300) (lf 1138728) (lf 108864000032838) (lf 900799099506311300)) (node (lf 130304007577741) (lf 125358553464916) (lf 130304007577741) (lf 130304007577741)) (node (lf 46734814781461) (lf 1035944469642133588) (lf 46734814781461) (lf 46734814781461)) (node (lf 1693419988264583272) (lf 8191237149027105013768) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10134659219) (lf 1026915279751708683) (lf 10134659219) (lf 10134659219)) (node (lf 12013887643) (lf 954875276826345512) (lf 12013887643) (lf 12013887643)) (node (lf 1810525) (lf 765694408279801878) (lf 1810525) (lf 1810525)) (node (lf 3178765) (lf 6272568606372032331796) (lf 3178765) (lf 3178765))) (node (node (lf 1302559) (lf 1117019160754192486) (lf 1302559) (lf 1302559)) (node (lf 46734412161093) (lf 8412724198492798189612) (lf 46734412161093) (lf 46734412161093)) (node (lf 125909316706469) (lf 1071953476592713776) (lf 125909316706469) (lf 125909316706469)) (node (lf 3162431) (lf 8781397859094644441110) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1597579) (lf 3162487) (lf 891802893152731172) (lf 1597579)) (node (lf 56628540153895) (lf 13422362676) (lf 56628540153895) (lf 56628540153895)) (node (lf 14832738445) (lf 8486529200181396406336) (lf 14832738445) (lf 14832738445)) (node (lf 2105521) (lf 7010483398720960593928) (lf 2105521) (lf 2105521))) (node (node (lf 112711552868493) (lf 13690830859) (lf 8781650087062056714310) (lf 112711552868493)) (node (lf 4228243495) (lf 15301689444) (lf 4228243495) (lf 4228243495)) (node (lf 2023647) (lf 1026943867457142880) (lf 2023647) (lf 2023647)) (node (lf 2105533) (lf 6272559594774731063308) (lf 2105533) (lf 2105533))) (node (node (lf 10182981044251920580612) (lf 136348770959412) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12953575583) (lf 1144034160575987752) (lf 12953575583) (lf 12953575583)) (node (lf 69825498701915) (lf 101165808181280) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227927) (lf 738671709728833556) (lf 3227927) (lf 3227927))) (node (node (lf 12819095707) (lf 136349643374616) (lf 12819095707) (lf 12819095707)) (node (lf 125907840311429) (lf 1035933474257109044) (lf 125907840311429) (lf 125907840311429)) (node (lf 127008828350631) (lf 134703328591940) (lf 127008828350631) (lf 127008828350631)) (node (lf 3457353) (lf 7231979443291280621590) (lf 3457353) (lf 3457353)))) (node (node (node (lf 9463472261) (lf 3506557) (lf 882796793409601574) (lf 9463472261)) (node (lf 57727649128487) (lf 15301640246) (lf 57727649128487) (lf 57727649128487)) (node (lf 16040714443) (lf 8486529204579442917448) (lf 16040714443) (lf 16040714443)) (node (lf 2007219) (lf 828753600028393480) (lf 2007219) (lf 2007219))) (node (node (lf 1187975) (lf 15436177510) (lf 1187975) (lf 1187975)) (node (lf 105564995944592) (lf 1026915279751708712) (lf 105564995944592) (lf 105564995944592)) (node (lf 2040009) (lf 720650715424620552) (lf 2040009) (lf 2040009)) (node (lf 1153061708850118846) (lf 7305586270103599759372) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 10268893331) (lf 918844284475113544) (lf 10268893331) (lf 10268893331)) (node (lf 106115691323553) (lf 864785690750517292) (lf 106115691323553) (lf 106115691323553)) (node (lf 1843297) (lf 1103512761596231716) (lf 1843297) (lf 1843297)) (node (lf 3162407) (lf 7453376399873705295892) (lf 3162407) (lf 3162407))) (node (node (lf 123708011454617) (lf 1116976278525100056) (lf 123708011454617) (lf 123708011454617)) (node (lf 15503794375) (lf 1035944469373550644) (lf 15503794375) (lf 15503794375)) (node (lf 57731273269289) (lf 6051162634893771505672) (lf 57731273269289) (lf 57731273269289)) (node (lf 3490133) (lf 828753601236353050) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1237127) (lf 83572212170776) (lf 891813893100847152) (lf 1237127)) (node (lf 1417261) (lf 123158724870216) (lf 1417261) (lf 1417261)) (node (lf 5704933443) (lf 9371972922318135263308) (lf 5704933443) (lf 5704933443)) (node (lf 2023543) (lf 7231916385199915925512) (lf 2023543) (lf 2023543))) (node (node (lf 9731940489) (lf 112159514787880) (lf 9731940489) (lf 9731940489)) (node (lf 11437512784544503480342) (lf 125351036895272) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 104576584825608357357961290) (lf 1103475376589717516) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3227907) (lf 747674510937079820) (lf 3227907) (lf 3227907))) (node (node (lf 12416393367) (lf 1008922873824018516) (lf 12416393367) (lf 12416393367)) (node (lf 5033746499) (lf 8486403088396713525292) (lf 5033746499) (lf 5033746499)) (node (lf 7181475939) (lf 101166479269930) (lf 7181475939) (lf 7181475939)) (node (lf 3506477) (lf 7231844335302459260950) (lf 3506477) (lf 3506477))) (node (node (lf 11476967587) (lf 9371954879332323426328) (lf 11476967587) (lf 11476967587)) (node (lf 13490495625) (lf 1116998268757737526) (lf 13490495625) (lf 13490495625)) (node (lf 1941613) (lf 7231790284410349322248) (lf 1941613) (lf 1941613)) (node (lf 3490145) (lf 7305676353091263610912) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539307) (lf 765702103586127908) (lf 77978150488493595035746308)) (node (lf 88255274414891845003001860) (lf 109962706092076) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12249124504285601153036) (lf 139646433312822) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 13503516619794991923246) (lf 6272586614173472079880) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 106507) (lf 425995) (lf 882809987549134910) (lf 106507)) (node (lf 8707709976289488486564) (lf 139652204838996) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12544308434414017740820) (lf 9372062998708729348180) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 17249018041) (lf 8191246156226359771144) (lf 17249018041) (lf 17249018041))) (node (node (lf 10403111059) (lf 94567328989228) (lf 10403111059) (lf 10403111059)) (node (lf 103366039781530) (lf 1035940071326973992) (lf 103366039781530) (lf 103366039781530)) (node (lf 6510321749) (lf 1103490770423824406) (lf 6510321749) (lf 6510321749)) (node (lf 3293453) (lf 7453160227091591118868) (lf 3293453) (lf 3293453))) (node (node (lf 6375612447) (lf 94568200896536) (lf 6375612447) (lf 6375612447)) (node (lf 97926090784102505085681668) (lf 9150611975841031946284) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1099008066820014244) (lf 134703731900490) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3350935) (lf 7453250300183650320406) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7158066364012550996100) (lf 3424633) (lf 828755801064947750) (lf 7158066364012550996100)) (node (lf 88858040197222780681601030) (lf 15033172020) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5302214727) (lf 7822338331533634011208) (lf 5302214727) (lf 5302214727)) (node (lf 974931) (lf 8191075019440519381000) (lf 974931) (lf 974931))) (node (node (lf 7527046280383705464964) (lf 14228217940) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 35737416622125) (lf 136354877866086) (lf 35737416622125) (lf 35737416622125)) (node (lf 2023575) (lf 9372063005305799114848) (lf 2023575) (lf 2023575)) (node (lf 1941725) (lf 7231790286609372577804) (lf 1941725) (lf 1941725))) (node (node (lf 83572884127876) (lf 119852807667723) (lf 83572884127876) (lf 83572884127876)) (node (lf 139650863194270) (lf 1117015860944044072) (lf 139650863194270) (lf 139650863194270)) (node (lf 12913153249393756454942) (lf 134700912672800) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3490073) (lf 8191102047635353419796) (lf 3490073) (lf 3490073))) (node (node (lf 14966841503) (lf 900803493189976088) (lf 14966841503) (lf 14966841503)) (node (lf 8412634141899923931268) (lf 1026930672914726964) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 135805189808295) (lf 108859503738950) (lf 135805189808295) (lf 135805189808295)) (node (lf 3260747) (lf 7453367393773962166294) (lf 3260747) (lf 3260747)))) (node (node (node (lf 10000375941) (lf 3408255) (lf 8191264187117543702566) (lf 10000375941)) (node (lf 57727112224777) (lf 17046683702) (lf 57727112224777) (lf 57727112224777)) (node (lf 1695949) (lf 1117002666804592712) (lf 1695949) (lf 1695949)) (node (lf 1859795) (lf 7453232278088559411208) (lf 1859795) (lf 1859795))) (node (node (lf 1695883) (lf 16644104312) (lf 1695883) (lf 1695883)) (node (lf 3557187603) (lf 3624304680) (lf 3557187603) (lf 3557187603)) (node (lf 15101239449) (lf 1103478674856214536) (lf 15101239449) (lf 15101239449)) (node (lf 17249067257) (lf 693631315408535564) (lf 17249067257) (lf 17249067257))) (node (node (lf 1253401) (lf 1008916277022687304) (lf 1253401) (lf 1253401)) (node (lf 106115557105825) (lf 1026915279751774252) (lf 106115557105825) (lf 106115557105825)) (node (lf 193520556818464) (lf 101166210785318) (lf 193520556818464) (lf 193520556818464)) (node (lf 3326247) (lf 909808495569223700) (lf 3326247) (lf 3326247))) (node (node (lf 1008911880453079184) (lf 7527172385566955733016) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1646665) (lf 1117012562409111604) (lf 1646665) (lf 1646665)) (node (lf 66527500509225) (lf 828739306377019400) (lf 66527500509225) (lf 66527500509225)) (node (lf 3440987) (lf 891813891624452122) (lf 3440987) (lf 3440987)))) (node (node (node (lf 40133852209157) (lf 900803497418096664) (lf 7453367408067613327408) (lf 40133852209157)) (node (lf 26941055082509) (lf 136352864600136) (lf 26941055082509) (lf 26941055082509)) (node (lf 1745107) (lf 8412697198885266473044) (lf 1745107) (lf 1745107)) (node (lf 8523800679) (lf 792708308187611144) (lf 8523800679) (lf 8523800679))) (node (node (lf 10805715081) (lf 123154362794024) (lf 10805715081) (lf 10805715081)) (node (lf 136352328261784) (lf 139646432886824) (lf 136352328261784) (lf 136352328261784)) (node (lf 122610379350219) (lf 1103489670241091596) (lf 122610379350219) (lf 122610379350219)) (node (lf 3318163) (lf 792710507210866700) (lf 3318163) (lf 3318163))) (node (node (lf 10805780617) (lf 116557293109332) (lf 10805780617) (lf 10805780617)) (node (lf 15235326147) (lf 8412634126500250615852) (lf 15235326147) (lf 15235326147)) (node (lf 15369789635) (lf 1103492970789290026) (lf 15369789635) (lf 15369789635)) (node (lf 3244337) (lf 6125057705276382412822) (lf 3244337) (lf 3244337))) (node (node (lf 12013854883) (lf 426024) (lf 12013854883) (lf 12013854883)) (node (lf 99739700883462732043010058) (lf 1035937872303685686) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7315693645) (lf 666607518621007880) (lf 7315693645) (lf 7315693645)) (node (lf 3375461) (lf 855785095008075808) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 1335429) (lf 3260783) (lf 7453277329477995986980) (lf 1335429)) (node (lf 125355869642914) (lf 123156845821996) (lf 125355869642914) (lf 125355869642914)) (node (lf 14832738507) (lf 8412634137495366893632) (lf 14832738507) (lf 14832738507)) (node (lf 16040911055) (lf 7453178234893030866952) (lf 16040911055) (lf 16040911055))) (node (node (lf 1155211) (lf 442379) (lf 8781541999571487998020) (lf 1155211)) (node (lf 8707709976289488437388) (lf 136354072559706) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14832804037) (lf 9371954915616207143002) (lf 14832804037) (lf 14832804037)) (node (lf 1007707) (lf 909801898499457032) (lf 1007707) (lf 1007707))) (node (node (lf 14161240211) (lf 109960491499572) (lf 14161240211) (lf 14161240211)) (node (lf 12953559213) (lf 1026937269984591912) (lf 12953559213) (lf 12953559213)) (node (lf 14832853205) (lf 765696607303057434) (lf 14832853205) (lf 14832853205)) (node (lf 3260687) (lf 828750302298767380) (lf 3260687) (lf 3260687))) (node (node (lf 4228112407) (lf 109961363914776) (lf 4228112407) (lf 4228112407)) (node (lf 125907840311491) (lf 109955995058228) (lf 125907840311491) (lf 125907840311491)) (node (lf 57731273252903) (lf 1103489673596534846) (lf 57731273252903) (lf 57731273252903)) (node (lf 3547567) (lf 7453277321781414592534) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483101701) (lf 3539321) (lf 855785095410728998) (lf 2483101701)) (node (lf 11208507526) (lf 16643981364) (lf 11208507526) (lf 11208507526)) (node (lf 7449731143) (lf 9150503904843137646664) (lf 7449731143) (lf 7449731143)) (node (lf 1007667) (lf 6272631650169745866760) (lf 1007667) (lf 1007667))) (node (node (lf 253969) (lf 15033491552) (lf 253969) (lf 253969)) (node (lf 91880723694654925561987088) (lf 139654620758136) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1108007568218308758) (lf 1144039658134257764) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 2089087) (lf 666609717644263436) (lf 2089087) (lf 2089087))) (node (node (lf 116558232961156) (lf 136348770959414) (lf 116558232961156) (lf 116558232961156)) (node (lf 175926223028256) (lf 1144039658134208552) (lf 175926223028256) (lf 175926223028256)) (node (lf 17114603743) (lf 101166076616740) (lf 17114603743) (lf 17114603743)) (node (lf 3277083) (lf 7305703368091958116372) (lf 3277083) (lf 3277083))) (node (node (lf 53330676293657) (lf 1035911484024356888) (lf 53330676293657) (lf 53330676293657)) (node (lf 1630279) (lf 954875276826345524) (lf 1630279) (lf 1630279)) (node (lf 1108012517094375590) (lf 134703731245130) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3391821) (lf 8191246163922941165590) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13221666949) (lf 9060024331) (lf 792726999885283370) (lf 13221666949)) (node (lf 10920940892388331913224) (lf 123158187999296) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 1843405) (lf 954875278302806092) (lf 1843405) (lf 1843405)) (node (lf 2007157) (lf 6494019600652427411464) (lf 2007157) (lf 2007157))) (node (node (lf 927828394321723526) (lf 94560953106443) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 1387172460461703188) (lf 116553870114856) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 16711753881) (lf 1103490769484300296) (lf 16711753881) (lf 16711753881)) (node (lf 2105593) (lf 720652913172807692) (lf 2105593) (lf 2105593))) (node (node (lf 18143619751945) (lf 109960223342664) (lf 18143619751945) (lf 18143619751945)) (node (lf 9445602264933595545776) (lf 1144008871808237612) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15101321377) (lf 1103490771497566246) (lf 15101321377) (lf 15101321377)) (node (lf 3162411) (lf 6493947550754970746902) (lf 3162411) (lf 3162411))) (node (node (lf 2617548835) (lf 8412616101106624823320) (lf 2617548835) (lf 2617548835)) (node (lf 57729259970569) (lf 1144037459110920244) (lf 57729259970569) (lf 57729259970569)) (node (lf 61030211084363) (lf 8190984947447971807240) (lf 61030211084363) (lf 61030211084363)) (node (lf 3211615) (lf 6125057710773940551712) (lf 3211615) (lf 3211615)))) (node (node (node (lf 40134926082057) (lf 1008889888475185176) (lf 8781541988576371720240) (lf 40134926082057)) (node (lf 11068532857727317475340) (lf 123158993305676) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1794259) (lf 8412724220483030745172) (lf 1794259) (lf 1794259)) (node (lf 17114800375) (lf 909828288926007304) (lf 17114800375) (lf 17114800375))) (node (node (lf 1319057) (lf 126453166161960) (lf 1319057) (lf 1319057)) (node (lf 12819341491) (lf 1116998268757737512) (lf 12819341491) (lf 12819341491)) (node (lf 122610245066955) (lf 134699570495500) (lf 122610245066955) (lf 122610245066955)) (node (lf 3547567) (lf 7305793435686459179020) (lf 3547567) (lf 3547567))) (node (node (lf 1269787) (lf 1117015861950873696) (lf 1269787) (lf 1269787)) (node (lf 14161633475) (lf 8412670155297269645356) (lf 14161633475) (lf 14161633475)) (node (lf 1876069) (lf 101166881923120) (lf 1876069) (lf 1876069)) (node (lf 3424565) (lf 7305649325995941199894) (lf 3424565) (lf 3424565))) (node (node (lf 1351717) (lf 13690830888) (lf 1351717) (lf 1351717)) (node (lf 120410282221763) (lf 1026932871938015286) (lf 120410282221763) (lf 120410282221763)) (node (lf 1941709) (lf 6124994647185017716744) (lf 1941709) (lf 1941709)) (node (lf 3506533) (lf 999900283084193824) (lf 3506533) (lf 3506533)))))) (node (node (node (node (node (lf 548869) (lf 3309929) (lf 891800694129475616) (lf 548869)) (node (lf 55528357437477) (lf 15435874344) (lf 55528357437477) (lf 55528357437477)) (node (lf 981897982089117834) (lf 1117009263874179126) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1957999) (lf 7305586267904576503816) (lf 1957999) (lf 1957999))) (node (node (lf 79791760605869320014209030) (lf 1143997877296545816) (lf 107764488405060) (lf 79791760605869320014209030)) (node (lf 103915728511141) (lf 139651667968076) (lf 103915728511141) (lf 103915728511141)) (node (lf 1744981) (lf 1026937270387376212) (lf 1744981) (lf 1744981)) (node (lf 2023655) (lf 8191210127429340741640) (lf 2023655) (lf 2023655))) (node (node (lf 3422724115) (lf 139647305891880) (lf 3422724115) (lf 3422724115)) (node (lf 12819259563) (lf 1035937872303685672) (lf 12819259563) (lf 12819259563)) (node (lf 999920078253801626) (lf 134700107366420) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3260681) (lf 909804097522712588) (lf 3260681) (lf 3260681))) (node (node (lf 14698143899) (lf 126452897759334) (lf 14698143899) (lf 14698143899)) (node (lf 46734143692867) (lf 8412697176895033917484) (lf 46734143692867) (lf 46734143692867)) (node (lf 107598678058756990325784612) (lf 891809491497566256) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3408183) (lf 7305658333195195957270) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1597575) (lf 3359091) (lf 855774096133701668) (lf 1597575)) (node (lf 25841275035683) (lf 139649520484396) (lf 25841275035683) (lf 25841275035683)) (node (lf 14832738501) (lf 954868681233039424) (lf 14832738501) (lf 14832738501)) (node (lf 17248936113) (lf 6272613635771236352008) (lf 17248936113) (lf 17248936113))) (node (node (lf 9887652990688889487364) (lf 13422362635) (lf 909835983359918150) (lf 9887652990688889487364)) (node (lf 3154468903) (lf 136354475212896) (lf 3154468903) (lf 3154468903)) (node (lf 1728711) (lf 1144034160576118874) (lf 1728711) (lf 1728711)) (node (lf 2105589) (lf 5903624713299868942348) (lf 2105589) (lf 2105589))) (node (node (lf 46732801155093) (lf 123154631229492) (lf 46732801155093) (lf 46732801155093)) (node (lf 11732417495893667069982) (lf 1035947767908483112) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1008927827197329612) (lf 1103478676466827296) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3227925) (lf 6125057704176870785044) (lf 3227925) (lf 3227925))) (node (node (lf 12819112095) (lf 125354526933016) (lf 12819112095) (lf 12819112095)) (node (lf 125907571875973) (lf 981890277923356724) (lf 125907571875973) (lf 125907571875973)) (node (lf 108203214782563847118569510) (lf 1103492972534120516) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3260743) (lf 891813891356016662) (lf 3260743) (lf 3260743)))) (node (node (node (lf 2483200005) (lf 3416479) (lf 101166210678822) (lf 2483200005)) (node (lf 22542605918217) (lf 14227767350) (lf 22542605918217) (lf 22542605918217)) (node (lf 1958095) (lf 981894677043822664) (lf 1958095) (lf 1958095)) (node (lf 2023669) (lf 738665112659066888) (lf 2023669) (lf 2023669))) (node (node (lf 647215) (lf 15301959780) (lf 647215) (lf 647215)) (node (lf 12953460909) (lf 918828887084204072) (lf 12953460909) (lf 12953460909)) (node (lf 1843401) (lf 1103464381204840456) (lf 1843401) (lf 1843401)) (node (lf 140204310388927) (lf 6272568601973985820684) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10256632915856673923078) (lf 1035933476740448320) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 106115691389105) (lf 139646433312808) (lf 106115691389105) (lf 106115691389105)) (node (lf 17114587343) (lf 1103503965503078436) (lf 17114587343) (lf 17114587343)) (node (lf 3244321) (lf 855765300040679444) (lf 3244321) (lf 3244321))) (node (node (lf 106113677910169) (lf 1143997876691959832) (lf 106113677910169) (lf 106113677910169)) (node (lf 12027736542807803314182) (lf 1144026463994478644) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 57731273498665) (lf 5534653800828964536328) (lf 57731273498665) (lf 57731273498665)) (node (lf 3391829) (lf 8781559988681230073878) (lf 3391829) (lf 3391829)))) (node (node (node (lf 319495) (lf 10200743947) (lf 7453376411968333201450) (lf 319495)) (node (lf 10994736874783047434250) (lf 139650862661696) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1008919579920498832) (lf 9150593979034708475980) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 2040053) (lf 8191120055436793167880) (lf 2040053) (lf 2040053))) (node (node (lf 2214731785) (lf 3624206347) (lf 2214731785) (lf 2214731785)) (node (lf 11437512784544503578662) (lf 139646432870440) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52232909905995) (lf 1103466580496564236) (lf 52232909905995) (lf 52232909905995)) (node (lf 3162371) (lf 828753600296828940) (lf 3162371) (lf 3162371))) (node (node (lf 10805780631) (lf 1026932874287022156) (lf 10805780631) (lf 10805780631)) (node (lf 4765294659) (lf 8412580083304722071596) (lf 4765294659) (lf 4765294659)) (node (lf 17248821409) (lf 1103478677137915946) (lf 17248821409) (lf 17248821409)) (node (lf 3375405) (lf 6493974572352735019030) (lf 3375405) (lf 3375405))) (node (node (lf 6644097059) (lf 8412697165899917639704) (lf 6644097059) (lf 6644097059)) (node (lf 13490512009) (lf 126450951569460) (lf 13490512009) (lf 13490512009)) (node (lf 109412288176133265261412394) (lf 6124985639985762959368) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3375457) (lf 828753601639006240) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 286739) (lf 3441003) (lf 7305658340891777351716) (lf 286739)) (node (lf 55528894341157) (lf 11543150636) (lf 55528894341157) (lf 55528894341157)) (node (lf 59928551710733) (lf 1117015860944044086) (lf 59928551710733) (lf 59928551710733)) (node (lf 69826438324271) (lf 8781325793804024987656) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 900803497552822404) (lf 11543085063) (lf 1071965575314260038) (lf 900803497552822404)) (node (lf 103915460010125) (lf 126458065109076) (lf 103915460010125) (lf 103915460010125)) (node (lf 51132995510293) (lf 9371981933915436531796) (lf 51132995510293) (lf 51132995510293)) (node (lf 206716307161204) (lf 882780300735184904) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 10403094675) (lf 1026915282369413164) (lf 10403094675) (lf 10403094675)) (node (lf 104466222563498) (lf 981896874993221672) (lf 104466222563498) (lf 104466222563498)) (node (lf 6510321755) (lf 792716006044074006) (lf 6510321755) (lf 6510321755)) (node (lf 3195149) (lf 6493929535256949604372) (lf 3195149) (lf 3195149))) (node (node (lf 2214846491) (lf 136348770959466) (lf 2214846491) (lf 2214846491)) (node (lf 55530505183301) (lf 9150593961442522431532) (lf 55530505183301) (lf 55530505183301)) (node (lf 1099008066820260036) (lf 134702926594110) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3244351) (lf 6494019608349008805910) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1335443) (lf 3252619) (lf 8781541981979301953572) (lf 1335443)) (node (lf 30239724199971) (lf 13690830900) (lf 30239724199971) (lf 30239724199971)) (node (lf 15906480269) (lf 1026926275271098432) (lf 15906480269) (lf 15906480269)) (node (lf 140753462198448) (lf 7231844327605877866504) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 112711552835717) (lf 13691347020) (lf 1071965570348154950) (lf 112711552835717)) (node (lf 7449468967) (lf 136354743648356) (lf 7449468967) (lf 7449468967)) (node (lf 1826967) (lf 9150612004428334268512) (lf 1826967) (lf 1826967)) (node (lf 2007277) (lf 6493920523659648335884) (lf 2007277) (lf 2007277))) (node (node (lf 10182981059645284720644) (lf 139646432870411) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 17114341567) (lf 1026943867054456872) (lf 17114341567) (lf 17114341567)) (node (lf 69825498701903) (lf 1103489671583268896) (lf 69825498701903) (lf 69825498701903)) (node (lf 3277079) (lf 6494001592850987663380) (lf 3277079) (lf 3277079))) (node (node (lf 14966579355) (lf 139648178307096) (lf 14966579355) (lf 14966579355)) (node (lf 125908377182341) (lf 918844280247222324) (lf 125908377182341) (lf 125908377182341)) (node (lf 135805726941383) (lf 1103512763743715396) (lf 135805726941383) (lf 135805726941383)) (node (lf 3162443) (lf 8191210135125922136086) (lf 3162443) (lf 3162443)))) (node (node (node (lf 10000343173) (lf 3539325) (lf 7453376409769309945894) (lf 10000343173)) (node (lf 57727112241161) (lf 15435874358) (lf 57727112241161) (lf 57727112241161)) (node (lf 14966972615) (lf 1026930673317609544) (lf 14966972615) (lf 14966972615)) (node (lf 2023651) (lf 7010510420318724866056) (lf 2023651) (lf 2023651))) (node (node (lf 1302673) (lf 1106026) (lf 1302673) (lf 1302673)) (node (lf 1466419) (lf 94565113888808) (lf 1466419) (lf 1466419)) (node (lf 1646745) (lf 1103472077786349576) (lf 1646745) (lf 1646745)) (node (lf 1153061708849987774) (lf 7453160222693544607756) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 10671562903) (lf 954873081225707592) (lf 10671562903) (lf 10671562903)) (node (lf 141300197744817) (lf 900814488306352172) (lf 141300197744817) (lf 141300197744817)) (node (lf 53332690051105) (lf 1103475378334548006) (lf 53332690051105) (lf 53332690051105)) (node (lf 3227943) (lf 8191246162823429537812) (lf 3227943) (lf 3227943))) (node (node (lf 864779649745617040) (lf 1143997876691976216) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 15503777987) (lf 116555346772020) (lf 15503777987) (lf 15503777987)) (node (lf 66527500738633) (lf 6124949611188743929864) (lf 66527500738633) (lf 66527500738633)) (node (lf 3539285) (lf 6494019610548032061466) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1368199) (lf 774702707851493400) (lf 909828291610361904) (lf 1368199)) (node (lf 26941055131685) (lf 125357748158536) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107586627) (lf 9371981929517390020684) (lf 6107586627) (lf 6107586627)) (node (lf 8523817079) (lf 7305703361494888349704) (lf 8523817079) (lf 8523817079))) (node (node (lf 10805715085) (lf 116557292929064) (lf 10805715085) (lf 10805715085)) (node (lf 136902151184537) (lf 126450682740776) (lf 136902151184537) (lf 136902151184537)) (node (lf 104576584825608357357961242) (lf 1103478675124649996) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3252619) (lf 765688909446594572) (lf 3252619) (lf 3252619))) (node (node (lf 10805780629) (lf 1026937272333533268) (lf 10805780629) (lf 10805780629)) (node (lf 13356277955) (lf 900814490588217388) (lf 13356277955) (lf 13356277955)) (node (lf 7181492323) (lf 855777395943653418) (lf 7181492323) (lf 7181492323)) (node (lf 3522861) (lf 7305631311597431685142) (lf 3522861) (lf 3522861))) (node (node (lf 12013838499) (lf 9150611964845915668504) (lf 12013838499) (lf 12013838499)) (node (lf 1646729) (lf 1144019866924613686) (lf 1646729) (lf 1646729)) (node (lf 7315742821) (lf 7305577260705321746440) (lf 7315742821) (lf 7315742821)) (node (lf 3514795) (lf 828759099197227040) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1106053) (lf 3162479) (lf 828759099465662500) (lf 1106053)) (node (lf 125905692565667) (lf 112161729380396) (lf 125905692565667) (lf 125905692565667)) (node (lf 100344827939107644646129676) (lf 8486403099391829803072) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13503584176538449985582) (lf 6493947543058389352456) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 221195) (lf 1138740) (lf 7453376422963449479230) (lf 221195)) (node (lf 8707655931444491223180) (lf 123159932829786) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 102762974726246480931749908) (lf 8412724223781565628506) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1153058410315284664) (lf 891787499989942280) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12013723795) (lf 1116987274916986924) (lf 12013723795) (lf 12013723795)) (node (lf 104465551409306) (lf 112157300195368) (lf 104465551409306) (lf 104465551409306)) (node (lf 6510321741) (lf 1103503964563554326) (lf 6510321741) (lf 6510321741)) (node (lf 3162383) (lf 8191029990041315360788) (lf 3162383) (lf 3162383))) (node (node (lf 2080595991) (lf 10200973336) (lf 2080595991) (lf 2080595991)) (node (lf 97926681079912863791333380) (lf 9371972904725949218860) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892455) (lf 134705074077790) (lf 1892455) (lf 1892455)) (node (lf 3408193) (lf 828759098526138390) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1089541) (lf 3449251) (lf 828759099599880230) (lf 1089541)) (node (lf 88859811084653856798556166) (lf 15301640244) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6375989323) (lf 8412634141893413404744) (lf 6375989323) (lf 6375989323)) (node (lf 974899) (lf 720650714149552136) (lf 974899) (lf 974899))) (node (node (lf 918828891648401546) (lf 14630838362) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 35737416622121) (lf 139653412798566) (lf 35737416622121) (lf 35737416622121)) (node (lf 14967005383) (lf 9150621013826612281444) (lf 14967005383) (lf 14967005383)) (node (lf 1941693) (lf 7305577262904345001996) (lf 1941693) (lf 1941693))) (node (node (lf 954846693886673028) (lf 125351036895243) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1581121) (lf 1035953265466703912) (lf 1581121) (lf 1581121)) (node (lf 12913288357382577569822) (lf 1103473179177041956) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3162395) (lf 747678908983590932) (lf 3162395) (lf 3162395))) (node (node (lf 8191210140627843104918) (lf 981868287690604568) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8412670170696942895236) (lf 1035937872303685684) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1108016365720846534) (lf 134703462809670) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3293515) (lf 882787997316579350) (lf 3293515) (lf 3293515)))) (node (node (node (lf 11074117765) (lf 3506559) (lf 909818391173873702) (lf 11074117765)) (node (lf 57727649128457) (lf 109964048269376) (lf 57727649128457) (lf 57727649128457)) (node (lf 1695945) (lf 1144024264971468872) (lf 1695945) (lf 1695945)) (node (lf 1859763) (lf 8191102041038283653128) (lf 1859763) (lf 1859763))) (node (node (lf 1302663) (lf 16643981323) (lf 1302663) (lf 1302663)) (node (lf 1466531) (lf 105557411659816) (lf 1466531) (lf 1466531)) (node (lf 14295834777) (lf 134702523547656) (lf 14295834777) (lf 14295834777)) (node (lf 2105599) (lf 6493974566855176880140) (lf 2105599) (lf 2105599))) (node (node (lf 18143619768341) (lf 1026930675263766600) (lf 18143619768341) (lf 18143619768341)) (node (lf 106115288670369) (lf 1035922479140732972) (lf 106115288670369) (lf 106115288670369)) (node (lf 193520556802080) (lf 134702523793446) (lf 193520556802080) (lf 193520556802080)) (node (lf 3424553) (lf 999880488116797460) (lf 3424553) (lf 3424553))) (node (node (lf 8265006124671624741008) (lf 7822320290746845429784) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 57729259987013) (lf 1026943867054456884) (lf 57729259987013) (lf 57729259987013)) (node (lf 13282128667113555558440) (lf 7231754255613330292744) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3473755) (lf 8191210137324945391642) (lf 3473755) (lf 3473755)))) (node (node (node (lf 40134925950981) (lf 900803497686532120) (lf 882802290967740464) (lf 40134925950981)) (node (lf 59926672416805) (lf 139651399532616) (lf 59926672416805) (lf 59926672416805)) (node (lf 14698586323) (lf 8486484175180238897236) (lf 14698586323) (lf 14698586323)) (node (lf 8523800631) (lf 855785093397463048) (lf 8523800631) (lf 8523800631))) (node (node (lf 11879456905) (lf 125353386082344) (lf 11879456905) (lf 11879456905)) (node (lf 16644513944) (lf 954868679756480552) (lf 16644513944) (lf 16644513944)) (node (lf 122610379350171) (lf 1103490769752735756) (lf 122610379350171) (lf 122610379350171)) (node (lf 3416479) (lf 891813890684928012) (lf 3416479) (lf 3416479))) (node (node (lf 12416458905) (lf 116555346771979) (lf 12416458905) (lf 12416458905)) (node (lf 13624729795) (lf 918828889097732140) (lf 13624729795) (lf 13624729795)) (node (lf 15369789603) (lf 134701583761450) (lf 15369789603) (lf 15369789603)) (node (lf 3309873) (lf 6272631657866327261206) (lf 3309873) (lf 3309873))) (node (node (lf 15235080355) (lf 442408) (lf 15235080355) (lf 15235080355)) (node (lf 99740291179273090748661770) (lf 109958276907062) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315693613) (lf 5682272789415183171592) (lf 7315693613) (lf 7315693613)) (node (lf 3391845) (lf 882806692772347936) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 1597573) (lf 3285391) (lf 792723701350400036) (lf 1597573)) (node (lf 1026915284114751620) (lf 125355869110316) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15906480331) (lf 8043735284817523802176) (lf 15906480331) (lf 15906480331)) (node (lf 17114718415) (lf 8191047997842755108872) (lf 17114718415) (lf 17114718415))) (node (node (lf 1269899) (lf 1138742) (lf 909834883848290372) (lf 1269899)) (node (lf 3288719403) (lf 139652607492186) (lf 3288719403) (lf 3288719403)) (node (lf 14832803989) (lf 1026940568922259546) (lf 14832803989) (lf 14832803989)) (node (lf 1007725) (lf 999873891047030792) (lf 1007725) (lf 1007725))) (node (node (lf 7748434236364146507923) (lf 116557292929076) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564735) (lf 1035944469373550632) (lf 1564735) (lf 1564735)) (node (lf 14832853197) (lf 792718205067329562) (lf 14832853197) (lf 14832853197)) (node (lf 3293455) (lf 7305631310497920057364) (lf 3293455) (lf 3293455))) (node (node (lf 6375596055) (lf 112160387203096) (lf 6375596055) (lf 6375596055)) (node (lf 125908377182403) (lf 125351036895284) (lf 125908377182403) (lf 125908377182403)) (node (lf 65428391780423) (lf 1103490773108179006) (lf 65428391780423) (lf 65428391780423)) (node (lf 3195205) (lf 792716004769005590) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630585349) (lf 3187075) (lf 882806693175001126) (lf 4630585349)) (node (lf 126455045701766) (lf 17046683700) (lf 126455045701766) (lf 126455045701766)) (node (lf 7449862223) (lf 8265096218100487585864) (lf 7449862223) (lf 7449862223)) (node (lf 811091) (lf 6493992579054663139336) (lf 811091) (lf 811091))) (node (node (lf 385041) (lf 15033171979) (lf 385041) (lf 385041)) (node (lf 11215841098488869093392) (lf 94561490010152) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1843413) (lf 134703328747588) (lf 1843413) (lf 1843413)) (node (lf 69826438225983) (lf 8781316788803793485836) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 116558434312324) (lf 139646432886795) (lf 116558434312324) (lf 116558434312324)) (node (lf 1441187619047604256) (lf 126450951569448) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 14967070927) (lf 855774097408770084) (lf 14967070927) (lf 14967070927)) (node (lf 3293467) (lf 792714905257377812) (lf 3293467) (lf 3293467))) (node (node (lf 53330676293649) (lf 774702702281457688) (lf 53330676293649) (lf 53330676293649)) (node (lf 56629748359235) (lf 1008918473160097844) (lf 56629748359235) (lf 56629748359235)) (node (lf 1108016365720617126) (lf 1103512764146368586) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3457357) (lf 891795196571336726) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13221798021) (lf 112159246352395) (lf 891813892698193962) (lf 13221798021)) (node (lf 1400875) (lf 125357211287616) (lf 1400875) (lf 1400875)) (node (lf 1679505) (lf 9150539935839179931724) (lf 1679505) (lf 1679505)) (node (lf 991349) (lf 828755799051681800) (lf 991349) (lf 991349))) (node (node (lf 1187857) (lf 94567328481320) (lf 1187857) (lf 1187857)) (node (lf 11363716796102272647188) (lf 119852807651368) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1117015867118911640) (lf 1103503963624030216) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 17249018049) (lf 6272631652368769122316) (lf 17249018049) (lf 17249018049))) (node (node (lf 1261025489527685140) (lf 109958276907019) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 9445602264933595545760) (lf 918828887084285996) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1843421) (lf 1103492970520854566) (lf 1843421) (lf 1843421)) (node (lf 3195179) (lf 7010456384819777716246) (lf 3195179) (lf 3195179))) (node (node (lf 2885984291) (lf 9371846792941266337816) (lf 2885984291) (lf 2885984291)) (node (lf 1477237857281671176) (lf 1035953265466703924) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 61030076801099) (lf 630578721601978376) (lf 61030076801099) (lf 61030076801099)) (node (lf 3244383) (lf 828752502127362080) (lf 3244383) (lf 3244383)))) (node (node (node (lf 79790579942186610048679940) (lf 1026904286984699928) (lf 891817192172601406) (lf 79790579942186610048679940)) (node (lf 11068532859376786243596) (lf 125358016593996) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1728707) (lf 8486511196778003169364) (lf 1728707) (lf 1728707)) (node (lf 16712130791) (lf 999900281473581064) (lf 16712130791) (lf 16712130791))) (node (node (lf 1450129) (lf 9060565032) (lf 1450129) (lf 1450129)) (node (lf 12819341483) (lf 1144019866924613672) (lf 12819341483) (lf 12819341483)) (node (lf 122610245001371) (lf 1103512759985618956) (lf 122610245001371) (lf 122610245001371)) (node (lf 3383707) (lf 882782499758440460) (lf 3383707) (lf 3383707))) (node (node (lf 1270031589404983306) (lf 1035953267681312868) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 15235375299) (lf 8486457131592242069548) (lf 15235375299) (lf 15235375299)) (node (lf 55531981545509) (lf 1103486374122078256) (lf 55531981545509) (lf 55531981545509)) (node (lf 3473717) (lf 7453223278585886048278) (lf 3473717) (lf 3473717))) (node (node (lf 29139809902627) (lf 14227767336) (lf 29139809902627) (lf 29139809902627)) (node (lf 8043708269824413548682) (lf 112157300195382) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1941677) (lf 6493929528659879837704) (lf 1941677) (lf 1941677)) (node (lf 3539301) (lf 101165808025632) (lf 3539301) (lf 3539301)))))))
set_option maxRecDepth 524288 in
private def p31945 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44fa8fec31d052947ee15180eb06720af28fcc33705e1458e02680ed00d6458a8d6c19900ce0b8c8d6455b8352156c0e8478f8e5a1e3a8fbc55b03a547d62a591f388fa14223c9c7e30f251ee63ca87b88e6f20fc39b51f1812a039413a8043014d47be0818157028547b610590cea3d701bc0d28152a3d3069406e51e780660ee286cc05321b11c7633b86fe89d701ac028808c89cb13ac27286fe81931c7406451e581fe110c06e51e381fe478622280dca2d745ac05551df867207028eec7a10e01476e39c87a2a26f017489b471981921ec438c5141854e45028ecc0ff22a5475e3d187b190821ec28a9c0a101b9100e05184028e2f018c0648717107e1c04041800504491e9616480dc8e531ca441f91528e37032438b871b107e20bc38087a50102001c1e151d581fe474a203c0a3080d474e03780dc8ea70b8c3a951d1807202aa8e4c0e9086a47228e7c0e9087616748e451cd88be0372390c7210191472e35f832a828b018c0ad814487f317841fc423d81ae08f28e4c25707b61bbe03186eea38f1c5c0644225844a08da414c847105219128e2c1730269470e0318247007a01fa8e0c7050ee946fe0ad80e704960a843a951bd80c600fc1ee8080a2f30ce416051498d7e18623a9c06322f21f8c3a98235001e00148a4517980c61c2439891788f23207c3c851bb8e5a1cea3b2c7e30ec946e60f682988f571e543d5516ba2d603228dbc057050a07b410d51b58e3203228d9d1a3068146368c681c0a363018c07080a7010246be3828710a35b042c0a142638132098a8ccc65f233146ae15c8340a3531cb43a351a7858e086a8d2c05b026903c607882890599452e04e80f10512452a8d1c8350f3146864d5812715211a36346919f8d4a20cc4238844a33b1dfc3acc8250eb1022606780d70111466e1e684bca33319bc346519790aa1f4e42387d2906b20dc41a47c7908e1f1a37bc6f70d4946562e190cea32703bc89d485190a621448935191888e03723a6c0ed0e99463e0f5821aa2ab01b40d881528ebf099406491550ebd1d7641f875c8e9f20bc3a7518d8e8e1c164178704a27f019c125913ea31701940a2516d80ca45b28c4c0fd0aca075a8c3c66505b64494346513f807601fa387c8410e1d434689f82be8dff191435290d1104d1b1637f86c4a30b197c37f9126a30721043af517d80ce45f28b5c717107e1c328b2c0e504ea0afa3a6c09d22c91bd65108a39041e2aaa374c74d0ea61ba437a87010f5245aa8c0c71b01911bbe06487170e361ba437787010f4a45ae8b58082a2ff20bc3d2517d83c608da8bdc36d079545e603f8003028545de38788410ee502260278088a2eb028c8b9c44101b945c68b880c8a2df45bc064472d905e1cb28b8c72d105e1c6a8b7c71d21e6050a8b6c0c90e361bbc39681488eef1bd43bb516b800e0f128b4c60916ad44ee04e913aa2cf20fc3945165809a02c28a7c065229d458e0aa8088a2c3019401e80e702b644f603f80c9227a1c028afc06f04791cf640f873ca2bb0f841da5145a28a1d328adc1970285456641f874ca2af01ac044473990821ce23d0c83f0f4145564208718a2a71d0c0e15151819e0b328a7c10b229b032438d86ef0e5a05128a5c05701611cbe397881f0ea145260a1807f228f1ca48a2c83f0e011c964208724a1d7028c87551438dea1d4a406c8550e3f211c40642258ea6032437a871e843b087400e8224a283078c11a513f81921dc489ec83f0e2d44ee02a80b0a27301bc0f5823c811f01ac0475137894204ea89ac66f0d86430c3455133803e44c6019821aa1c3014c870512f8cea44b636186ff90a21bfc421c8430d49431633790c48f171b5c30d86cc8dfb1bf43c5512b83ea07dc32d51298ce2172434551278cde446a892c8330ef7211c3bd46f9906a1be43cc833aa24703f40ea512183e200d288fc6770d8944760de833c8f0b214c3c2511b8d321b12876c2dd0efb1a94876877c8d1f197c34751198a3e1aea88bc5fd0d7520ae41586448f9320dc3e447358cfa1b3237dc6fb0e691f4642987d0a22b0c4418982d704d5444e41b877ca2230b2c06e510f83f609aa886c551106a20dc3f5510b8daa1a5a884c67706460b9a883c01b00620eca882c315220702840f6826aa2030cbc18844bb897612dc08f456786ee159a87fc0a308920ddc20350fd86360c523c6c83f0f1943ee36d831d0d7543e606880db03a143de038868707a543d63d390f3903e1cba878c0d501b200d2877c6a50ff243b641b884883e307bc0f8865aa1d7112c20350e982ee137a873c45301b9435e07a806b02ea435a3edc16f09bd076641f87da83a7076406781d2a1cb01ac07b808c8acf028c22483fe8ac3159c2b086baa1ab028c1b890d4a1c7110c03883e106de0f4a870c06b01f20fac04650df8352157486ec4450a95436e035844307ce0f4a86cc06b01f2435e1f5808aa1ab106c22083fea16b1a9419d8845108e1e5a37bc8490df21df442286f7106642d2869c6a50fa243464298842a19f197c3468585219b20cc3fbc8470fed432e13d86a50ed6209442550c98a461aea863c5b30485431634686c3218720c4860c85310a142fe32a8651047a16f285ec65f0baa1a4285dc65f0ce61a3a85cc47908f600d285bc65f216b1a3c31b82da848707cc12150b3845a0962345c65f0d15) (ReplayFast.packedGroup 6 0x11f428252a986361aea944c51125114a9e8d1833ca54b1dbc13e52a386021aea950c6850d9d4a7e40887c2a53b1a94318868ea53715043675299813602649455297906a203a94ad19f0d1d4a4e3ea9291906a1a3a947c445251b119406e528b8ada17a2944c46b09e51b4e34286d2a50f019c3d4917f228646040058236a50b026c21c87eea507027407780dc9faf006c10d4faf8a3e14227b0c05901653d7e7af81971f5d3d7e7b08f5f033e3f5a7b0c19d033206847b0523f81fa48fa7d7c19b03323eba940c70f0f4549fe1b683db24fb0f1493dd1dd010549e60d480fd23c149de032884521ea052293ad1670e1949ce7cf83db1f350c9e1518339064d49c63348220a4df00fc074825707ba020a427c0e508160114427526da3ba0202935c04d016549a6011818aa4cf11f4281522f814e48bc0e152658cb607c401a85750445498e19c8193231915860ce82e302850d5623e851b0a72140a146c35523260154146828b03a604fc33585608c47188c35d5261807202a292fc5a90b5e196a1aac0fb2326015414680b3027e14943358354a4bb03ec0e7437b87de02421bcc37b06f2196a8a2d145046d46b617191ad0e5e08d292dc17703ad0d6e1ba83b286ab0d6c1aa86baa4b3110c1e9525787de023292ac61f0d95494e23584eca4a306940e7524f83ba470c8a28234a49b1b8c1af524b80da06c406e435186a21aea36cc6850db214f43675249a35e02a2923c1b302a505a60b491550036455a922c50f0de547a603691e8a48718b431586baa48313840c1523f8aba075291ec5250d7548ee19680dca47306d4873523786ce0f0a91ac1b523c548ce0d8806d232148c60e180a9245f1c3c3a2522d8a321a92393c7270e2148ae259908aa45300cc110522785b61dec3cb833aa44b43cc37852238886119a148c701227d0a3e148828f0d7547268e48700a4430dbc1d9521f80660ed2003c7ef0e421c043d58083000e0f0a8d4d1a923150f1e3aa87ab078d4876012821aa43707c41115179832e45e290bc1a7242d486633382f4a42f0d240e752158b3a0d9c1e2521386920bc2908c6850d95483e0868152a41b065c085918aa417114406e42978082029a149c2970d6e0a4a904c6c9066947be8778588a3d700bc11151e58e5a05128e8c10b031e1c3439b817ea39f063c01d918ca393459c0a240b581e610ac05a51c786de0eda8dfc71123631cb48c551858d4a1e6c19e437586ea0dcc32d517b8db21a1429e86caa2f31c048b3918aa2d71e143bc516181fa119a8a4c411226b1f04413511f8ea243cc0a450c581e602c23b1c7630f220c9a429c43f2291213e04a916a844b019c11246c58d321b12426c09b2391212e15091ce8dd301a4374484983224582423c2a322f10fe604d83f8908b10dc8bd48418d32461241fc095236120de34c90c4905f06448f7482d80e247920a2c191028920ae0c891be904b02548e848238d3244d2410c699223d020e031808280ff018c03f408580c60212040c0630101021e03180868bd71a6c2f545e78d36179a2f4c69b0bd1179634d85e48bc71a6c2f144f18d3a13c2276c69d09d9161e33085868b1319842c4417f812e05fa11ac067046902ae04a80aa84cb02641324183812e060a1e3c069078d0f1603483c4814f025405343f781360fda1e1c06907850f2e03483ca879301a41e44181812e060211dc067047508de03382368473019c11c414980ca05220a3c065028d050e032814287eb026c1fa40a9812a02a216fc66505bd0b7633282dc85c3199417044958cc6125224cc6630931125e33184968927198c24942db8cca0b6a133c09904cd1b0634c86c089e71a7427944ef8d3a13ba348c65f0d21124633184908d871a64361458b8cc2162a2c1c6610b0516163308584903f05948f54817906e20aa3c4c8370f111d5e41b87568ff320dc3fc47f3908e1fca3dec8470f791da642387688ddb20bc3764727905e1c9a33dc83f0cf515c641f85708fdf20fc8e346e7907e1b9a3d7c83f102d1e7641f87ae8f371e743cd47838f3a1e0a3b7c79d0edd1d6e3ce875a8fdb1fbc3f647d98fde1f623e6c7ef0f991f063f787c0902320944084803904a200a3dfc8250f7d1eb641287ac8ff720943fd464590a61912405c85310151e563ca882290131e5440447e58f2a1f923f1c7e31041201e3f1880688e7207c23947e1903e1f823a4c81f0e911bae42086ea8f3f21043cf474b90821d2a352c84f0d49209e42686a48fe7211435247c390961a92379c8490d4919ee416867a8c8b209c32245718fe615c2239c7c308e5005637980148de31bc400a46ed8dda0052375c6eb00291b9e3738014a31b039c031918ca283019c8a0515b821601948ad51ff831e47fa903c0ed009a455a887c0a1221d442e333910a87ff028c1ff40b9813a02e205ac09d016916463348590a18f01bc863440181461002202c0a3080908fe037823e848301bc120426b814209aa1e9c07107a5054e0368152811701ac045409180d60242059c09d016502c604e80b0816f027405b458f8cd2163a2cac6690b29164e3348592894b19ac252408d80d6023234bc6670d2d062e04f818aa1cb014487250d780a6435a121c06f0485481630086baa40701b40d2816502a546368c6807ea40309b410d51ff812e04140bf476b8efe20943b5513f81d2)) (q (ReplayFast.packedGroup 6 0x1dd437684c3024604ec78c487391ca21ac011801702b6056417184c302763c941a48f46900b01bc0368f8b0b46056c9ef880490e31344266833f0daa0364066806f00da21c423393cd0bfa18bc303861b10e601f4498891b12b22574168822d0cf215bc4a18f8b2076168c0ac825126f220024a1c0d7019a01bc03682571f06056c0e88fe490e7036406686d508ce17f49e6862f0c36199c037806b0046005c73989431262246c43984c3129e04ec0938de69ce7035c066806f00d6005c0128e751d3e396436482451c8e086c18e81d106c1250e038806f00d6005c01285cd127221cc7258e5304a60f5c71d8e510436109c87d487380da01ac1268e731bfe1b241718e6a90e321c443a86d50cce0364066807100de01ac23393cd0bfa18bc30d8881045a173481d90511cb209441ec84c31e52413421386ba867f222419f88a110ca06f445e47f1849a38fa19fc0d7019a075c33e807100de01ac3f8833f128221cc03e8e311c4a38dc2ce85d3128a4f4c4a147f1a78621f219fc5550fe21e6c19f53c380e201bc035895300fa38c47128e370b3a174c4bd93d312f10cfe36a806f00d64f9c71b8feb2786092c19f53e78daa01bc03593e71c4a093419f8e28a7cf1b5412b8fe5067f0cfc314831f0e694f0e037806b278638da7f2c24f04ae3f929f2c32f27c70c641b04f298046005c09d806b004a0c7410d8f2927c3224c43253df8fda1552794cf291e5a095c6f24f1b80de01ac7928f1b049e378a9eecf3f1bd2093c79753db80fa38aa9ecc07100da01ac7d38e7b02b63fe2885c67d22154f5e0ad8864a7ab092c1239016a7a701c403793d18ae616f29e7c02504414f3636f86290e6a19f41a3910aa6931acc9a4432783260c9a9e5c2a104491ba63748236a7930c6c18853c7a1e20f4a9e2c45107a54f0e7f9824b1fd5495636b9254a78303449dfc6c90c414ef60828182a7770a940729180a77344ac8af47b787ee18543f187b6a76f13a40c151cb83420ac48e553b588fe0dfc32d53b3833a05229d8c0ed01194ebe32d93ad889a0dfc20053ab8f864ea640885e2a74f28dc4d381271519224e449812711614e9641987f70b054e8e18c86baa743186c34186caa73f19c434553958bea4e5296fc04f011d1f3e1c887cf092a18fc321858926be0b723e7c7cb0f9e1fec3c192dea73b0e449cdc56d0b054e6631a863726a94e5e23e850325c612f29cac38f0b9e160a9c9c1a722a54e4631f848d0b114e3e2b9858ea5b316442c7805f25b14e363e187bf08314e2e287852d09d90e661cc83a700694e26191833ca70f016405c53859c9a40fc1ec9040a70740d482185e120914e061169046a6ff15cc1e685bca6fb19fc9bdc6df0d2d4de63bd82dea6ef048416f5375a2260b6a8a2d14501054dce33c856f0dfd1e2e341878aa6e3081c2c5536f8d021a5a9b6c02b22bd4dae3e68490a6d319ac958536785ba1e0c41e868ea6cb027400c80a10056088414d53638ba2433a9b0c58526bf1fec3bf5347863a027405082c7268d4d7616882dca6b715b42c2535988d6124a9a7c0a3013e14749a7486990d2225c09388b4a6af01f46f1535589264d4e16e93518f061f3a9a7c4770a114d3600c802b04354d2e01c807ea69349c414d53478bfe0a629a2c8110bc949fe21a927ea6870a6c9a0c0190056088299fd29f0bc94cf623e85410a154cee339933aa25f1e0c897533b85d24ce634786fd10794cde29684eea66b028c04f91f2a66700e404091af10494cc618e82c706c54cbe95b86f2a65b4b54248512f907a1a2a586c3dd04aa16045824b03963a2c341c78b0283f71a642f98609225d07e60fc81fb0cb54cae0f5823ea653019c0ee86e6a64f03ec1ab82cca64b10e41b685a107954c8e20084070a3e4aaa990c09b086e1fba98fc257208d4c7615681a123014c6e07280eb1b954c6633a86c2a62f03ec98ac1a701b94c4e07d81a901b94c46028808a90a321444184967a19a1a2a4abc56d0b11252e4ab894b0722259a4abc393071a255a987c65f261b467c85d526da4da0f0a93dc4510d950bb693d83c885cb0b9431b82eca61713a41fa530980b604ea983c5b3047d4c160cb810b02fd4c0e3f688268c2f178430b53018206042c75252ff8dd61c0a97ec7030e1e029a8a6c065229946c6081819723621cec0bf52fb80be00d297cc0f502ea022a162c2c5063a181497bc0ad05314bd621e859907894b8e22492e29e2f3c5c2558f12a2e306448b88146a5e714542a887e90fd61f1c41a849909260f5c31a868aa5e312fc26383b2a5df444c3cc52eda1821b02975c56b0b09215e3f68856a5d31b7c35d52e78a421aea09fc6dd0d2d04e609f801b02714b9628a8498a5c70ddc1e952e18ff2203a96fc2df25bb19042c443bb8bf61aea1d8c3b1003e0eea96dc6dd0d754b661b883b2a5af0b443c182daa5ab1f3441352d385a20c8c19d9109048a0b6a968c52d0a1e154a967c5ef25314b363e387f70b064b2e31f8490a59311dc25252c7875212923dec7bd0fd14b162f985e79086202c2f352c385a20c8c17452c18f8620442f443738caa16442c7805f06e60eca3b3c80b0ecd4afe1d485928f77202c3dd52bd8aee00d295dc52d09e14ae63e6883b0d1d4ade3e48492a56b19bc34752b390661a3a958c6e30d754abe2bb857500694ab623b8502a557) (ReplayFast.packedGroup 6 0x44644bc41e78ab249f20f2c1e703ca19121e0c06b0a9a0f0403a909b1be649f4035806f1bce37cc0388def0a9a01d41ea8027002e13142568df507ae16746f683b727a63e22979c7a722fe43cc8c08009231549f61ea80d9019a119c204806b09be149488f8475094a106c6f8806b00de379c0388def1bea3ca42ce897f1315426e2a683c100e201ac84d91279b5639ea85ec60700e201bc2cc85bb1316175447d4ea19d420f5c748509b9e3a0f04035817321363a02855c56d0bde161284dc3d500d60f040378e4d00ea009c00b83d70b3a39e425083b722323e264c592f312e521ae43590bd110936d62b9859092ff17242e7897e900b201472c4dab82e63c72481c31d25611d4e94287008bbf0ab43a943c18bbe49f41e088379f1201bc03885bb0c0e0f5403a806d1e8a05cc6da83d9120641346d58629024621cc83b8837200536d603a806f00e216ec303806d1b6a41447df8629024621cc83d9007106f03a412582a102b606443a98885106e221a7c4c07107aa01d403683dd07b6449c7a2817321363ecc256815b27a64f0a1e0c5df24fa0f541e08f8907ba42ac893c07500e23d140b98873200142ae1ee83d500ea01c40368f4502e63ecc0ad88850b92220284ac6e327453e26038806d1f7e01bc82890ab00ea01840b98873200e039c0ad8881110a21649cf8671106220ec86087ed0aa2143c43d8541110e449c36086111f110f062ef927d07aa01d4037806d00c20f641ed890327be41346d590a102e621cc80180e702b6232444288590b420f047c490a3212a20dc3648886a7bf177c93e83d500ea3d12481cf451f6d177e93e83d500ea0364066806f12060f641ed8f371eae3d2c233841b085610247aa8ebd013610d41b6803901c23ca49ef8f59055e16843db898b0bba177c979869112e620cc1d487f70b0625fa9efc06d1e3201bc79b86291e7e092c15088fb27b31dd49bc8f248eeb01843ba819122794f363bd82e09e530db421a80d901ae165c091854b09c23ca41e5490387aa01d4038806f00da009c00b8f331e263d441ee824f1e92240c47d9119076e13144398f1f02b64f0e44285cf10fd240e2e489028b7f01c47a8806f1e66181c2cd88fb0b7716fc32785baa4b7035c066925aa6f305dc4395371807244f293ec07124fa4bb67a092e587b63d0a93ed27d02de21ca93ec3d500ea01b493e815527b20f6426f8fa589423e940ad8ff6a4fb49f443252c7a58e0f741ec908ca58f42141ed9086a4fb1314913526980e201bc820824f2119489e01180170279475e82f827120d945c604a803901521c4438687050e5a1fbc03f822b02850eee33483baa29f01c40368f6f02b23c7a88fc4750a4a4b1a88cc68727a5403e33786c091071a8c286851510f211d425283a910fe160c2b688829fcb0a2c1664f8985c60ab48b84f47804e005c2fe85fb07693d160b984a109bd048e34181229e6b16844644f29a3ae0fd2791c7390305378e06c80271bc53c76011801702693c6e1b683f49e2f065c8a747c581ae49a2277c46b09221f143e891ff09dd0d0e06b834306693c2e4198e958ef60b6a73ac2e322dd39ce10785f70b151c9e05487270259378e2fe840092a7004c002927c928b1b749b749438bf6163a49cc5f726e10cfe036806b067d24c638087a1078523fe30186ba91df049c24c48e185a2489a449c07100de01ac729900f04a240e2438d35f05b51a568e082be867f075c19f8deb00da01ac2aac1571c010cfe03681d700d638aa0ebc1d702b6057478841d79e3a05647b4407590e2055403a84cd03ae1a5443984c3095a01c4037806d0aaa0cfc0ae81591ede3dcc4778f62867f01d443884cd03ae12b4261869502aa21cc474855500da224c19f88a4912701c478f8f251e3623822aac15511d221cc038806f00d6009c00b88931bc637d46f38def0b3a0c642aa83d71bda0edc9e98945037a25ea47bd11f047523a6011801702751a5606c80d70a9612b4333813f0d2a0364066846710ea44620ebc4c303ad21d606c80cd0bfa119a439c0d7019a07420ebc681027e1334438868100e201b425e865500de16f40eb887510e523861ed88e890eb05540118017027621d447b815902b63c8a43ac06d00d6382c4708e3483af21cc0aa80d7019a01c40358023002e075c1a4813b12623a5474f887511fd24c603888f702b23d147ab8f4f05c623fe2ce893891ef01c40368fc91f7a23be1ed824f11d123860ab8df290eb01b40358e0b05c63a1a439c15500de01b40358023002e395c7c4815902763cd2438c4d110c91f9e97687e690bb1a049bd4805848a39d23bac07100de01b40ad815d1e163c4c2ce8f188aab254c43a81bd12810cfe0ad815d1e320f6c78b423182064532091c07100de186c2df407589a2133419f887111c221ac36a80d9019a01ac011801708ce4f342fe862f0c3623ec03a84c311de04ec09181271be9048e470886b00e201bc0358023002e23bc09d81271bde16746f3407590e2036406684cd22161b5423385fd09a20cfc9e6862f0c3623ec47f856f0c0e23a447a886b00ea0f6c1ee85c511ee048c0ad81590aaa130c3f488ef0f8e4b92091c8e110d601c40368023002e3ecc1d488ef0276049c78b407590d601d403d88e50cf2238442e833700e201b40308023002e2014119823110e649cc7df82c1077e))) (q (q (ReplayFast.packedGroup 6 0x398c774842b20960f748284e6380da01c40378f87020603640668467081200ec74943c187820f5406c80cd1cf6119c2048dd903ce00ec038806f00da398c7c38ee902063a4e47a91e50e21398e1e083d501b2033473d8467081221d46ec81e71cc601c4934824b048e093c749907b050e40b2749c6b90d6601c47188e072035398e0ae80e7007601c4036807f0e021c0c8b3870f11ea3b34449c10302890f061ea8e7b10ea37640f3815d01ce00ec73187070e920f040e04889a13a0f7485743c1866e3a4c44486b90d661ab41e088929d2703347f248939e8a01c444982472035398e35c86b30d5a033403f92690782398c1a88fe49cc73d140388e62885f157c2174e8980e2005c01292711a8539ee6ec81e702ba132c4324e639126470c80d4e31802e4872703c0cd06a20b326ecc07100d6079c066806d002e39ec703810311d238c40ab819123161cb43a38e631d12038c78e8dd89d131534035807100da381c0c881570385398e035807100da381c0f38e7b11d238c40c8810302ae462c39887770e560f5403580711c62036406684671cc601040248dd908563a22731c4090e1e01ac038806d1c0e040c0378e5300c223d46ec842b1d1210847a58e931cc60da46f94f4b819a005c058826d00de01c40358e531e960a0c7218e6f048a0a8407582be9e97033400b8285016137ce04c81e30dd536ae02088f581c602a2474c17710c7035c06688378aca0742290c027002e14846f943c1802e0094147821a8467195425241e780e201ac0f38233106e0f044318dab00de01b4035843b1e9637b47288e051d1e05cc47a819f1c5e3d44736862911d23a8426190bc9ea3167412682a101d64a1c1e5800d00264f2a7a5c06b0046005c1eb91c51be93d2626f8def8a4a11d42524863906e08cc038806b1cf239ea1e0c83700d60f044318dea878320dc038806b078236ae6d58dee885f158c35d842f12f93d06038806f1e7f1a1c2de4f3d8bf6252a1e0c233106e0f024a5c3d512953ce6036806b1e67381478fc3d71c190f061e0806b07ae218c6f64f1d88ba02ca1e0c06b078237d247ac17310e520de47a83dd106e08cc03892c700e236ac7a8482b85c620aa789c6870979378613a80aa91eb01c41198837210a36ac7a448e590721a4241bc23300e24b1c11983d907b620dc0b98f4a906f08cc1ec83db1e3a3d2a119c2330eeb0f54013801701b2033424ad2f108cd08ce47a8023002e1254119435980da01ac0ca819f1bf108ce22e81e7046620dc1ed877486a30d641a84775906e102421d806f00da018479b8f19083610ac0cf8f551d7a026c1b6803901c223941e593251eb218a479f824b0542426c3ba815510e63c92472c0e1013601bc79b8061004a1e8c8bf870f23022094153826d04d63ce241bc06b081210ec06b806f00c2008c6f3841b1be20db46fa859d108a1e8c3d883f509c213a40c58de08b7f01c403686550c9e12f2119c8f507aa08cc41b807100d615940368027002e37bc7898f1f02b611741d984d510c908ce1ea807111ea079c29480d9019a01b42338427083620dc7898f4d033e10dc119849b0a061314038806d1e2601ac6f7852910e63c7c25e815b0d0a21ec43e852d110d08ce035807101b2033423388371bde10ac75b80e1007202540368f13004e005c1db85bf0d264f4c119887327ae3c7a119c06b00e237bc0378f331ea2093c0368f1302ee3c7c47d88e504661dd22dfc06b00e237bc04a806d1e2601bc799806109be055484d8f3d0c523d447a9824f0b7d23d6038922711ea3d02927c78305c123d61ea922703ce23d40358027002e0ecc20d8e7d08123a041b6806b00de393421d80d700c2008c2ce88450f461ec41fa84e109d2062c70c48f583ce10ec1ea8027002e489c1d9842b083601bc036806107b64b948488fab208e3be404d819f01c2493c838909b02aa23d2927c06f208e01b47d58027002e0ecc20d909100c218a484988e9055e4c940aa92f2a44f01ac03884a125da37aa7a0d2271e8145f632984bca24f1a2c89282dca13703a412582a11f4b1fbc8a68701000601fa7c4c1e304493d5e153917c91370b8c44d4f4f848e493a7a2c2b30496224a7a1c851233137ce29183b28ee7084c15f874b0ee525f60668017016525b612293ca92cb009c00b866b0cd20eda4a5c94b12ca0e3c4b749258a224d621e0c1731249079e1e0886303cd249625f88e891eb12844744837894220da431c4bf244d20de0b988e8892b12840b981368783079c1e083d500da01d44be8df3106e25ec2e486710d1620cc3bd87c710c60f6447a849509be21f44398fa4892b13144b684950c860b744924863878220dc4bd807512fa17240f3806b1b563a0241bcdf30782079c41b807500d6218c6d58e799d020f5c73c486392fa0f540358f4510c63a0241bc3d500e2009c00b8837258e128488c83b691eb05cc47a4df383ce489c6f983c1098a23d26f9c1e700e201ac893497987aa0364066846683cf0f040f380711e9e3d442ac807512fa218e2e4897883cf0f041ea80d9019a01bc03681e707b20f6c7a58f431e6e3c647ab855910c6119c204841b08563d5475e84351e5200e4070897b0b423d643148f3f04960a849ec48f590fa01f447a41e783ce132403a41e780d601bc6f38df30782079c265897d1bea16744bcc5cf12f6) (ReplayFast.packedGroup 6 0x19a466d843112950a1e21a810300de01ac1438559085e337c6658cd119aa38660cf8494850f0f5406c80cd08ce21d42168286869701ac71b428781ae01ac14386bb0696380636b833490bf380404d806b10be1084430ce8b07ae3a7242fc86307aa0364066806b08ce217c26a842f10c20e3466d4e01812a01ac6eb83d71bbd37562b186ba90c7025c04a809900d60f046e483051ba1216e395918a877f070c0c8810323510a2e061829100e201bc03586290b763a8446485990b423962143cce107ae336a061c22702ee0a441ec83db0516030c774900281870a2c14883db044e05dc0378feb05160a441ed83d903ce00ec113817702060efc80183db02ee05541ea89651e8e224c2138edd01863f8c92182871c0d0efe145822702ee0a440f383bf10b603840748ed690b70f54449840902ee055442d8862912703640668027002e119c26a83b290c70f6c7f9485b87b63b7489f8efd0e050efe145829107b60f64113817720050a2e14883db07b2079c0aa810307aa0364066806101ce0644145855f08ce1024213842d083a218c3a98e011de241d421a917085170a441ed83d903ce055411383d501b20334012885b0ea63754233887508120efc7748421112618a43168dad213e428c35d843506da168415787b705161784135906491273ba483b43bf87aa03640668467081201843a983db07b200ec08188931c023bc41df80c3203138060c880e7020618a477f90a3087a45c2449c3d501b20334233840910ea1d4c07383db00762594449872b21e61c3c38388f523863bd49218e07050e3b926eac0e702aa009c00b854d0ab21354394845d07651ca60c881030e523764850485b85220f6c1ec81e702aa0f54265819101ce00ec08180d9019a01bc233840910b6218c20d8eed20ae13be47a8727086a0db4388870d0e261cb439b879d0e9237641fa81c30a1e13ba431c06f2099216e06c80cd08ce01bc215904c877f039c01d8017004a224c395870f2402029a061c1dd048e025407091c30e02459c8ac932923160efc06182368eeb1f1c2484495854208be075914c84571b5c35d4227844e079c0aa812110c60cfa113c29100d608ac1138e788457079c035806d044e3804081806f1c9a335c1488ee91baa01043ba84090836109c73e836d045612543958561045e39dc0cf81971cfe386418092431d023ca4734859d049a23ea24ac09500de01ac7268061004a1c3c3758df303ba397c720826b04da0a0405580e51cd108be113806b03ce01b44418e008287010404a8103032223d407187110e1a1cb437687ef045e050a115c7750812079c03582271dd23754020806d1c02040c2b28e2b045306448df88f4844f0a441ea80d9019a01c41ed822701c2039c9638ef91ffe10ac2b28466844f01c496383d505220f6c06c80cd004e005c113909108361252113c29107b6216c0f3806f208e44fc83891c3204601b47d58103007601fc030809b086a0db4113872b0ac2420c1148fff105e0644749822b230108a606b80cd0aca3c0a113c06d1f5601bc82380cd00c21bac6f98229044e41848b78281032206741668fff069a420a42dc29107b6079c01d83d501b20334038806f00da018401287030e1e4b1c8238fab10b6159408184670812106c21590911df20db40558df304da09ac8304f1d8322220e081918a90b701ac0f3812100da05ec1ea87030e1e0a441ed83d9007603640668f1d08ce21f4204842b1e8a216c294807510d620cc41d87f70fda220c2a84f459ed223d47654f1d8e0e1d24036854d0ab2216c7b48fa91cf706540e1485b83ce1c048b3810310b63ff46ecc19f2315216e42d81e6852301c46ec8e7b258e37640f3806d00e239ec7d3815900de4104148803b07aa0364066908d049e1594233840908563bdc070924900fd3c0e1a681d49dfb00ec779c70f01513ba60668017085602ca73dc8e90521398e13a80a69a2b067c0a1497d850e38c2444c19d0bbd0e161ee8da4852337640f38291070a25f40388889200d0e16038806d1ede040c0378fe90242453c01d83d500c2009c00b8edb012a038468a8711014e02a413684091c623f848e181dd0e061bac3928385025a400424383b29a2b01c476d80e100de3fa4090914f00761c1403f824f200d22261ee842b20011d4e081875290b7040c8e44753a39244fa1e0c0cd002e0c6c0584291852206440368071032a3ef46ec81e70ab201b4038806f1f0e0574073803b07aa0364066846708123efc1ee824f1f6601fc21587031d9a1c3c47a42919bb2079c0ae80e700760f5406c80d7019a01c40118e7b08ce21d420483c11cc60a443a988890a4a147c213818b10b622c468a83dd070e3ba438888f51e053ba60ae80e7007601c403680610e0a01fc7df8e938e5a040c41782290dd93456038806d1dfa3ecc7ec91d111e92226204815d01ce00ec03880610d76490c312888907ba093c03f87010e061c3c47a8ef31e0a3bf4150841b250a3c02444c15d00763c0c83d88f5235e44fa3a9c3d500e201b433489651a2a369467b81030e4e0e44461429181b203341ea887508ce01c42158421085a0a446d283dd1b6d0a460ae80e7007601c403086bb2486189444482af05220f7412790990ea601fa148c2af02ba039c0388061214e41ec94282909cc7036406683d508ce376403881e700de)) (q (ReplayFast.packedGroup 6 0x3c7a061c22700ea4de4036806b00c20a440f383d501b203340618df91c0a119c77484090836371c7048041086a0db447a870d0e6e1e741fa84e10f8a47fc6fb40c387b601b447480c31ee60f540368ee901b20334233840907b600ec038806f01ce05747688f8b11ea1c4438291c3227e3e044be9272818701b47db407580c2089c14881e707aa01d41ec83db04521adc061422983ca157c2b1806d0d763d1c7db41e580da259468940c387b615642b2806d018607940ca8fc883cb01b47b8819b03423d6c1808f6a81870f6c2b2806d1ee60f6c1ec806d01863edc0368ee91da1030e0ae80e70d6600ec2af854d00da01bc91881c3245e10243a3826d0e0a01fc7038e310186092c1288f7481870f640368027002e4bc47cc407580da01ac0308291198e01d421783c110c6371c036806b00c2331c1488075085e15942ac8e0b06b237e40718e0d063601ac030806d00de37f4148859d087638c46fd824903ba050c1128dff055e18a4707407587aa3d1c79c4061844e23a403081e70186056442c829107b60f640f2810302420f5406c80cd00de08a42338def09be01d4801904d033e10ec0738753229a41dc157862921450d0e29284a48453079c061815905220f6c1ec81e50a9a156480180e70e51030e0f38291044e01840f2822902ae030c09083d501b203341a184df08ea129429284668687130c03a85290b7e3d0427742f58a2211ac24841e587aa0184113829103ce0364066806f00d607941148159091a148426182f5068638942ce898b12fe0ea425f8466868712fc43942f587aa01c403785bb0c4a3d1c0ac83d50a42130c24e896500de01ac01380170d7614d41da93d30d060d0c17a83531c4a226c716453587aa0564290849b00e201b403584090d0e12fc25e887308363ca47194521804e005c1db911909df01bc035848d09de16744748e2489df25cc0938928891b01ac4748e368453018443241e5870601840f38103044e04841ea8157032207942a6822909be2214435849d106620e48c587f70f5a43cc383848d223e21fc2e783df0076039c03f893910de0bec302831d26d112360f2854d12f108a603084c327c2079a0f2c1e702ae018443e84c903ce055c030887d07aa06441c181030522009c00b8885097e0edc43c918b0e661f9411481e50d1e10ec29a88330a2211ac3ba42298cda19c49e9888083cb0f5403081e702ae221425f8879004e005c1db852110b206441c18103052201c4037868f106620e441887c70f5a43040f2888722361b04303843d056216ec8a6888101ce16641ef41e580e201b4342853d27a612f49cb846910f61444248414383ba25b2061c4bf27c1018614881e7044e030c0a181e507aa009c00b8061098a0eda030c48d07aa0e0c0bb815500e201bc035889308120ea4030862908ba16ec2778229199a33247198e371c7210d41b6859d055e25cc4bd87b70a2a17742b0d3030aad13be03780710b7601ac72c8e5b0b322322030c041020601bc03580611c4a39540c880e309dd018602080a5020601ac1148e291c664c6c21a836d0ac2065c0ce8e111c5a01843d183cb0b3a38da030c06b00c237cc1858e268ac301040818ef310b508a60208103045112360bb8155020601bc0358ee91bb6372c6e7809b086a15842468dd28ac301ac0378ee91b9e01c46ef8629069716742dd88c883cb0f540f28142851713fc0c541e58836224a0a1c0c3044e05dc0aa81e702060a441ea80d9019a01ac14581e5069606440a18467081210842b08dd7237e36aa2b0c3d501b20334233842108120644081806b00920f5c42d870f11ea377a24ac64b0463191c25e414382aa05dc42f834b020615342ac84d5092a0d9c0248231032201ac20484210286030421d92311bb9050e037806b00c2158472581431ba515860c8810300de01ac07592311b9e38646ee4495832201bc0358e511cda3a3415080eb087645321a5c06b1c5e0f5c1a5442f8abe37520f2c2910186217c145822702ee05540f3810300de01ac03081e5085e10d41b684951ca238bc7368e83054206440758e74892b040c037806b00c2012424a8e251c5238b4150819d0ac20b8c8b7872b26361bac6f981dd1c4e46dc71144958092040c037806b00c2064424a8e6b1c96158417182ad0e5645bc3758df301c6077472e8dd3236e38fa24ac10300de01ac24a8e4f054608ba24ac103091910be035886083cb0a44061822702ee05540f3810300de01ac03081e51c663954745819106ce012442d87391be6399418593051c390796113829101860a2c0f3843503ca0f04217448d83221252217c6b90d6e217c0bb815502060f5406c80cd00de01ac218846709aa10bc7288e6d054238bc117c191045d10be35b86b9086208c2143c21b0b2508c6458838d11550796148836d086a089c061885f051605dc0aa81e707aa03640668287085e119c43a84090862397c28f852500920f5c3e288b1116e12341c8869d118608c426881911162198c061815503ce040c037806b00c2235488c869123162324418872b0ce21c3c37588f503ca373a118c06b00de38947148e1126360a840cb8230885f05dc035855f0ab2158c26a842f0322067c71a442f885e1aec21a845d1295397e037806b00c2394471781431bad252e037806b1e7a39447178e6d1ea23a3a217c06b0d5e) (ReplayFast.packedGroup 6 0x4f2406d83349f0f028c2528371006a0b6408f822927913dbe1348f6901b2028c7c390b91edd3ece342865a9edf3da47c38f6f021e3eaa7b7c5251edd3eae26281349f534b844864f878036007c7bac18b01b6101a7b8c31d1c313d6e32f866117c50e8629283a11eb6043c2524f6f883612927b4c52508ee3da42824f6b8daa37827b4c3fb07fa028c0c48e1108ee005c7ad88ce92c301844b0494180c22502703c3231c0d2576030895c9eb714941d084a509ae04d2708c18904d20c6c23b85251baa00d405683ab094a03fc7084f5981b6054a7a9c0f901193d4609082dc9e97049c16e40d9804e03627a3d1b30d1d3d162f7928a968f17445a34f4185f634ea79ec64305b53ce633b83230d85036606c84069e6b1a6c2b7867110522f3a799c455080d3ca62038f1f86fe3c0e1b8858e9dff19bc9498e749dfb0e8c9c74ef3835604540c54ef18d1e20cc3bd87c71b953bb678586909dd337e4379863f256d3b8e34d8665199a1fcc6fc8aaf106618cc3474edf89a204e276ed0d31ce93b5e26891a09da319fc2db4ea1901e3a4e88982e09d1b08b41754e83824e26ba73fc56f1bf139f60a984bc846311541184e79a79a20ca73ac46b271539c634292549cd700d416c8e658902196a731c67d24a9397e32a84bc9c7333345da4e29a4aa1b5c714499b824e266a719c481023d230e02f82208463230c71c8e33083a101c05182c906fa0c6c87f92430c9a4f2492582309cb30ccc7164e45a182242a71cc8c3080e00c41be831b21fe062c0d58e33083a08c49214e358ba247b24b6c96d14c138ce461840706e20dfc134831b08420a742c78e2f080d38c633392da9c5f007c1104e2d8dae1b3c714c6470d75389e18d80a30dc60b1c22a8407004e00c4713841d1206193422f923b2791389e185818b03460d8270cc66725d1384602d829c9187147c46192aa90a3214434745eb8ade18242f54e0f83da164a703d2a7217537fe88982dc9bf7068c06e4dd78ae6106c2c749a5824e2692461c4211186375a6fcc69b2581376e34c87f310664662461c41b0d5a0fec1fe80a31186376c2df858e9237018448d4ddb84d206246ea803501fe086414e491fa52e4e7a461c3fb04be028c1f888c3123e376a461c66307f6097c05183f108be230c6ea4bcf90661a2a467c0611149230e4618ccd119d253e030894e92eb2f2c5e7896f8cc2333248fc91f12ea25bc3328ccc9be706f44cb4de18cfa1b3a6efc10f027937760d181d49baf140428f83fb01460c6c35d8dd71bb7117c6ea4dd78c8e29ea6eac18701b9333634d85ef1999372e249864305b933362b692c099932aec5d0c699160319bc94a4a7b80da01c425e498ba33e1a424c1c66f0ce62e822f3c69b0bcd25fe0d584bc92fb1a6434d8bea92f71a6c94a47b788721eda0f2c5c303c925e60758e6292ef1abc9a44973812a4eea4b6c5cb270125ae033931c92cb067c93b495f855a46b243ac65710e91f962f787e48087010c6f0495783364eda4a9c5ef2739252e28792ba927305748e7484781d6211a1fcc43907f121160348844907f00e441f492983ea08fa246c1af09190a2e0d7828a92271b8c998490d8bde255a485c323104123e60da920891eb03cc05948e9835248fa417c065105d2096070882491bb0c6488048c98dae4e82440c04d27611cd636a873490ff02cc02c88c88edb22542f685ff0bf609f604a809911a2224443f88c4816f02dc13e8095013617fc2fd88950eda0874771476d8bf617fc3b647678806100423b85e986e2129213ec27d016e025404c88950bfe17ec10e876d1dbd09f644a85ff04fa14843b3840904d600cc200844d08921a6c2f6809b013216ec46588810ade17a244dc5a10dd102de44a80f30ece10242ff80b6910f141432c83148edb226c1058205121909f63b385ed0136025404c88870bf6260c107827d0eda1f0420b8393071e25dc260895e9193007c02a92c9080922de06888ab84d600cc200489b91f2083c46e489391263914125901c912709141238e70910f17fc48948858ca60c3a440c665253d1d9e2fd87670bfa25a23b3c5fd0ecd21fe94c820f254a20523b3c5ff0bda025404c890b041e25ac13e8767253121f634d92c490f7171c10385f725d521e6017801b04411c6e38d8001001a49b243ac311062e0c6c88748738cae16f22efc15b0bbd21be07486e890d703cc05b486384de47ea374c9530dd1218622981b50d92152a42fc5412555216e02d813c8f8b14443e24859a122424c2f090608fcb0e4c4ab47c58a3229ea3bad0b7147d1d4e18a828122091ca61c98391160113be01c84ee8b0705ac90340ed81da49aa2bdca17143e0e4c50c456388ee14122afc57b006914d619a8319062914860f9826a89df038497e807e891b112c27f854a878304548aa435986b20f04507820b143d0f061028207146d0d664f98a05041e27d21a5c01f02690a4634385b6845306c419a4227a376060a0f3c5f50b050796338856b274a1a2a061c2d10dfd01d62fa90ce80c3030c03a806105220f540f383d907b607944bc822700da01c403788750d7618947c58fcb0b763cd2113c06d084e3eda0f3c07507aa0364066846700c201b403580c300ea0a441ea887503ce109c79941e780d601b40378dfd198e01c435d862506963832061c061052201b403580c307b2)))) (q (q (q (ReplayFast.packedGroup 6 0xfc412f831b0a1a38c47748a91152629e428b8a8b17ce19a4546856d1e8a203c3fc939520eb11845354ee98636143471885190a2a29f45418a87150a2f9c337866914fe3d142f3d291101d06ee18d80a30462179c0dd8e3109f60c4c18a865705ae3ba47818e630802009c3d280dd203303cc14c4f03a0360cd2774c0cf01b6100400f837101660a6c2c78220837706ec1188ee911922a44549869b146229e454785f11de319c473f4c9385a2324a774c1bb152208c40dd869b14f228c454a8a930be22faa700c32323092bfe1058afc94af082c57f41bb8636179c0dd86d7084a295c18f8e0114762ae45318a5121760b44419883d0ef61e6c16d833b03fa3b8e15982949c030c6c11881bb0dae295c46483f11c02299452c8a610be215bc338868f10661c7c2f186072421380618d82310bce06ec36b8425063e23241f88e010cd24aa427d83150ca6195c92a8f030801380634d86631fe63b8c35287c30fe61e6c3c186fd0ff620cc7748aaf150a2ad4529856d07263f940f3867905a23802774c33b05660a540fe90b69dc728f451b8a2f12fe28e2714c0a30a3638a4200802725193a362e1939e837708c40dd8e8d14762ae455d8a83154a1a645f38669155a17d47fe4e8d837608c42f383f10d36198c18d8e8d17ce19a47f98ee3104e1f0c3e087fb1ffa2abc54283931dd13b8e80c8a3c9d1b1a6c3318aa7155229f433785f1252914062f885ef18390b169cc8ef083770c6c11885e7203606ec51d8ab91576298c504866f0d1e20cc418883d0ef61e143cd92d314a106ee18d85e70462406c7718501089206ec5338a65145627e4337868f10621e1452082d1058a0cd4187865305ae0b6425e8be902823a345305065803e02ca80dc2c711eb0a5414c805711e9140632c850121f906ee34d8663037628f45428abd141617c4352879b0f061bf49698a5283771a6c80d81bb1cfe19bc3398a54837717c454388ad0cde1a3c41988310ef6430452282d10646381c79c82dd267606ec0df81bd0c1e1834092914ca03728fc337868f106243045148f390c0e182451c8573052131962f885ef18c93b8e1188ee3157228ec5568abb150617d434c8ffc9dc7198c2f3823106360fc434d901b20962abc7718a84a09717c42f78c6a9dc7209c3e183930f821fec20b8ee3121940b60fe829aa0371a6c1188ff31ffa406651b8a3f145e15b41c98e392007079c86691989ffb198c35288270fe64a543c187cd106618d43378691216e12442c08ab09fe717c42f78a7e9dd31f9420b8ee383fa029414d4e2d8c123f92700c59b05cd34161bf89749993028c1cc858f0b2a0dfc10c8034992707f416d45e78bce32461188c8d88823c7c2004be98ae616442c7821906e243c42004be78dc2146c9544bdf890a06242824bb984164baa52bc6e3065e38b436784fb11bb194c46e4975888210022f3c25f04620c6c1f885e717be25d24bfc39303c925d6464897512fe25bc52b8c9118ba32342b586710b8601d41058b2094af25bc54183930bea2ae4464896f03ca2aca4bfc8c9177225d64ba897f0cc6295c4b78bc317ce0e4c5f0c5f503c92f7e36b86670cfa378471886cb060e13e49d74a5797822f847008bde8bcf097c118844907e2295c3328be90bce25bc62e8c930bea1a6441387c1190e32442668c43071e1042643c69917d719bc73f45e78cca316c6458c871c021a642f88c851bf2179c2b486330c0e3b4473f8c8897d3295c12f823107e22fac4b78665199213341d884d10272468454183930bea34145f44cc992de199454185f519922ae25f5ca5704be08c41f88665177213449d38a7f155a1a6c5f54bb997722ab273fc665252938062f88e7e97d717c47744be9a5aa12625dcca7f0be23b8a52bc25f04620fc44be89750cc62fa42668a5709a225d451d8663177233344138bc1274e1f341c6849897d30fc4118825f12fe25d4331897d08922fa45f08beb178619bc2fa929497d338045f48ccd0c0e15a42b7829117bd38e62e889f49c032ee42f3444986ee11242004be99bf22ee62f8896f1781295e71c8bb892ff2f8c4b78be8910b297c1c88a56846310741184425910a1b3a162cff312fd08c6162842501b6101c1be831b046243fc7008ff3835a06c48be83149c030c6c06d840706fa43fc4bfc30f0626194c4bf4425863608c4162828f084a0c4c18a864d1c024aa2212c31b04620b14147818b00620b64203830f1c520cd2147c31b0dc60b1c14a829908aa109414784070c9a00c487e830f14f706b40c542c584620b1428f8669110f0c6c7fe40af8f4a02bc10b8294858b08c428f831b110e061c53d82c51fe6400c19a830ea0070c6c28f888700e201b4280917c9ffb108492182989fe7028c11883fb0a3e0c6c44381870f4a108414c4fe98d3615b42f78fe1a1de1612785c2d11e15240e2f78dda815f1e9401a80af05310b1628f83fb0636028c48182c7058a192c14a82990a0a02bc0c393cf01b929ee18d851f07f608c40518e590dae4aa4325864714f63f827f2c69b0ada17bc9d54fe18f4a4bdc06e4fd98ae63f26343865a9f6f17542e48b369f0f39e43474f6f84d2028c7b480d91f7e42e47b745e9814600d409a85e89edf3da47b7852504d2389c335831b0d761b5c7df80d9098a3edc7c34fbf803e3cca7c3c1351f0d3ede01882d9080e) (ReplayFast.packedGroup 6 0x1c76539899d0be61c728b7ca15132a27cc09381bd26ad1dd63318a2715522aec2f985150d3613444d7871d837a158213bcdd703761de41f8871d04ee1a8c28a8aa7154a19bc34788330ef61c7c8518aa31b6a07f48a48a4a84ef09dc34c866307e22ae451285f30d4a1f0c3c1881121462ad46da81fd2292294a13bc66f0d1e20f43cd88330ef61a6473f87750be62944191914904ee0cea3bac66f0d1e20f43cd88310f0a4304419877b1446224450e8a1105a20c8c8b78e068e3b198c5138aa9157a2aec28a869b0be61a94379871d0f0620d46da81fd0ee9375e27c877912fa28fc22e81bb09f2283c51d85f30cc60fc451a85150f8620448518dd714713a4e1d690a30b2a203c0fe8e92a37717347924ed18ae636d4343858f03e20eb401a477989f211743bc4ccda356282a442c66326591de666684f90a3e06ec3bc91bb1da2147c8dd85ef0d36198c1fd91bf2386083c8e28667212a297428a87c30ff6116c442890ca38b198c05183f111aa299455386e3212a14543258fe50a0a181c0c391110c5d470e51290cd142546fe51e90cd145546ee52f90cd155d1de627c81bb0ef22ab4768ca3b154a2aec51185150d32083c2fb8ed1072246a622d8a728ef313e40dd91a9235a254c10791b30a2a2aa4525856d0d36198c168867722921dfc3bc87fb0c8a122448651b3841e17bc34d86630d4a1f0c3c187fb229224341c8845b1485467e093899c92a717bc34d8663143a14543e187fb233e254c2e989f2a35b17bc34d8663146a14543e187fb08b628b44a985d313e946a634d8663146e2a8455888c5143e14542f986a510861e6c3c186fd21822934168867706464e248b7cf3905d20b7419d81bd1ffb183c3068103045d333627c81bb22de333422e91a8891f3ff434788330fee1dec17082db091e4b728d4d1a915593c2e78590baa3532a9455d8a230a2a1a642fb8ffca33f116c50a4ccda2de13e40dd845d1999465641987f72329333666685ef0d363ff428a8aa9143a19bc107868f10661fdc3bd890d091e0b82666c69b0cc62a845588a1f0a2a33328b7d16f147546561ac8584a2df13e40dd916ea2fb1bcc41a90bb145145be51b845d141e45bc8b8c515146945be331916f040e27d28b7cfe90b9e116c51651698bde1bcc88988350f920b8416e86430c6e125c2c0868aa233196418b5099a2d22d72666c66f0be64a5227cc1bb07e213e436b88c9220a333453c8a1915222a3c5238a8d146217c4107856f22921dfc3fd88110b0a178c2e18607152641d633e86ca9a0b19e48ca4ccd837613e44649099199a2a0c5118ab314a22ddc5568393041e15ac16888710b1133361f888c9199a396446486d720ea42f42b68a17148a2a1410782d10cfa341416d50758d36198c53f8aab155e146483a50bd8a3242f2666ce5921e2446428c8ccd0ce22a0288cce590d36198c37990bd222645bc50b50f18d3629fc5558a4d0a3219e473f50998cc60fc45178a3b146e14642f89098a13f4ea43bf4d059a0a1dfa83ac56f0f8619f4682c8110d96181c2f14b5796aa2d444bf8b5689f306ec88281bb09f2341450c8a31151a083c53c851715162a5454886a320ea132454950758ada19bc86785cf20e9341628c8a2f220a29f428c8a87150634142648a849a0b146453f866f199b146450b820f0ada29f435190cf0b9e118453444f9837613e454a8a31143233348828a8c999b0fc454885f30d3219943e1881121462a3c37987f9089215b41078fe50b0a181c84f8d05152513e60dd8ccd09f22a0c55d8a2321e2441455650f18d3217e4107909187263b4633188270de61f343fc92cb0b1113e60dd910509f122ae5428abd156a17c4878471d8cc62adc33892948af72a1c8518a8089f306ec4558ccd22323fcc34d8ccd0cc611241f8857b0f86204476883190e3a105c5588aaf2146199c70c8aab09f213ec33f83150cae372e9dc85bc8e3b198c34d8ff30de61fe453f8a871b9629142b6820f27220b4438e4ed18d36198c7f987c310221fcc42a844907e23b4420b8ab114be2abc85184411556100433f837f0b6e29343038f389da31a6c7f987c3102211241f88a8514fe2a1c2208fe5214610043038a8106fe3b422bdcff30cc60fc450b857b212145be53f8a45229f083c8a4c2d105b5446634d8ff31ff933365078ccd220b0a1c4ba4ccd947625f41f88a2f146e105e1c985f10cc6209c3798ccd0f821fe420b82730fc9440692786a4a1e31f0c40890a2a19b0c6470c4dcb8cc61a6c72c88270f9a1a943c18dcaa17b198c84c4d059a0a3b4272cc5ef1cb10a1e019801f050d428e2b786090bc542862f985f116a142661c990918d364522774c0ff05992e4e96b86a496ef2e4c2fb85f516ed2e4e5c985f918d139662f985f116e922ae0dd8441115538a6019826a9bab00bc135428786fe0dc414341bb9c520fec0dd850d0146117c72c88b11ba939660dd85151c52028c286845f07f6117445e8dd59baa4aaa714c1bb0a1a0c6c7748e591c52406e53e8a790a2e2a2a53ec5190a2a29f2774c31b037614347188ee9203642645498a5b063629e454a851715162f9c3268669061e2a3418f90912332427e2e889fea1330c6c2868e310a32145453e8a87150a29645f3866f0c9a0c3c18f868f212320f43cd833b05660a5414c8465210b015c0594ee98376)) (q (ReplayFast.packedGroup 6 0x170c34588330e3e1fcc851850f1905325e0bf8a30923f17bc85185c3123d32461c79002987f428c40687d097b717dc3f94ac387224e6c3fed36b0ff9254e107820b158505fe0dd817f17b6254a5eac0d901462f543694bdb8dae036405186850d9e49545eac3332399254e0bf81bb114339c42014829a1de4e6a0bfc1bb02fe17f45ab47e38fc61ea22e0d15f0b8105fe0dd894f02fe06ec4a988a1105222da450c1bb02fe0fc44508abb0d32254c3318aa51536288c5568e750bee434a249c127092522860dd817f153614444504bd38aee383a4a9c5110a2a3262328c5f5072622120bfc1bb02fe22dc4a783f116ae19448d68953152e46ca5c5d15f0b79194634d866315422ac454c8a1f0a2a19420bfc17f0dba199c0dd92a916ae2e1e286823082ff06ec4a7817e891f28942478aae970b2ac42478a2696ab017c1db48a1837620a61188b568e7f17c42f78c6c82ff06ec0bf88b70e7e05fa3e8c6090cea1b0239fc1bb0e7e3284648473f8376036428a8231080a00cc018837f19924b6237bc2d110524aca20bc393259905fe61f81bb07e205fc20b873f0a221a6c33186f7114217bc42187d11cea2a9a37bc5111dfe2d5437b8b8c8e7f1cfc351851519362e1464b866f041e15b464e473f953a1cfc5aac5ef190d1cfe5c386f78be6321a20bcbd3082e09fc34d86630dee3b745ed46f79dfe28d220bcbd304fe1a6c3318b0117a905fe1f88a3f0dee2af42358b550d36198c55885ef1fca25bc20b86f310860aac09288350fa213b4944843f033605fc39f87e31d1a186237bcb550d36198c6548ca3171617bc10786f6952f144428a8a96987f06ec5ab81bb187e08c4650c511152d32769b18b24987f14541184bd38a2214545e94b578882100a5aac5110a2a32724bfc1270589253e220845d080522de14388b18882101a450c69b0cc632bc5ca8ca10ca317cc76e448f841e3fa220bc69b0cc645a213bc22d202507960c58335062506ee0f28a9104ee06ec0f285fb151a17fc50c820f0bda15b42fe8a79091e145c545846114d60e3c2c487ff0f06105a247c5fb151a17fc50c820f0d3619942f686f32226105e8a48a4684ef28c40f2c1bb0bfa17ec35a86af0d5217b420b88c9091e07945568a83157225fc55941e5837617f420b86b50d521abc247827703ca17f42fd83f10ca22abc4588a848ca323242fe85ed07e219442b6820f11622a046828a448ca323242fe85fb0bda43c20f2c5ff144a253c46485ff0bda22841c981e5144109de35a86a90d5e17f424788c90bf617fc2f683f10ca21a6c51b8277145d19465ab8b5a884b17f46f185ff0d6e1aa405186d1084a113445b80dc891f19f46f08e630d9610049d6837d0a0a0c2432d4417837617f42fd85ff0bda105c55d8aad1476288c5418699041e1464848441787e21a6c5aa848f0a32105c3284a7da6a61262328c1bb0bf617fc24785190ca21a6c33185ed0de6444c526899f85a21f3e1ac82da891f2d5432881bb0bf617f453f820f0d36198c2f6848f05c21f3c3c18a690d4a118453e448f824e267c24784d11509123e53f820f150e1a6c337848e96ab2d5461f81bb0bda0fc485e4c3f914206ea5aac1bb129f17fc2fd8a1e917b082c56948a18bfa17fc50b4817803a457a328c6510d3606ec1f8881704ee2282458c5190d36105a450c5fd145d205e2fd8a368ca306ec2ff8a0e89f314643e142778a32105a0ddc4f904ee06ec28f86d70ca20fec40ac0a308b6117c4a780dc8ca3061c19985050ca21b3a0ddc27709f2147c36b81bb0cd21de63bc86ba8eff145452547798d0a0c0642f83010d9d06ee27c8277119206ec3bc8a3b14462ab45598a510bee083c2b591490efe1fec2c285c523511de628f87270c0e0fc43bc88c9102a17bc2b685e3101e444c3318fe50a2a205c22e8a1c902f083c8a4845d1495205634d8663143e2aac52685f30ade19e416885e3101e204488988170f86122c16e477991920fc451b8a0f147209fc2b685e3101e1fe443d89f48edf0b4433c86448eaf427c9ae47278dae1b4c36586510c8e4a8c282427f8bde17cc5aa427789f2147c5ef81bb04ee1de4334845b212a29ac52d8a95152228642f98a31116219a41fe840901460fc43ba81fd0836163c9c786550cae193c5479265214600dc407881513fe444c3ab879b0ede0ae42e6827f05c20b6c12e8341020e039c03e87268ef313e422e827709f2147c0dd8a310ef22864546820f08b6117c5358667212a296c54592ab1bba13444d081bd151a27fc10e85d31fc51de613b8a91037609dc27c8a31143217cc54a8a8d1526083c2b6866f219e173c22d8a6a8eeb16542c883ad25791c761058ac88b7f2df47168b7e860731f42e78c3e84ef13e422e81bb09f21de4051851f17be19a484a866307fa0fc413b8a5d14c6299c50988a10a2a1a6c2f987c31022428c23e8ed114c109de6eb81bb09f21de4051851f17be19a41fe83f104ee38c43ba85bf0d46145445e8aa508fa1a0495584d10606269432d85770ae600d47498aa28b7f1a6427c851f1c6206ec0518bdf08b619a484a866307fa0fc423e868125560c0c268865b0272074c2bb85730b7e00d41d6859503fa014438e8a1d154a26942f991008e3b1a64331916f0e3a46fc8d089ab156628240de91baa37f1a642f987c30ac220440de90a31351) (ReplayFast.packedGroup 6 0x123e0bf84770a3a0ea425281210cbe123c73f86f30c6e37fa247c17f0752203c22d865f0de620d451691291471057e0df827f0be6057c509817f08ee1474282845b07f60ff42fd818717be028c18d8f69128202ba0afc5f302fe11dc28e827f08b606fc1d4880f25c6129409085fb091e221c22e888f1442285450e912910761bec26284bd132a05040de815e914b1b5c95186ce911f193c33692bf0d1e07f473c488782fe11dc28e850507f60ff42fd818717be028c18d8f69074202ba247c5f3091e283a407c5fb271d123e0bf84770a3a141422d83fb07fa17ec0c38bdf01460c6c7b4891b015d09fe0df85fb091e44140bf851d17be09fc2fd866b07e24aa413e86d714c2299c33885e72145123e0bf851d17be09fc2fd848f220a1a6c2fd851d0cd64aa413e86d7190e39fc406c671156d123e2fd910502fe14745ef827f0bf619ac1f892a904fa1b5c51c8a3f101a0c8c514427f8bf619ac2f885f314b2285c954827d0dae2a0413f8a870d1e182441890c11e7229121c4c21704d20a6a13fc66f0ce231ba13ec5fb1b6a085c5f441bf82fe11dc28e8bdf037e09f451e827f0d462abc16a83f10a3a11dc22e8a25041e15b424785e30712203a247c51d0bfa181c3938abd154e28941078a6514ae1e5c26289ad037a4e2452942d58b8214c213fc1bf04fa28f4332827f05aa116c53a848f0ba6282a1c4d1130ff227ba16ac27f0bde05fc0df84770a3a2f7c13e8a3d0cca1a6c2e08a85154e2994512820f0de61fe4486838f14ea135c2b081bd135909fe557827d837e09fc44386a302fe09f428e8bdf114a116c1f88aff042220cc74686910d1e173c3378a71119229da108c56d0a3a11dc3fb877b0e3e295c7a285e30406083c10882ab111e285413185cf0ec24e6c1c18389094a1bb409082d505b92bfe22d8a6f15fe1a3c894866f155623245584aff90660d643bd91491499295e28e847714ad259e1028b2e914b11dc28e85c1114215b435184c112ce145c50e8a6d041e173c452807492cf285c534820f12cd295e3fb877b13df243428082e092cf173c86788a58c6e3bb2443c17f08ee14745ef88870cd614742fe845b145a28dc3bc8a3f0b9e28dc2b686a3232a4662443c5c10b7d09fe0df827f123e197c34d86f3222620d44528886923f17bc2f98a1e8ef31b5c3bc48a59d1a321c85b820f0dea23245134887990e39fc85b8ab10ce2232437a427f837e09fc32f869b22f9170622084010066009c00f84d50bd114061c18121094906fe0df817f0a3a11dc28283fb07fa17fc28e866b08ee028c1d08e11110d0e8600b8061074222920dfc5ff02fe147433592a90dae2f9c23b869b0b821994280904b0a6206fc61886f322261fe457f890d07062fb425282d126ed14c65428517154d06fe825866506361a6c1f886f310861fcc889878921821e5c48f8abd14a62abc46b890b0a620b441918677221215b44b7852f0dfe0b74174833d054e04240ab81bf2299247e332869b196a32bc607896f04620c8c12f81fd1dc642d245bc4c513dd1cfe65a90a3196114062e0817f0cd617fc5f3873f103a05fc34d85ff0a3a19ac954873f0a021b5c5f586650d3630cc5f786f305a2444c52b82da8e7f17fc0bf851d0cd64aa436b8be70e7e1a8c37c866f114215b471a8a030a2e291419190bb1c0e20c42a790c110412286550851714fd1cfe39f8ff3190d1cfe2ff817f0a3a19ac95486d70d361cfc332930d14a9207652e851714b120662b68e3513f91be65548517150d17060bf866b0bfe147495486d7147e3d6c23b85050cd617fc5f385bf0a3a4aa436b8187146e112418d85ff07e23f944b786070c12097c781830f0ca6195c16b85c1147116fe51a8517145d06ee28e847700be016c252417f82fe06ec54842878bf60a1a118c665172507ee19190b4837706ec37c85fd103222dc37c85fd046207ec18c841d1c3107ee64b88190df208c40bf81bb21fe1104203803306fe07ec33f8b8a83f71b744a787d90cca0fc42df860703f6378418f86650d363f946118b7d163a17cc15c90b483f73f946458c23190a30045be832303f516fe2208bd50cca1a6c1f88a9508ba1f642df85f31086202c8518a8e90331be42fe82310dba199c5c392a8901b1824851880d263120562f885ef18b50a3e5e9826a846308c437c81bb0bfa0a3c06c80a30882117c20e8407212a00cc326831901ba09ac196830e851f17f4713828e8df306ec5ab4231846205fc0dd86d711421be4226881506664a823ecc7d915111be62208bd489db1be43454231837608c4181c5fb08823ca2118c1bb129e05fc64b81bb04620c0c6158c29184219bc27646c5a21a4662276c17f0376307c28785ef0cca25ea181c5ef16ae199434d830318f23254640852d0a1e210c860890b180d0c0e2b685ef07e21b14544845b09da320c181866f219e082c58d44ed8ada17bc332869b0a1e37e47f282ab160213b23ecc50f151513b633288270fb21fcc3cb86f32226165c94a8635103213b42958618903320743c888190e7218d431b867309da13cc16e91cb23fe0cf2420c5ef12ce4e6a362c5ef0cca1b1464c8c8f18fe14b428788410646300a362cc7b123e31da118c1bb02fe325c5ab85fd18ea322c6448c2318fa14b428782310cde19943628323180108c62f9823116f932662f7869b0ce2))) (q (q (ReplayFast.packedGroup 6 0x2f4e2c7805f04351b0e34790c30d852f1e06d84669743197c5d044038896100a5e1c6430df52e6e26e82f09733049c9a9892497270e344424b8f80be2e1e89883b2970b0cd418842bb85760ad40644b818a2e14545de46c18fe6215436047cf865e1f3a5bec44b08012dce093892496b30b444524b358a521b3a580c5fb1b692bfe2fd859094f71a143b64a57871a124420887cb8f7e1f2a4f7c67325720bd24c5d10d0d1d25ee4bd85f90be22e024bdcc5d0be62dca46ed0a111ba2d6240cc01d00660eca2c4c69b0b1118de40c878305b618f431b929492c311ac99b495d8ce619c4601494f85a219cc173494185720cea48dc21b0b21243616b830e9207197c4c548dd8bf22f0a46ac3110626028416b48ab813e028418942d785ae0b6401a47cf862602843e748a58cca43b2447d0ff08063d6425e488791ba1db243fc69d0d36329240cc83d2539203679984308f9f0cbc88a476d8db60cbc367422b8cd217ec11547578cd20b5c2bb865a8e7f1cfc2f885f316f11cfe5cc85f918e117a623486430bd11c9e2fd8e308df7081416d466d8c023bf22f4cf510949179e0fe91868b8307c410d45898d321a7465343fb840a45221c4c6731cfd0c0e36a9074842346640dfd0cf1066190474a41bb8c6e21c206cc1bb129e06ec06c8b5682bf39e434840d9815e28ec0bf81bb0a4a17f433580d90dae1aec36b868524aa057a06cc0af02fe06ec2c48ab902fe06ec1c485fd1f7e0364057821107f63dbc0df8abb0742149425281210cde0c0c7c38477841628221fdc0af15490e263328211015e05fc0dd858907f6329c6598cbd07122e6c34e850f0de6083c889914918290fee55c8aa50bd2143c54d43038cde327c617852d0d1e30447228830842306ec18140d981b2028c1088269217106ee0bf851d037611dc5ef845d0b8106ee2f381ba87132e6c2fb8cbc837702bc51d817f015e0fec28e866b03761b5c1c4866d0df317fc954466d957223245568a2315062acc107856b0b8619c403a43898bf64aa488241bb815e05fc1fd851d17be06ec55c8aa515762ab454186990cde17d437c41bb8a3a028c2fd81bb06e20e941d7840112ba00d4068887f0cda0c6c1c4466d83760e944ae837101460ebc01a857708ee19ac16b865b0cda2ae45528abb14462a0c34c85f90df3145c73f468d8bf616520ddc4770a3a12947d585fb037616522a7c5f70a9d17a66438aad0bee288a1fdc0af02fe11dc28e850508b625741fd8187014647322f3c4c302fd162606c85250882101c0198031003e0df426c85e8815f05fc26180ae8af7083c1058aca8847108c289850f18cd108e64d851718c502be057842316ad153e1078230884705fc057842308f23cca280c20f04162b420dfc3a1075206fa247caa70a1e2a7223dc26b0629108e292844121aa101c2528031003e3eaa1d0c66b0bfa149484a42fd8cbe4a520f2c31b03c9084632c847b042229ec87e42df8cbe1a32108c65908f211ec7ba8316837f0c6c2fe83710846101c14d80db10f207920afc4070d9e0bf49da40af82be28f40af817f08ee1474057866b212a17f42fd85ff0bda1a6c3328a25155e083c2b684bf0a621bcc0df82d114a506fe88987f905be14042c4415f82fe11dc28e8505030e02bc3359095037e17ec32f815f042228dc51f8e3912050846057815f02fe19ac28e90950bda0844337865f12f5084623b851d0a0a061c3359095037e17ec2ff8ab10cbe2e142e88a0c82bf05fc23b851d0a0a061c3359095037e17f42fd815f146e16fc2b68461042228b451f85cf192108460bf84770a3a14140c3866b212a17f40af85bf0bf6118451b856d037e17fc2f68bc716a22ebc33785cf0d1620cc3fb8585040e2b6a0afc17f08ee147428281870cd642540df85fd0bf61db42ff85ed07e2057c23083a10cde123c10892b2891f2934168868f10661dec3e7442586e201741da43a195622a1c5138a7714aa15b410785cf0ce601d20afc17f08ee147428281870cd642540df85fd0bf617fc2f688a10df219bc40c8517143a083c0af42d582424d7213ec37112e906fe197842482bf295c95940af82fe11dc28e8bdf037e057c05782d5147a17ec34d866b07e219941d092a904fa1b5c45543a18bf64412057c15f147a05fc23b851d0a0a116c1fd83fd02be06fc5ef80a30742258405743a1874219941d4880f0a3a17ec34d83f1144a2ad42f9856f1086202c85185e30af62af21d0c4770a3a14141fd83fd17be028c1d088d5015d0e8653284770a3a0ea4252812107e20e844078ab50ade1a8c2fd848f0e4e181c3ab8a52891f203c55a8a250d462af437d8c3f0f2e153c66643a18a3a17ec1d48477094a11743518121101e0fc45c783a11d4232c42b785e30af61cfa1d0c2051669057e0df817f08ee14742828bdf01460fc40af848f07fa0fec2f383a10a3a17ec1d48477094a048440786a30a0a19ac44788a50df620cc34787798cde203237dc80f0ef61c7c17086fb214628841028a068df7289c1028a0c874311dc1d080ae8bcf14741d4880f08b61a8c2fd866b07e228b451c912910661c7c8518779147d15ee3038726891f05fc23b851d17be17042fd91050bf6147433583f1255209f436b86f90cde179c37c86a30af6428c13fc5171545057e0df869b04fe057c24740af8bf6061c18d8e11015d) (ReplayFast.packedGroup 6 0xeda2bdc57b12ce2e3293ec64105b549de3348051044207b410e86b30d5e22048728298a4e7477483a52098bee4822936c1dd054208da934c70100fd4996056829ca49f4774042524b81e648fe2158f60a4630674441522f81b2140a414c5ef1051489e2a39254a44b1ac4334866b0d5e0064016809d0196035499a83b7101a119a90fc6690cd6471a90eca93024e28f2905c64d0d6639628cec66714e9301e33c8c0684b3467412c44fd8352068c443437d86fa13f420341f983f209aa904c20f037548069668bcea3fb007490f51fb895616ea8f6c20b037547ae301859098eb1b5c2fd8c74a3cb114c989503b8d0a15243674e39835e38e2808c51f0a05201680888051c8d4046808824b048e407a808d01104a240ea8e8c4a927710af68c382510579084633785f70421473e335851d0d751cd618192350e694736296900ea397010407180a70bf236aa8e2c6010b29470e2108055017146fe0508ed0a0ff41fc2ce903ca3770ab411c489b887a226a858c0e10105416680b902320e209148235017a02e094c1249036a02f405c126900ca0af0e3c0f3504fa09e415c85385a12161413e8dd904f0b3241628ddc59d0b3642a2572c01f01192b4659d8ae5041e2b425f1c205040e2f8a8d9d1b3173e08145b151b38416081c5a545c180a217028d6c985122e083c49651a9a6da03728c3c03d230d465601e80809dff092c77f518f8072029a15ed1c10579461e128807ea2fb0ab43f75173807202028b5c01b22d545be02f8035073e43ea8b5c031076945a60ab8eb086f703e41bd51358c06163a898caa3135206f4530512983e6457a88dd287078a003600680130449445e12a8de68fc7299c55481bd135d18562cc83cb0fc6185288ac43f0aa14436032806705d543b62ff91fc90bf0bac8768065244906fe28e885e837706fc31981ba837f06fc345510581d21a5404146f78cca1bda87dc05f04450e9e1e686870ae6203c58083a7231e16f2878d16b229143be2bc83cf0b7943b617382eb033a462a1ffc44b07fd1d8e18c831306c2068c76841e983d21d8c131488f863a0b1c44750d380be376a608c661182142f62ff9094a17301b446a8115006932ee2d0859b211921be150886e98e332ec2fa8c70a16f068c04f80fd22e54286895823ea13f028404e829311bd426e01d810501ce060c73c8080a123067c4415075886a0db41e15061820a063c0c15013822a0a2a801c1a502ca07427f4c19f02913efe1f780f90ab232922b1c51d0ac53eae2ff90fa966b0c7c59a4f8781d2020a7bac5170fe53dbe1d28942867f0bdc19f4f6982b2055c71b4f5ba5fe020a7acc5ef0fee1c7c9758a9703fa097c14a4f518bfe1b8c163862e9e9717ec78ec3a5271d25e60208978990f055c78e4c2f8bde321a54bc5ef185d1f6654b87d89e6b17bc9cd4f338c024afa021c0e500850a5e07182968a73146c29c4e658c06399278bc6651eb5030e33280c29e071a6c9b948538562214a77fc7510e0e01fc00282369dfb025c78b4ef988ba10025edc66117b5215e2a8885722353bb628986f29dc7013c0454c759192186c63a878a9dbb01741d94ed181fa464230fc61f01b90cc619880dc904314b44104ea180a6023a74ac09d014610c2749c3d10c3a0a42746c575073e163a60cc5950b2215d41d94c17982e182460c4e798e721c0a738c5b10cb539a622084669ccb15dc10b85909bd715dc57f45398a724aaa2aad0231df209cc83041d783ae38ac2aa8dea9cc71a1c7324e59813e028418a4a578a2a295c208863b226939162fc85170ac1376e0518dda9c7306d41884e3585ea2e9a716c0cb0599389e8fa85069c330a1c2004bc7819e2f1a708ccaf0c5d383e6578ca89bff017c2c74bd3850e101a0f7c65703de2f4a6f1c1ab022a054a6f0c02f1fad376e1b880349baf197c6ed4d05858e0a72227c44f07a5333633b92c29993194c9e982d6995332a43174cb397763c2c5fd4c97992e39049ea900c84b3081412c4b2d96460bd459644ad895a07c205ac059016932c625a84a90cb532be06886209937197c79a4c979936325a654c44708cd329622284668d8719bc3614ca380ce426a650c1bd193b145c2ab4c9b84a209147264c999d0241c41259046992f40dc9ea8e688e3701a438d41138222044c32d4b9b97361a5a648cc91206e093c734438188fe0e0264ac22d2211324612682571c99107e20f86ba8423083c1084c8b819e0cd2643c56d0bc53216191833a98ff0e4c63f4c838a7a232238ec20f0e39320619786d898ff0e4461e488f8dc60d82201c403111d06ee0dd85848abf1a1c32d85790abd0e6e1cd84a490a319bc42848e591ca161263dc20f1e1531e60aa82f898ef1b5c30d88c918eb48d43174c6f8f3a1c32633c6d70d9923963fd88e49663170c2e88b3098c71a741c446f78ce61bda62ec6d7222d22f61688f4a8ff3083c45e47eb8ff21faa61fc05b23d522f645e8b5c9867145409391008fcf1f9c2a94c318bfa38c2617c56d0bc9308e1058c2290531a6c41449b3840e26ca614c39105e9308e8a4935f26b52e2634e869b171121c6107887126b530463e1856d2689301e11685a298030074017813a97df01c490547bd8f7a104207ac0f501212dde72c8b7697db19847f44beb8d36198c87787e497d3015409d4be785a22e625eac12714f9)) (q (ReplayFast.packedGroup 6 0xf842c7487589c2231c43a48a98cbe42d2446c8bb10da225c4548021111a172c46648a980424d3c45a865f160207f4469888d0baa22a433688af0be218da404c601101121ce1f9896e90d3225c43488731182231e45d851308b622ba460d34f116b22d428c8515115e1174460487390e622a243ac5130a1e253422e895490e700842ea888c90d321a49a7802110da17ec40488bb11a622bc34e85f10cbe18dc77881fd16022332436c021118e17444464869804221a416288b4901314941d48e948fe3008446f85d10b96243c58089108fbf086c58040e58d0615cc2dc91391601008601088d881ab035406980a3013e389a010c0e5005a00a400c802b004213349e3402189a219fc09f802105e104ee12782571e5d008601680e50fbe008406580a300520064050802b013e13449be8319011a457c18a88d5094e12ac26182cf068e142c09d829310d2086c3f884dd1bca094c6f447f191c621b44788b9911e51f7e1e680e48f6b0c6472c47418cc23f9230ad15f0b7114d601c85db2162202438540e581ca236444687df0daa19f401080d301aa032c8d485350142027c5cd87b521fa1d0430a47b58196006401587b48fbf008406980d5019646a429a801900560cd48ed87b5859a086c26e45358042034c06a80cb23520064050802b013e4a7c19785350ca64dec1a382930436223426ec24f04ae09548054293813a0064050802b05261e441104181a2fe41d2072c0e5030203540698021019646a49e8867f11b106063ef80e50302032c00c80a10056027c16685fb253e0d1418a82778436195c2c8418181ca1f7c13b80a1013e13748ed832f21fa0d1c0c0865326f6263226ec0e50c061fc436e87b51736185213bc2770c06032c00c808d22ae13743f8c09d014224f44c68905125a19e411682d123b60c6c18f829b05ce07f48784277819600640469157059a09dc94f47df81ca1f7c43988750fe121de8eb8ef690eb1e44015823f019600640469157043609dc26e890505e6416213bc02b0032086c11f80d5065e1374310893d131e24b448b8991131a2414102860904ed1fc607287df10e61e4443a832f0fe11e4604e80a10c061e423f8c0190056086c3f889171222237c36a867d17361734484487590e6060446648738fbe0394015915f01a6028404f93d10e821a0c29a47f1813a02846e887f11b9a09bc6e947f184e209cc71f47df81ca0064015809f0bf6476c43a891a83030354310802b047e3a642ce81808fbb15cc33f85bd227236d230ac88d119a173445440e58c2a03923dcc5ff0f230c6c14c46158c2a23623a0c65310e518560658019099a02320b0cea90b023ad2085c7f11c7503960728e43021606042ce898d02c20ed606a862083030354310802b047e028c72a80a10301042e015823f0146028408583b51caa06060c08e5b0b3226221dac59d131a05862ce80a3005a006405084cd0986256c1db83d71cc23a2c74882a7086a0db42f086148217042c2ce8981131a13341da410b805608fc085816113190ed64ad85d311f905860168019099a130c4ad83b707ae3942085c02b047e027c70980d30052042c6fe8153076a04146f381611c990ed6015823f013e384c0518e550e821b2472b84e903360ed23a0c02901a600ac11f810b1bfa054c04f8e130032393c8ed819904460ed471d874109ba46b2085c02b047e1af43ee8e570d920284724809f1c26393c15481970216028c72a8435013a373c35e806901a6032c04983b50e820f5483a87a722fe43cc3c8918123160ca40718155066e073c7124741805a00643a085c507ae261470b8e508e83258c49984d1098621dc48e8be712a10ed60518e5506da10d404f8e13005a00640c1873b0e8245fc3dc83b48fbb027c7098197014639541b68435005a006427485370fbe1f748bf87b1076b0f0c1fa83d507ae10241da8e508f6b1a1432980d30142027c29a8316830339242f08e5a81cb38f407280d3014200ac04f86870a6a195c5c540e59c7a390c051809d005a006404f89491cee4a8c8fa8f5f01ca37dc6e38e0b1c1213a421d836d03020fd4204840b1c0a0fa41da418189d21ed439e818081cb39dc9518e030b2e027c0728e1f1b92028c74d836d086a0f2a072c597014600b400c843b01ca38541e583c906ce0f547458e1789860eda70ac09f014638746e4c7a30e724c12072c597013a027c42287a30e7238540728dc90216255a70ac0a1013e38540858e5c81cb165c422917f087606740348093013e0aa4791918101ca385c9b68e1b8c5216ea701c5970146027c7428e1b23ea380c7918e86a547034c01492a182da054a8fac5590146035406980cb013e47d42a5851f099a119a791c197021613a44228f230f4539de33f813e9293252494f82f2929338f44c8893d1cee4a7c4a44e77864639da94fc0a1013e399a8edc0a1013e0c6c1894e6786320c4a72ec0a1013e3854733884523b6255a71ec61b0056457c2dd4dd19ba238f413a8e5c9c87006401582211c86225c463820b11194a7623e850a9d333a642cd8e528eeb18043ba52998c02163a94bc5ff1c6108ce29283a904663cca611c5ef18454a565498515154d4a4e35191ed8ba247b2948c515151946be8d78824a51b07ac983528b8bea06ea897c673225e4522942c2f31b3148a65708bd7040e2d4a4b3c05f2452) (q (ReplayFast.packedGroup 6 0x96078889b0502241c334866b0bfe0094499805f08b60ee2012c66911364d0407880250c2a09940bf862919fe10fc21e8cfb1d1249e20bfc61504ca0304163814b004a226c1fc80f10502241c1369333081205fc31488e90a6636fc21f8dba8a6710e42058dae84cb03c444d8281120e19a49a080250d62192c16482650c5233f42998cf9088225d4203845b0bc2068c0d485048bc31924323882d23a616dc4a445338c5233fc140864919fa33b433493410c8e1784299882d19ee16dc2cc932b130e252422b89468a6733fc35886470d4e192c0d181a70352339c28286cd19e633ec35f84e9194d0996163814b004a226c1fc826d01c2099499943f98cce19ac0aa82fb261225340ac89811a210996078889b0502241c334934100c60b1c204826519da33d43148099007e33f467f8975055633e41b483f902aa020438087a10fde4bd40c6882d19ed0fe633382fb19e1099620480f111360a0448380250cce0b24163826d02fe230c2058d710c5236bc132815505f63642132c5e1055600e404a806301021c043ae879d0f5e1fbc47482650c2e36a4009853307f1230e01c809500c635d43148dbd1b7e0aac461815501021c043f7818d03aa11843db48c38cce0bec6ca417f8cd62df40bf489b81e233ac30a82c711360554136883e9137199c7a047b78cd246743afca6f051317444fd40f18f6e0a241418d3904da18a444d86151a9a0aac0788283013a1934359875e8f6f0a241418d39013a193435982c904da02fc30a923f01e21d7e478882c81e335043148d4d1a9219243238d430b6e0d9c97a88c30f4608fc8c181db04c50096163802501ce038469280f119d1090e02e813c804b226c30a86290c92191c2ff80250b2e16e42db83e5227235048948d4d0cd21acc335829b1a720aac4878d4506d217846278c4307261eda012c6150c52018c3348667004a01bc995823f048635246a6803303b634e43af92591a8616644bb475f8c523534155809904da116c22b8975128e35140c685e108721d7a012c89b0c2a18a416388c301e20a0448389891202009400b92709313496448489498cd2199c4a4897798a62c1c2e88c4c920318a430a889b11860a0432686b308ae23c44a348c38cd219ac6a48d4d1a6e35042cd824f166e2c1c58f845b07262c5244dc6150c5219a432486470cd624041d883e10b6e25dc11f88c31a9235346a18d37055e093c44d49778cd219ac00e91e68e2f0abc1278716928f19a435982c90bfe1e948a9809d2685240630a82c70bfe09b4204845b085624cc1408d4919d600e441287110e0a24020a5c667058e0bcc0a5487988b60eda0a5c9470036008c01482c913121e940a580e119e21154059414b829604346888947058e0b2433488791a76262401180290f4a2634695815b020247244bb498d88b207524c4c14b0cd626240aa81389313036c4a38023005200bc0a5810d0cd221e469d810f1a42261498b8d2b01ce3444080917912ed26166888d8f22be355c12381dd12bd052e4c28667058e052c17d866910f234ec4a686690cd64e9c4cb820b132526164a382c70cce052c17d894d059205640ae8d1124a234aa4adc2c70cce0bec30a8d9904aa256c0ac815d1a2234ac4c0c1a52311256e33489bb136a16041f48d908297251c039864d0cce192c163895b0296047c0d182f302f525de30a919492b7008c01486470c9620b48f1814d0979253633382fb1a01251e164894d128d25560d6811e92a3133c046494d8036495a4a4c9490b3616746dc49499ac616646ae4947858e24ee33382f319ad24ae8ab891a9203199c040808302aa09547a04615858e240430a892a926719a4359866b0536241c5aa492b8cce0bcc4848d931b220f6c8708cd68c2b24041ea86490c8e199c163862905e6364490f90e3003a1852480c2c712020f74484491d87ba3662480c2c71212199c16383d705e6364c4808cd69237199c17d8cd6921f108422449098cce4a12483c033003e25da480c3d5059202342ff86b3110249dc14d801f0c92191c3149259225216e247ec059243d185e155861691e723cc8119047048e3a02479c8f3049e092472048f3a01a095472648f1a1fa06b418748ed93522a3c0938a3891d7324464c48e39d0628fa470c1ef0439237e26e810a918f231c4c948d391a63f741278e2291a709541248e24919b14544ff48c7940606f44fc48c18dba1a04446c69710db134417848058a96035406e44dd82f20dea09dd3dd027637d41258f36827704ec1268de68217201443684dd021521d656b895315f121b6402825304aa0924725486981ee05e404847f181ee014c04647df876e00cc87d41e5803a00cc1db40218056006406580210d1221a443a81e504da0b343ef88fd047e086c17990168fbf0794436826d0f23006401587de83cb21b44348875111a13843f8879101a600a4050894701ca07923c8c5fb013a028418d902d01a6476c3c8831f066a0acc072892b11c224ea3f8c0190056086c3f84875a68e21b42fd8277803200ac13b486990da17ec00c802b10d24d1c13bc2770f6921a601085cb10da240444685c911d6116c47683f30be215bc43488750056165c11f85fb0d3a055432f80cb01460274421880b0bc6428c303859b120e413c77586d70c5e0f9c1668e5504da13ba072c61b01c922ee23a8fc8915f) (ReplayFast.packedGroup 6 0x165c0a3823680f313747584037a1e60512002cebd036e3aac127803701ce3a9c0d281a3034e3a8c7528eb305c601e40fb895f0e6243cc00291430e0e08f42cb91ba80f300dc0748eaf00f207d201bc619036e3aac127818d006e3adc2ce83db22360ab4759881b06fa451c0434037836e3aac12785df1d7618640c687951d72026c01b881b1d6625ac3a7884909663a8a424c2ad05c608d4007916c9037069c0d88ea702b63a8a01bc7951d72026c0db8eab049e177c75d8619031a035c0698ce3132a3afc40d91bd00fe3ad401b836f21c61a1c25385a905ae196a40dc1b71d56019c0c6870126420a84377479586ee06dc755824f0bbe036c87f818726451d5620d84488c3306dc755824f01b603042ef8ebb087610dc75b8eb906ee18641ea83dd1d6a106c77c8bc68c3303042ef8ebb08763adc30c8701086e3ae41bb8083006e00fc1f28eb508364bc45e345df836e3aac0c681b3036a06a475185df1d6508e606381b71d56167421d82391d7606cc0da8ea305c63aca30cd1590e6e459c06381b71d5618642cb82370472003c3aa8ea305c63acc0d381451d4d1d560c680db035606cc7528ebb086e3ae41bb86d3a482101a30cd167018206dc755818d0da63acc30c8ebb036606a475185df8bbe3a9a369c1a7036206b47538ea32602051230cc4371d72185e1f292e28b6303ac0748ea7009e37121bec18d036206b430b8ea2852303a48c3423d810a0f741ed8eb521c63ada0fbc1a503463a8c8ad8ea4836f06dc1be8dc4836f06dc67181f700f23afc12085b123a107de0f981b7034a3a9c073806303663aec0d88eb303ee063403f87090e0a1ddc8af912903d63ab4754886312a23abc21f81f58c523afa0f9c03d123506de1be8ea3036e457c75381a7034607d40f98316836f37140fb80e702b608f40f58ea9007a01fc3809167036e06341484617a602462a1bed15f019e007492b41f7a2be0074067837d011a0f9c8af81eb1d5207dc75e82530ddd0a468c581ad260107de8af81f7052209021becebd13ca371203dcea904aa3af203ccebd0f3a181c03d8eab00f23a8c8af824103ee12cc148407b8b36093c157818d00f63a8c0d28ea701ce185c1ed84b31d6d01ee157815b1d4e06a40d38ebb1d660b8c11c87550f2a214a03cc15b1d4e069c75981a91d761afc21f860700ca186403d8ebd0da60df4424881b22fe0f2403c8b0b07ca3ada30cc1a71d660ac40d48ebb0d7e10fc0d18ea5012e063439087950c32165c1204849834e3acc15881a91d761afc21f861906fb338c2cb8599047e24a475b81f7050506de75e8dc5161a06dc75f8dc501ce3acc0c680db00c6338c89c8ea9007a09048af912900fe165c2d885b31d5a1c148958eb712a249fc21d8eb906fa3aea15ecdc51d660ce415180e722723aa415e826d04de148475641b79b8a039c0db8ea5035e26a44248b0d84aa246a424cebb087e44e4754884915cb44a404c8eac8ddf18a475741b7935206346e28097036e3adc2cc843d07b61bbc4f2c23d04aa07ac75441b7837205040be81b719c6099411e49a9855626224cac063055e166c11287ef000a49a24c8c071004203724c6c29f01fe3aba4c4d1291d5923de1f38ae521b50de61bc83d28477067403282e3001246048b6874f001e08ea004c009001623da0e2c1c5130f05540ad81531d45261614f826f04c51cbe07e8ea6828f01ac3a890f3028e462c17193011d66027c0d680dc80270044009918b0e5e08da3d4c7a70f5243cc8a1918b1303003c11b497780d603dc06e495b83260a8c3f7495181320aa48c0416582ca3ac2153c2a1054e3abc8ec8eac929b0dd497d494990d23ac24a3c59d1d7925061ab8eb09277006c97c4817902e0232499c0851257093c12a8eab123744e4754490f82d64362483c44b06f9240604c8f8891e33ab4461c30b1d49226e1268ebc907f05e4758427d883609f23dbc0211d791ebe27f90fe8f3b10f421f8eb70e2f12ac75d42ff8542019c11290d103b6078c1368ead05fe0c2c183847a8c2f166c38b80010016451230ac53d1d6117860b68eb08a7b1784753920302ca0454752819b03323aec7598349242e322c29e81d28bc3063c752853382da378a25cc94125de1bea1fcd22701b90b262fb85f516f50a0e25884a70cb5099625b84b92255084e18d88f083ab0754139826f1d91075676182711ef1052e47189e481e3265450c8127141d013636b903a804b0b1c012804d01e2246c6658177004a335c078c2c701e20134695804f82ea0dea026c025029619ac163893b009e013209ec36725e90136163866705e63404136804d19e2009449d813d02fe344209ec2970e221cb4643404d858e009449d82c9009a2544495404f809e04f20bfc16b06f503c6333817905f5009601282c70cce0bca012c025058e05fc07881d308c2084a078c17f01e2027416482c703aa47a40d2898c83ab03c40bf8155004a0b2416385650c2a36640ea8ddd0f6e069c690845b130a007405942138cd219ac22e8d9907622c346c8417f81e200940a5866b058e084c5f4817e8427009413281551a56039c01280f1050635ac0ef803d059209b403f87030e96084c29983f908563642299cf611b220fe62c08d9884cb09546cc40f1804a19ac16380f102aa04e40bfc95b129903c630a8667058e09b4179883f19e1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x84002811581ba0abc01080791b8a0014219811502ca05f64168eb682cb0f6c374411580f2371408a801282c305540a9406b80420014035414980f2371412782551d564cac754414781f223da08ec2a52301046e00291d4822b039c08d8ea68027047475180210b623abc002882d1d6e0f6c06080bd017e045475d91e3088a01bc75586190b3a004c3d483c4822b047475180210b623abc002882d1d6e0f6c0608147022a0f24037859d1d55051e1ed87a70f5643cc3858dd9000624ca08ec0e71d4e16c4757800502aa25048c4411b82ca00240028152822b001406f80210b623abc8c88ebf105a037475b8441011a0db475c40bb8f4241d2046c3db25e9021e0ca932080d703fc8c840619d4e371403580610ddd01ae3db800523c601aa030c15b01820314004800500de01c47558eb71056092c21a80611d663ae404388f90e0e0cdc145874926023a940e2854d011901ae7538dc51d5e01ac75580bb1b8a056c15e40bb9d4e37140358eab19c61b2405d8115091a3ae421a8eb70b66099411f4115a602023475240bb800a4a3a035c00510563acc03593011d4a4a3c046c0c510c21384113814480d710cc00280dd0012338c184828b1d7210d475b84b724be4f02004c03102363adc0be8ea5001210cc21d84351d763ae427f84068013002475d806b022a3a8c0118029000a49e42228ea701ba064407c8dc502b6002475d817d1d4a046c75b81151d4608f4080914d0e36026c1ec8eb91d6a13fc86a406b804600a400280df23c100260048eab022a046c294817d1d4a04740178f13047d002608a8ea300120b8c0468eb28013046c75b806b1d7e168408a8ea3033e08f40808149001245b2046c0bb1d4e051c757806b0a5205f475281151d4608f4080801b004600a40028eb1068e0c2c19a8ead060602640b080df01ce03746e28457011905860cf8c79229902ee08d8eb700d63afc2d081151d4605f4752823d02c2026405d8ead04760c2c7594161809e37140a38eaf01f6046c75b806b1d7e168408a8ea3033e05f4752823d0046001417f814905c642dc7598eb11d720d1c0b08845039e05543d442ff82363adc0358ebf0b42051c75781151d46067c11e8101000a08ec8a68eb31d6205541a3925c80d7051c75781151d46067c11e8101000a16d417f914d22da01ac0aa82e31d4e3acc1a6925c85ff05f4752803101360bfc75c406b828e3abc2da81151d46067c11e8101229a45b40ad916905c637140358eb2828f0454751819f02363adc032823d0202006c2d883c71b8a013c7538327229a1c840aa87ab028e023a193c099064e3ab2006c5a111360032193c17d1d4a0454751810106163acc1718fe90f1e0c9a1e3c5b1022a3a8c0cf811b1d6e08f4125837d928e003217fc44d0312101a006d287001a0f2a0bec029004604540be803100360b5c719414982363adc08a8ea30202008c014800501be037422284411d76259475c411b822a3a8c2ef837d1d5600a4002811b105a3aba08dc23d0b620f1c0a4859707c6371412589011d5a0454751811b05c63acc17f809711850f8e0a483cd003620fc04743c7829200c400d8023005200bc671879d1d7e16bc2d48e6a829300c422183e507a5046e221801b07c6046c7a98dc4823716ac757803107c612041e981151d46040400284ab1d76067c0a490f3023605540ad8ea701fa20da08dc5b10b2e0454751823d19c63bfc75583c70b66046c75f8ea5087e3bf21f1c5ad21e61c1c1f38dc50b563abc1f184bb1d6916b608a8ea30b5a177e0cf87168b5b04547518101029116ae0148005105912ee9378ebc82d3095c75e41158052008c002816901ba1cbc2d58ebf0b5a0454752818f09763ae40148023000a05a406e80df06fa3aac0338097047a040401880c90e7a1b4a25dc5ab1d7e10e40148023000a05a406e80df06fa3aac03381151d4a025c08b823d02021e5475b84bb0bbe3aea2d5c5ab0052008c002816901ba046408b803119c6188492f8eb70f2a3ae422f84008f2b00a4011800502d2037406f837d1d560454752823d020210d43ca8067012e177e0cd80c90e7a255a2d5c029004600140b480dd01be16ac759837d1d56019c08a8ea5012e046411e80310d7a1b2475d819b0bbe3ae421b84e901921f8429b46158c323af20b4c61501a216ac759837d1d56045408c85b5088a110428581691d4a110475c84451d7613a42218ebf0b763aac2218eb70b422c9a0b4c1611b8a05a475846158c2a206c22580d8903704547528097047a10cc1be8eab00ce032439e81011d72255c3cac4af1d751866002824d049e3abc4bb8dc48bbf101c200851f0a0916d60118029000a037c8c845ab822a0c7c08b802f0b560c5a2d6c117022a10fc21e8ebb09763ada2d5d3c904d50f1e2d685b50cb508f611e837d805e457a153c5ab1ce108f60118eab04730abc75f8005088e0a9a0fbc44d264503de1258f8680d701ac00280f7068e1edc30f833483eb059c8c441b7903e3ac20b0c24f1d79051e1ea83ed1d7a485475a4005828e3abc0028dc507de25220a3cebd000a37140278ea7036e3aac0c6824d054203ac0a383d507ce0fac75b8eb50b3a0d9c88d83c70471051e0db8eab05423af412680051b8a063406d80cf21c2024404684eb1d6a05840aa801f1d5207743468b0507ae3adc0b590db1d46) (ReplayFast.packedGroup 6 0x92c98f473d886a3c6a2f0c3e50bc105f6371817c80f71a1c03d41f5834a07d21cdc52507351cbe07091728e530b1c876471b8d0e43ba313c5ff0c4d1c5e28e92ac823b0fbc08e46ef8d0a489a374c6991c011b4e3318a568c6f199431b46c58a2a2b0a354c5f517d5187630e8ef88c7317cc4384123824631da313c31d1a09188e18c87ce8c3314444b046158b9e3eda2f0c4430471177e1f092228b6b016c89045b181c6070a2d6c271231d0d3e0d69152868b0d141a786ba8b5713fc875453987ca159c29c9222827b0f5c09e45a386de45722c3c517072648022a2c54524a91616296885684b7172c116825a882f146420b45798a322e4a2abc605255115462b58c068a7b19a447f44bb888e4c5208ac66b0229127e1d4880e80df0c74371806e891b017c3ef43ed812a018c070937087c703e440b43d18ade18242d14193832a064c7a143c78cc2198c62043c586360a7211cc56522c1075611c81d51d8d0eae24f813887473f9c7c2815b1c990df6331932e869b19cc16f41cf865e073c3b6434b84160c9e33287c30d4a1fec3c18326868717dc10787f70ef60c9e93e85848607199461942ff90da0bca176c3ed07610b8e28b8550857b06440e142af8c4e188a13cc15d213509960938a5a84ab14bc362423d8662013430f423b874647120e7c6db06be0d748f286cc838b07140e78b12847302940ea8f7704ea3e3a0f9c02f006620643ba83b683db2ebc1c98bb0839f2c0c0e2838d160907163948b02836f10dc985417d863a17fc8e7416981de02ce02a80b282cb1a1463341618a5a1f9a0a4c5170f7a155a046c20b011a0b8208ec17125bd0146028808e823717f437090c8822b1b8497340fb8bde304207bc665216903161d58342817718e4867408da6be161a03dc579079e16da03cc031069500160028ef51dca09bc777406f858e0d72035c1a303a1018613c876b05b500de3be83fa804f03ac868401399262c02006c6ab0d524314218400b82aa04e40eb400981d60472002c00520ba09cc80f400584ea09c480a4003884202e400f89748003000c7558001001a26344c440038002003406682388003003400480fd000201e400680051d723a9c0308eb700263a8c6e2806b1d56000c380916722b2118c971859713020512002c0131d4601e421c8437004d000e753806b1d56004c75180791b8a056c002800d1d5e00040308eb701be01fc00580031d6a438c2cb80371dfd01ae48d80131d4601e46e2815b000a3abc00680df230e1c043ae806f00d63ab2037c7090eee0014757800d01be0afc036c26d0a4101860098ea3001a01e421e843b01fa009e75f80611d75002603c8dc5000a05a4757400180123aac00080791b8a44e403d40018002004c75180791b8a009c0aa815b1d62484c753402780da009a035c1df1309009e00080091d5601ac00680df00f2371403181f3227900260098ea3001a01e46e2800902b61cba004c00100263a8c006806b004e0022036c00d00263a8c013c1910e5d00260048eaf00263a8c03c8ca31b8900260048001004e01ae04c809711e1009e0098ea3001a03ec753819101be01e46e280631f49002600680d101961852000c0011d5e001607f800c800301e46e28169001a037c03c8dc500c6004c7518eb3033a00048c0874f0e5a001475582e3011a003c9d9400580f237140f980131d463acc0ce80791b8a018c00680df00020024002806b2279002e03c8dc5007e01b2000ceb300263a8c04c800100163ab40138ea903da01bc036870122b2023489c8eaa811b0b8c11a406f80f23714125915f1d5501b600680df00f23714004800500fe01ae07e806a804f004c7518eb300f237141288ae51d560b8c4734013801200142f08152801b003475b8443000a264475e400d80260314006401380f2371400985b100de3aac150824b128e059475e400d801a01b40468435004e3ae2046c01300de3aac15080791b8a092c2d8837c804f00148ba400d802601bc75582a100f2371412585b11d463ac40138597001a3afc75e802107b6059421d8ebb00c215740468eb324720d2492d408d84960b8c8dd875122b243cc38093b3000603da006c01300de3aac15085b10019009e009806f1d560a842d880271d7e003621e800c804f3a8c009806f1d560a8403c8dc50496001475e84470b3a0f6c465886f109a212c75c8ebb00c215740138ead1eae4564380926f1d6a0fa420d8466804f46fc013895908b62df2003c063000d01c62ac8f49194901be037800522ea3ae404680711d6d0236037800508860232038c06f000a01c475d8445011b1edc06e407180de3af400980791b8a001401080dd088e3afc2cc82a5109a01c475840139d5e004c75e40718a7a067c751406b930e3a9a009c0791b8a00840098597029201ac755811b265606dc754803d08863adc2cc83db1d7e020c226870101763ae2035c013004200142cd859d1d7e2fbc75b401380f23714009806f1d56093c47d801300e201bc70d401380f23714495806b1d7e00840028013022a3aaa009c17d00d63afc01080791b8a002400291d307a23adc1ed84411d720db404687ab0e1644e4754803d039e02140b0801282fb008400281c51d56046c9958ea9036e073c0be41b780f2371400480e7002606dc75341cf80f237141ed803d08660bb20e2c06b1d7e)) (q (ReplayFast.packedGroup 6 0x2b747858ae899f318ec2484cf38a2a280a5f9c5151551157e23e855e83df0a24580880f00be17ec2b9866903de086c0f582831e7d2ec65f99149176133b638d83b299d7328c14a40278c1e42ec41e879b113610fc7038c85032a009a627c67305a2049c9b34289989e173c1444c4f989e29ba1afc6e306ba0d7c0e38b0699d305bc0b9835e893719a42c6849a99cf45c45184ce38a8214749cb4cbd87524a6265dc54124cd32e62418502937b166c4de4c99941a172c55b4c3b80360ebc64c8e8d0cd200842c786550c9e30ea1e2c3c50b2932de95c8490995728842fc8a808937126c32d4ca7978e448a651d0850531326601085950b220ebc5f54c7f8cae31fa028c0511d42165263ac6e318e932461ce894298ff07bc2c84c79922600841e8cf5107a201ba2e4c5d50b92281a63bc45f08aa037263ac31d084e0eea633c5191501316e241850a985b146c35d4af9985a172c57c421f8066007c10f4b058dc6111c314846312560d8256ccad91609251e4a38b2e968711d425e4b05967a172c65c4ad98b8617445a149478b9632aa30ac615128e185456c8b04959f17bc5674c53819e03442a549b98baa173c50249b7936e05844dc4c5188ae118c06e45b795ae17445d544b78caa12dc2db4c4f8baa2812626c02522a1312e4c68a8894af295c5374c458cde143c296898a98831ad4355862e987716d42524c37836a037261ac5170a2a316a619c6992259279634c869b197911fe23f855e8ffb1ff4535485793ca215c61a45e785a2179a613cc4b0a2e30ea5b5c785129d2bbe41092d1132b0c7c0dc888e878f0f1c2618a7515de309c18d899515de309c18d8b6b0be6313a613c5ed0dae0f1c4618a570dae0f1c2f688c3186e17c46274aef94de28b48f689fa95b3172c626480b8d0a4a6a3fac7f510162a5a536ca6d0a2e29a2562cecb1ef609cc7c8495992b22b624b1c3830bd317a437b4959841e2b1243dd293069508f6377823c878f0f1c535475b840e21ec15c87ff0eb625621e3c963078d238e23e922e878f0f1c5378aef0ffa04dc3799113145a27ec10591491485005e00b88e29257005c4954483802e120a4a4c0171291073e00b81ce8eaf005c3ab45b5802e16d22d8c0170b610e6600b839887a3005c1e8434f802e0d3a0f9c01703e5157e00b855e847b005c11e4c11802e45d24a6c01712992fbe00b90d287f3005c1fc4beb802e4aba402c01710092fa600b8e6a97c3005c63a4735802e1cd25e7c01722dd2e6e00b91be921b005c4864331802e0cc25ccc0171da12e4e00b90b68c3f005c30f4763802e1d8a5c5c0171bb52df600b923a85af005c16b48d5802e23523bac0170ee92d0600b9392966f005c8a94b35802e4c5a3d2c0170f492c9e00b9282962b005c93c4b0d802e48e2585c01724692c2600b91e2960f005c88840dd802e037201ac01700692c0e00b90be95df17bc5394ae58c0e0c7c0b249638992258a4d4c801180d258e4d48963002e2b924d4ca6f08ba29a41c98be113512b9636c917b0666119430f49d587262752561d3c5097929761c98a6894af17d42f78c3a93cb146453447fd8a2a29b231ac8850c6a0bf22c3c6051ee1079e28c83930b0e18cc31a87fd03cd105e20b8bce9353320c53849958bee28524a3c5d10b862c1a467c3f3128d0d8e18e836290cb02e49c3805509490cfe6228c7f18a104de34d8a7281af1a149558de3272d005e00b84cd119d03361b38394804717f44614017919e130423084cf01ae03340e888650046005c09b833e9323147496448d391a63f8c71b82471fd5263634e8eec9313181414e40bd817a02022c3c5f50b0d261e07380e91e8d26162f88902930307f47d4430d861a196a0e7c319065e22ac0e7496592ca260465b85d318a526062e685c718a125965848b3b0b8a2d024b0c6710ce62bba4afc6570ca619646e549598b8e42ca3abc6690eae39aa4abc57703d616424a4c6850dae059431786cb0666478a11ec23d066205924a3cf3512834b846174933a5222a822bdc57b245124ae04f8dfa92531a9c359836292370edc1d986011b69240604a809b1da523fe7b98fb106723e7a3cac7951ed923ee47d8fbb086e3ef247dc43b086a3f0a242cfa306723e5a241c485090600d2110c057044123de28b8a0291e3418473c8848889b113420048e38142439a34ac0e904ae1a5493748c38cd648f245dc319061d226e85d90c31e7121c606c871690df21bc50585c3140d21be2e385d115691fe63fc8ae710c7081c1058b5c90af14645354853a12632ec823484d95261464542484b836206949269150909300ec073815d00fd1f7e1ec87de908b026414f91808fbf48dc01f924e8733180c3ef8e65073120fe2e2856b20ad20ae9a88924905319844144043808645dc8b247e98ce2172c34545538fd21e5c0de85532239207e53885cb13f5154e59a8552903715bc6034819a2ce321a1e2d24b0789205e19e91a323311f7e3ef858e8fcf238c54a47e181f2118427547dfa55e08642ca47cf81c24d2a3ded21d13591ede7928f691ee51ea652d851514b91e766128609184d1e5619c8fac8f1f45ac252477d811e075a3b5c2f311d5151e2a3927a8b6304c409980348977063c2d844178bea105a1e8c0fd09750dfe33a83d084f3063c13c41f786fe07da3a8c66b1175048e091878a8e9f) (ReplayFast.packedGroup 6 0x21441168c070fc62b94574466d868212261598245052a44a47f343cd83a619cc345883d0f3620cc3bd868905f2231c18d89f51fbe09b4339935d06820cf402382b305460a5414e9129240e3f9c71581dd130e1dca1b5ca2b0ce61a2c419877b26ba0484119881d0d36261452c423b898e1fdc00586730d1620cc3bd868905f2074c7ff88c7079a08ec4a3914926ba0fec0fe848101e108ee00587f7079a1a2417c81d31ffe231c339868b10661dec34d823b03fa25b48a48f4b0cda23741b5423b8d36120411d848906d50f3634482f903a63ffc4638a5f03fa0f344b6912f128d25b634482f9265625b252fc3e90d191fde339868905f2002c34588330ef61fdc52f93a726ba28da52fc4bf03a6258c7ff49e1986a31f23fbc95300161a2417c8ad90d1219cc34588330fee42ac4f08acf0bde1a6c52f834c959f0be45674ad9801619cc34588330fee3cd42f7877b0d3612fc08f8acf83a62a8e4a38ffe94bf11742e149e18416080e10189fe802b19cc34588330fee42ac79a871f0bde20c43c2877b0d3639fc8a782030029254e00586730d1620cc3fb8a5f215628ac10589f88ecb254c43a82071699105e20b8aac89c726ac5528ca1150512262f985f116c911ce2df834c86d719cc3d482de840717bc85d88310d3619cc16884891cfd012e36b86f8802b012c967856d0d3619cc168935d04061bdc886836b02120054378876508e6138c6178f450556098a4b2c3d91d01122e2458c9a92bf467c51649018a2e0d3208fc34d0a1a047a2f4c95f148115fe30485e4823f3c2c1c1857f0bd100a6014811e896f1a1c25b46158c2a25922d6c0e10b5902ee31880ba83e700ac0f9477588f21dd22a3c6850a8d11e62ba8c908757025c480439b88f20e6a0b7c16f075526f634d933e9373018c89e49b780c63d6a3b1d29f0ec5058628781608da70e3436940fb8d3603ea05dc69f017507ce00e81f292b703ac4ad48df91be41623b7c6650edd07a615481e8934f22ac85c46c58bde1b12354c5190d512436455890c92c7297c4d381bd1541257e52581bd1331251e6f98a34924b0b4431c48f98d2220cc3bd87f70d3615b44b18f3491ab1b8437c48cd8c02164220bc00b1506105c548489b8bfe0452437c391071e2782244c65f0ada210424486448abf4cd42af4619924a4b448ff861890a3182444d45d5824226422e8ca8f0a2a2a8a2e5cc67151d170e5188519145d16de5488519150507be58586ca801707bc260800a89030e94346400b83de118c005845703dd0b366328cac8427061c0c285070cb238e20c2c1870a11054618e85ff19461ca208fc31b0062006c46a818501b9002e166800b009a1b5c2ff80210f4a187c317400b859a0c6c0f786890042084c1cc8e6500360f343bc823f08c2172c09c82f722ae31e40e982d9023e1e945c288eb1bc60624463800b19321f644db89bd1fcd047e16c848102a2061408f43cd9cca457c2db4213859a07bc34485cb05ee31e42e1831b079a174410982698c9a257a109c6871c72084c1348b03097a06c46f183108b97133c0f745c38ef22b6457c868f106243043c285d50b96170c5cf8aec8bab1a244378aaa8ba3008406e42cd83de130416643a7809a062a166c1ef074e2b3c2e884630bf61b5c01086850baa0b34317923307d20f9447c8e5f1285175636b903b0c3e05922e8c1ef159e0084231823c809b0ccc02643a783de11841d3885116ee251c2e889b90ce6175417e869b167e170c59c45d1a52217444664acf83de118456783a719312be657c85c30ba22bea567cacf03de2e441d2868d1ede15dc1d3845b176214345c04bb18bf630ec10d4acf83de0e9c22d8acf170126e65bb89b8973f0c8c79c86090b36253c51d4b91874e32641d3885120362e065d08cab0b962dee4fe85f114112cc652285f114a1251e5988946968f2dec28b8b9096372e045e48519177d1dfe3bf8a46959f22842e888f791ee27f2546ca8d0a3229fa4f2ca450a2e292a2a7c6990a9d22a634c869b1829153e34d8aba874f07bc1d3854e903f291c28c8a448b6f1a1c9bf454f8a9e16dc0f7881f0ba2116c23088a0903f27dc5028c7b13e91e2e67988cd1635153e2a7881f0f162b3c566481f8be617dc55645b78f1627ca2a7c54f0b6e1e2e2e88a1e8b6f27cc2a7c689103e0bcc10e865f13ca153c2e88b47147616dc34d82b911520c7c191878b17c92d1e1fd82050f0634f4352454f940a207c34482f313ca08744fa854f041e34f240fc9e5261e207c197878a8bab19cc2e885d493cb27dc2e88a4c937327dc2e891b30c6e2e7a428c45b03dd207e34c869b168e27922e4c56f08d61bda0f7c5c903de207a198c3310c4117260f785c88ebf0e0c14440ef81de0a6231ad019195107be010875f03de203c1d785fb1d1a15cc31a475f93721d7a013c89b0646009c4284af58c0a230a574d339129d2b7626282f6937326e40f7880f075e17ec7468573004218d666487508bab0bf434d8aac851333e431a41ef851200845f08b0103fa07bc5748add256a1754419877b176107be14481ef160207f4407838300422f846768af50baa1ff4659866f256a32dc41986430ef60b6c5164af599fe2bd2676ce651602203c02f845d22be33b257acaf51e162b9a67fccf30cde4ad465b88330c861dec16d89f495d32f447858c0895bb))) (q (q (ReplayFast.packedGroup 6 0x56013801300f619cc005868b10661dec51d84730d3e046c301935d225e011c0fe82d110621e140a5815511a22a4400a812516022a6c5048ab3047607fc1168c95099e11f418f82eb10be2aec0b2814106ca1a142a08ac2804f004c23985b71506004c0138a908237004c0a58673098a105a072c63f092d01ee0098a62804f19cc005868b10661f1c009814b14760e24144838d099e04da00ac46b13de1bdc1c185690b25004e00a811f0026052c013807b08ba002c072811b0be60774507411b898a1a6c1a681dd19cd039626286730d36039408d82df0be602bc34d8a21141e172450d40af8a3e02ba03dc4c508ba19cc005815500f6002c34d811b05be17cc50c411b8a1a1f64057ccbb0a8202ba013c14b023e005433486730026002c345883121820c6c08d802705360d040ee892717ba3ce43048bd90d0e203c5808573073a0eb410b8be8868319a418d811b009a08240fe912f124e31da14dc00b0296047c0098015004e19cc345883121820a6c0ee8a3f0646242c41085291466089606c847d20210776339868b10661dec897935d03fa04940948b01068244bc16886730d1620f43cd88310f0a4304419877b0646321440b8f39221221440c9823b01d6183c30681dd119608921a0c1fd160219cc34582d110621e140aa88db156e326c2368a0d03fe08b442f429b809a08240fe912f112e31da104c31b0bfa0824050809d0535082618d85fd0dde01343d2926501b9009e2628155004e01ea056c8811c9901ee339868b107a1e6c4188785218220cc3bd88b314622a549ae8323190a205c79c8ffd1999009e18d84c502aa0394115851f0ce61a2c4188785116628c454789ff15120b448978c9b03fe0824116847108dd005608f814b004e1174339800b0d36131400a891f05bd009e08f845d0016052c08f801304da19cc34588310f0a20cc3bd807b0bde02b451b802709c62ac2013c67305a244344628027156102b618d84ed0bfa1bbc02687a501ba02b414e81fd225e28da03dc4c50682005667380151265004e08f814b0016004c262845d0f521a6c50985f31205004e08f845d12a6052c262869b0ce6002c3d4807b0bd2299c34582df106620c43bd87c70fa64304009879d0d96165c4078773070638d23cec6090bba1dcc5d48e75174d004e60f8c21002647322f4c4c50ce6002c07285e90d161b2e41c88030d962eb440d8ad68d9720e440188330ef61dcc40d89f88bd31b5c34287a90c0e0594365831f0a521e7434d86730d160b7c41985dd0fa617a49298ba68bd320c43c288330ef61dcc2f4894e8f3b19cc5d28c2515ee1a2c1168b6b106101ee4a9831b023e147c115800b0ce61a2c41988310ef64304533851f266a11f403d876f201d01ee30386090ee62eb4343880f0ae601ec1d687568ee745240fe8b0114c1004e5d28c2b00261e723b7c529015e140a3acc56f0c12301a08fc14b0996047a336c5f1189513b62ff936488df11bc42f411f8ce6047c34d814b02aa002c239901b05be17c451790bb10621e14419877b0d3619cc168912f26ba07f40238b0114f2049445689fd150207fc2b7876f045a11b442f4473898a052a08fc6730016047c34d901b1fe60b7a08fc4ed14fe42ec419877b0d3619cc2f78841023e11ca276c69b0be213b41a6866d0a1a16fc47c88a089db1a6c276466d8d3620541a68b1b002a27822f4c22d13f1144e28b82de89db17c428c834c89c70c8c11d4489945e144c51942c38eee0b0a1a0c6730d360b7a0a5c14b14a2052c00586730d160d04419877b091228ec8a48205144512260a58a088683052c1a0831b001619cc345883b0fda20cc3bd8a3b22924d7450481fd041604848d08aad0466180c08a84e28683052c531425d841645220a5c14b1332002c1a0814b091227dc5088a290d2220f43cd88390eb20ae48d5820504ba05740af44898296002c24482651452052c27686a312fe291a276c00b02961a6c481850d0efe1b8418d853c891312241b5c5ff06d512260e9868905f2052c2f4800b1ffd0f362f78a4c84cb28a4526826513ed0d060a58a4084cb15b42f7820b11c9096e0fe8121046509162b98750847719cc8a484ed048a253a0a5c7f7001608ec0a582650682265c00586730d1627d441e879b10721d645078897145a0ae403e8c8504b628fc5f08a388683052c1a086730d1620cc3bd935d09120fec25f80f084cb0f340a5c3410d120be4132814b132e052c4fa85fb145a01f40288e80829719cc3458839100620cc3bd914926ba07f45808489097e23b42b78c0710a2181c336917b029519b645e917b152912263bd84bf132622f44ff42658ce61a2c419877b145617ec132836b86360452132d35d133609944e843418ce61a2c419868905f2074c1b583cd09122a8c0e986730d1620f43cd88330ef61a2417c914903fa2c043b98341048a09447f38e2b047e007404744898d12197c46384df13ea1dec34d914926ba07f40908233140627f472289f2879b19cc34588330ef627e451583fb14250dae0e9868905f20dac0fe83cd225e2a8a1e6c36b03fa19cc34588330ef64524515436b8d12137c58081d30bf615f4339868b107a1e6c34482f906d60f34336894706360d042448fde8cdb074c339868b107a1e6c419877b0d120be48a48773063619b23b9c6730d1620e440191310ade) (ReplayFast.packedGroup 6 0xf7e10883df15c11e3e5698b3d24122b9a3c2cb2f1626145c3ce475f97820fec5fe471f839a2ac231bd199106618dc4f9834313e918de8cc88330ef629344cf8a368b9717dc3e285f504ba2d422dbcd491ac2091c670457f8f6e1e3a248c09f0146141a245cb8b19710f7e7ba8ada841b111c31041cd841a0734523820d039a37ac00983df0916189c076800b1602257434588310f0a20e4401801313fe2a445478759058e08fc3448c9705ee05dc447831f065e253c1168c8e8917002c580820d039a257434588330ef61fdc4ff43df841a07342e18bbd147617c424541cd839a2c046f5823f0026002c34483df058e189c39480ed04be294452289f7149e15bc2f88c970ce20bdc0bb868b111e20cc197871f0afe29521efc3df041a073440f8b01001612441c1868c89231244419868b0ce2293a248c77b0f8e12444fb8bc314210f7e51481cd960237ac11f8013039a0f7c46e8a3b058e189c2f880ed02162b6a245c00b10bd0f7e0e6800b041a170c42f41cd960237ac11f8013039a002c339868b10661dec5bd83fb07be0b1c31380ed0215073610681cd2036002c339868b10661f1c3af868c839b0b443398b01041a002c0e685b70b96122c89341cd96020834009800b08c22e8464086730d1620cc41887850f8e29dc5068ab7150e0e3411687e3105e253c51381cd063e223a240c54114f5083624086370026083434486270e520b1c440912915ba325a31bc9f7041a004c0be8637097e23dc5bd87ad18c62c3a3d6cb7b00162c044b0868b106a0834009817d0cbe26345004637897e23dc106801300162b8456a8adb0d2219cc41d898b0fda14a464e81b90e5205f44478adf061631144438ae6841b0834508820d0c6e210450b800b0ce61a2c41d87ed0a2e0b8c294800b10e20d3231bc20d07bf214450b420d801621e410687e3097e18dc2fc85f317fd08364f989f7002612fc43c800b160225843458833112e1dec9ae81212292083441d87ed10721eb437185fb11ee0cdc48188170d3a1a6c41e8383113e0f7c44c8b0e87bf327417183df032a05748c6489f8d3a2c9444cc319239d225e2fc89fc90f3002c25f85bf11ba217a438c871171118de34891250c6d217e32f869110661fcc34d8a3a90a317c45114841897e287231bc20507f6279431b483d93222ca2417c9af147e23bc54a4823a35e1f3a40ec6b90539205e09b8a6d120506be0d780dc902b1a1c5f447f7946228641fd8a468fc7081489747d984ea3bda3e8c6e118591f162fa85f716bd1ede2fa85f7158d1e76337869923320b7c419878f17b617d4563478f959a17e458947738142008404e80050216427a3b7c9e907e6278a3b0c16d09791bde22384450da11ba63fa90aa8d97412c63846c1840e105a34fc5c70ada3d644d4466d9fc63e040ad8e468ca303fc233463f88fa3eca045c0cb01150cfe237833e8c3319848f7460f88ea13043c745d5a48e4554367411f8cbe0b7c34585b70f8a20d408f42c985921752306c02d10f23a522f4cbf31529177e2fa86a4837b29940de8aa68bab31b42fc8b968b93306c62c86e917f10c5613583148b3b315461e83f3189116666f18b8503620c422b4c5190ca10e1e1878335062b0c3c0d6831485370e1c14d8df48a2317e453f44e388ca4c4224bca6b14ba29ba23fc9d713aa2772239cde3095e158a234ce2b08d23fda238c6990d8111be2378c89071a0e44635446f871e0e4462f446d8a0a07fc285446987b23fe220bc6611fc110164d085111345100e329865923350f3e1e7826887eb17cc16f43d193b2277c29689da879b100c0188404873b03fc2ef413382662d121c4c4e91d390e1e3db815d02b63c621bfc62f08be1154919895501b90d06731847f00690b1601883b685373da4706423b8476244a144c52508610996132859b0b3a423a132d0410b324122131c05d076d096e4e689cb1382273c2f98dd680ff0a8403f423ba68e0f42119c42706b508ae20e8e6883ff10744ba407f81d2092c16091c100fd07764a090aa82cb00ec01c800082bf1804461414b81f20242099cb1907e62caa098c339105e3e0a08fc66d14f1046e1e38bba815f09444dc407b8bea375a009c07b0026294203dc14b0996046c057807b00261dfc005801302960ea408f81fd1496143c5148a490baa057a08fc80904663ccc098813317d5046e009800b04c902be0098a4b0d36002c0578903002617cc50840af802628a4005801300f611cc08d831b02961a4441890c110661f1c3bd8a47058a226444e8129024a133c521811f09220e0c1c3880f149e326c16986ed0e761d843d9889f00161a4441d87ed1072200c419871f0fa61f1c13680af1492186452a804d18ed02be20484e1015e295412a860906fe0fd441182ad04c617aa08fc4690c8611ac16d8a4903fa147c580822b149e29543b787d08237004c34d800b079a240a03dc01313ca002c009869b1662240a00aca910a2a2a92009c013002a28ec339800b0d1620cc3bd802794460fec5044015802a009c334807b0a46235203dc0130296005451d802702362a44552851505a2002c339807b224e0494468868b107a1e6c41d87ed10621e14860912f03fa05541048abb1e7232146668e07054a4454117411b85a219cc005912704b63c2a013c013155a19cc005868b10661dec51d825d1411)) (q (ReplayFast.packedGroup 6 0x40dc15283e1207e018c4b987050c0e45fc1e493850c0217440658d5700b612cc7c284a7096208bc0f88101006a0ddc821884f04da44ca300c0f901fa12cc1d143c99c9a1cbc1d184b307924102055c7030e1e1c041f0903f01fe40dc15280f91c9a018c0798ee70072025407e8fe701be18044ad87ef207a06447c280ab0816404c82140ab815609c431cc30b2069180621e843920821ebc82145e9822616d22e8c0951c9a018c8da870f206e16168f8900c87c303f47f383e10a8306540c89045095e3e121f0c3e1208210f407f9037054a03e472680f31dce00e404a80fd01be033c2a089b90a270554289454181f2393407f874f206d0f8607f9037054a03e472680f31dce00e404a80fd1fce037c06880cb1aae0f841b790f7095612cc25390451f0a0e8c21f8195137208bc64b810103e21c7a289cfe71c9a0e8c0ae920f1e61143e4ab915e8603341c35d41238d7e40c200acce70f16048c499901b08b61ff43bf85d318460052091c1230a1a406c30086692129048e09180132529048e09185e90efe1ea41918ce705a20c043c584b90a1d0c0680d850d1861096635685410601048e3c586d70a1a048c49983bb116a2f842e88ce72036116c3fe877f045a173418d83190a2609643d4412399ce406c03a92950a1a30c4091850f8636144a091c77f05a2406c2fe88b50246174400a86390b8e1e2a27fc95f14d5103e0ac8822881b0cbc1068f5087ff143c2c240e58f9a03920fdc69903f50aee9d380750f79098627f83fe84031c4c206840f086e026c07182970192070410082610576432a42fc369081606dc63780a890b3111461b45a197d64a621e4d237079242242d0903e8aa708746a4850195a2154c5f1850116b5154e59d8be317290f3e03a8a0a868300b41e783408a2b12ac3ee425987f60ae412c42dd8a2a049c2a9877b0f8e0b72249c83d00dd0b7616e86430925214646681cc908319843328bb481170064045483d85ee0bcc0e5888e905f294c55a822d1415207e10c821700691f960818d14862f238418b47bb8bf632323abc7570f763a5c1268e528f77095c12590508eaf41ec737824f207103be447831d01dd0a9e1208269054d18de034809b086a4602288c51110ea2eac1028b6681231334048808f019e006c0a944f98c6e256220cc5f507261f940fe8f510e52189c303825f014a2a5c3dd8418875f198c27c439f88ea0e7c1d78756902f1994880441f98da2ff41918c1c883b107420f47f793da272419189d28fc744a408547c5a76a25d223dc5c5140d0b1600d82c4862b0c540c5847a8e6b18a439a47b7839a0ea48e247ada08210ec822478f90b2263a3c2ce65006a08643ba40ef81de33aa2c3c51f0b0d1d7e332875e816302c400d80570ee91d966f091a48b6316c42bb8cbc8ebf15bc4de45b188f216c488f471f80be00d2360c3b120510c0e10783028c6f082c1038b4e8b7f082c5f645138a2628721cdc5bf1362082c4df407980f20e6a2f3c3911779105e2fb820f082d172e02b90c48b8732d428b8c728b7f083c4d945519bae271a289c515143114462be876488ff006401683b71d2911de06d862087bf07c401a434d806638ba03dc21d00f50d0e2fb86c080eb01d4009420386362bd203ac00b04060e8403a420387be0d341a18c2304050d0e1a183df0bde1a6c3bf8902869b0d0c1ef85ef0d36339c1a68a2887bf28ec5288477225d0f16525850f14910d0e22e807485c700c40c54075801601d2166c6730bce084203ac2cd00ea08440fe912f14890b3603a8a2e85930cdc0094075801601d410881fd251501d60058a290ce608440fe8a3b0ada01d2108c07b0025079e437847e8377171c2a8417d8c060f120a8c2c702a104563428ce280f701ec05dc689065e4a7c18c86db0d0a1bbc11e804d039e2c1c17b81cb06c101ee00580bb022a01ec5438a0d0bea47b208ac71f017702ec0dd919910661dec337869900f6045433590bd0a1a05f416f85ef0bea084458b417d817601ec0dd862701da045433590bd0a1a05f48cc883b0fda20c4860866f0d320b7c1638b570e5244a40e682cd03ce2c4c6348c6117fa473429688210bba0c7c449888f21be41520f3c5f1193e14b41714115a33220cc3bd866f0d32406c0f382df0bde17d408a821184ba2ffa0f3d01b0cde1a640e682df1fe62ab20ddc0bb0c4e132c34482f71226072422c8b2680f701ec51f411596662c5c0f38b2080f7002c05d81bb022a16fc03d4115863a17fc08a85c300f701ec51741bb839a28da05dc00b0a22073432f8637017615fc3c78699233220cc1ef869915962b1c4808ac081770734288863703760b24431834301762d1c1938b5c8377073428881bb0c6e466441982110d3216fc5ed41bb839a144431b919910661dec2e58699037621ec5a841bb839a144431b919910661dec2e5866f0d32144c2bd81bb16a518de31b87850f1d18de3d6919910661dec31b875f16e918de8cc88330ef619bc34c86370bf2144c2bd8bd72292303231bcb8d0a2e2d8c34c8b770699144628881cd0c6e1e3a3ced35f1ce5144628887b7144e0d0e3ce8343147d1e76419879c8f6f14440e687ad97ca304c3f18b968f3b1a2c90489828a2312fc0e6919910661dec2888a1f0b961e746eb4511a33220cc34c85110f3a2f6a288ca8d0a22375a3ced2930b85) (q (ReplayFast.packedGroup 6 0x1002035c04f1c9a038403c8f31030640fc02480a3007200d42b280a9270a02cc2048145099e01ac08040a980f23cc40c1903f009217842558409208a066405442279bb21ccc3d59236833749cc04041998e221cb40b7c0791e6200e4259816e83070fa43aa84410836043411c8fe6820b01e47988039006a067c441872b12561c3c6d58fe6820301e47988fcd1c9a041401c80350a724e1439787010e061cdc3878101030613845ab4101806a066c0cc9045207a112c5a08b35020108067c28191832201e4798810300ca038c020809b007200d46aa8d59190e0efc395872d21e6153438787250e8e36ac096812b0812102c243903f00a60fac1d98ca506ca411410086f0831f0e5c388872d044e063c7e64227807248340bf8f84831f01e4798818f095e06ce6438f84831f01e47988039006a41140ca88831f0a06ac608410d888200d40c7810d1c9a0fbc7df8467208a0a34121410d831e410407381b30e021c1c3d08749007200d4113903f208e04f482486290a8240dc60882970219089e2208039006a0dc41f4826108ce41142a68e7a8367039c03c8f310076410401c828b0101063e03c8f3100723f34082818f044e393401d80e703661d1c3a287050e7202040c18369270906ce82082271c9a039c03c8f3100763f340c78441007200d40e1854d08ce0f541f48081207e1c043d09167072a483491b8f8503661eb2113cfcd088200d41f78467044e49ac773439780f23cc420484211b563b9a1cac03518210da627090d4852f03ac8ef428d8a9a0a342b28fe6851b01e47988039006a065407181c30e8e304439681ab11063e12113c0791e62153401c85651fce12ec3a2873923fd05be8488f8482c713a49de410d835a40f203cc0790996032a080d0350b5a40da059c72f01c2492203cc163006a01e421080b280f301e408e8e4c80f33b9c03c810f1f9a04041ea80390e5e1c048b3810d02dd01e60398079044e216c4794227844e40fc080807910b6411c1ea8ee7201a160422d82110a69058e8218227207e04041ea8039023a0f947269041086a037c0b187de848703b477340859c9a00e4042872f02c5089e1f48100832f492c773417188a603720b1cee711d6452c4794101820201e476f4145806a10242058bc71822410a080c101207e01e426f87db02e2058c7f38e4d1f0a065c0a281b780ea29d20cbc07909be05c472681010b09051601f80e7007200d404087010e061e848b3879f028a00441cb84092446329482087ad246d04060808079048504060868f85021e3f3401c920d0e561c3c03c910708120b140809041032e137c3ed81711fce3934073842b24c23b9a0cbc039006a355c26886811dc6044c726858d208e23cc1ed89b48203017403c8d57238e06dc7e68243020204440868f85032e15cc7314197832e0dbc01c92e3089e410c822920d09d2089a0dbc07900ba377a0b7d20d1f0901e601c803500f212840b784c12446119c65290450e2e04749c284c50dde0f420d3d075208105be03c80350882130423340cd84ea208a03cc409090e00d425084c5019a128429285fd03a2074c2ad81a3034e01bc2b1807923262032066d03f023a39340668fe681bf0db421a89310e5d033628980e7007e00e404087010e06459c3cf80cd072a410400884b3028a3e1201cc0df1dce06dc72680e100c6025401c8fe702aa00d42b281d10ab606340d3903d02de0f541f283e920821eb481f8367078645fc8c082b105464124314903682df06dc72680391fce00d40aa856503a206947c281591e62074c6ab8bc70bfa05bc84a41b782aa0dea06fc0391fce055401a883722c63934031924b207e00e47f38155031a068c0d481a7034a3f34822903d1f0a025c0ac8f31051a05a481b8409084203a4151904306d210dc38c81b6819712fc09c40ab8966410201cc15500720dec726403981963b9c03981b9087a057479883a3021a039c0aa8de301563f3401c904510be036482140cb80e606e40ae8f3100aa0e8c0868155026902ae89b903e806b03fc07980f9206e3b9c72680ab006a1d3c3e74035806a412407c8e4d01fa3f9c0798ee701fe40dc0658d5701be0f5414b8f3107c212c42c2d03f0a270f7482344b18942438c1b7805d0b5e16a448d84a70bd10f86726904105170f6c82340df81fa3f9c2a0828b07c2410c06f83c887c303fc81b80f31dce03f47f380f91c9a00d48248541052e3cc414583e50e061c3c06880cb1aae0ddc97190f7094e497c08885b50b09037e07e8fe70a82037c07c8e4d01561c1c3a4870100c6021c0e080ff206e02ac07c8e4d01e63b9c15b82b509dd0a5e381870f12f20a5c2d6900d04da440c81a428ba0821c048b380ab006a41241f084350f5a410c2578f85241a462c7e6810105150f8638087a1078648dc83a8365207e410c20d844c815703e407e80cf0a2500d607c8e4d01e63b9c01c80fd01be0f8401a904509624e140558081087b12bc1d140ab8962410421e8035208a03fc81b82a501f2393403180f31dce025407e8fe701be1c0405587ef031e3f32258c035079312ac822403587c203fc81b82a50c0e03e4726806301e63b9c01c809501fa3f9c06f843f032a25cc8da87ef22fe1c14387874307924e1430089b9006a3cc414b82b9038100d607e8fe7032a03cc773809501f2393421f80df01fe) (ReplayFast.packedGroup 6 0x2ae2fc86f2810b0cb49f1408181561b7404286e30dc2020428f86d701aa17f4009800d003a02b405f84310c5a1d34058805722be042c1e78aae815b033c63b400d8102021405580ad001904365798afd06462d22040c27d01561b8428f86d701aa1ab4040410584ca214a056c0ab0dc21b5c37186ad01b2147c06a854307fa16ac16b8b848157147c47180ab010a147c2fe80ad020a017c10d821d0cd211f425640ad815602142fe9133014616ac483821d11c2440c18b810d017a02b2086c6691fb104162e58430815702ac082810c827b004c505410d815617f457f85950caa09f47d741058312027c3ba4101a3662b54560820f15d903263fc8b3d172e08145f240ab8156032463b40ad961618ba055c0ab0a860362055c0ab0192147c63b845f030e02b442c8506819317f428f80c8808f0e6c02340df96fa22ea064c019269e1832056c18722320612055c0ab01b2028405640ab8bfa147c05586bb060a47ca055c64b0a3e061422a80aa810b02fc28f831b010a0eec109831b09da31da042c0bf0a3e1b5c37080d5010902fe11280a3015b150c63b40ab88be2cda042c51f063602061098c7680f343e411c406b845a005a032c24111d5013e9c78db50fba017c91040499b6a1f7402f836f18ea0eca01bc665006d011e4e189c5040a26ea01cd07f210500d61168a52802f00e47268035207e144c023904500f23cc401c8e4d0076005c0b790f30e0e0212023c4ab002d00d600b80651fce01ac82180791e6200d422180471f0a48fc77384ab0bc24114204819f02de04143958fcd0e72058a023c4b3002d00e6032804f1fcd005e0328fe70aca01947f38017034a00d40b381d0802f02040248f8500d6410c82080ad20ea02ac39587b10e7a138400b904509d23f340328fe703460f5449d818a802f4104035904306da10d47c28049015a0f2c055872b0f621cf4270859700ca3f9c01a81a9008e005c05f80bd00723f340c5801b00620c64486403980f23cc401c91b0817b114c9df4047a08201ac821836d086a3e1402480ad079602ac39587b107ee15bc39e87310f2641d41ea808100f23cc40818069013600d46aa8d5920924e0c305859f0bba1824275900d008e1bac0f080bd09ca3f3205fc06511d23f9a05ec0651fce0c2c81e819d11d20cdc19440ab80d6410c8208f85009202b483a83d506da10d404080791e62040c034809b007200d46ec920d246241147e6903d09d6403402380ab07ee1ecc37681df0c7102ae01a809f161a01ac05540ad80f23cc4081806b20860db421a8039006a1e8c3d387b121e60fdc6ec920d246241147e6903d013e2c34055c30b270502067c2904100d6410c03c8f310072393401d83e1015641d2024c0791e623e140359043208210d401c8409010240fc2058ee701da39349c28049246e02ae3d387ab21e61c2c05e8882810341040328fe724963b9c04090d71c9902a62ae8ca4810301ac82180390516037a032c0a9032a01ac82180791e6200e4055903f009202fc03283d507de0f94726904101ce0204382863680cb02ac81f80a900d6410c03c8f3100ca3b9c2058dab0e221c3c396813d02de4102032c0bf015602a40ca806b208601e479880652082040431b81450e5a04349c24065817e01ac82180a9086e065404d84b302de3e148798065015a03220a2c0bf0152065403590430202060431b413d817e01ac82180a9086e065404d8069020246d2086c583036502b607380ac817f02fc03c8f31015640fc024806b208600e40868f85027a39342599041270a066a09ec10d1f0a051481b813d206a0aac3149048827b04347c28145206e02ac81f806b208601e479880a10c524124158903d036220b482085831dce102c8238dab250204f20a2c03505460a7c152903d206a41240509232821b01ac82180ab207e01e479880a9190e043472681911dce220403c8f31020601ac821843700720f541f38227208104368798707017e02ac81f8039237a411a055c0a9032a06e403c8f31007204341ea80ab1f0a040c643872b0e5a43cc39287470e0e051405f82bd038215348708e4d02f600ec424812d056e121c81b84df0c5a4dba0a2c0a901563e1403c8f31020604341ea806b208610dc0ca809b0072453411780e7206e1fc472640ab821a4384726904707b602aa086c10d1f9a027c0a281ab031e243c726418f80d6410c03c8f31007200d401d80e701021c043d080dd0886069a0a2c0791e6200e47c281451c9a00ec073808103072064380414580d6410c1008196821b02a4035904300f23cc4274827920c2393439d90d90e5a05ac0d940b3908e256c3b840a9815241142559041016640fc1eb90468167411422280b30ab200d423380a900d6410c255904108563b9c08690d902d60802086c28b1c9902a605490448203038c07380ad1dcd02a6255904100d6410c03c80a91e6102ce255904100d6410c03c8f3107aa02a6257907502023e12035c06b028a0f22035c0a91dce01ac7f380791e62060c81f804900720434204818f1c9a4e14059414580d63f9c0ca80a91dce01e4798844101c600e401a83e5096605bc7c2872b077e1c3c2a6839708cd02a621080a8820343d464340a980d63f9c0c1903f00f23cc401c8035021a0f942b392e32446264440784cb03ce4e9a035c03500d63b9c210844120ca))))) (q (q (q (ReplayFast.packedGroup 6 0x236c45c82131139013e44a804f11ae236c06b86d5063622fc14591cf15ea052405b428b823e228c02788db01ae22fc46b86d50cfa22cc16e886709a2235a130c6610bbd013e13088d10636013c46b92970a3622fa027c8d70dba0c6c02785f11159013e46b81490136026414592cf0bd6232c26680b7239e013c4b48a6f0da625c2145c1490136025440987c1082a22b2130c31b11ae147c61842138646025c04d894b232e20820e7d0811ff60ce483740b9884202e20c2c1b51009047e08f84c911ad047e08f88d709a222e40b188950136025c94487d50f922dcc433411f91ae061408f41bf89a2265a0c2c163090e005405b90cd0a3e133404d8095112a229c4568127071a12643e5841282c7130c45941498a2e22b208fc4d110cd03fe33584de81db32843f5883e80a7061451a40458982011425f8ca6808b0bcc02284bf098a058a022c053021e13046948045097e03b45378a6d029201d42fa85c881db13042128ff7097e110423380f91c560f747ff404581da014c08784c1063609b40228ff9097e488c07f8c8b01f217fc7f7829d1fea38ac151805b0b463fdc34a8ffe808b3fec0768ed900a6043c260831b04da0dac08f804509423fda08fcbc7066a3fd408e83bd0cd638ac08f84a31fee11a4205814994de01d461e411fa4863fbc7ff82a307b6095c8824053821e0c6c25f84c503a60be40b18d2d1a52014c08f851d08e6264410990d9066a075c00986cb1fea1fdc2988560823f130408784bf098a0be40e9816301da3b640298ffb037e05247fb82f903a62f1c86c815303ae047a0a4c1491db106fe0b182f903a645ac7fb814988162f1c19a8ff5083e01d4542405389822d5c1f884bf098a058c17c81d30a3a11cc4c8860f070647f45c58bef00a608440eb88b713d6278c2fa814881db03b426282f881db12fc26084c501da074c9258163037e06dc53741bf88d203cc911419185f2074c7ff8163837a01d44b14115898a11cc08a410f89860156342805500261314062c2f7039d015626282f700a9023e48682e30625015602a8685039d015625f868509820c6c23a82f903a601546f180c5032217fc36b808f239e043c1e6877d023d031600d808f863617fc36b91cf074d015625f81bd03a60be43428475037e023c062801900b60154026831b0bfe1bbc13040c5818a0f340b18ffa811f19ac23a81bf097e1a14260831b011e149462e408f837a074c17c83cd023e3fec2ce808f27b604ca13cc0a100421e3a132d1b90539047e17c81d30026047c0de8ffa80d72414035893c81df17fc16380ee826b29d40de846880bb04d402d805c84c31e9414e41bd837a26b212dc575070109262b585c70685081e02393a701e2081c0d942219a021aea0d4c1a902e107ae0f5822084872df418842398492445a116c79d229d089e168839314f908961d883b700b22622033c06722f9086e4cc8a47024e28a2106c1171cc5080e18e9296840335e485a41e78a8e0de20f0c38f0c31077e23c834c8013065421f8008838f15ac20b41c18ad6097410585c726c103965e18578811b082c170808d01ca1e020d9c9ff024e27d20d5c82b26b906060c0897481bf1ed406f409182d60242054c0fd01510446088885a834f1d8426f40af807a02ba0d1c4910915066e2b986690c0639940a283411029066605f8a6e82bf1aac7078c4080930a04018c20d0c5d00a69a38f510092057c018815108be11e40148784806308ec177819b08c6116c018415f80924d1c0af815108c60e647a88029888e4d1c19884470051057e7a88447058e1b8c9a3831d0c06117c23c815f0f0a31d409c89430caa195c1bf802882a33d442239161081a223a024c23b0c06203c2b9815105ee1f7445784c30091054611d815105de2a9a0a8d347033205445f08f510c0e068c447831f0d862aa20d1c1c7173105460cc823b034605440bb888e82a33d442239347066100c61638f5102fa08642238e650dc64d1c18e8603195205441cc803101ba11340e3853d111e149c42c834f18b5068e11d8689081a20f20cdc2c70dc64d1c30184d70b6232a4206849283331a2417b823a832f12741d841918dae080a02ec05d0d19063e18e82c70c69035e29d88c9099614ec28d84c701ad061e6db83d91b5906165ac8c0e83030204458416f8db64f9206ac5230aad02fe22e86690bf602fc3e883550636116470c40cb819610dc21f90a88197429421c90ac817f132405f845d02c617ec22e8c8d017e132c06a80cb097e04e43de8df0819717ec22e8c8d017e132c2b280cb097e04e43de8f208197117423084cb017e032c2fd8c8d135a05740ad8a7507b612fc09c8f4d09663c52065c5650bf61174646816f2012035474e80bf099626b40ae80cb1ea905be22e80bf02c72ae454e83f31509047e3b789f0817f02fc2b284cb00260bdc48940bf802632040b1877908ba05bc25f81cd0b1207f4005868b10661dec08f80be82df058c3bc845d039a07f426584bf080a002c345825b10661dec8a488dd0aa1058e25f816e817f002c05f816282df17ec2b98145101e11740e68461170d047e08f897b024e23720b1c2e1147d05166ff859081ab118422e85fb0cd203543f085910d1a195c327805309aa0d6a06ac46109c6436434640bfa33220cc3bd82e1091223746eb40ad98062c7c5e683fb16fd) (ReplayFast.packedGroup 6 0x3e0a020c0730966361425482a70ead004621d843f001e3e84259907c801f10ec21f84331c5a4544007824f23aa3e342599052801f3f2c25990ae8013004400783d500ce00240ca80e310921c1c3a481c30a9a1c0c3878dab081213bc020918d066e09b41f682b500da039409290730ca2110c84983db211d004605b88490e061c3c8e5819501c61c1c3a481c31b56145c2778041231a003c03380090a9a1024392870122ce018c21984370a56321c36988f1025e021c008806309de0654020918d10921c0438187250e1e36ac8e580e30e0e1d240e18517016e003c21b86d3025e021c21983d500ce00242a684090ca241ca008c3d50ca2047a007c023016e00240ca80e310921c1c3a481c30e061c3c6d5851723961c24403874b0e4a1c048ac84ef0082463438280a7025604bc008800f020604240838663009e0ebc44285690dfa200c408840b042a04b407b8271056a21f44dc843b0a5e04c417482e50cf208da098d159046a04c2096c19522b21e343ae806324c6432c4a8852f025904c6098814905fa176c2d341498c6619c42ed85a48263175c2b889030cf61bfa096c2a904ce0cac78185e3046e18cc17540a7832a038c42487070e92070c0538067016e0024381870f1b56145c8e587250e0213bc020918d066e018c043806d01ca09b4092cee9023f3f4c2998fa0810f008c33287c30f7e02ac88980e3008209d415a811f05b6021c09282d308220e2c3734067804602dc0ca80e310921c1c3a481c30e061c3c6d5851723961c9438084ef00824634031806704ea0ad4043811f009e0ebc36987830f7e10441c5812d025626dc16982da825b04944fd84cf132d047e096812f020e19949ba80aa80cf02dc0ca80e310921c1c3a481c30e061c3c6d5851723961c94020918d01ee0c7c0728067014e18a4242907107b612cc8364067808206548c688490e061c943878dab2396038c38387490386145c05b80f70c52019a072c1831091019e036819501c62124381870f1b5610243809167008246343828067023e10ec21b8c87026203947ae41318a663e742248f9a823f459c03183ed12a20c847e787e50a663e3a036c8490e021cdc8ff406780462124381870f1b5610240ca80e30e02018c03682ad00ce2224043843b018e14cc072c4b31fa1031e7ce8f9b06ee1132036c8490e02459c036843b190e031c86384b31f0501b60ca88490e02459c2778041231a0fb419087e5023e01b4072411f9eba05b44cc40e58a6604c2063cf9b0a663f4205bc009032a038c42487010eba01048c683370e0a13bc1368063016e498c063811f0c52052429080e48293008c03388890876343c2598d86823f18a434d8d6905522544133843b03b6078c6c3930701c9031e1368ee91b1902de34e88f110921c048b384ef04da02dc13a8271190e031c08f91031ade34740a48d0c823f34fc68d81491a15031e69e91031ad902de004819501c62124383874903861c0c3878dab0a2e472c020918d016e047c3148d9a816f0654071884909de01048c6833b0f321e243cb87690d3a23c4381870f23961c040ec915922ce0cdc05b88190c7a18c434e869905d2450413d8f4f018e14da05bc63d0c620b9c3f280b71a1e360468f814982da0f02072cd530c523592004c023032a038c42487070e92070c381870f1b56145c8e587250e020764020918d0e0a018c21f800907da0ac407b86990d3a14da053c19501c621243838749038613bc020918d01ca029a07bc33b0f3603dc027812e823f35f410040e584da2124381870f239636ac28b82b501ca35f46bc90b5055a0aa400b852120b5039619b80b784da3ba2053c023032a038c42487070e92070c381870f1b561c048b3804109de018c0dc81211372021c21f843b0a56321c4788073016e12cc8458409014d02de0bd8fa707ca2672053c0a5096a12cc2548d93211e3f5431493ad061a21da04dc70d0e46029c6d591cb0d4a1e0c04d8109020e15e437d812e813704b4072812a81331a1c9e840978a3e4812049c445035d023e0c5801b011d01862e38bb8809f198c91640298692074a011c04f0592008c0278061012619cc33780288127008c347804e80c3013c85d88e68053008c027809300ea24fc49b8be10fd2232a011c8a30046231403a804e8047026401180290102013c0e680bf0bf61b8c0308285031d018633485fb0dc64e8c04a80610755025627a80d880c317ec027800b0dc619a49d1809b012a13ec7834029809e020400581cd0126025c04a8463073242140c48ed4804720cc3e986690bf61b8c9d1850d017e0264014811f009e0c640308023039a07f405b411f812e026c49184f10a5a14a453d892e816f1f4c3bd80970136452449a8f3d09e5018641980990cd217ec37193a3017e1f4c3bd80610a4e227464986e30cd217ec9d1842d0c4d026602780b70132047c88181cc823f1b8c33485fb2746013c05b800b013602542168f068133013c005809b013241aa05bc2870301018604b809b12424a24491404f913a225408f88a3009e224444582d1012a026415c820500c1013e46b84c3112a05240b18015016e235c36a804f0cce025c04d88b911664a243ea91132552149c44e914903fa08220a4c149117e058e0b187d71022234496780bf1189058e46b804f1172025c04d928902c50526027811f1146)) (q (ReplayFast.packedGroup 6 0xdd4079830705310256334804b0dae0254071866900961b5c32b864f017a4f2427b86ce817b180c327831b0cae396407285450ae615d432a8333017a1e942368189103e05f2072c6d70c5e07bc36640e3901618fc184933c81b3043c29340cf812e0bcc00980c7905e005a059cafd0266073a04bcf51018e1b8c18e93470c0619a435d8097084e31dc4078476812f025c05f93470336054204bc0c71ea2111c04b86e3063a180c22d80bf0cd21aec2938f1d0c41025e9a380b3012e032e1968c50812f1b8c3018669063a025c05f818f1ea2033c580847d0195033e7a893470432085c241819b0197031c059830b017a142c22086208167032c371831d0cd2025c44780bf268e2f1c05940cb8dc60c743348097111e4d1c23187bb1ea22c140d4929c818f1b8c063832f1015031e9a3823d019e043c05f86691f5631dc29340879e72242c21f832305a21e6c3c186fd06760cf48a4910901d60654043401b802a006a060c69d2489006e107801a8173171c2df408f914a190c1be40358dae023c009868505fe1a5c505808f00261a1436b82ff0d2e030405c8ab5006a005a060c5fb12ae08fc05cc79117c102d636b85fb0d0a02d428e8259239d02d604780bf002602d4261873f084621fc05c893d122e24b401b89048173130c05f808f00261a1423a866917c2428426080b9098a0dec0e981bd11a6282a05ccbe1011e02fc00984750dde1a1433481f11bc217048998bcf07a6131426181d305f204d205bd0e50fe2165205ac49f075217ec3778def098204545e9828908be44ea059cb991ea1023e18c8a7b0c460cbc24085490316375404740af84162e72053ca6f00ea053427f84c314e9008e01180b28147008c05740078046001a043c0230285020e011822e80db008c4b540678046453202bc0230e41013e01191808083421c4b2908c80770c64470830e806707b41c785e6803717dc19340118daa19f433381e6801f13f40b7400d80ea2a62001c0110076003c31484b5087610cc21b801b096609b400680030066010425482a6808310cc21d8437003612cc020826d001a000c019816d009e16f43128cb1022e4a842ea8476809f10ec2948437003612cc0368040806733dc6b982711b090036135801d0066101c006844c808309b483680412206000c3ec9020808341b4136905f10ee09bc0339020803748ac25990790082006c08b8119096a36c4136865b221e419c13890c51e0101062599079009e020c25990791b6209b425484b50082419c138826f1e0240ac04e805707bd010625a84a902da12cc83c8db1221e010418690051fb6429c12b813912723d32041c16d097e130426192a1178e0e8417c404f806612cc13684a9096a013c1359066809f007c6d8826d04e209bc780902b016a096c90d4041834a2e6a007c03b096600ec027826d0a5210fc21d80b700060104782906904e209cc83e843f0876423c817827d213a18ac85783dd001e3c7c10f400f8c5610cc0ff840106a2116c00789fa809f14a421d80b7086609b4714840701021002020c4b31b7100ee21b843b087e00ec7e38fc121fe0204224403b807609b429488fb086e18a47ce8fc504ae029a01dc43b007601043148f9a808309b4043403b8c2e14a41f284a70076159407e822b21fe2e4c282403b84da01042d985af0b2e00ec7c58f73009e092c3148f9e807700ec13680a3009e34247b1808303f23d92041c0c104da3d5c8ac870101060f747b680b51d8218a41388f668147093c12b86291f05013e42480090e0245640018ce51d8a3d5c0fc8ec6808316a42d78377014609b40208d111e22044c8e184a70b6a07e4562404186ee0f94020861d0c523c3c027800101e61084911404f84da09c413a8f0d22063c22020c4a70b5216bc1bb80a304da470c020866b022616d431481f903a9010613691c302e60f941bb804108924a6405c804f180209aa05ccc3f2611013e31481d48083106c76e40118082013c00840b78966032a027c43f087612cc847816d23f100460208011087610fc7e084371f8e0f947e589fb07ba09f47dc4041802210dc21d85290c52013c0208f9b07ca3e7c7ce89fb07ba3e6420d80c6808310cc136804111f6029e0538ecf016a3ed41f28fc507ba27ea053c26d04ea09c47bf91031f2901061368041010f021c7c9910300063df413a8ecc810f09b4138826f1d9a019c7be404187ca0ddc92c827d08924c8c0518c77172606b447f80410f29013e21b843b0a52013c06c922a80cf015c05c400982ba0022027c62900220cdc21b843b0a5207d403384b3009e09b48878fed200a3fc413893ad08423b6a027c16d096609b4887804f00db14cc0fb404f84da41e4833804f04e24554780801b2189019e04384b3066e019c0b681f5086e10ec2948d31200a3fc4053806d1961029e0fa8d3102da083495082f9099a13245e39007083601048004087866e019c21b843b010e12cc0278d8504d232c2027c339009e425a043c4b3066e019c21b843b010e41e419c9096810f0cdc033843b0a52013c6c28cb100ce05b4036c11705f24a847b58476809f0ce4027406782da455490c81171961013e136804f00063bea027c26d04ea09c4812910320c5010693783dd0e12201c2cb800b0bb1004619b8437087609b415c80110c5201047ce8f9b07ca4b8c7cf85b3049e) (ReplayFast.packedGroup 6 0x2bc19b831d14e615bc30480b30172161c5d980b714de21042f780fb0e82210c2388c3309ce27ec32281a1058e1a7c0f440b9816200c453980af01662ebc2f880610c1202f433a80ab14de210407d8c3304be0c7c07740b394e602ac4fd80b7017229ba057c0af016628ea057c0b1006229bc06189fb0b8e200403080ab17da1d6405740c3816200c45378661016602ac09b87f30bde28ea059c9fb00c2165c0588a4305a202cc3c38801192a305c0dd80ac8167290c058877b04ba02b2030c0b1015a02cc5dd866518ae02ac09b85ef0f861fec03089fa8107198435287830fe621543c386750ad6030c79c935d064633348c281fb0212184c3088157010502f64fd80b714de02f45a780ab026e092205ec9fb016200c4055813714de171c0e38a14816f00c405840b3816200c41e340ab8156143405886670dba1be450a40ab948627ec05880ab015b00c453740ab8a1a1a8c05380b103821d6c8668ba2814f28b435b86b5016202dc05386b501621adc6188a68814f02ac4fd80bd09f215f410e86650bda04dc379834b102e444c2e3812105b6190416786190726029c31580ac814f0e4c05e80a713f602c42618b690572296a056c409016202b480e840b10d63b82056c6b50cce1f1422087670cfe02b2055c4090165029e35b80b10d6a4a5c4fd85fd014e2dbc05580a70bda02c409b8bf70992309c01b40ab9476029e05386b70d6a02c44fd80c5018e17f494b8b6d17ea2edc1fd911318722db43328137016602aa063c6b70d6a02c42e380b6818b02c435a8031040629bc10e84f9016200c435a86b718624df417784c3076213fc09c84971e55029e05886b70d6a00c4618820314de03144fd821d09f2031c33f937d05de267406780f506ae391c085852101a63cb40ac8f81014e480a069c169000a2852067c2ef0d6a080c018821d0cce3f8c06780d325be024479681571f01034e33691d10215033e35b86b501a5031e058803114de1ad410184f9043a408c17780b10d6e27ec35a82030062087453784f920460314333899d018e033c069c34710d20abc813866d206612bc09140cf8482237a063c9fb01ea0d5c120810a818b02c40188a6f078e046c5fd892516e102f635b80b10d6a4a5a05bc72714dd02ce058885709a629b2058ca75016201d40cc40b1836e29bc0588a750016290c339868b10661dec00a8a2d14da0b5488f40b1816229d40058137148619cc16f868b10661dec50a85f314760fec4fd40b1836e00b4537408d952215f405b83c70162005405983911476282476b808c816f02642668ab88167174c50440b181322ae2054c075146d026605d8012812b02540e58685065e4a7c36d876d03521b3204ac0950d0a031204ac095099a02a204acf6b0692442a035c1b31325017651d85f3157e002c51d8a3910362d2a02cc5f30df628ea024cb550449003e36d832f0ec605bc0078b9a8073002c10881fd225e2932018c4cd0d0200e401885fb009231fc01a86dd0cd2251434985150986017404a80db08ee0164317806b06a20eb41194095806202fc86e406b809200d405f803100ba314c2fd801f18fe16542c7934d1bc215dc058880d0d720c5202ec031017e17ec0248515006a14fc2a1805908be147c40240598dba02fc2fd84670ca23842018c4d1099a130c02485fb18fe19a4018857305061f72018c0bf0dba4dbc34980490bf631fc00f866924b200c41b98bc70cb612f402c857702a63f5c2ca40318dba23042fd804900620b2c9b7866906a231fc22a8427051e037a02cc373220e39f2018c9450bf6143c349804918fe19a40188573050616f2018c049006a17ec36e8030803f007c8998e8d08f23062024c097118100e636e888c805b399404b80bf0cd20c6c032802d009200e4329865705b244d41788399073e04fc26f403980720c6c71c80490cd202fc04b8e6500ca00b4301819b047e11148fb854b0f4a1884040847d188232342848e3103120bec1cc805d00a223ac4c984af03ad0126032803900b2012433480971cca0c6c016806b0ae608fa035c6030b22066c995402d81420064016809480b3025c47440498072019402484d1012e12ac0bc809900262ad408283b508ee32bc0b8404989a200e404b8049095e1314179831b11e623ac0bd82190222377c3a9404989a2025c09e40399cca457c04b801300ca0c6c732860300922c0452f91eb0b2a195432b864f0aea016405b9259097a08a42cc84d102da2ad4479810d0071016618d829d24b2016425e8229134d01260328097002602cc149819b0c0601ac02486dd019d01ae149819b0432019418d8e65012e02fc3018669070e025432c86530cae0b6474681df226a0e64910815f097a01ac1148ef3062502ce10c831b1cca025c3348281070e19643298657226a02cc04a836f097a08a418985331bc613440634095870e195c329809517d102ce18d80970e36066c04ac90d01a60cd2035cbdf0345019618d80bf0cd21b5c025809500ca195c3278e5901661b3c199806a81670c6c72c8669009602fc71c806b98ee0362032c095012e004c301831b017e44d417f804d0dde442c794806b017a186c43088ab18a21e948708c7700ca02a405940bda21609e44a4406b8dae025c17f910b0dde1a1402686031cca457c0a29135063619a436788c9156a01ac1fc87a517d2))) (q (q (ReplayFast.packedGroup 6 0x19a435786b108fe01841ed84df02aa000c25780170d4e117c20d842b013a18bc6c58d191b7a2c3421a8da30546067405180731a91000e00180ad002e1ac433486470c9a1acc333866b0c96001c1d882c50836117428181a706de471c024801d0629001e0568003000e015c01080090cd619a4030845d07ba0f6400b86a70d5e008c3178db7038a092c1288d61251a3522011c0171b150026001806100ae02b4003802107ba02ac32386670cd6192c00a81a709be12cc0aa81731a6a008c91180f301ce0f7401f86b10d661a9c32e86af0602330468c800919f9008e05680030cce19ac26f817300c2015c003802107ba1ac435986a70d5e0c0400381950006199c33584df02aa02b43258647034e12cc030805700420f7401188490e02459c4418d18804702b4001864b0c8e199c33581a70966018402b800700420f7468c8409000602b40308057000e00841ee8c870e561cb43878dab19fa005c2108d8b000e065402b80e700c6092c1288d490cd246dc0f58d4f1abe10dc42240218156005c33486470cce19ac3258d831a5e0084204845d034e137c259815502e6344c6818c870e5643cc38787071b560a4489f8cf51a8207ac6ad4021815634bc00b8d8301d232fc03086470cce19ac32e864b004200540d384df0966488c0aa81731a2603cc6818cf502ca0026643800922ce026a010c025004210dc2248da6804302ac69780250966344c0ad845908ca005c6c1806100c61ac433486670c9636b401082570046367406e81ad0a0a348c29c8da709d223c46818173135a173c4f34025808e0182003c00300c202b402b86690c8e199c335864b000e345c25981a700d236ca003cdc1002e362403086690cd60f6c1ee82571b6636a405588fd06de0ec46998cfb16aa10240ad8088800702b402b80170d4e1abc23183e507d218bc0018d891b523704074926f04ae1c243bb8495002e36240578da10546211c1608d33066e07d2001c0170d5e1a9c31783e907ca118423183d5092a050405780031b0636146bf836708760f0c8bf800701ce400c69340078342018c00b895100da44a46b3400380c603a4001843b000e36b46d1923703420a8c01240078876095c0038d9d246e47749374007887603a40d082a3000d000e07480631b4a36dc6cf926f03420a8c38286950006013a057d20b246502b602b80ad1b2e02bc69580b108c6005c6bd80630d4e1abc1f2862f1b32364c0108257087648cc0118d8e816302b402b86690cd60184058845d076236441ec84b31b2502c603086690cce19ac07f84b3029e48946c983d91b2231dc1d840af815a07d400b8929015e059c2308017125203f435986a706ba06c40e840af802e24a433380af0aca03fa057c01702ce24a2056c49507ca018402b891d092a0f9402b80170d6219a435986a70cd61abc6888d7b1b2223f41b783b116aa33c413184091a7608841288275081d02260668d4680d30f6422e83b11b51015e02b8cdf0cce125403484cb05ee335a034c3e5198e199c33584df19ae05541f2819f002e335405581731996331407588830e621ddc8a1801719aa1a9c357862f19c201a42cb85b319a20224150926d1eae0afc6678cd304da440a034cce10cd2199c30a405799be005c66a86a70cce19ac35780ad09663374034843b015e137c1ea846307d218bc6708cdb004248dc91987ab19b20a8c0d0805701d6332c0d28b98815f19a4335846108ba01841d8803d807a3382056c16d19ad01b600b81a100da013c1518d508157199c335856521d1027600b80e901c233ba044c017049e093466a407380be005c33486b30cd61abc10e834d24e20ee4215826480cf36442158cf0808f01cc0c3803d807a0e1466e403d87ae0f6c66d40258f56015a00bc669004a087433380171b3234ec0058500802f009404482cb2416192400b8e9301ba00f40c6823d0cd2087435886b30d4e199c33586af068e0d5c17b81550996133c00a80470016352468c8d351b460404064857b19d221a419282550602338408180e700cd011e0308669004a087432486470cce19ac28080470c5216e48af83e303e6333c1ee8d4081130094626866705e619a410e8d3b0a0214440808099066a03241918d8e808f19a43338552802f19a40128017014202740109341015635246bb8cfd013209cc1da8915123224443048dc2802f005c023808912ee11144168494811305fc00b4047802e009435886690d661a9c333866b0d5e454401e8047015a022415d8220815b036c359835f036a051c24a4047802e199c0bc82f6807b1acc333814f05ee212a00bc025048200f43338669043a19ac17b8cd71a76005c2808101008e091c03a8b1d189e2b8a01ec241004a19a43338155015a0cdc165920b047a0874057861519c216dc6a4803d0a0203246cc93271a6a064c8c640af815a09043348025043a199c314845b00f62ad42808d371a92166c6a640ad899e19a43338615121102ae01286690cce00849a091ad1a91018603084c90161029e2fb830280c302c426880b1015a018405380b1219a130c516899d09fe00542be8137015602bc28f8bf114ae2d62057c01513f6082c09b88170bde2fdc6218be7188d02ae4fd820b05c21e0c00a813704c10186058806110da39da043c7f30d4a2154043406194e2029c0588137015602f413680610cea) (ReplayFast.packedGroup 6 0x216030831b0afa13b401380a5016d01ce0138013010a020400680c3005a002401d846b018e018404b86c500e5031e22d808481870c6c2608af500c21b5c05b4085805a02cc04282b30026009c18f80a3801e1a6c78b809b216a019a04bc0c300110216009830b04be009c042802d0012025c006809b01f625bc30383f1188247ca04bc085005a0024013801304be1384051887300e9021601380970d7a021403080b78102003404e80130d3600b402980091e2e17bc37987c9001230a401d409780c6025c05080a5866631da04bc027014a025c03a40a58a1a00fc05b4097810a01840168009071e004c2f78f170d360c6c04b80a52719025e2ff829d03fa15b42f7869b0c31021622d8013005a00242b685ef1e2e0c2c050825f004e026c00989bd1bf2181c620846310b24aac00683f300e9009e2ff831b004d003e007806fa68e0b1c371845908ca03740e48084801f031404b800f00de02c400482c70dc617fc009801d0ada3d440c78ca90c0e097c07985e51302189a005c31d0dc617fc216800a80df0c7437185ff001610b4163831d0bfe0a6437180c7268e117c22a80c900de2d0448940c982ee2df41b040c7818a003c26f40c5863a226c16386e3018a03f456e8362818b0b1c00785ff0dc60e84654400f9ea203141638457001e1882062c6e308c63d449a3845701ba0b1c230823b063a2df40428b0520062c54201824280a700b400980090bde3c5c34d8081013a209c3f68081013a00341d085ef0d3603142628def017a048402992d100c50316040809d098201841c188290187174c03d400980122aba060c0091359014e0048052817b00240de40bb80122ad205cc0090a0102de00485c28167002436540b180120cfa057c00908dd02b6004884c815700243de40a980121cfa051c00908450276004848e813700242984099801224b2049c0091279022600488d8810f00245bc408380122f1203dc009141501d60048a8480e70024553406d80122892034c009122d019e0048a6480c7002455e405f801228f202ec00914a500ee0048a92803b002404b86ca80272ae4004c01d005a004c00e85fb001201740e682772206032c01d405d88b6002202cc2f30ae6025c57f85fb11c2091202bc3d707b639441268e6c809f0e34030404b865e399a024c5fd0dc6002a023c4c30d81010e018821c80831ad440e40038006107201fc003009500f6001894c8073000c9dc4027800610ba010c00306a1002e00186ba8013007405f802101320054005802d0d2220e440180090ae6009c51d897d120617cc01e402780161a4441c880310661dec00a800b0132153c4818039004e294201cc5f3007e27ca00fc51f00190026009801d005a002c01080bf0bf6007c580880f0012378402f88e10706010401c86908083000c28f855e803f0074016800b0042026405f85fb0ef21a2c41c8803003e164c0fe8041147628e44fa8a3f0eb228a2020c00b01321de434588330ef601048a489f68083002c04c87790d1620e44018041001602643bc868b10661dec00a83fb1152240c2f98a508083288c01fca2714421d64508403d805a28ec84c805c807320cc3e3877b106a197c00682f51516030401c803d0be6016451d82d11809007e1c1801d017e008400580990ef21a2c41987c70ef600b42fd8851028a007c0fe83b30102003417a8a8b188a02645e89149181100f604c8c45170500e60068099188a2cb2010c01d004217ec63f8245003a17ec7468689004202d403087b70026002c92c8025007213ac2c68add008100e600e85fb004202d43db8013004a1b8c88180bf197a163c654803b000612741a240258dc60b2c7084021805a0076009802101020072010c0bb00ea00945588021188a0032012c45d003b01ec054801d00ea00e2010c0751541007600e8075154202ec03a8ab1256a20ec3f688312182181418e8a4d00422bbc00640218006147c958401d8152002c03a8a4d059a1b9400e40178d321994010400d801a005c54e402387220182010c083010d00360068012803b000c06a400d802e2a740068017153a02ec54f866f0d3228cc04b80bf0016007400583c516c20fd4605401da25e286c1028a00802f132426884c3002a268c51984cd00c2292454482d117aa0e440188a988013203c5808097171d000e001801c800f2a2c4d28a348007001c26e8002800f000c1f78d99000e199c07f806100061ac433486b30d4e19ac35780091b260f5c6c8811d21ae05ac17682211a5634442048067190e49d46d54009800e199c07f80030d621acc35386af08a204740ba816b01f208846958d1108ce321c204872b0e1e36ac4408cf0800f19a4333866b08c211740308d9907623644005846e800700840038003002e1ac435386af0c5e111423084630011008632680210d660c42010c003000e027c2318092803b005c35386af0c5d00263648184800f001c0048061007a19a43358007004200744b3801719aa333c1298ce0804319a4335842b0761007633586690762102400389671986005c66a86b30d5e333c14e804305420a7c668852119a500262558002800f000c255800700c219a433583b1008d001e03080470812000c00b86690cce19ac0038d850ab210ac26f8cf702aa0024411826d04ea12346a14009802e361412880731a85001e22e86670cd6)) (q (ReplayFast.packedGroup 6 0x87417780050272000c1ac800b21b207940068f2d04364e9c11680f0801b002401082ef000a04e4000801322be0072005c00900420bbc002813900023cac0099028800f0024163802b00021f8c3944001801213240048019004200c41778993000600140008b1d15da005458940018012001401082ef00d60004005800d000d00565f385fd002d001e004802105de001403580010016006458885fd000d0036004802105de264c001800500d6009405389f2801700240028015006200440018b230e3a003434c8816800300144ff801913fa002401082c7005600ec13682ef000a01ac09c8019066e116c00584270046000479d8ded104a03a4161871480331024013802900320c747a885ff058e23d4303825f005a1fd401c402d801200a42f88027000600841778993024e009428c803116b22bb200cc009004e000c01082ef1326049c0128519081200c400c40298012009c28c800300420bbc4c9812700622bc41138b38804f00144ff40078012001401082ef000e000c57581ab002f007c00b40258d4218f431d9355000500662bf808e801b2b242fb8b1c800727d40048031002206fc2668043004a000c25784a9099228d426880050122378c74f801917962f94296800d003e0ec45e0804f1d1d006600880090d024dec0df84cd0086132451a84d1000a04e40078df51d1e00643f380330a5a007a001c009099206fc26884cd000a04e40108027005243e407a929f004a27d400483530dbe010c6fa80fd22c22c5400c892b0006015c00f4025801213340124027801206fc01084d1000a04e426684dd0536009600489f5007e00c451b400f80121334002800f0852109c00b402190ba002200ec23900e50066004800505de00642668012803300242668009002e1adc1778005006217fc02493a7043a081c0308046802f43340044013801200fc01893a6801f002401883b080130024007801880130064008802d0012004c2f7805f00ba00d4033801700c5006600c8021003a017c008805d012e009200cc05f0042017400c83190092007c34e8025806a01b401b807a80430174008805f05a201b40338063064612e403d4019802617cc03640058986001400484c10082130c0108019000a1174262819080430e8400cc4c3000a006400484c100ea01b4013805500bd006600284c3008900162fd8019223e12fc26084c308ea3a3400284c50d1a203c4a184a5004a195c32786ab0d72034492c8ca900e22d0c6f18752800b17ec26084c30032447c25f84c501820014029805100f20a6a002c04d0986131424e85fb0032447c23a84b502a600bc08b849b005a2194036805304d61554002802105f1013600c911f097e13045e34025802219443108c40803313042618065098a02fc034802505ee006400787648033074c05e80191ffd00962fd8e8d017e016c40789430aee009492c804c804b00443718025234e32a2034c3a91012019402d85a1005a3782032c4a10d19013617c81d3017a3fdc7fc804d023a38aa02cc461097e016426d807b017e003c00480b900da17dc01f845d0162162c3ff878300ba452402f40618046009c53c4059897e132405540579d3e0e247104055845a0172029c4c30031011606280448033130400c8009008300fc03d401980f602fc00c83a916024384020913900a60e7402c88ea80a716ec314876a808300642fd8b010ae6003c47087508033130c05d8041098602ec1d280188083010403d404d87b20182025c07700c1010e03e806080831734030403f8ba6018201ec3dd00c10036282800c8077080c00740398a32106200ec01d015100d601c84bf006900e6056845d006b026c040809c80571334268814a804f0e3c030401980aa0022008c053009a00e401d86d70032314463b8061006a00ac2ff8065007e010c654862f01e603e430387b90082097c0fe8011004e02ec00980090b8a1ba2013c1fd0a1a018401c803b1ed612ac0cb804a802300fc2ff86d7007632a4079804103fa1ee412f831b04ca18bc30380f90a1a019403080390d8e009c1838011007a012e0258ff300ad00f68b5803c80af015c51b875f1555015e02b86e880871b5c58486290e6a009c36840358dae0cbc04a816f0dee2c1a015c02b003231dc01d8c5100c200e401a80310e6a010c025ca83154a2ab45598a6301da023426c89aa808700c45bb803b00c200e434d804315562a0413f86f50ada0782021c03100760184021810b140a23dc1ac85c517d900d601d801918a2018463b80390176004c01a809b0012171405c8bec805700ec00c8c7718a21b5c07c861f194a484200cc6d700560064044867d0d2e0fbc0bc808a8057019418d84ec8033028404f804b1dd20064015803b0ee607f41118031016a004c03480990126005434d85f3046101ce6f2824f1e4d015e23d80570ead01562e3807a80a7090401cc61b11921a0c25b803923f500ee22e84c900ea132406b800d00260fcc2648013017e00242308c8322f6018401d80bb0c0e17140ee403b802601842be80d722f6320c25f800d0c0e02ec2e2803b08ba02bc4678083041e021a01dc6d9004f00ec02a803b004e014c01d800f005a011201dc31b0bfe01cc01d829505660214013831f002600b405980a2812f1a64031403b83fa0214009802d001201d4354803a810b116c042802d0011) (q (ReplayFast.packedGroup 3 0xa000c00105fd001e3408008800b1b7400440038d2e0022000c009099a002401082ef000a04e4000800b00060044018806f1ea200ec01582c7000e2a2c30391390276086c9d387e70cee0034030801f02c226541ff400d80120014000802105de002c163802b0272001c89c813b0026003c19b8e8f209a41dc021804b00fd000e004800b00420bbc00281390002000c19b803100560b1c003800f227204ec9d381290026049c011904d20ee01fc747400b801200c41ac80090016008410e82ef000a04e4000800d002600f426e8de4801b0024010821d05de001409c80031a963cb402c93a7003603c2005c0090042) (ReplayFast.packedGroup 0 0x8007000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31945 : (runProg 6 (evenMask 217) (s31945,get4 s31945 0) p31945).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3043 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [57, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [57] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6179 := (m.poolC false [10, 17] [60] 0 0 (by decide))
  have Z6187 := (m.poolC false [10, 20] [60] 0 0 (by decide))
  have Z6191 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6239 := (m.poolC false [12, 17] [60] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6251 := (m.poolC false [12, 23] [60] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 30] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 54] [60] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 23] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6459 := (m.poolC false [20, 30] [60] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6499 := (m.poolC false [23, 30] [60] 0 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6531 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6567 := (m.poolC false [27, 54] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6621 := (m.poolC false [33, 51] [57] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6645 := (m.poolC false [34, 51] [57] 0 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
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
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  intro h14 h28 h30 h64 h78 h84 h87 h90 h91 h93 h104 h107 h108 h116 h117 h120
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s31945 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3786,Z7461,(R u1 Z4 1)⟩,⟨Z869,(R (R (R Z4913 u14 14) u78 78) u84 84),Z869,Z869⟩,⟨(R Z1920 u117 117),(R Z5467 u91 91),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 Z2815 126),(R Z6754 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z163,Z4030,(R Z7735 u28 28),Z163⟩,⟨Z1103,(R (R Z5007 u14 14) u78 78),Z1103,Z1103⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5772,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R (R Z6846 u28 28) u116 116),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z387,(R (R Z4176 u84 84) u117 117),Z387,Z387⟩,⟨(R u93 Z1476 93),(R Z5127 u84 84),(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨Z2339,(R Z6130 u28 28),Z2339,Z2339⟩,⟨Z3351,Z7016,Z3351,Z3351⟩⟩,⟨⟨(R (R Z623 u14 14) u29 29),Z4676,(R (R Z623 u14 14) u29 29),(R (R Z623 u14 14) u29 29)⟩,⟨Z1706,(R Z5273 u117 117),Z1706,Z1706⟩,⟨Z2576,Z6499,Z2576,Z2576⟩,⟨Z3569,(R Z7213 u116 116),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3824,(R Z7524 u28 28),(R u65 Z24 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z4932 u14 14) u78 78),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u104 Z1954 104),Z5610,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R (R Z2877 u87 87) u117 117),(R Z6777 u116 116),(R (R Z2877 u87 87) u117 117),(R (R Z2877 u87 87) u117 117)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4070 u14 14) u78 78),(R Z7815 u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1135 7),(R (R Z5036 u14 14) u78 78),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u108 Z2177 108),Z5826,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u62 Z3182 62),(R Z6883 u116 116),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z440,(R Z4275 u90 90),Z440,Z440⟩,⟨Z1558,(R (R Z5153 u84 84) u117 117),Z1558,Z1558⟩,⟨(R u126 Z2386 126),(R Z6254 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3390,Z7076,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4741 u14 14) u78 78),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1749,(R (R Z5326 u90 90) u91 91),Z1749,Z1749⟩,⟨Z2632,Z6590,Z2632,Z2632⟩,⟨Z3642,Z7247,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3868,(R Z7590 u28 28),(R u1 Z40 1)⟩,⟨(R (R (R Z968 u84 84) u87 87) u91 91),(R (R (R Z4953 u14 14) u78 78) u91 91),(R (R (R Z968 u84 84) u87 87) u91 91),(R (R (R Z968 u84 84) u87 87) u91 91)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z5666,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u57 Z2946 57),(R Z6796 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4096 u14 14) u78 78),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1207 u56 56),(R (R Z5058 u84 84) u91 91),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u108 (R u107 Z2270 107) 108),(R Z5947 u116 116),(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨(R Z3232 u64 64),Z6902,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z493,Z4422,Z493,Z493⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5185 u84 84),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2439 107),Z6370,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3449,(R Z7130 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R Z779 u14 14),(R Z4769 u91 91),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1771,(R Z5367 u90 90),Z1771,Z1771⟩,⟨Z2665,(R Z6702 u116 116),Z2665,Z2665⟩,⟨Z3677,Z7277,Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z88,Z3935,(R (R Z7650 u28 28) u116 116),Z88⟩,⟨Z1024,(R (R Z4986 u14 14) u78 78),Z1024,Z1024⟩,⟨(R u120 (R u104 Z2073 104) 120),Z5726,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6821,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4126 u84 84) u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5081 u84 84) u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2295,(R Z6022 u116 116),Z2295,Z2295⟩,⟨(R u126 (R u120 Z3304 120) 126),Z6948,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨Z575,Z4506,Z575,Z575⟩,⟨Z1656,(R Z5214 u91 91),Z1656,Z1656⟩,⟨(R u104 Z2495 104),(R Z6442 u116 116),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3521,Z7185,Z3521,Z3521⟩⟩,⟨⟨(R u1 Z819 1),Z4849,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u104 Z1845 104),(R (R Z5404 u90 90) u117 117),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2735,Z6732,Z2735,Z2735⟩,⟨Z3754,Z7404,Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3800,(R Z7477 u116 116),(R u1 Z12 1)⟩,⟨Z878,(R (R (R (R Z4917 u14 14) u78 78) u84 84) u117 117),Z878,Z878⟩,⟨Z1924,(R Z5472 u91 91),Z1924,Z1924⟩,⟨Z2836,Z6758,Z2836,Z2836⟩⟩,⟨⟨(R Z188 u84 84),(R (R (R Z4050 u14 14) u78 78) u84 84),(R Z7747 u28 28),(R Z188 u84 84)⟩,⟨Z1114,(R (R Z5013 u14 14) u78 78),Z1114,Z1114⟩,⟨Z2141,Z5777,Z2141,Z2141⟩,⟨Z3071,Z6856,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z396 1),Z4208,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u93 Z1485 93),(R Z5136 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2346 u125 125),Z6174,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3357,Z7039,Z3357,Z3357⟩⟩,⟨⟨(R u93 Z644 93),(R Z4696 u117 117),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1715,(R Z5288 u117 117),Z1715,Z1715⟩,⟨Z2585,Z6522,Z2585,Z2585⟩,⟨Z3575,Z7224,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3835,(R Z7544 u116 116),(R u65 Z28 65)⟩,⟨Z919,(R (R (R (R Z4937 u14 14) u78 78) u90 90) u91 91),Z919,Z919⟩,⟨(R u104 Z1962 104),Z5615,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u120 (R u104 Z2914 104) 120),Z6782,(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩⟩,⟨⟨(R Z269 u14 14),(R (R Z4076 u14 14) u78 78),Z7822,(R Z269 u14 14)⟩,⟨(R u7 Z1143 7),(R (R Z5041 u14 14) u78 78),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u108 (R u107 Z2219 107) 108),Z5837,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨(R u126 Z3201 126),Z6887,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z460,(R Z4294 u90 90),Z460,Z460⟩,⟨(R Z1577 u29 29),(R (R Z5168 u84 84) u117 117),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨Z2401,(R Z6309 u28 28),Z2401,Z2401⟩,⟨Z3422,Z7084,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4746 u14 14) u78 78),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1755,(R Z5345 u90 90),Z1755,Z1755⟩,⟨Z2651,Z6618,Z2651,Z2651⟩,⟨Z3649,(R Z7254 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3876,(R Z7596 u28 28),(R u1 Z44 1)⟩,⟨Z974,(R (R (R Z4958 u14 14) u78 78) u91 91),Z974,Z974⟩,⟨(R u71 Z2016 71),Z5685,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2951 121),Z6806,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4102 u14 14) u78 78),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u120 Z1224 120),(R Z5063 u84 84),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u108 (R u107 Z2274 107) 108),Z5969,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3257,Z6906,Z3257,Z3257⟩⟩,⟨⟨(R Z519 u43 43),Z4464,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1638,(R Z5192 u84 84),Z1638,Z1638⟩,⟨(R u107 Z2446 107),(R Z6394 u116 116),(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3472,Z7145,Z3472,Z3472⟩⟩,⟨⟨Z794,(R Z4806 u91 91),Z794,Z794⟩,⟨(R Z1790 u43 43),(R Z5375 u90 90),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2674,Z6715,Z2674,Z2674⟩,⟨Z3710,(R Z7290 u116 116),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z3976 u14 14) u78 78),Z7672,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u93 Z1054 93),(R (R Z4991 u14 14) u78 78),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2083,(R Z5739 u117 117),Z2083,Z2083⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6829 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4142 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1364 u28 28),(R (R Z5092 u84 84) u91 91),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2310,Z6042,Z2310,Z2310⟩,⟨Z3318,Z6964,Z3318,Z3318⟩⟩,⟨⟨Z580,Z4531,Z580,Z580⟩,⟨(R u1 Z1666 1),Z5248,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2507,Z6451,Z2507,Z2507⟩,⟨Z3528,(R Z7192 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R u1 Z828 1),Z4881,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u108 (R u104 Z1855 104) 108),(R (R Z5413 u90 90) u117 117),(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨Z2744,Z6737,Z2744,Z2744⟩,⟨Z3759,Z7416,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3806,(R Z7499 u116 116),(R u1 Z16 1)⟩,⟨Z884,(R (R (R Z4922 u14 14) u78 78) u91 91),Z884,Z884⟩,⟨(R Z1945 u40 40),(R (R Z5495 u91 91) u117 117),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2842,Z6764,Z2842,Z2842⟩⟩,⟨⟨(R Z192 u84 84),(R (R Z4055 u14 14) u78 78),(R (R Z7757 u28 28) u116 116),(R Z192 u84 84)⟩,⟨Z1121,(R (R (R Z5017 u14 14) u78 78) u117 117),Z1121,Z1121⟩,⟨(R Z2157 u44 44),(R Z5784 u117 117),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),Z6862,(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4236,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R u93 Z1496 93) u125 125),(R Z5141 u84 84),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R u62 Z2354 62),(R Z6194 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3375,(R Z7043 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z710 7),Z4732,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1726,Z5297,Z1726,Z1726⟩,⟨(R Z2608 u116 116),(R Z6538 u28 28),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3610,(R Z7228 u28 28),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3858,(R Z7564 u116 116),(R u65 Z32 65)⟩,⟨Z932,(R (R (R Z4942 u14 14) u78 78) u90 90),Z932,Z932⟩,⟨Z1975,Z5641,Z1975,Z1975⟩,⟨(R u57 Z2938 57),Z6786,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4082 u14 14) u78 78),(R Z7842 u116 116),(R Z294 u78 78)⟩,⟨(R u7 Z1149 7),(R (R Z5046 u14 14) u78 78),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u108 (R u107 Z2223 107) 108),Z5845,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨(R u126 Z3205 126),(R Z6891 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z470,(R Z4322 u91 91),Z470,Z470⟩,⟨Z1589,(R Z5173 u84 84),Z1589,Z1589⟩,⟨Z2411,Z6322,Z2411,Z2411⟩,⟨Z3428,(R Z7097 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z748 71),(R Z4751 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1759,(R Z5353 u90 90),Z1759,Z1759⟩,⟨Z2657,Z6630,Z2657,Z2657⟩,⟨Z3663,(R Z7263 u116 116),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3880,(R Z7616 u116 116),(R u65 Z64 65)⟩,⟨Z982,(R (R (R (R Z4962 u14 14) u78 78) u91 91) u117 117),Z982,Z982⟩,⟨(R u71 Z2022 71),Z5696,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2956 121),Z6810,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4107 u14 14) u78 78) u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 Z1239 57),(R Z5071 u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 (R u107 Z2278 107) 108),Z5978,(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,⟨(R Z3261 u125 125),(R Z6915 u116 116),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R u107 Z532 107),Z4476,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1643,(R Z5197 u90 90),Z1643,Z1643⟩,⟨(R (R (R Z2475 u40 40) u44 44) u64 64),Z6406,(R (R (R Z2475 u40 40) u44 44) u64 64),(R (R (R Z2475 u40 40) u44 44) u64 64)⟩,⟨Z3503,(R Z7156 u116 116),Z3503,Z3503⟩⟩,⟨⟨(R Z806 u78 78),Z4828,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u107 Z1808 107),(R Z5381 u90 90),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2681,Z6719,Z2681,Z2681⟩,⟨Z3733,Z7346,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3990 u91 91),(R (R Z7695 u28 28) u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1079,(R (R Z4997 u14 14) u78 78),Z1079,Z1079⟩,⟨(R u57 Z2102 57),(R Z5748 u117 117),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3020 57),Z6833,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4152 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z5098 u84 84) u91 91) u117 117),(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨Z2319,(R Z6062 u28 28),Z2319,Z2319⟩,⟨Z3323,Z6984,Z3323,Z3323⟩⟩,⟨⟨(R u108 Z587 108),Z4567,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R u65 Z1692 65),Z5257,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2530,Z6462,Z2530,Z2530⟩,⟨Z3545,Z7199,Z3545,Z3545⟩⟩,⟨⟨(R u65 Z847 65),(R Z4899 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1871,(R Z5443 u91 91),Z1871,Z1871⟩,⟨(R u62 Z2780 62),Z6742,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3764,Z7437,Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3820,Z7514,(R u65 Z20 65)⟩,⟨Z909,(R (R Z4927 u14 14) u78 78),Z909,Z909⟩,⟨(R Z1950 u40 40),(R Z5594 u117 117),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R Z2850 u56 56),(R Z6769 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4061 u14 14) u78 78) u91 91),Z7797,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1126,(R (R Z5030 u14 14) u78 78),Z1126,Z1126⟩,⟨(R Z2162 u44 44),(R Z5819 u117 117),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6868,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u65 Z428 65),Z4252,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z5146 u84 84),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u62 Z2365 62),(R Z6226 u116 116),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3384,(R Z7051 u116 116),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4736 u14 14) u78 78) u91 91),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1741,(R Z5308 u117 117),Z1741,Z1741⟩,⟨Z2619,(R (R Z6562 u28 28) u116 116),Z2619,Z2619⟩,⟨Z3616,Z7240,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3862,Z7581,(R u1 Z36 1)⟩,⟨Z942,(R (R (R Z4947 u14 14) u78 78) u90 90),Z942,Z942⟩,⟨(R u7 Z1993 7),Z5658,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2942 57),Z6792,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4091 u14 14) u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1193,(R (R (R Z5052 u14 14) u78 78) u117 117),Z1193,Z1193⟩,⟨(R u107 Z2232 107),Z5856,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 Z3209 126),Z6895,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R Z4350 u91 91),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1614,(R (R Z5179 u84 84) u117 117),Z1614,Z1614⟩,⟨(R u107 Z2428 107),Z6354,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3443,(R Z7116 u116 116),Z3443,Z3443⟩⟩,⟨⟨Z758,(R Z4761 u84 84),Z758,Z758⟩,⟨Z1763,(R (R Z5359 u90 90) u117 117),Z1763,Z1763⟩,⟨(R Z2661 u116 116),Z6650,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3670,Z7271,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3895,Z7622,(R u65 Z68 65)⟩,⟨(R Z992 u28 28),(R (R Z4980 u14 14) u78 78),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u120 (R u104 Z2064 104) 120),Z5707,(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R u121 Z2963 121),(R Z6816 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4116 u14 14) u78 78),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z5076 u84 84) u90 90),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u108 Z2284 108),Z5994,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨(R u126 Z3293 126),(R Z6936 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z548,Z4494,Z548,Z548⟩,⟨Z1650,(R (R Z5204 u90 90) u117 117),Z1650,Z1650⟩,⟨(R u108 (R u104 Z2485 104) 108),(R Z6411 u28 28),(R u108 (R u104 Z2485 104) 108),(R u108 (R u104 Z2485 104) 108)⟩,⟨Z3512,(R Z7172 u116 116),Z3512,Z3512⟩⟩,⟨⟨(R Z810 u78 78),Z4841,(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1822,(R Z5398 u90 90),Z1822,Z1822⟩,⟨(R Z2691 u56 56),Z6724,(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3739,Z7370,Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z158,Z4010,Z7712,Z158⟩,⟨(R Z1097 u30 30),(R (R Z5002 u14 14) u78 78),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u121 Z2117 121),Z5766,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3033 57),(R Z6840 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4167 u84 84),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R (R Z1445 u84 84) u91 91),(R Z5121 u84 84),(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨Z2326,Z6078,Z2326,Z2326⟩,⟨Z3333,(R (R Z6999 u28 28) u116 116),Z3333,Z3333⟩⟩,⟨⟨(R u108 Z592 108),Z4650,(R u108 Z592 108),(R u108 Z592 108)⟩,⟨(R u65 Z1700 65),Z5266,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2547 121),(R Z6493 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3563,Z7204,Z3563,Z3563⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4908 u14 14) u78 78) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1897,(R Z5452 u91 91),Z1897,Z1897⟩,⟨(R u62 Z2792 62),Z6749,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3778,(R Z7446 u28 28),Z3778,Z3778⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3789,(R Z7466 u116 116),(R u1 Z5 1)⟩,⟨Z873,(R (R (R Z4914 u14 14) u78 78) u84 84),Z873,Z873⟩,⟨(R Z1921 u117 117),(R Z5468 u91 91),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u126 Z2816 126),Z6755,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z164,(R Z4034 u117 117),(R (R Z7739 u28 28) u116 116),Z164⟩,⟨Z1105,(R (R (R Z5008 u14 14) u78 78) u117 117),Z1105,Z1105⟩,⟨(R u121 Z2126 121),Z5773,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3055 121),Z6848,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4182 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u93 Z1479 93),(R Z5128 u84 84),(R u93 Z1479 93),(R u93 Z1479 93)⟩,⟨(R Z2342 u125 125),Z6138,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3352,(R Z7020 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R Z625 u29 29),(R Z4679 u117 117),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1712,Z5276,Z1712,Z1712⟩,⟨Z2581,Z6502,Z2581,Z2581⟩,⟨Z3570,Z7216,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3825,(R (R Z7529 u28 28) u116 116),(R u65 Z25 65)⟩,⟨(R Z915 u90 90),(R (R (R Z4933 u14 14) u78 78) u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1957,Z5611,Z1957,Z1957⟩,⟨(R u120 Z2908 120),Z6779,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4071 u14 14) u78 78),(R Z7817 u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1137 7),(R (R Z5037 u14 14) u78 78),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2180,Z5827,Z2180,Z2180⟩,⟨(R u62 Z3191 62),Z6884,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z443,(R Z4283 u90 90),Z443,Z443⟩,⟨Z1560,(R Z5156 u84 84),Z1560,Z1560⟩,⟨(R u126 Z2388 126),Z6262,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3412,Z7079,Z3412,Z3412⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4743 u14 14) u78 78),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1750,(R Z5340 u90 90),Z1750,Z1750⟩,⟨Z2635,(R Z6594 u116 116),Z2635,Z2635⟩,⟨Z3644,(R Z7248 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3873,(R Z7591 u28 28),(R u1 Z41 1)⟩,⟨(R (R Z969 u87 87) u91 91),(R (R (R Z4954 u14 14) u78 78) u91 91),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z5668 u117 117),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u57 Z2947 57),Z6799,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4098 u14 14) u78 78),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1208 u56 56),(R Z5060 u84 84),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨(R u108 (R u107 Z2271 107) 108),Z5954,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨(R Z3233 u64 64),Z6903,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z514,Z4446,Z514,Z514⟩,⟨Z1633,(R Z5186 u84 84),Z1633,Z1633⟩,⟨(R u107 Z2440 107),Z6374,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3469,(R (R Z7135 u28 28) u116 116),Z3469,Z3469⟩⟩,⟨⟨(R Z780 u14 14),Z4778,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R Z1787 u43 43),(R (R Z5369 u90 90) u117 117),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2668,(R Z6710 u116 116),Z2668,Z2668⟩,⟨Z3703,Z7280,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3947,Z7653,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1044 u29 29),(R (R (R Z4987 u14 14) u78 78) u117 117),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u120 (R u104 Z2075 104) 120),Z5730,(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6822,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4128 u84 84) u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1358,(R (R Z5082 u84 84) u90 90),Z1358,Z1358⟩,⟨Z2300,Z6030,Z2300,Z2300⟩,⟨(R u126 (R u120 Z3305 120) 126),Z6953,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u108 Z576 108),Z4508,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1658,(R Z5216 u91 91),Z1658,Z1658⟩,⟨(R u108 (R u104 Z2497 104) 108),Z6446,(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨Z3522,Z7189,Z3522,Z3522⟩⟩,⟨⟨(R u1 Z823 1),Z4857,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u108 Z1846 108),(R Z5406 u90 90),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2740,Z6733,Z2740,Z2740⟩,⟨Z3756,(R Z7409 u116 116),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3801,Z7490,(R u1 Z13 1)⟩,⟨Z879,(R (R (R Z4919 u14 14) u78 78) u84 84),Z879,Z879⟩,⟨Z1931,(R (R Z5484 u91 91) u117 117),Z1931,Z1931⟩,⟨Z2838,Z6761,Z2838,Z2838⟩⟩,⟨⟨Z189,(R (R (R Z4051 u14 14) u78 78) u84 84),(R Z7748 u28 28),Z189⟩,⟨Z1116,(R (R Z5014 u14 14) u78 78),Z1116,Z1116⟩,⟨Z2143,Z5778,Z2143,Z2143⟩,⟨(R (R Z3092 u44 44) u64 64),Z6857,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),Z4211,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u93 Z1487 93),(R Z5137 u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2347 u125 125),Z6179,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3359,Z7040,Z3359,Z3359⟩⟩,⟨⟨(R Z647 u78 78),Z4702,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1717,Z5291,Z1717,Z1717⟩,⟨Z2586,(R Z6526 u116 116),Z2586,Z2586⟩,⟨Z3579,(R Z7225 u116 116),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3837,Z7546,(R u65 Z29 65)⟩,⟨Z922,(R (R (R Z4939 u14 14) u78 78) u90 90),Z922,Z922⟩,⟨(R u104 Z1963 104),Z5616,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u120 (R u104 Z2920 104) 120),(R Z6783 u28 28),(R u120 (R u104 Z2920 104) 120),(R u120 (R u104 Z2920 104) 120)⟩⟩,⟨⟨Z270,(R (R Z4078 u14 14) u78 78),(R Z7830 u116 116),Z270⟩,⟨(R u7 Z1145 7),(R (R Z5042 u14 14) u78 78),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u108 (R u107 Z2220 107) 108),Z5838,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨(R u126 Z3202 126),Z6888,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4296 u90 90),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1579 u29 29),(R Z5170 u84 84),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2403,(R Z6310 u28 28),Z2403,Z2403⟩,⟨Z3424,Z7087,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4747 u14 14) u78 78) u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1756,(R Z5346 u90 90),Z1756,Z1756⟩,⟨Z2652,(R Z6621 u116 116),Z2652,Z2652⟩,⟨Z3651,(R (R Z7255 u28 28) u116 116),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3877,Z7605,(R u1 Z45 1)⟩,⟨Z976,(R (R (R Z4959 u14 14) u78 78) u91 91),Z976,Z976⟩,⟨(R u71 Z2018 71),(R Z5689 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2952 121),Z6807,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4103 u14 14) u78 78),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u120 Z1228 120),(R Z5066 u84 84),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u108 (R u107 Z2275 107) 108),Z5970,(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨(R Z3258 u125 125),(R Z6907 u28 28),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨Z520,Z4470,Z520,Z520⟩,⟨Z1639,(R (R Z5193 u90 90) u91 91),Z1639,Z1639⟩,⟨Z2451,(R Z6395 u116 116),Z2451,Z2451⟩,⟨Z3489,(R Z7150 u116 116),Z3489,Z3489⟩⟩,⟨⟨Z801,(R (R Z4809 u91 91) u117 117),Z801,Z801⟩,⟨(R Z1791 u43 43),(R Z5376 u90 90),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2675,Z6716,Z2675,Z2675⟩,⟨Z3712,(R Z7292 u116 116),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3978 u84 84),(R Z7676 u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1072 u87 87) u117 117),(R (R Z4992 u14 14) u78 78),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R u57 Z2089 57),Z5741,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6830,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4144 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1365 u28 28),(R (R Z5095 u84 84) u91 91),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2313,Z6046,Z2313,Z2313⟩,⟨Z3319,Z6965,Z3319,Z3319⟩⟩,⟨⟨(R u108 Z581 108),(R Z4539 u117 117),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R u1 Z1668 1),Z5252,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u57 Z2509 57),(R Z6454 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3531,Z7193,Z3531,Z3531⟩⟩,⟨⟨(R u65 Z840 65),Z4887,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u104 Z1857 104),(R (R Z5414 u90 90) u117 117),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2745,(R Z6738 u28 28),Z2745,Z2745⟩,⟨Z3760,(R Z7421 u116 116),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3808,Z7500,(R u1 Z17 1)⟩,⟨Z887,(R (R Z4924 u14 14) u78 78),Z887,Z887⟩,⟨(R Z1946 u40 40),(R Z5498 u91 91),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2843,Z6766,Z2843,Z2843⟩⟩,⟨⟨Z194,(R (R (R Z4058 u14 14) u78 78) u90 90),(R (R Z7768 u28 28) u116 116),Z194⟩,⟨Z1123,(R (R Z5019 u14 14) u78 78),Z1123,Z1123⟩,⟨(R Z2159 u44 44),(R Z5785 u117 117),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u108 Z3107 108),Z6863,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4239 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R u93 Z1497 93) u125 125),(R Z5142 u84 84),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R u62 Z2356 62),Z6202,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3376,Z7046,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4733 u14 14) u78 78) u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1729,(R Z5299 u117 117),Z1729,Z1729⟩,⟨Z2611,(R Z6542 u28 28),Z2611,Z2611⟩,⟨Z3611,Z7231,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3859,(R Z7566 u116 116),(R u65 Z33 65)⟩,⟨Z935,(R (R (R Z4944 u14 14) u78 78) u90 90),Z935,Z935⟩,⟨Z1977,Z5642,Z1977,Z1977⟩,⟨(R u57 Z2939 57),Z6787,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4083 u14 14) u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1182,(R (R (R Z5047 u14 14) u78 78) u117 117),Z1182,Z1182⟩,⟨(R u108 (R u107 Z2224 107) 108),(R Z5849 u117 117),(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨(R u126 Z3206 126),Z6892,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z481,(R Z4324 u91 91),Z481,Z481⟩,⟨(R u93 Z1595 93),(R (R Z5174 u84 84) u117 117),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2417,Z6338,Z2417,Z2417⟩,⟨Z3430,Z7100,Z3430,Z3430⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4752 u84 84) u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1760,(R Z5355 u90 90),Z1760,Z1760⟩,⟨Z2658,Z6642,Z2658,Z2658⟩,⟨Z3665,Z7265,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3881,Z7617,(R u65 Z65 65)⟩,⟨Z983,(R (R (R Z4964 u14 14) u78 78) u91 91),Z983,Z983⟩,⟨(R u71 Z2023 71),Z5700,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2957 121),Z6811,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4108 u14 14) u78 78) u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u57 Z1244 57),(R Z5072 u84 84),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u108 Z2280 108),Z5982,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R Z3263 u125 125),Z6926,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R Z540 u91 91),Z4486,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1644,(R Z5201 u90 90),Z1644,Z1644⟩,⟨(R (R Z2477 u44 44) u64 64),Z6407,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3505,Z7157,Z3505,Z3505⟩⟩,⟨⟨(R Z807 u78 78),Z4831,(R Z807 u78 78),(R Z807 u78 78)⟩,⟨Z1814,(R Z5390 u90 90),Z1814,Z1814⟩,⟨Z2682,Z6720,Z2682,Z2682⟩,⟨Z3735,Z7352,Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z141,Z3998,(R Z7696 u28 28),Z141⟩,⟨Z1082,(R (R (R Z4998 u14 14) u78 78) u117 117),Z1082,Z1082⟩,⟨(R Z2105 u43 43),Z5752,(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R u57 Z3022 57),Z6836,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4160 u84 84),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R Z5100 u84 84) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2320,Z6066,Z2320,Z2320⟩,⟨Z3325,Z6985,Z3325,Z3325⟩⟩,⟨⟨(R u108 Z588 108),Z4570,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R u65 Z1694 65),Z5258,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2535 121),Z6466,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3546,(R Z7200 u116 116),Z3546,Z3546⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4904 u14 14) u78 78) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1879,(R Z5444 u91 91),Z1879,Z1879⟩,⟨(R u62 Z2781 62),Z6745,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3765,(R Z7442 u116 116),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3821,Z7515,(R u65 Z21 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z4929 u14 14) u78 78),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u104 Z1951 104),Z5596,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u120 Z2856 120),Z6770,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4062 u14 14) u78 78) u91 91),Z7800,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1127,(R (R (R Z5032 u14 14) u78 78) u117 117),Z1127,Z1127⟩,⟨(R u108 Z2164 108),Z5821,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6871,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4266 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z5150 u84 84),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u126 Z2377 126),Z6239,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3385,Z7069,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4738 u14 14) u78 78),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1743,(R Z5309 u117 117),Z1743,Z1743⟩,⟨Z2620,(R Z6567 u28 28),Z2620,Z2620⟩,⟨Z3619,Z7241,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3863,(R Z7586 u116 116),(R u1 Z37 1)⟩,⟨Z943,(R (R (R (R Z4948 u14 14) u78 78) u90 90) u117 117),Z943,Z943⟩,⟨(R u7 Z1995 7),(R Z5659 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2943 57),Z6793,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4092 u14 14) u78 78),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1196,(R (R (R Z5053 u14 14) u78 78) u117 117),Z1196,Z1196⟩,⟨(R u107 Z2233 107),(R Z5858 u117 117),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 (R Z3210 u125 125) 126),Z6898,(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨(R Z490 u90 90),(R Z4352 u91 91),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5181 u84 84),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2430,(R Z6362 u28 28),Z2430,Z2430⟩,⟨Z3445,Z7120,Z3445,Z3445⟩⟩,⟨⟨Z768,(R Z4762 u84 84),Z768,Z768⟩,⟨Z1764,(R Z5362 u90 90),Z1764,Z1764⟩,⟨(R Z2662 u116 116),Z6662,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3671,Z7272,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z3899 u14 14) u78 78),(R Z7633 u28 28),(R u65 Z69 65)⟩,⟨(R Z995 u28 28),(R (R Z4981 u14 14) u78 78),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R u120 (R u104 Z2068 104) 120),Z5711,(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6817,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4119 u14 14) u78 78),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5077 u84 84) u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u108 Z2287 108),Z5998,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u126 Z3294 126),Z6939,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z551,Z4496,Z551,Z551⟩,⟨Z1652,(R Z5206 u90 90),Z1652,Z1652⟩,⟨(R u108 Z2487 108),Z6418,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3515,Z7173,Z3515,Z3515⟩⟩,⟨⟨Z811,Z4842,Z811,Z811⟩,⟨Z1828,(R Z5401 u90 90),Z1828,Z1828⟩,⟨(R Z2692 u56 56),Z6725,(R Z2692 u56 56),(R Z2692 u56 56)⟩,⟨Z3750,Z7377,Z3750,Z3750⟩⟩⟩,⟨⟨⟨Z159,Z4018,(R Z7716 u116 116),Z159⟩,⟨(R Z1098 u30 30),(R (R Z5004 u14 14) u78 78),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u121 Z2119 121),Z5767,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3043 u43 43),(R Z6841 u28 28),(R Z3043 u43 43),(R Z3043 u43 43)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4170 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5122 u84 84),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2330,Z6090,Z2330,Z2330⟩,⟨Z3337,Z7002,Z3337,Z3337⟩⟩,⟨⟨Z593,Z4654,Z593,Z593⟩,⟨(R u65 Z1701 65),Z5267,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2548 121),(R Z6494 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3564,(R Z7205 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z4909 u14 14) u78 78) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1899,(R Z5453 u91 91),Z1899,Z1899⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6750,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3780,(R Z7447 u28 28),Z3780,Z3780⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3791,Z7468,(R u1 Z6 1)⟩,⟨Z875,(R (R (R Z4915 u14 14) u78 78) u84 84),Z875,Z875⟩,⟨(R Z1922 u117 117),(R (R Z5469 u91 91) u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u126 Z2818 126),Z6756,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z165,Z4042,(R Z7741 u28 28),Z165⟩,⟨Z1108,(R (R Z5010 u14 14) u78 78),Z1108,Z1108⟩,⟨(R u121 Z2128 121),Z5774,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z6850,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4184 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u93 Z1481 93),(R Z5132 u84 84),(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨(R Z2344 u125 125),Z6139,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3353,Z7021,Z3353,Z3353⟩⟩,⟨⟨(R u93 Z637 93),Z4688,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1713,Z5285,Z1713,Z1713⟩,⟨Z2582,Z6506,Z2582,Z2582⟩,⟨Z3572,(R Z7217 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3830,Z7532,(R u65 Z26 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z4935 u14 14) u78 78),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1959,Z5612,Z1959,Z1959⟩,⟨(R u120 (R u104 Z2912 104) 120),Z6780,(R u120 (R u104 Z2912 104) 120),(R u120 (R u104 Z2912 104) 120)⟩⟩,⟨⟨Z247,(R (R Z4074 u14 14) u78 78),Z7820,Z247⟩,⟨(R u7 Z1139 7),(R (R (R Z5038 u14 14) u78 78) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2187,(R Z5833 u117 117),Z2187,Z2187⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6885,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z450,(R Z4286 u90 90),Z450,Z450⟩,⟨Z1571,(R Z5165 u84 84),Z1571,Z1571⟩,⟨(R u126 Z2391 126),Z6294,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3413,(R Z7080 u116 116),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4744 u14 14) u78 78),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1752,(R Z5342 u90 90),Z1752,Z1752⟩,⟨Z2636,Z6602,Z2636,Z2636⟩,⟨Z3645,(R Z7249 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3874,(R Z7594 u28 28),(R u1 Z42 1)⟩,⟨Z971,(R (R (R Z4955 u14 14) u78 78) u91 91),Z971,Z971⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5670,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u57 Z2948 57),Z6800,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4099 u14 14) u78 78),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1222,(R Z5061 u84 84),Z1222,Z1222⟩,⟨(R u108 (R u107 Z2272 107) 108),Z5958,(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,⟨(R Z3234 u64 64),Z6904,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z515 u43 43),Z4450,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1634,(R (R Z5188 u84 84) u117 117),Z1634,Z1634⟩,⟨Z2441,Z6378,Z2441,Z2441⟩,⟨Z3470,Z7142,Z3470,Z3470⟩⟩,⟨⟨Z783,(R Z4793 u90 90),Z783,Z783⟩,⟨Z1788,(R Z5371 u90 90),Z1788,Z1788⟩,⟨Z2669,Z6713,Z2669,Z2669⟩,⟨Z3707,(R Z7281 u116 116),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3974 u14 14) u78 78),(R Z7665 u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1046,(R (R Z4989 u14 14) u78 78),Z1046,Z1046⟩,⟨(R u120 (R u104 Z2076 104) 120),Z5732,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6823,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4130 u84 84) u91 91),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1362 u28 28),(R (R Z5086 u84 84) u90 90),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2304,Z6034,Z2304,Z2304⟩,⟨(R u126 Z3306 126),(R Z6957 u116 116),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z578,Z4514,Z578,Z578⟩,⟨Z1659,Z5236,Z1659,Z1659⟩,⟨(R u108 (R u104 Z2498 104) 108),Z6447,(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨Z3524,Z7190,Z3524,Z3524⟩⟩,⟨⟨(R u1 Z825 1),Z4867,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u108 (R u104 Z1849 104) 108),(R Z5407 u90 90),(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨Z2741,Z6734,Z2741,Z2741⟩,⟨Z3757,Z7412,Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3803,(R Z7491 u28 28),(R u1 Z14 1)⟩,⟨Z881,(R (R (R Z4920 u14 14) u78 78) u84 84),Z881,Z881⟩,⟨Z1933,(R Z5488 u91 91),Z1933,Z1933⟩,⟨Z2839,(R Z6762 u116 116),Z2839,Z2839⟩⟩,⟨⟨(R Z190 u84 84),(R (R (R Z4052 u14 14) u78 78) u84 84),(R (R Z7752 u28 28) u116 116),(R Z190 u84 84)⟩,⟨Z1118,(R (R Z5015 u14 14) u78 78),Z1118,Z1118⟩,⟨Z2145,(R Z5779 u117 117),Z2145,Z2145⟩,⟨(R (R Z3093 u28 28) u64 64),Z6860,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),Z4231,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u93 Z1490 93),(R Z5138 u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2348,Z6187,Z2348,Z2348⟩,⟨Z3372,Z7041,Z3372,Z3372⟩⟩,⟨⟨Z705,Z4704,Z705,Z705⟩,⟨Z1723,Z5292,Z1723,Z1723⟩,⟨Z2596,Z6531,Z2596,Z2596⟩,⟨Z3606,Z7226,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3850,(R Z7550 u116 116),(R u65 Z30 65)⟩,⟨Z926,(R (R (R Z4940 u14 14) u78 78) u90 90),Z926,Z926⟩,⟨(R u104 Z1965 104),Z5638,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u120 (R u104 Z2924 104) 120),Z6784,(R u120 (R u104 Z2924 104) 120),(R u120 (R u104 Z2924 104) 120)⟩⟩,⟨⟨Z289,(R (R Z4079 u14 14) u78 78),Z7831,Z289⟩,⟨(R u7 Z1146 7),(R (R (R Z5043 u14 14) u78 78) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u108 (R u107 Z2221 107) 108),(R Z5839 u117 117),(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨(R u126 Z3203 126),Z6889,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4308 u90 90),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u93 Z1582 93),(R Z5171 u84 84),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2404,(R Z6311 u28 28),Z2404,Z2404⟩,⟨Z3425,(R Z7093 u116 116),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4749 u14 14) u78 78),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1757,(R Z5347 u90 90),Z1757,Z1757⟩,⟨Z2655,(R Z6622 u116 116),Z2655,Z2655⟩,⟨Z3656,Z7257,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3878,(R Z7610 u116 116),(R u65 Z62 65)⟩,⟨Z977,(R (R (R Z4960 u14 14) u78 78) u91 91),Z977,Z977⟩,⟨(R u71 Z2019 71),Z5693,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2953 121),(R Z6808 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4104 u14 14) u78 78),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1229 u84 84) u87 87),(R Z5067 u84 84),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R u108 (R u107 Z2276 107) 108),Z5971,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨(R Z3259 u125 125),Z6910,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u107 Z523 107),Z4472,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1640,(R Z5195 u90 90),Z1640,Z1640⟩,⟨Z2454,Z6398,Z2454,Z2454⟩,⟨Z3498,Z7152,Z3498,Z3498⟩⟩,⟨⟨Z803,(R Z4811 u91 91),Z803,Z803⟩,⟨(R u107 Z1799 107),(R Z5377 u90 90),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2676,Z6717,Z2676,Z2676⟩,⟨Z3713,(R Z7322 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3980 u84 84),(R Z7690 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1076,(R (R Z4995 u14 14) u78 78),Z1076,Z1076⟩,⟨(R u57 Z2091 57),Z5742,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3018,Z6831,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z361 71),(R Z4148 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1366 u28 28),(R (R Z5096 u84 84) u91 91),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2316,Z6054,Z2316,Z2316⟩,⟨Z3321,(R Z6969 u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u108 Z582 108),Z4562,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R u1 Z1672 1),Z5253,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2512 57),(R Z6455 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3533,Z7194,Z3533,Z3533⟩⟩,⟨⟨(R u65 Z843 65),Z4888,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u108 Z1859 108),(R Z5441 u91 91),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2772,Z6740,Z2772,Z2772⟩,⟨Z3762,Z7427,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3809,(R Z7510 u116 116),(R u1 Z18 1)⟩,⟨Z888,(R (R Z4925 u14 14) u78 78),Z888,Z888⟩,⟨(R Z1948 u40 40),(R (R Z5505 u91 91) u117 117),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R Z2848 u56 56),Z6767,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4059 u14 14) u78 78) u90 90),(R Z7774 u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1124,(R (R Z5020 u14 14) u78 78),Z1124,Z1124⟩,⟨(R Z2160 u44 44),Z5788,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u108 Z3116 108),Z6866,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4240 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R u93 Z1498 93) u125 125),(R Z5143 u84 84),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R u62 Z2360 62),Z6206,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3378,Z7047,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4734 u14 14) u78 78),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1734,Z5301,Z1734,Z1734⟩,⟨(R Z2612 u116 116),(R Z6546 u28 28),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3613,Z7232,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3860,(R Z7568 u28 28),(R u65 Z34 65)⟩,⟨Z938,(R (R (R Z4945 u14 14) u78 78) u90 90),Z938,Z938⟩,⟨(R u7 Z1990 7),Z5653,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2940 57),Z6790,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z296,(R (R Z4084 u14 14) u78 78),Z296,Z296⟩,⟨Z1184,(R (R Z5049 u14 14) u78 78),Z1184,Z1184⟩,⟨(R u108 (R u107 Z2225 107) 108),Z5852,(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨(R u126 Z3207 126),Z6893,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4339 u91 91),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R (R Z1604 u87 87) u91 91),(R Z5176 u84 84),(R (R Z1604 u87 87) u91 91),(R (R Z1604 u87 87) u91 91)⟩,⟨(R Z2423 u43 43),(R Z6342 u116 116),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3437,Z7104,Z3437,Z3437⟩⟩,⟨⟨(R u71 Z751 71),(R Z4756 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1761,(R Z5357 u90 90),Z1761,Z1761⟩,⟨Z2659,(R Z6645 u116 116),Z2659,Z2659⟩,⟨Z3666,Z7266,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3882,Z7620,(R u65 Z66 65)⟩,⟨Z986,(R (R (R Z4965 u14 14) u78 78) u91 91),Z986,Z986⟩,⟨(R u120 (R u104 Z2059 104) 120),(R Z5703 u117 117),(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,⟨(R u121 Z2961 121),Z6812,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4114 u14 14) u78 78),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u57 Z1245 57),(R (R (R Z5073 u84 84) u90 90) u91 91),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u108 Z2281 108),Z5986,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R u126 Z3291 126),(R Z6930 u116 116),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z546,Z4488,Z546,Z546⟩,⟨Z1646,(R Z5202 u90 90),Z1646,Z1646⟩,⟨(R (R (R Z2479 u40 40) u44 44) u64 64),(R Z6409 u28 28),(R (R (R Z2479 u40 40) u44 44) u64 64),(R (R (R Z2479 u40 40) u44 44) u64 64)⟩,⟨Z3506,(R Z7161 u116 116),Z3506,Z3506⟩⟩,⟨⟨(R Z808 u78 78),Z4838,(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1818,(R Z5395 u90 90),Z1818,Z1818⟩,⟨Z2686,(R Z6721 u28 28),Z2686,Z2686⟩,⟨Z3737,(R Z7355 u28 28),Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z156,Z4002,Z7706,Z156⟩,⟨Z1088,(R (R Z5000 u14 14) u78 78),Z1088,Z1088⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5762,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u57 Z3029 57),(R Z6837 u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4162 u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1443 u90 90) u91 91),(R (R Z5101 u84 84) u91 91),(R (R Z1443 u90 90) u91 91),(R (R Z1443 u90 90) u91 91)⟩,⟨Z2323,Z6070,Z2323,Z2323⟩,⟨Z3326,(R Z6990 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u108 Z590 108),(R Z4574 u117 117),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R u65 Z1695 65),Z5262,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2541 121),Z6470,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3547,Z7202,Z3547,Z3547⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R (R Z4905 u14 14) u78 78) u84 84) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1893,(R Z5449 u91 91),Z1893,Z1893⟩,⟨(R u62 Z2789 62),(R Z6746 u116 116),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3775,(R Z7444 u28 28),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3822,Z7516,(R u65 Z22 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z4930 u14 14) u78 78),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u104 Z1952 104),Z5602,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u120 Z2857 120),Z6773,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4063 u14 14) u78 78) u91 91),Z7802,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1128,(R (R Z5034 u14 14) u78 78),Z1128,Z1128⟩,⟨(R u108 Z2173 108),Z5822,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6872 u116 116),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4268 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u126 Z1541 126),(R Z5151 u84 84),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2380 126),Z6247,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3386,(R Z7072 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4739 u14 14) u78 78),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1744,(R (R Z5315 u90 90) u91 91),Z1744,Z1744⟩,⟨Z2623,Z6570,Z2623,Z2623⟩,⟨Z3620,Z7242,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3864,(R Z7588 u28 28),(R u1 Z38 1)⟩,⟨(R (R (R Z964 u84 84) u87 87) u91 91),(R (R (R Z4950 u14 14) u78 78) u90 90),(R (R (R Z964 u84 84) u87 87) u91 91),(R (R (R Z964 u84 84) u87 87) u91 91)⟩,⟨(R u7 Z1996 7),Z5661,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2944 57),Z6794,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4094 u14 14) u78 78),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1203,(R (R Z5056 u14 14) u78 78),Z1203,Z1203⟩,⟨(R u107 Z2241 107),(R Z5859 u117 117),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3211,(R Z6899 u116 116),Z3211,Z3211⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z4364 u91 91),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5182 u84 84),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2433 107),(R Z6363 u28 28),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3446,Z7121,Z3446,Z3446⟩⟩,⟨⟨Z777,(R Z4763 u84 84),Z777,Z777⟩,⟨Z1765,(R Z5363 u90 90),Z1765,Z1765⟩,⟨(R Z2663 u116 116),(R Z6666 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3672,Z7275,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3903 u84 84),(R Z7641 u116 116),(R u65 Z70 65)⟩,⟨(R Z996 u28 28),(R (R Z4984 u14 14) u78 78),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u120 (R u104 Z2070 104) 120),(R Z5713 u117 117),(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨Z2965,Z6818,Z2965,Z2965⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z4123 u84 84),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5078 u84 84) u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u108 Z2288 108),Z6002,(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z6944 u116 116),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨Z557,(R Z4498 u117 117),Z557,Z557⟩,⟨Z1654,(R Z5207 u90 90),Z1654,Z1654⟩,⟨(R u104 Z2489 104),Z6422,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3517,Z7177,Z3517,Z3517⟩⟩,⟨⟨(R u1 Z814 1),Z4843,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1834,(R Z5402 u90 90),Z1834,Z1834⟩,⟨Z2722,Z6728,Z2722,Z2722⟩,⟨Z3752,Z7398,Z3752,Z3752⟩⟩⟩,⟨⟨⟨Z161,Z4022,Z7717,Z161⟩,⟨(R Z1101 u30 30),(R (R Z5005 u14 14) u78 78),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5768,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 Z3045 121),(R Z6842 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4172 u84 84),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u93 Z1474 93),(R Z5125 u84 84),(R u93 Z1474 93),(R u93 Z1474 93)⟩,⟨Z2332,(R Z6094 u116 116),Z2332,Z2332⟩,⟨Z3339,Z7009,Z3339,Z3339⟩⟩,⟨⟨Z599,Z4666,Z599,Z599⟩,⟨(R u65 Z1703 65),Z5271,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2560,(R Z6495 u28 28),Z2560,Z2560⟩,⟨Z3566,Z7208,Z3566,Z3566⟩⟩,⟨⟨Z864,(R (R (R Z4910 u14 14) u78 78) u84 84),Z864,Z864⟩,⟨Z1902,(R Z5458 u91 91),Z1902,Z1902⟩,⟨(R u126 (R u120 Z2812 120) 126),Z6751,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,⟨Z3782,(R Z7450 u28 28),Z3782,Z3782⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3799,(R Z7472 u116 116),(R u1 Z7 1)⟩,⟨Z877,(R (R (R Z4916 u14 14) u78 78) u84 84),Z877,Z877⟩,⟨(R Z1923 u117 117),(R Z5471 u91 91),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2825,Z6757,Z2825,Z2825⟩⟩,⟨⟨Z166,Z4046,(R (R Z7746 u28 28) u116 116),Z166⟩,⟨Z1113,(R (R Z5011 u14 14) u78 78),Z1113,Z1113⟩,⟨Z2136,(R Z5775 u117 117),Z2136,Z2136⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6853,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4188 u84 84),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u93 Z1484 93),(R Z5133 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2345 u125 125),(R Z6162 u116 116),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3355,(R Z7025 u116 116),Z3355,Z3355⟩⟩,⟨⟨(R u93 Z641 93),(R Z4694 u117 117),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1714,Z5286,Z1714,Z1714⟩,⟨Z2584,Z6507,Z2584,Z2584⟩,⟨Z3574,Z7220,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3833,(R Z7537 u116 116),(R u65 Z27 65)⟩,⟨Z918,(R (R Z4936 u14 14) u78 78),Z918,Z918⟩,⟨(R u104 Z1961 104),(R Z5613 u117 117),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u120 Z2913 120),Z6781,(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R Z268 u14 14),(R (R Z4075 u14 14) u78 78),(R Z7821 u116 116),(R Z268 u14 14)⟩,⟨(R u7 Z1141 7),(R (R Z5040 u14 14) u78 78),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u108 (R u107 Z2217 107) 108),(R Z5834 u117 117),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨(R u126 Z3200 126),Z6886,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z456,(R Z4288 u90 90),Z456,Z456⟩,⟨(R Z1574 u29 29),(R Z5167 u84 84),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R Z2396 u78 78),Z6306,(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3415,Z7082,Z3415,Z3415⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4745 u14 14) u78 78),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1754,(R Z5344 u90 90),Z1754,Z1754⟩,⟨Z2638,Z6606,Z2638,Z2638⟩,⟨Z3647,(R Z7250 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3875,(R (R Z7595 u28 28) u116 116),(R u1 Z43 1)⟩,⟨Z973,(R (R (R Z4956 u14 14) u78 78) u91 91),Z973,Z973⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z5683 u117 117),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u121 Z2949 121),(R Z6804 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4100 u14 14) u78 78),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u120 Z1223 120),(R Z5062 u84 84),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u108 (R u107 Z2273 107) 108),Z5962,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨Z3255,Z6905,Z3255,Z3255⟩⟩,⟨⟨(R Z518 u43 43),Z4452,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1637,(R (R Z5189 u84 84) u117 117),Z1637,Z1637⟩,⟨(R u107 Z2444 107),Z6390,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3471,(R Z7143 u116 116),Z3471,Z3471⟩⟩,⟨⟨Z790,(R Z4798 u90 90),Z790,Z790⟩,⟨(R Z1789 u43 43),(R Z5372 u90 90),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2670,Z6714,Z2670,Z2670⟩,⟨Z3708,Z7282,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3975 u14 14) u78 78),Z7667,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1049 u29 29),(R (R Z4990 u14 14) u78 78),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u104 Z2078 104),Z5736,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6826,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4131 u84 84) u91 91),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1363 u28 28),(R (R Z5087 u84 84) u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2306,Z6038,Z2306,Z2306⟩,⟨Z3317,(R Z6961 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u108 Z579 108),Z4530,(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R u1 Z1663 1),Z5241,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u104 Z2500 104),Z6450,(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z3527,Z7191,Z3527,Z3527⟩⟩,⟨⟨(R u1 Z827 1),Z4877,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u104 Z1851 104),(R (R Z5408 u90 90) u117 117),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2743,Z6735,Z2743,Z2743⟩,⟨Z3758,(R Z7413 u28 28),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3805,Z7494,(R u1 Z15 1)⟩,⟨Z882,(R (R (R Z4921 u14 14) u78 78) u90 90),Z882,Z882⟩,⟨Z1934,(R Z5492 u91 91),Z1934,Z1934⟩,⟨Z2840,Z6763,Z2840,Z2840⟩⟩,⟨⟨(R Z191 u84 84),(R (R Z4053 u14 14) u78 78),(R Z7753 u28 28),(R Z191 u84 84)⟩,⟨Z1119,(R (R Z5016 u14 14) u78 78),Z1119,Z1119⟩,⟨Z2154,Z5782,Z2154,Z2154⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z6861 u116 116),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),Z4232,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R u93 Z1495 93) u125 125),(R Z5140 u84 84),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨(R u62 Z2351 62),Z6191,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3373,Z7042,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z707 7),(R Z4716 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1724,Z5296,Z1724,Z1724⟩,⟨(R Z2607 u116 116),(R Z6534 u28 28),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3609,Z7227,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3854,Z7551,(R u65 Z31 65)⟩,⟨Z928,(R (R (R Z4941 u14 14) u78 78) u90 90),Z928,Z928⟩,⟨(R u104 Z1966 104),(R Z5639 u117 117),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u120 (R Z2926 u116 116) 120),Z6785,(R u120 (R Z2926 u116 116) 120),(R u120 (R Z2926 u116 116) 120)⟩⟩,⟨⟨Z292,(R (R Z4080 u14 14) u78 78),(R Z7832 u116 116),Z292⟩,⟨(R u7 Z1148 7),(R (R Z5045 u14 14) u78 78),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u108 (R u107 Z2222 107) 108),Z5841,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨(R u126 Z3204 126),Z6890,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z466 u14 14),(R Z4311 u90 90),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u93 Z1583 93),(R Z5172 u84 84),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2409,Z6318,Z2409,Z2409⟩,⟨Z3427,Z7096,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4750 u14 14) u78 78),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1758,(R Z5352 u90 90),Z1758,Z1758⟩,⟨Z2656,Z6626,Z2656,Z2656⟩,⟨Z3661,Z7262,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3879,Z7612,(R u65 Z63 65)⟩,⟨Z980,(R (R (R Z4961 u14 14) u78 78) u91 91),Z980,Z980⟩,⟨(R u71 Z2021 71),(R Z5694 u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2955 121),Z6809,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4106 u14 14) u78 78) u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1235,(R (R Z5069 u84 84) u117 117),Z1235,Z1235⟩,⟨(R u108 (R u107 Z2277 107) 108),Z5974,(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,⟨(R Z3260 u125 125),Z6911,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u107 Z526 107),Z4474,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1641,(R Z5196 u90 90),Z1641,Z1641⟩,⟨Z2458,Z6402,Z2458,Z2458⟩,⟨Z3501,Z7155,Z3501,Z3501⟩⟩,⟨⟨(R Z805 u78 78),(R Z4812 u91 91),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨(R u107 Z1805 107),(R (R Z5378 u90 90) u117 117),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2680,Z6718,Z2680,Z2680⟩,⟨Z3715,Z7332,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3982,(R Z7691 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1077,(R (R Z4996 u14 14) u78 78),Z1077,Z1077⟩,⟨(R u57 Z2100 57),Z5746,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3019 57),Z6832,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4150 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1439,(R (R Z5097 u84 84) u91 91),Z1439,Z1439⟩,⟨Z2318,Z6058,Z2318,Z2318⟩,⟨Z3322,(R Z6980 u116 116),Z3322,Z3322⟩⟩,⟨⟨(R u108 Z585 108),Z4566,(R u108 Z585 108),(R u108 Z585 108)⟩,⟨(R u65 Z1689 65),(R Z5254 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2518 57),Z6459,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3534,Z7195,Z3534,Z3534⟩⟩,⟨⟨(R u65 Z845 65),Z4892,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u108 (R u104 Z1862 104) 108),(R Z5442 u91 91),(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨(R u62 Z2777 62),Z6741,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3763,(R Z7434 u28 28),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3818,(R Z7512 u28 28),(R u65 Z19 65)⟩,⟨Z897,(R (R Z4926 u14 14) u78 78),Z897,Z897⟩,⟨Z1949,Z5593,Z1949,Z1949⟩,⟨(R Z2849 u56 56),Z6768,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4060 u14 14) u78 78) u90 90),Z7776,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1125,(R (R Z5029 u14 14) u78 78),Z1125,Z1125⟩,⟨Z2161,Z5817,Z2161,Z2161⟩,⟨(R Z3119 u116 116),(R Z6867 u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u65 Z427 65),Z4248,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5144 u84 84) u117 117),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u62 Z2362 62),Z6222,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3382,Z7050,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4735 u14 14) u78 78) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1735,Z5302,Z1735,Z1735⟩,⟨Z2613,(R Z6558 u28 28),Z2613,Z2613⟩,⟨Z3615,(R Z7238 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z35,Z3861,(R Z7578 u28 28),Z35⟩,⟨Z940,(R (R (R Z4946 u14 14) u78 78) u90 90),Z940,Z940⟩,⟨(R u7 Z1992 7),Z5657,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2941 57),(R Z6791 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4090 u14 14) u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1187,(R (R Z5050 u14 14) u78 78),Z1187,Z1187⟩,⟨(R u107 Z2226 107),Z5855,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 Z3208 126),Z6894,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4347 u91 91),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1606,(R Z5178 u84 84),Z1606,Z1606⟩,⟨(R Z2427 u43 43),Z6350,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3441,(R Z7105 u116 116),Z3441,Z3441⟩⟩,⟨⟨Z754,(R Z4760 u84 84),Z754,Z754⟩,⟨Z1762,(R Z5358 u90 90),Z1762,Z1762⟩,⟨(R Z2660 u116 116),(R Z6646 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3668,(R Z7270 u116 116),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3885,(R Z7621 u116 116),(R u65 Z67 65)⟩,⟨Z989,(R (R Z4979 u14 14) u78 78),Z989,Z989⟩,⟨(R u120 (R u104 Z2062 104) 120),(R Z5704 u117 117),(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R u121 Z2962 121),Z6815,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4115 u14 14) u78 78),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R Z5075 u84 84) u90 90),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u108 Z2283 108),(R Z5990 u28 28),(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨(R u126 (R u120 Z3292 120) 126),Z6935,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨Z547,Z4490,Z547,Z547⟩,⟨Z1649,(R Z5203 u90 90),Z1649,Z1649⟩,⟨(R (R (R Z2480 u40 40) u44 44) u64 64),(R Z6410 u28 28),(R (R (R Z2480 u40 40) u44 44) u64 64),(R (R (R Z2480 u40 40) u44 44) u64 64)⟩,⟨Z3510,(R Z7170 u116 116),Z3510,Z3510⟩⟩,⟨⟨Z809,Z4839,Z809,Z809⟩,⟨Z1821,(R Z5397 u90 90),Z1821,Z1821⟩,⟨(R Z2689 u56 56),Z6723,(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3738,Z7367,Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z157,Z4004,(R Z7710 u116 116),Z157⟩,⟨Z1089,(R (R Z5001 u14 14) u78 78),Z1089,Z1089⟩,⟨(R u121 Z2115 121),Z5763,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3031 57),(R Z6839 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4166 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R Z5117 u84 84),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨Z2325,Z6074,Z2325,Z2325⟩,⟨Z3331,(R Z6994 u28 28),Z3331,Z3331⟩⟩,⟨⟨(R u108 Z591 108),(R Z4575 u117 117),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨(R u65 Z1698 65),(R Z5264 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2542 121),(R Z6486 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3550,Z7203,Z3550,Z3550⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R (R Z4906 u14 14) u78 78) u84 84) u91 91),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1894,(R (R Z5450 u91 91) u117 117),Z1894,Z1894⟩,⟨(R u62 Z2790 62),Z6748,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3776,(R Z7445 u28 28),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3823,(R Z7520 u116 116),(R u65 Z23 65)⟩,⟨(R Z913 u84 84),(R (R Z4931 u14 14) u78 78),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u104 Z1953 104),Z5609,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u120 Z2859 120),Z6776,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4064 u14 14) u78 78) u91 91),(R Z7806 u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1132 7),(R (R Z5035 u14 14) u78 78),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u108 Z2175 108),(R Z5824 u117 117),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u62 Z3181 62),(R Z6881 u116 116),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z436,(R Z4274 u90 90),Z436,Z436⟩,⟨Z1553,(R Z5152 u84 84),Z1553,Z1553⟩,⟨(R u126 Z2382 126),Z6251,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3388,Z7075,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4740 u14 14) u78 78),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1746,(R (R Z5321 u90 90) u91 91),Z1746,Z1746⟩,⟨Z2630,Z6574,Z2630,Z2630⟩,⟨Z3633,(R Z7246 u116 116),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3866,(R Z7589 u28 28),(R u1 Z39 1)⟩,⟨(R (R Z966 u84 84) u87 87),(R (R (R Z4951 u14 14) u78 78) u90 90),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u7 Z1997 7),Z5665,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2945 57),Z6795,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4095 u14 14) u78 78),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1205 u56 56),(R (R Z5057 u84 84) u90 90),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u108 (R u107 Z2269 107) 108),Z5923,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3231,Z6900,Z3231,Z3231⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z4367 u91 91),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5183 u84 84) u117 117),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u107 Z2438 107),Z6367,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3447,(R Z7126 u116 116),Z3447,Z3447⟩⟩,⟨⟨Z778,(R Z4768 u90 90),Z778,Z778⟩,⟨Z1768,(R Z5366 u90 90),Z1768,Z1768⟩,⟨(R Z2664 u116 116),Z6670,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3675,(R Z7276 u116 116),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3931,(R Z7645 u28 28),(R u65 Z71 65)⟩,⟨Z1023,(R (R Z4985 u14 14) u78 78),Z1023,Z1023⟩,⟨(R u120 (R u104 Z2072 104) 120),Z5715,(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6819 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z334,(R Z4124 u84 84),Z334,Z334⟩,⟨(R Z1312 u28 28),(R (R Z5080 u84 84) u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u108 Z2294 108),Z6018,(R u108 Z2294 108),(R u108 Z2294 108)⟩,⟨(R u126 Z3303 126),Z6947,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4499 u117 117),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1655,(R Z5211 u91 91),Z1655,Z1655⟩,⟨(R u108 (R u104 Z2491 104) 108),Z6426,(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,⟨Z3519,Z7179,Z3519,Z3519⟩⟩,⟨⟨(R u1 Z817 1),Z4848,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1844 u40 40) u44 44),(R Z5403 u90 90),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨Z2731,(R Z6729 u116 116),Z2731,Z2731⟩,⟨Z3753,(R Z7401 u28 28),Z3753,Z3753⟩⟩⟩,⟨⟨⟨Z162,Z4026,(R Z7734 u28 28),Z162⟩,⟨(R Z1102 u30 30),(R (R Z5006 u14 14) u78 78),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5769,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 Z3046 121),(R Z6845 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z4174 u84 84) u117 117),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u93 Z1475 93),(R Z5126 u84 84),(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨Z2336,Z6098,Z2336,Z2336⟩,⟨Z3341,(R Z7014 u116 116),Z3341,Z3341⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),Z4674,(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨(R u65 Z1704 65),Z5272,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2570,Z6498,Z2570,Z2570⟩,⟨Z3568,Z7209,Z3568,Z3568⟩⟩,⟨⟨Z866,(R (R (R Z4911 u14 14) u78 78) u84 84),Z866,Z866⟩,⟨Z1919,(R (R Z5460 u91 91) u117 117),Z1919,Z1919⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6753,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3783,(R (R Z7451 u28 28) u116 116),Z3783,Z3783⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31945 ok31945)
