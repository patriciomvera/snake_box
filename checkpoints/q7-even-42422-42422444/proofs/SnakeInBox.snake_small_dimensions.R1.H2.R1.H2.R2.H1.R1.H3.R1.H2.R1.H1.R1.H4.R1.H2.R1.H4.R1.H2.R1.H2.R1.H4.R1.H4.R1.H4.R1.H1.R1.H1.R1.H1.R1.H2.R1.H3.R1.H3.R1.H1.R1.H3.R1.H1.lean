import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s25825 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 13691347020) (lf 155653) (lf 155653)) (node (lf 11476983971) (lf 136354475212896) (lf 11476983971) (lf 11476983971)) (node (lf 129206509478091) (lf 81372987424776) (lf 129206509478091) (lf 129206509478091)) (node (lf 7315693613) (lf 15972810840) (lf 7315693613) (lf 7315693613))) (node (node (lf 900803498022609030) (lf 1117012563684425818) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 103915460059277) (lf 1053965465221333056) (lf 103915460059277) (lf 103915460059277)) (node (lf 123709085573325) (lf 7453250294686092181516) (lf 123709085573325) (lf 123709085573325)) (lf 2039929)) (node (node (lf 1812127763) (lf 9150593950447406153752) (lf 1812127763) (lf 1812127763)) (node (lf 136901614297241) (lf 1103490769484300296) (lf 136901614297241) (lf 136901614297241)) (node (lf 104576584825608357357961242) (lf 7305631313796454940698) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3162407)) (node (node (lf 828746454143238280) (lf 8634085127377715462188) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 46734412161093) (lf 16442982432) (lf 46734412161093) (lf 46734412161093)) (node (lf 6913040483) (lf 7674737338654227218470) (lf 6913040483) (lf 6913040483)) (lf 3506533))) (node (node (node (lf 1204363) (lf 100064886784054) (lf 1204363) (lf 1204363)) (node (lf 125355869642884) (lf 7822338321638029361206) (lf 125355869642884) (lf 125355869642884)) (node (lf 59928551710733) (lf 87970057289736) (lf 59928551710733) (lf 59928551710733)) (lf 1958123)) (node (node (lf 112711552835717) (lf 10201071640) (lf 112711552835717) (lf 112711552835717)) (node (lf 3154468903) (lf 8412697192288196706376) (lf 3154468903) (lf 3154468903)) (node (lf 6107603027) (lf 828744804740546580) (lf 6107603027) (lf 6107603027)) (lf 1941725)) (node (node (lf 117108257235077) (lf 954865381221548072) (lf 117108257235077) (lf 117108257235077)) (node (lf 103916399648923) (lf 1103503963892465676) (lf 103916399648923) (lf 103916399648923)) (node (lf 6241869909) (lf 7674737332057157451802) (lf 6241869909) (lf 6241869909)) (lf 3522871)) (node (node (lf 2214764557) (lf 12482773050) (lf 2214764557) (lf 2214764557)) (node (lf 125908377247941) (lf 1103489672254357546) (lf 125908377247941) (lf 125908377247941)) (node (lf 13134604253569890156580) (lf 7305766433879904206896) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3408249))) (node (node (node (lf 4630814725) (lf 116557561364544) (lf 4630814725) (lf 4630814725)) (node (lf 8486322024707295297670) (lf 900822184887844922) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8117504253868195217548) (lf 107761266884616) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 15973843152)) (node (node (lf 1302667) (lf 8486322012608304431128) (lf 1302667) (lf 1302667)) (node (lf 1450033) (lf 8634031101774372962380) (lf 1450033) (lf 1450033)) (node (lf 102762974726248130400518164) (lf 101165002588180) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3547567)) (node (node (lf 10268893331) (lf 123156845821996) (lf 10268893331) (lf 10268893331)) (node (lf 35738356211759) (lf 1103503964429336596) (lf 35738356211759) (lf 35738356211759)) (node (lf 1826911) (lf 999900283084193824) (lf 1826911) (lf 1826911)) (lf 3227975)) (node (node (lf 10805829787) (lf 15435874368) (lf 10805829787) (lf 10805829787)) (node (lf 13893181639) (lf 16443228222) (lf 13893181639) (lf 13893181639)) (node (lf 13208400238163494748198) (lf 936859785516154954) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 102263909990407))) (node (node (node (lf 1122439) (lf 954875280517398604) (lf 1122439) (lf 1122439)) (node (lf 6862972516324592599178) (lf 918844280247222336) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14027448523) (lf 81373255860236) (lf 14027448523) (lf 14027448523)) (lf 2007267)) (node (node (lf 5435957257) (lf 8043699234030272217112) (lf 5435957257) (lf 5435957257)) (node (lf 1499191) (lf 9150593983432754987092) (lf 1499191) (lf 1499191)) (node (lf 122059885166742) (lf 720658409657204758) (lf 122059885166742) (lf 122059885166742)) (lf 3195157)) (node (node (lf 48929945329673) (lf 7822320301741961707564) (lf 48929945329673) (lf 48929945329673)) (node (lf 1597507) (lf 134702523695130) (lf 1597507) (lf 1597507)) (node (lf 53332690018385) (lf 7305703376888051138596) (lf 53332690018385) (lf 53332690018385)) (lf 3359067)) (node (node (lf 53330676293657) (lf 128656551526476) (lf 53330676293657) (lf 53330676293657)) (node (lf 114912455614661) (lf 1103512764549021776) (lf 114912455614661) (lf 114912455614661)) (node (lf 109412288176133265261609002) (lf 936856480538820676) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 126453166161960)))) (node (node (node (node (lf 286739) (lf 14630871130) (lf 286739) (lf 286739)) (node (lf 15235113123) (lf 128658296356966) (lf 15235113123) (lf 15235113123)) (node (lf 129207314800843) (lf 7305586267904576503816) (lf 129207314800843) (lf 129207314800843)) (lf 15906726093)) (node (node (lf 352267) (lf 1117021359777448042) (lf 352267) (lf 352267)) (node (lf 103915460010125) (lf 8265060189303468556360) (lf 103915460010125) (lf 103915460010125)) (node (lf 15101206735) (lf 855785093665898508) (lf 15101206735) (lf 15101206735)) (lf 206716307144792)) (node (node (lf 10403094675) (lf 12214255656) (lf 10403094675) (lf 10403094675)) (node (lf 136351858475160) (lf 16442785800) (lf 136351858475160) (lf 136351858475160)) (node (lf 122610379350171) (lf 828752501724708890) (lf 122610379350171) (lf 122610379350171)) (lf 3457321)) (node (node (lf 6107160603) (lf 9150638997438796218412) (lf 6107160603) (lf 6107160603)) (node (lf 97926090784102505085681668) (lf 1103486373316771876) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15772459235) (lf 122056931524646) (lf 15772459235) (lf 15772459235)) (lf 3359083))) (node (node (node (lf 1597587) (lf 1008906381418037302) (lf 1597587) (lf 1597587)) (node (lf 56628540137507) (lf 8043735279319965663286) (lf 56628540137507) (lf 56628540137507)) (node (lf 100344827939109294114947140) (lf 6494019600652427411464) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 16040911055)) (node (node (lf 918828891648401546) (lf 119856968712216) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 7449468967) (lf 8486511190180933402696) (lf 7449468967) (lf 7449468967)) (node (lf 14295916691) (lf 7010456383720266088468) (lf 14295916691) (lf 14295916691)) (lf 16040845503)) (node (node (lf 116558232961156) (lf 1008922871206674472) (lf 116558232961156) (lf 116558232961156)) (node (lf 105015911211163) (lf 1103466581033435156) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510321741) (lf 909811793030365210) (lf 6510321741) (lf 6510321741)) (lf 3506491)) (node (node (lf 1279072873855746060) (lf 119859250413626) (lf 1279072873855746060) (lf 1279072873855746060)) (node (lf 8412670172896167502018) (lf 16443113520) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 125909316706469) (lf 111062486171696) (lf 125909316706469) (lf 125909316706469)) (lf 3506553))) (node (node (node (lf 13221568645) (lf 126453166161984) (lf 13221568645) (lf 13221568645)) (node (lf 26940786647049) (lf 8265042167208377647162) (lf 26940786647049) (lf 26940786647049)) (node (lf 8707854109071898083468) (lf 108860778528776) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 15839396016)) (node (node (lf 1433735) (lf 954846689523925016) (lf 1433735) (lf 1433735)) (node (lf 11879686289) (lf 8634058123372137234508) (lf 11879686289) (lf 11879686289)) (node (lf 1098999269653364884) (lf 7674728321559367811092) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3227913)) (node (node (lf 12282159251) (lf 7527091331768779194412) (lf 12282159251) (lf 12282159251)) (node (lf 105015911309471) (lf 1103469879702585366) (lf 105015911309471) (lf 105015911309471)) (node (lf 123710025195727) (lf 107762877497376) (lf 123710025195727) (lf 123710025195727)) (lf 3490125)) (node (node (lf 10671579287) (lf 116561655005256) (lf 10671579287) (lf 10671579287)) (node (lf 8486430125394151096454) (lf 1103512763743715396) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407143297191) (lf 14899675230) (lf 131407143297191) (lf 131407143297191)) (lf 10200743947))) (node (node (node (lf 1122313) (lf 1035940073810214988) (lf 1122313) (lf 1122313)) (node (lf 1417261) (lf 1026930672914726976) (lf 1417261) (lf 1417261)) (node (lf 13893198023) (lf 828747003226963980) (lf 13893198023) (lf 13893198023)) (lf 1859763)) (node (node (lf 9731940489) (lf 8043735262827291246616) (lf 9731940489) (lf 9731940489)) (node (lf 101717107957927) (lf 8486511200076538052698) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526426865737) (lf 909828289865531414) (lf 66526426865737) (lf 66526426865737)) (lf 3277079)) (node (node (lf 88520954929301) (lf 8486403088396713525292) (lf 88520954929301) (lf 88520954929301)) (node (lf 13356277955) (lf 16442933274) (lf 13356277955) (lf 13356277955)) (node (lf 12986944728738600517712) (lf 12349374500) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3277151)) (node (node (lf 88521290481808) (lf 125358553464916) (lf 88521290481808) (lf 88521290481808)) (node (lf 114362699792580) (lf 134706147213400) (lf 114362699792580) (lf 114362699792580)) (node (lf 131407411765419) (lf 936857580050448454) (lf 131407411765419) (lf 131407411765419)) (lf 918828891312324652)))) (node (node (node (node (lf 1106053) (lf 15301640203) (lf 1106053) (lf 1106053)) (node (lf 10773096719422698307588) (lf 1026920777310011446) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 8634058123378647646346) (lf 828747002958528520) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 1941677)) (node (node (lf 1400971) (lf 1116976278524985368) (lf 1400971) (lf 1400971)) (node (lf 8707655931444491223180) (lf 9150503904843137646664) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 123709085556881) (lf 101164465717260) (lf 123709085556881) (lf 123709085556881)) (lf 1007707)) (node (node (lf 12013723795) (lf 13690830888) (lf 12013723795) (lf 12013723795)) (node (lf 34638576050203) (lf 1103469879031496716) (lf 34638576050203) (lf 34638576050203)) (node (lf 120410684874907) (lf 7305676349792728727578) (lf 120410684874907) (lf 120410684874907)) (lf 3391789)) (node (node (lf 837756402512576650) (lf 112162400469046) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 117111747289283) (lf 1103496268921569316) (lf 117111747289283) (lf 117111747289283)) (node (lf 15504007363) (lf 7453376411968333201450) (lf 15504007363) (lf 15504007363)) (lf 3162479))) (node (node (node (lf 872488965) (lf 102263910039610) (lf 872488965) (lf 872488965)) (node (lf 88859811120685952352403462) (lf 9150539923744552026166) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 130306155323595) (lf 891813890416492552) (lf 130306155323595) (lf 130306155323595)) (lf 16040943847)) (node (node (lf 385055) (lf 128653061865496) (lf 385055) (lf 385055)) (node (lf 12819243183) (lf 8634103157169387765832) (lf 12819243183) (lf 12819243183)) (node (lf 14698569923) (lf 7010483405318030360596) (lf 14698569923) (lf 14698569923)) (lf 15973728446)) (node (node (lf 30238650343447) (lf 1117015860944044072) (lf 30238650343447) (lf 30238650343447)) (node (lf 846779546229620890) (lf 1103475377126588436) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 761933) (lf 90170691190816) (lf 761933) (lf 761933)) (lf 3375425)) (node (node (lf 4228128799) (lf 128655343566906) (lf 4228128799) (lf 4228128799)) (node (lf 8412670172895966150788) (lf 134703731900490) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9003074083391570215076) (lf 909831590682116158) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3375485))) (node (node (node (lf 11074183301) (lf 918844280247222283) (lf 11074183301) (lf 11074183301)) (node (lf 90067113590792198824411146) (lf 9150485882748046737466) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6376005711) (lf 9127526408) (lf 6376005711) (lf 6376005711)) (lf 974931)) (node (node (lf 1695919) (lf 7527172385566955733016) (lf 1695919) (lf 1695919)) (node (lf 3959840803) (lf 9150593979034708475980) (lf 3959840803) (lf 3959840803)) (node (lf 14967005383) (lf 111060607123476) (lf 14967005383) (lf 14967005383)) (lf 3195149)) (node (node (lf 18143619768341) (lf 7527109346167288709164) (lf 18143619768341) (lf 18143619768341)) (node (lf 12819292335) (lf 134702523662358) (lf 12819292335) (lf 12819292335)) (node (lf 15101321423) (lf 936836689329520672) (lf 15101321423) (lf 15101321423)) (lf 3375445)) (node (node (lf 14966579351) (lf 126457259802696) (lf 14966579351) (lf 14966579351)) (node (lf 40136939708425) (lf 1103496271471706186) (lf 40136939708425) (lf 40136939708425)) (node (lf 130857387475110) (lf 108864402407486) (lf 130857387475110) (lf 130857387475110)) (lf 954846692946640920))) (node (node (node (lf 79791760533807327459983364) (lf 981901276059746388) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26941055082509) (lf 981896874993221696) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714439) (lf 828750301761896460) (lf 16040714439) (lf 16040714439)) (lf 958565)) (node (node (lf 10805715081) (lf 8634031073187070640152) (lf 10805715081) (lf 10805715081)) (node (lf 101717107859607) (lf 9150639028225121796196) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287234073) (lf 7674737329858134196246) (lf 53332287234073) (lf 53332287234073)) (lf 3490073)) (node (node (lf 101715631349911) (lf 8265060173910305767468) (lf 101715631349911) (lf 101715631349911)) (node (lf 13624729795) (lf 134702523744288) (lf 13624729795) (lf 13624729795)) (node (lf 123710025212065) (lf 11006574628) (lf 123710025212065) (lf 123710025212065)) (lf 3440993)) (node (node (lf 123156108083344) (lf 123159932829786) (lf 123156108083344) (lf 123156108083344)) (node (lf 114362699792520) (lf 5903588682303826657288) (lf 114362699792520) (lf 114362699792520)) (node (lf 1071986469458493610) (lf 130855172161606) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 1116987274916986924)))) (node (node (node (node (lf 1597573) (lf 15704580202) (lf 1597573) (lf 1597573)) (node (lf 125355869642914) (lf 8265042165009354391606) (lf 125355869642914) (lf 125355869642914)) (node (lf 59928820162635) (lf 828750301493461000) (lf 59928820162635) (lf 59928820162635)) (lf 1957999)) (node (node (lf 81000834017446539126980612) (lf 8264916047727113371672) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1433647) (lf 8486457146985404858440) (lf 1433647) (lf 1433647)) (node (lf 14027399313) (lf 111060070252556) (lf 14027399313) (lf 14027399313)) (lf 1711434936395595868)) (node (node (lf 1220629) (lf 15704342568) (lf 1220629) (lf 1220629)) (node (lf 11585104751532957843482) (lf 1103490769752735756) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 990912328639266970) (lf 999900282681540634) (lf 990912328639266970) (lf 990912328639266970)) (lf 3211569)) (node (node (lf 8043618172539877081226) (lf 125356540198966) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 125907840344261) (lf 1103512761596231716) (lf 125907840344261) (lf 125907840344261)) (node (lf 8634112179769926238370) (lf 114360618450986) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3391859))) (node (node (node (lf 1409392645) (lf 1053944576715079738) (lf 1409392645) (lf 1409392645)) (node (lf 819750800901554310) (lf 8412724203990356328502) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 114912724033677) (lf 7305766411889671651336) (lf 114912724033677) (lf 114912724033677)) (lf 16040911023)) (node (node (lf 1187975) (lf 7822239225953552613400) (lf 1187975) (lf 1187975)) (node (lf 16040452267) (lf 8043735291414593568844) (lf 16040452267) (lf 16040452267)) (node (lf 48933972254741) (lf 91269397528596) (lf 48933972254741) (lf 48933972254741)) (lf 3318163)) (node (node (lf 10256632915856673923078) (lf 109962706092076) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1564735) (lf 1103490770289606676) (lf 1564735) (lf 1564735)) (node (lf 15101305045) (lf 882806692772347936) (lf 15101305045) (lf 15101305045)) (lf 3522881)) (node (node (lf 6375596059) (lf 14227767360) (lf 6375596059) (lf 6375596059)) (node (lf 98531217785703672605851654) (lf 1507451) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61029808136231) (lf 936856486981271620) (lf 61029808136231) (lf 61029808136231)) (lf 3473789))) (node (node (node (lf 73735) (lf 1008916277022687304) (lf 73735) (lf 73735)) (node (lf 102815948431523) (lf 8486484160886587736122) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449731147) (lf 7010429357724455305228) (lf 7449731147) (lf 7449731147)) (lf 811091)) (node (node (lf 3288473613) (lf 8486403077401597247512) (lf 3288473613) (lf 3288473613)) (node (lf 12282388627) (lf 8265123246295321624660) (lf 12282388627) (lf 12282388627)) (node (lf 14899888326) (lf 7305604289999667413014) (lf 14899888326) (lf 14899888326)) (lf 3211535)) (node (node (lf 48930482233367) (lf 900814488306450476) (lf 48930482233367) (lf 48930482233367)) (node (lf 175926223028272) (lf 134700241453078) (lf 175926223028272) (lf 175926223028272)) (node (lf 14967070879) (lf 130852622024736) (lf 14967070879) (lf 14967070879)) (lf 3490133)) (node (node (lf 4362346521) (lf 119860458373196) (lf 4362346521) (lf 4362346521)) (node (lf 48933703852101) (lf 1103512764146368586) (lf 48933703852101) (lf 48933703852101)) (node (lf 59930565173291) (lf 7674737355146901635140) (lf 59930565173291) (lf 59930565173291)) (lf 1116976279532273688))) (node (node (node (lf 684626317392527492) (lf 1008926172627337306) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 103915728511147) (lf 1053958868151468096) (lf 103915728511147) (lf 103915728511147)) (node (lf 101553310987325458780586000) (lf 87970325725196) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 2007253)) (node (node (lf 14027071633) (lf 9150566928849641881624) (lf 14027071633) (lf 14027071633)) (node (lf 855785096552530086) (lf 1103472077786349576) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 12691900407449987383320) (lf 122055857782806) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3490077)) (node (node (lf 101715094446217) (lf 8634031084182186917932) (lf 101715094446217) (lf 101715094446217)) (node (lf 15235375299) (lf 1103492970118201376) (lf 15235375299) (lf 15235375299)) (node (lf 123709958095008) (lf 96768163708966) (lf 123709958095008) (lf 123709958095008)) (lf 3375461)) (node (node (lf 11208532131) (lf 136354072559706) (lf 11208532131) (lf 11208532131)) (node (lf 58829979623499) (lf 5682263782215928414216) (lf 58829979623499) (lf 58829979623499)) (node (lf 7315742821) (lf 13959364688) (lf 7315742821) (lf 7315742821)) (lf 1105984))))) (node (node (node (node (node (lf 286725) (lf 14228185172) (lf 286725) (lf 286725)) (node (lf 12013854883) (lf 126459138850916) (lf 12013854883) (lf 12013854883)) (node (lf 120410282221763) (lf 5903633718300100444168) (lf 120410282221763) (lf 120410282221763)) (lf 7315497005)) (node (node (lf 1138699) (lf 1035951068658057312) (lf 1138699) (lf 1138699)) (node (lf 103915728511141) (lf 1117015860944044096) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027448525) (lf 93467883945996) (lf 14027448525) (lf 14027448525)) (lf 1693419988264583256)) (node (node (lf 3422740499) (lf 9150638986443679940632) (lf 3422740499) (lf 3422740499)) (node (lf 12416630936) (lf 1103492968507588616) (lf 12416630936) (lf 12416630936)) (node (lf 104576584825608357357895706) (lf 7453205266386399789082) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3227943)) (node (node (lf 828750302635278472) (lf 9150593961442522431532) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 55530505183301) (lf 1103512761327796256) (lf 55530505183301) (lf 55530505183301)) (node (lf 7181475939) (lf 108862791794726) (lf 7181475939) (lf 7181475939)) (lf 3539301))) (node (node (node (lf 1335435) (lf 918834388870463542) (lf 1335435) (lf 1335435)) (node (lf 1368103) (lf 8265060179407863906358) (lf 1368103) (lf 1368103)) (node (lf 44535388872717) (lf 90169080578056) (lf 44535388872717) (lf 44535388872717)) (lf 16040943823)) (node (node (lf 774698310208405636) (lf 109961363914776) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 4228243499) (lf 8486484168583169130568) (lf 4228243499) (lf 4228243499)) (node (lf 1745107) (lf 675621313871790100) (lf 1745107) (lf 1745107)) (lf 1941693)) (node (node (lf 83572884127876) (lf 123151745286184) (lf 83572884127876) (lf 83572884127876)) (node (lf 103916399583387) (lf 16442818572) (lf 103916399583387) (lf 103916399583387)) (node (lf 6241869901) (lf 891797394520850458) (lf 6241869901) (lf 6241869901)) (lf 3359035)) (node (node (lf 1279072873855795220) (lf 109963645616186) (lf 1279072873855795220) (lf 1279072873855795220)) (node (lf 117111747289221) (lf 1103490771766001706) (lf 117111747289221) (lf 117111747289221)) (node (lf 107598678076771388835266596) (lf 7453376415266868084784) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3424633))) (node (node (node (lf 9463472261) (lf 119856096297024) (lf 9463472261) (lf 9463472261)) (node (lf 26940786663461) (lf 7527172404258653405242) (lf 26940786663461) (lf 26940786663461)) (node (lf 8707800064226900869260) (lf 7453376393276635529224) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 15973843120)) (node (node (lf 1433739) (lf 7822257240352062128152) (lf 1433739) (lf 1433739)) (node (lf 35737416605737) (lf 9150539935839179931724) (lf 35737416605737) (lf 35737416605737)) (node (lf 117112149942421) (lf 12349243412) (lf 117112149942421) (lf 117112149942421)) (lf 3383707)) (node (node (lf 100615985504407) (lf 125355869110316) (lf 100615985504407) (lf 100615985504407)) (node (lf 35738356211743) (lf 16442884116) (lf 35738356211743) (lf 35738356211743)) (node (lf 12913153249393756454942) (lf 12349341728) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3260743)) (node (node (lf 10805829783) (lf 15704342592) (lf 10805829783) (lf 10805829783)) (node (lf 15503794375) (lf 1103490773510832196) (lf 15503794375) (lf 15503794375)) (node (lf 131407143526599) (lf 13557497930) (lf 131407143526599) (lf 131407143526599)) (lf 123154362793995))) (node (node (node (lf 1237127) (lf 981896878281670732) (lf 1237127) (lf 1237127)) (node (lf 8633859947400709554314) (lf 954873077803057216) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14027448519) (lf 7305586270103599759372) (lf 14027448519) (lf 14027448519)) (lf 2007251)) (node (node (lf 3288604689) (lf 8265060162915189489688) (lf 3288604689) (lf 3288604689)) (node (lf 34638307581975) (lf 8486529211176512684116) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287332425) (lf 87970996813846) (lf 53332287332425) (lf 53332287332425)) (lf 3162391)) (node (node (lf 48930482233353) (lf 8043681230626878980140) (lf 48930482233353) (lf 48930482233353)) (node (lf 4765294659) (lf 1103490770692259866) (lf 4765294659) (lf 4765294659)) (node (lf 53332690018337) (lf 96768029491236) (lf 53332690018337) (lf 53332690018337)) (lf 3391835)) (node (node (lf 87046201075363972919787536) (lf 136353133035596) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 110514274869385) (lf 134705073340504) (lf 110514274869385) (lf 110514274869385)) (node (lf 109412288167125515646877738) (lf 114362363281476) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 136348770959400)))) (node (node (node (node (lf 548883) (lf 15033491552) (lf 548883) (lf 548883)) (node (lf 8338730055520019054755) (lf 136354877866086) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8043708269824413548682) (lf 7674521149379438624776) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 15906726061)) (node (node (lf 614411) (lf 10200875032) (lf 614411) (lf 614411)) (node (lf 130303739076749) (lf 8412634141893413404744) (lf 130303739076749) (lf 130303739076749)) (node (lf 123709085556937) (lf 882806691430170636) (lf 123709085556937) (lf 123709085556937)) (lf 2040052)) (node (node (lf 12013707411) (lf 12482723880) (lf 12013707411) (lf 12013707411)) (node (lf 136351858475160) (lf 1103463281961631756) (lf 136351858475160) (lf 136351858475160)) (node (lf 122610245066955) (lf 7305649328194964455450) (lf 122610245066955) (lf 122610245066955)) (lf 3162411)) (node (node (lf 6107389979) (lf 102266795671606) (lf 6107389979) (lf 6107389979)) (node (lf 97926681079912863791333380) (lf 1103489671851704356) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369789635) (lf 7305703380186586021930) (lf 15369789635) (lf 15369789635)) (lf 3391851))) (node (node (node (lf 1597603) (lf 1035927979182309430) (lf 1597603) (lf 1597603)) (node (lf 56628540203047) (lf 8265096208204882935862) (lf 56628540203047) (lf 56628540203047)) (node (lf 100344827939107644646129676) (lf 7305703361494888349704) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 16040911023)) (node (node (lf 918828891447050372) (lf 123155503644696) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 7449600047) (lf 8634085142770878251080) (lf 7449600047) (lf 7449600047)) (node (lf 1794259) (lf 693635712381304852) (lf 1794259) (lf 1794259)) (lf 1949918)) (node (node (lf 116558434312324) (lf 1117009263874179112) (lf 116558434312324) (lf 116558434312324)) (node (lf 855787295844221098) (lf 1103469879568367636) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 794717) (lf 114359544709146) (lf 794717) (lf 794717)) (lf 3522875)) (node (node (lf 1302559) (lf 123157785346106) (lf 1302559) (lf 1302559)) (node (lf 7822338331541218279556) (lf 134702926594110) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 130307497435301) (lf 114361021104176) (lf 130307497435301) (lf 130307497435301)) (lf 3539321))) (node (node (node (lf 10000375941) (lf 128652189450304) (lf 10000375941) (lf 10000375941)) (node (lf 1333091880732508196) (lf 8412616119798322495546) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1695823) (lf 111059801817096) (lf 1695823) (lf 1695823)) (lf 958515)) (node (node (lf 1695879) (lf 1008889885857677336) (lf 1695879) (lf 1695879)) (node (lf 97318457409680) (lf 9150566957436944203852) (lf 97318457409680) (lf 97318457409680)) (node (lf 1098995421161226388) (lf 107762072190996) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3293449)) (node (node (lf 12282224791) (lf 8264961094718503436332) (lf 12282224791) (lf 12282224791)) (node (lf 12819325111) (lf 1103472078725873686) (lf 12819325111) (lf 12819325111)) (node (lf 15101321435) (lf 7674737335355692335136) (lf 15101321435) (lf 15101321435)) (lf 3178833)) (node (node (lf 12819095707) (lf 119860189937736) (lf 12819095707) (lf 12819095707)) (node (lf 1646665) (lf 1103492972668338246) (lf 1646665) (lf 1646665)) (node (lf 130857387704518) (lf 15973417070) (lf 130857387704518) (lf 130857387704518)) (lf 10201686040))) (node (node (node (lf 40133852209157) (lf 1053954472319729740) (lf 40133852209157) (lf 40133852209157)) (node (lf 26941055131685) (lf 1035937872303685696) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966972619) (lf 7010456379322219577356) (lf 14966972619) (lf 14966972619)) (lf 1728691)) (node (node (lf 10805715085) (lf 8265096191712208519192) (lf 10805715085) (lf 10805715085)) (node (lf 101717107957911) (lf 9150593986731289870426) (lf 101717107957911) (lf 101717107957911)) (node (lf 48933972287513) (lf 101165136805910) (lf 48933972287513) (lf 48933972287513)) (lf 3293463)) (node (node (lf 84122774184073) (lf 8633977040986658373676) (lf 84122774184073) (lf 84122774184073)) (node (lf 13624713411) (lf 1103472079396962336) (lf 13624713411) (lf 13624713411)) (node (lf 12986944728738600517664) (lf 7674737337554715590692) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3318163)) (node (node (lf 123156108132504) (lf 126458065109076) (lf 123156108132504) (lf 123156108132504)) (node (lf 936859236700815496) (lf 16443621486) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 129207851638955) (lf 114362497499206) (lf 129207851638955) (lf 129207851638955)) (lf 954857688331354156)))) (node (node (node (node (lf 1138821) (lf 15301959780) (lf 1138821) (lf 1138821)) (node (lf 125905692565667) (lf 7527172402059630149686) (lf 125905692565667) (lf 125905692565667)) (node (lf 8634058124478159274122) (lf 7010456377123196321800) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 15906676941)) (node (node (lf 1663115) (lf 94568200896536) (lf 1663115) (lf 1663115)) (node (lf 8707709976289488486540) (lf 8043735289215570313288) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14027432081) (lf 12349177868) (lf 14027432081) (lf 14027432081)) (lf 1007675)) (node (node (lf 12013756563) (lf 14227767336) (lf 12013756563) (lf 12013756563)) (node (lf 32439015923739) (lf 1103472078054785036) (lf 32439015923739) (lf 32439015923739)) (node (lf 999920078253867210) (lf 93468823470106) (lf 999920078253867210) (lf 999920078253867210)) (lf 3457325)) (node (node (lf 981871590588432522) (lf 116560447045686) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 125907840311491) (lf 134701180977188) (lf 125907840311491) (lf 125907840311491)) (node (lf 15504007331) (lf 7674737340853250474026) (lf 15504007331) (lf 15504007331)) (lf 3285391))) (node (node (node (lf 1409359877) (lf 954865384644313146) (lf 1409359877) (lf 1409359877)) (node (lf 100617059360931) (lf 8265123229802647207990) (lf 100617059360931) (lf 100617059360931)) (node (lf 114912724082829) (lf 936849886690279432) (lf 114912724082829) (lf 114912724082829)) (lf 131407411994831)) (node (node (lf 647215) (lf 136349643374616) (lf 647215) (lf 647215)) (node (lf 16040468655) (lf 9150611991234194735176) (lf 16040468655) (lf 16040468655)) (node (lf 14698569875) (lf 720657310145576980) (lf 14698569875) (lf 14698569875)) (lf 15973728446)) (node (node (lf 84022336846697872777953286) (lf 1117021358502264872) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 855786745484361882) (lf 134702523645972) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101305051) (lf 91270202834976) (lf 15101305051) (lf 15101305051)) (lf 3408193)) (node (node (lf 6375612447) (lf 136351925076026) (lf 6375612447) (lf 6375612447)) (node (lf 8412670172896167501956) (lf 134704134553680) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1099008066820014244) (lf 12752191550) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3391869))) (node (node (node (lf 13221666949) (lf 918844284475113544) (lf 13221666949) (lf 13221666949)) (node (lf 90068884478223274941366282) (lf 8265096210403906191418) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449747535) (lf 122054918258696) (lf 7449747535) (lf 7449747535)) (lf 974899)) (node (node (lf 7600842271574581133446) (lf 7822320290746845429784) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3959840787) (lf 8634103159368411021388) (lf 3959840787) (lf 3959840787)) (node (lf 14967005335) (lf 114359142055956) (lf 14967005335) (lf 14967005335)) (lf 3244301)) (node (node (lf 13745439023113) (lf 7822257251347178405932) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819292319) (lf 1103489670912180246) (lf 12819292319) (lf 12819292319)) (node (lf 15101321375) (lf 114359947362336) (lf 15101321375) (lf 15101321375)) (lf 3391829)) (node (node (lf 14966841503) (lf 128656283091016) (lf 14966841503) (lf 14966841503)) (node (lf 48933703852103) (lf 134703731114058) (lf 48933703852103) (lf 48933703852103)) (node (lf 1071983720075411622) (lf 111063425695806) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 1008889888475185176))) (node (node (node (lf 79791760605864921497911300) (lf 981901276328181844) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11068532859376786292772) (lf 1117004865827602496) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 16040845519) (lf 7010483400919983849484) (lf 16040845519) (lf 16040845519)) (lf 958549)) (node (node (lf 11879456905) (lf 9150539907251877609496) (lf 11879456905) (lf 11879456905)) (node (lf 105015642841239) (lf 1103458883646619656) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526963769369) (lf 108861718052886) (lf 66526963769369) (lf 66526963769369)) (lf 3375389)) (node (node (lf 101715094462601) (lf 8412634126500250615852) (lf 101715094462601) (lf 101715094462601)) (node (lf 14161600707) (lf 101165808181280) (lf 14161600707) (lf 14161600707)) (node (lf 123710025113761) (lf 122056797306916) (lf 123710025113761) (lf 123710025113761)) (lf 3490145)) (node (node (lf 2617548835) (lf 125358956118106) (lf 2617548835) (lf 2617548835)) (node (lf 114362699776136) (lf 7305541231908302716936) (lf 114362699776136) (lf 114362699776136)) (node (lf 1062978719843958954) (lf 114362765934666) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 12214951990)))) (node (node (node (node (lf 1204359) (lf 15704612970) (lf 1204359) (lf 1204359)) (node (lf 1026915284114751620) (lf 8412616117599299239990) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535388921869) (lf 7305631303900850290696) (lf 44535388921869) (lf 44535388921869)) (lf 61030076833839)) (node (node (lf 95117487743109) (lf 9150359763266782461976) (lf 95117487743109) (lf 95117487743109)) (node (lf 3288719399) (lf 8634031099575349706824) (lf 3288719399) (lf 3288719399)) (node (lf 15101206673) (lf 114358605185036) (lf 15101206673) (lf 15101206673)) (lf 2007277)) (node (node (lf 5704458261) (lf 16643981352) (lf 5704458261) (lf 5704458261)) (node (lf 11585104749883086422042) (lf 1103492968776024076) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 999919527894007962) (lf 12349292570) (lf 999919527894007962) (lf 999919527894007962)) (lf 3359031)) (node (node (lf 2214813717) (lf 126456051843126) (lf 2214813717) (lf 2214813717)) (node (lf 125908377215173) (lf 134702523793446) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876069) (lf 11409227818) (lf 1876069) (lf 1876069)) (lf 3539315))) (node (node (node (lf 2483134469) (lf 1116994971498381370) (lf 2483134469) (lf 2483134469)) (node (lf 1035923583015338118) (lf 8486511180285328752694) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 121510062301325) (lf 7305793433487435923464) (lf 121510062301325) (lf 121510062301325)) (lf 16040960177)) (node (node (lf 1302673) (lf 8043600154838469885976) (lf 1302673) (lf 1302673)) (node (lf 12819226791) (lf 8265096220299510841420) (lf 12819226791) (lf 12819226791)) (node (lf 102762974726248130400632900) (lf 93468420816916) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3326211)) (node (node (lf 10256632915856606773254) (lf 112161729380396) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 35738356244535) (lf 1103492969312894996) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101305037) (lf 891813892027105312) (lf 15101305037) (lf 15101305037)) (lf 3547567)) (node (node (lf 4228112407) (lf 14630469696) (lf 4228112407) (lf 4228112407)) (node (lf 12027736546106405347334) (lf 1103490773108179006) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 65427854647335) (lf 13154844740) (lf 65427854647335) (lf 65427854647335)) (lf 3506557))) (node (node (node (lf 188423) (lf 1026930675532202056) (lf 188423) (lf 188423)) (node (lf 129204227498147) (lf 8634058113476532584506) (lf 129204227498147) (lf 129204227498147)) (node (lf 6375989319) (lf 7231790286609372577804) (lf 6375989319) (lf 6375989319)) (lf 811059)) (node (node (lf 5435957261) (lf 8633977029991542095896) (lf 5435957261) (lf 5435957261)) (node (lf 12550824099) (lf 8486484175180238897236) (lf 12550824099) (lf 12550824099)) (node (lf 14899888278) (lf 693636811892932630) (lf 14899888278) (lf 14899888278)) (lf 3244303)) (node (node (lf 48929945346057) (lf 918828887084367916) (lf 48929945346057) (lf 48929945346057)) (node (lf 175926223028256) (lf 16442900502) (lf 175926223028256) (lf 175926223028256)) (node (lf 1827023) (lf 7305658340891777351716) (lf 1827023) (lf 1827023)) (lf 3539285)) (node (node (lf 6509830169) (lf 123158993305676) (lf 6509830169) (lf 6509830169)) (node (lf 44535120437257) (lf 134704133767248) (lf 44535120437257) (lf 44535120437257)) (node (lf 59930564976683) (lf 891820484265033796) (lf 59930564976683) (lf 59930564976683)) (lf 94567328481320))) (node (node (node (lf 7379382255801213173892) (lf 1026940571136852058) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 97318390292621) (lf 1117009263874179136) (lf 97318390292621) (lf 97318390292621)) (node (lf 12396576851988690042896) (lf 7305649320498383061004) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 8121147495)) (node (node (lf 14027202705) (lf 8412724187497681911832) (lf 14027202705) (lf 14027202705)) (node (lf 855785096552530070) (lf 1103475376321282056) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 1794139) (lf 6272613645666841002010) (lf 1794139) (lf 1794139)) (lf 3522845)) (node (node (lf 101715631349897) (lf 9150539918246993887276) (lf 101715631349897) (lf 101715631349897)) (node (lf 8338874188302428700867) (lf 1103496268653133856) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1013431976714698912) (lf 909828290939273254) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3391845)) (node (node (lf 11476967587) (lf 125359358771296) (lf 11476967587) (lf 11476967587)) (node (lf 58829979639883) (lf 5903624711100845686792) (lf 58829979639883) (lf 58829979639883)) (node (lf 7315742797) (lf 122059750096976) (lf 7315742797) (lf 7315742797)) (lf 1138752))))) (node (node (node (node (node (lf 155659) (lf 14228217940) (lf 155659) (lf 155659)) (node (lf 15235080355) (lf 128658162139236) (lf 15235080355) (lf 15235080355)) (node (lf 129206375243971) (lf 828744803935240200) (lf 129206375243971) (lf 129206375243971)) (lf 1941739)) (node (node (lf 106507) (lf 1117015861950873696) (lf 106507) (lf 106507)) (node (lf 97318390243469) (lf 7822338331533634011208) (lf 97318390243469) (lf 97318390243469)) (node (lf 123709085573321) (lf 7305703363693911605260) (lf 123709085573321) (lf 123709085573321)) (lf 206716307161204)) (node (node (lf 5570224147) (lf 1008900880973791272) (lf 5570224147) (lf 5570224147)) (node (lf 16644513974) (lf 1103496267042521096) (lf 16644513974) (lf 16644513974)) (node (lf 104576584816600607743361050) (lf 720660608680460314) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3260711)) (node (node (lf 828750302635262088) (lf 8634103141776224976940) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 55531042054213) (lf 1103473179177041956) (lf 55531042054213) (lf 55531042054213)) (node (lf 7181492323) (lf 114360350015526) (lf 7181492323) (lf 7181492323)) (lf 3359079))) (node (node (node (lf 1597579) (lf 954863185889493046) (lf 1597579) (lf 1597579)) (node (lf 30239321546787) (lf 8412634131997808754742) (lf 30239321546787) (lf 30239321546787)) (node (lf 59928820162573) (lf 7305658325498614562824) (lf 59928820162573) (lf 59928820162573)) (lf 16040943791)) (node (node (lf 918813498284261508) (lf 112160387203096) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 7449468971) (lf 8634058121173113978952) (lf 7449468971) (lf 7449468971)) (node (lf 14698586323) (lf 82473304375316) (lf 14698586323) (lf 14698586323)) (lf 1810621)) (node (node (lf 116558434312338) (lf 136347495432232) (lf 116558434312338) (lf 116558434312338)) (node (lf 105015911276715) (lf 1103512759985618956) (lf 105015911276715) (lf 105015911276715)) (node (lf 761947) (lf 108861986488346) (lf 761947) (lf 761947)) (lf 3391803)) (node (node (lf 1279072873855795212) (lf 112162668904506) (lf 1279072873855795212) (lf 1279072873855795212)) (node (lf 125907840311429) (lf 134701583630378) (lf 125907840311429) (lf 125907840311429)) (node (lf 13134604257418382180388) (lf 7674737344151785357360) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3449251))) (node (node (node (lf 10000343173) (lf 123154362794048) (lf 10000343173) (lf 10000343173)) (node (lf 22542605918217) (lf 7822320309438543102010) (lf 22542605918217) (lf 22542605918217)) (node (lf 8707854109071898132620) (lf 7674737322161552801800) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 130857723101360)) (node (node (lf 1695883) (lf 8043618169236979400728) (lf 1695883) (lf 1695883)) (node (lf 11215841098488869093392) (lf 8265123241897275113548) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 121510330671253) (lf 104463537258516) (lf 121510330671253) (lf 121510330671253)) (lf 3178761)) (node (node (lf 10671562903) (lf 128654404042796) (lf 10671562903) (lf 10671562903)) (node (lf 11732412989545260630046) (lf 9933119508) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 12913153249393756454942) (lf 8191210140623480274976) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3293511)) (node (node (lf 12819112095) (lf 16643981376) (lf 12819112095) (lf 12819112095)) (node (lf 13893165251) (lf 1103496271069052996) (lf 13893165251) (lf 13893165251)) (node (lf 131407143526567) (lf 13960151120) (lf 131407143526567) (lf 131407143526567)) (lf 10200743943))) (node (node (node (lf 1368199) (lf 1008918476045942860) (lf 1368199) (lf 1368199)) (node (lf 8633913991695816810634) (lf 981894675969933376) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14966989007) (lf 82472767504396) (lf 14966989007) (lf 14966989007)) (lf 2007219)) (node (node (lf 5436088337) (lf 8412634115505134338072) (lf 5436088337) (lf 5436088337)) (node (lf 11437512784544503578662) (lf 8634103163766457532500) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526963769429) (lf 93468555034646) (lf 66526963769429) (lf 66526963769429)) (lf 3211543)) (node (node (lf 10330573015638421454868) (lf 8265042159511796252716) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 5033730115) (lf 1103496268250480666) (lf 5033730115) (lf 5033730115)) (node (lf 53332689952801) (lf 936849888569327652) (lf 53332689952801) (lf 53332689952801)) (lf 3473755)) (node (node (lf 123705863954585) (lf 119860995244116) (lf 123705863954585) (lf 123705863954585)) (node (lf 114912455614601) (lf 2007128) (lf 114912455614601) (lf 114912455614601)) (node (lf 131407411962059) (lf 13154058308) (lf 131407411962059) (lf 131407411962059)) (lf 819749699509993516)))) (node (node (node (node (lf 548899) (lf 15033524320) (lf 548899) (lf 548899)) (node (lf 1351717) (lf 136355146301546) (lf 1351717) (lf 1351717)) (node (lf 8634004080183119200394) (lf 675614716802023432) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1941733)) (node (node (lf 1155211) (lf 83567179005976) (lf 1155211) (lf 1155211)) (node (lf 6936768500368374268044) (lf 8486421118188385828936) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14027432137) (lf 909828289194442764) (lf 14027432137) (lf 14027432137)) (lf 16712106168)) (node (node (lf 14161191059) (lf 524328) (lf 14161191059) (lf 14161191059)) (node (lf 16644513944) (lf 1103464381473275916) (lf 16644513944) (lf 16644513944)) (node (lf 122610245066907) (lf 828753601236353050) (lf 122610245066907) (lf 122610245066907)) (lf 3195179)) (node (node (lf 120409073901723) (lf 12214337590) (lf 120409073901723) (lf 120409073901723)) (node (lf 117111478853827) (lf 1103490771363348516) (lf 117111478853827) (lf 117111478853827)) (node (lf 15369789603) (lf 96768432144426) (lf 15369789603) (lf 15369789603)) (lf 3441003))) (node (node (node (lf 7158066364012550996100) (lf 1053942377691824182) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88858040197222780681601030) (lf 8412670160794827784246) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 114912724082885) (lf 96766150443016) (lf 114912724082885) (lf 114912724082885)) (lf 1958095)) (node (node (lf 253969) (lf 125354526933016) (lf 253969) (lf 253969)) (node (lf 11879702699) (lf 9150593976835685220424) (lf 11879702699) (lf 11879702699)) (node (lf 1728707) (lf 84672327663636) (lf 1728707) (lf 1728707)) (lf 1949886)) (node (node (lf 1237015) (lf 1026940568519524392) (lf 1237015) (lf 1237015)) (node (lf 855787295844221082) (lf 1103472078591655956) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 6241820749) (lf 10335485978) (lf 6241820749) (lf 6241820749)) (lf 3309887)) (node (node (lf 2214846491) (lf 125356808634426) (lf 2214846491) (lf 2214846491)) (node (lf 8412634141899923931268) (lf 134703329247300) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1099008066820260036) (lf 11811881008) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3187075))) (node (node (node (lf 11074117765) (lf 136348770959424) (lf 11074117765) (lf 11074117765)) (node (lf 1400875) (lf 8486403096093294919738) (lf 1400875) (lf 1400875)) (node (lf 5436465227) (lf 936823495189987336) (lf 5436465227) (lf 5436465227)) (lf 1007735)) (node (node (lf 1433759) (lf 1053925882802470936) (lf 1433759) (lf 1433759)) (node (lf 1466419) (lf 8412724216084984234060) (lf 1466419) (lf 1466419)) (node (lf 9003002017000365523092) (lf 108861583835156) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3326217)) (node (node (lf 6715326495144419672198) (lf 8412535047308448284716) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12819325103) (lf 1103473178237517846) (lf 12819325103) (lf 12819325103)) (node (lf 1843423) (lf 891800693055733792) (lf 1843423) (lf 1843423)) (lf 3244369)) (node (node (lf 14966579355) (lf 123158724870216) (lf 14966579355) (lf 14966579355)) (node (lf 44535120453701) (lf 1103496271203270726) (lf 44535120453701) (lf 44535120453701)) (node (lf 130857387704486) (lf 7453376422963449479230) (lf 130857387704486) (lf 130857387704486)) (lf 819738704393715736))) (node (node (node (lf 40134926082057) (lf 1117004866834595916) (lf 40134926082057) (lf 40134926082057)) (node (lf 26941055131661) (lf 1117002666804314176) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040714443) (lf 7305604284502109274124) (lf 16040714443) (lf 16040714443)) (lf 134155586912434)) (node (node (lf 11879456909) (lf 8412670144302153367576) (lf 11879456909) (lf 11879456909)) (node (lf 105015777091751) (lf 8486529214475047567450) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526426865689) (lf 12349259798) (lf 66526426865689) (lf 66526426865689)) (lf 3326231)) (node (node (lf 101715094462613) (lf 9150485875051465343020) (lf 101715094462613) (lf 101715094462613)) (node (lf 14161584323) (lf 1103473178908606496) (lf 14161584323) (lf 14161584323)) (node (lf 12986944728738600452128) (lf 108862657576996) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3342687)) (node (node (lf 123156108132496) (lf 128657088397396) (lf 123156108132496) (lf 123156108132496)) (node (lf 936859236700815496) (lf 5534653800828964536328) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1071986469458690250) (lf 13288276038) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 1026915282369413164)))) (node (node (node (node (lf 1204357) (lf 15436144742) (lf 1204357) (lf 1204357)) (node (lf 125905692565637) (lf 7822320307239519846454) (lf 125905692565637) (lf 125905692565637)) (node (lf 1679437) (lf 7305604282303086018568) (lf 1679437) (lf 1679437)) (lf 15906676909)) (node (node (lf 1155085) (lf 774702703086764056) (lf 1155085) (lf 1155085)) (node (lf 8707709974640019669132) (lf 8265096218100487585864) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15101206729) (lf 7674737324360576057356) (lf 15101206729) (lf 15101206729)) (lf 1007725)) (node (node (lf 14161240211) (lf 14630469672) (lf 14161240211) (lf 14161240211)) (node (lf 11585104751532957909034) (lf 134702523580428) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 999920078253867162) (lf 855785094605422618) (lf 999920078253867162) (lf 999920078253867162)) (lf 3522861)) (node (node (lf 981886983952621706) (lf 119858981978166) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 125908377182403) (lf 1103503965503078436) (lf 125908377182403) (lf 125908377182403)) (node (lf 15772442819) (lf 108863060230186) (lf 15772442819) (lf 15772442819)) (lf 3482023))) (node (node (node (lf 2483101701) (lf 981886982677020730) (lf 2483101701) (lf 2483101701)) (node (lf 127005875298467) (lf 8412697182392592056374) (lf 127005875298467) (lf 127005875298467)) (node (lf 121509793849541) (lf 101164197281800) (lf 121509793849541) (lf 121509793849541)) (lf 131407411994799)) (node (node (lf 81605370723245044590002182) (lf 7379517368183718068248) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11745452199) (lf 8634112164368642523208) (lf 11745452199) (lf 11745452199)) (node (lf 1744981) (lf 87970862596116) (lf 1744981) (lf 1744981)) (lf 3195139)) (node (node (lf 10256524826167014998022) (lf 100067101294636) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12685107373) (lf 1103486372243030036) (lf 12685107373) (lf 12685107373)) (node (lf 14832853205) (lf 96767761055776) (lf 14832853205) (lf 14832853205)) (lf 3440961)) (node (node (lf 2080595991) (lf 13422362688) (lf 2080595991) (lf 2080595991)) (node (lf 1630279) (lf 16443179096) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 891820490707484740) (lf 1892455) (lf 1892455)) (lf 3416479))) (node (node (node (lf 13221798021) (lf 954873081494143048) (lf 13221798021) (lf 13221798021)) (node (lf 102816082665643) (lf 8486457139288823463994) (lf 102816082665643) (lf 102816082665643)) (node (lf 5302214727) (lf 130851011411976) (lf 5302214727) (lf 5302214727)) (lf 1007715)) (node (node (lf 1187857) (lf 8265042148516679974936) (lf 1187857) (lf 1187857)) (node (lf 12550856883) (lf 9150611993433217990732) (lf 12550856883) (lf 12550856883)) (node (lf 14161600663) (lf 9932832788) (lf 14161600663) (lf 14161600663)) (lf 3326221)) (node (node (lf 48929945346069) (lf 8264979109117012951084) (lf 48929945346069) (lf 48929945346069)) (node (lf 860289795624386718) (lf 1103490770423824406) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1827035) (lf 10738139168) (lf 1827035) (lf 1827035)) (lf 3424597)) (node (node (lf 8191210140627843104918) (lf 136352864600136) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 44535120453641) (lf 1103503968053215306) (lf 44535120453641) (lf 44535120453641)) (node (lf 1925227) (lf 114361960628286) (lf 1925227) (lf 1925227)) (lf 1008889888743620632))) (node (node (node (lf 79791760605869319544422404) (lf 1008922873824018516) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11068532859376786243596) (lf 981901273039798336) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1712209) (lf 7305631306099873546252) (lf 1712209) (lf 1712209)) (lf 2040053)) (node (node (lf 14026940553) (lf 8265123213309972791320) (lf 14026940553) (lf 14026940553)) (node (lf 100617327796375) (lf 1103463281693196296) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526426767385) (lf 114359276273686) (lf 66526426767385) (lf 66526426767385)) (lf 3391773)) (node (node (lf 88520954912905) (lf 8633995055385167888428) (lf 88520954912905) (lf 88520954912905)) (node (lf 15235342531) (lf 1103486373048336416) (lf 15235342531) (lf 15235342531)) (node (lf 123709890896033) (lf 130852890460196) (lf 123709890896033) (lf 123709890896033)) (lf 3514795)) (node (node (lf 2885984291) (lf 126458467762266) (lf 2885984291) (lf 2885984291)) (node (lf 1663051) (lf 76974940848136) (lf 1663051) (lf 1663051)) (node (lf 1071985919098699946) (lf 13556711498) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 12483354682)))) (node (node (node (node (lf 1335431) (lf 16644104312) (lf 1335431) (lf 1335431)) (node (lf 125355399856260) (lf 8486403093894271664182) (lf 125355399856260) (lf 125355399856260)) (node (lf 59928551710789) (lf 7674566185375712411656) (lf 59928551710789) (lf 59928551710789)) (lf 1648378493627121710)) (node (node (lf 112709673787525) (lf 100065759117336) (lf 112709673787525) (lf 112709673787525)) (node (lf 4228259887) (lf 9150539933640156676168) (lf 4228259887) (lf 4228259887)) (node (lf 8265082710607389065360) (lf 9395961868) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 2007261)) (node (node (lf 10182981044251920580612) (lf 1026920777309929512) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 105016045559979) (lf 1103496267310956556) (lf 105016045559979) (lf 105016045559979)) (node (lf 1810525) (lf 7305793443383040573466) (lf 1810525) (lf 1810525)) (lf 3408183)) (node (node (lf 2214813709) (lf 128655075131446) (lf 2214813709) (lf 2214813709)) (node (lf 117111478853765) (lf 134701315194918) (lf 117111478853765) (lf 117111478853765)) (node (lf 13134604257418382426180) (lf 909828291610361904) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3252619))) (node (node (node (lf 4630618117) (lf 109960491499584) (lf 4630618117) (lf 4630618117)) (node (lf 1035927981061849222) (lf 9150593966940080570422) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 121509793800333) (lf 7674728314962298044424) (lf 121509793800333) (lf 121509793800333)) (lf 16040730801)) (node (node (lf 1433745) (lf 8264961083723387158552) (lf 1433745) (lf 1433745)) (node (lf 16040452263) (lf 8412670172889455689804) (lf 16040452263) (lf 16040452263)) (node (lf 102762974726248130400632852) (lf 96766955749396) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3449251)) (node (node (lf 87421443301523) (lf 116559775957036) (lf 87421443301523) (lf 87421443301523)) (node (lf 35738356244527) (lf 1103496267847827476) (lf 35738356244527) (lf 35738356244527)) (node (lf 14832804045) (lf 909828290536620064) (lf 14832804045) (lf 14832804045)) (lf 3195205)) (node (node (lf 6375596055) (lf 15033172032) (lf 6375596055) (lf 6375596055)) (node (lf 12027736546106338197510) (lf 1103496270666399806) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13208400242012121219142) (lf 936857586492899398) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3539325))) (node (node (node (lf 319495) (lf 1035937874786959432) (lf 319495) (lf 319495)) (node (lf 129205167038635) (lf 8634103149472806371386) (lf 129205167038635) (lf 129205167038635)) (node (lf 7449731143) (lf 7453151215494289850380) (lf 7449731143) (lf 7449731143)) (lf 679987)) (node (node (lf 2214731785) (lf 9150485864056349065240) (lf 2214731785) (lf 2214731785)) (node (lf 12550824083) (lf 8412724220483030745172) (lf 12550824083) (lf 12550824083)) (node (lf 14094483606) (lf 84672461881366) (lf 14094483606) (lf 14094483606)) (lf 3260687)) (node (node (lf 18143619751945) (lf 1008900880973955116) (lf 18143619751945) (lf 18143619751945)) (node (lf 1441187619047604256) (lf 1103469879971020826) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1826975) (lf 91270471270436) (lf 1826975) (lf 1826975)) (lf 3178841)) (node (node (lf 6509830161) (lf 125358016593996) (lf 6509830161) (lf 6509830161)) (node (lf 48933166948361) (lf 1103503968455868496) (lf 48933166948361) (lf 48933166948361)) (node (lf 61030076604459) (lf 8191246189211708604484) (lf 61030076604459) (lf 61030076604459)) (lf 1105960))) (node (node (node (lf 900799099506311300) (lf 1035947770123173978) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 103915460059301) (lf 1008926169741606976) (lf 103915460059301) (lf 103915460059301)) (node (lf 12396644407632502259728) (lf 90169349013516) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 8121147447)) (node (node (lf 1204243) (lf 8486511163792654336024) (lf 1204243) (lf 1204243)) (node (lf 828762948696850582) (lf 134702523547656) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 52232909840411) (lf 828750302701420570) (lf 52232909840411) (lf 52232909840411)) (lf 3178785)) (node (node (lf 720660063086346376) (lf 8486484153190006341676) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1613893) (lf 134700912541728) (lf 1613893) (lf 1613893)) (node (lf 123709957996704) (lf 12349390886) (lf 123709957996704) (lf 123709957996704)) (lf 3424613)) (node (node (lf 12013838499) (lf 126458870415456) (lf 12013838499) (lf 12013838499)) (node (lf 113813212455107) (lf 828743704423596040) (lf 113813212455107) (lf 113813212455107)) (node (lf 7315742765) (lf 130855843250256) (lf 7315742765) (lf 7315742765)) (lf 13422878792))))) (node (node (node (node (node (lf 548875) (lf 14630838362) (lf 548875) (lf 548875)) (node (lf 12013887651) (lf 136354743648356) (lf 12013887651) (lf 12013887651)) (node (lf 129207314784459) (lf 7231799291609604079624) (lf 129207314784459) (lf 129207314784459)) (lf 15906726117)) (node (node (lf 221195) (lf 1053968765970890854) (lf 221195) (lf 221195)) (node (lf 103915728511117) (lf 8043699260418551283784) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027448521) (lf 96766418878476) (lf 14027448521) (lf 14027448521)) (lf 1693419988264583256)) (node (node (lf 10134659219) (lf 1116987273641295912) (lf 10134659219) (lf 10134659219)) (node (lf 136351858475160) (lf 134699301928968) (lf 136351858475160) (lf 136351858475160)) (node (lf 122610379350219) (lf 87971265249306) (lf 122610379350219) (lf 122610379350219)) (lf 3309863)) (node (node (lf 1269787) (lf 9150611975841031946284) (lf 1269787) (lf 1269787)) (node (lf 55531042086981) (lf 134702523777060) (lf 55531042086981) (lf 55531042086981)) (node (lf 15504023779) (lf 11140792358) (lf 15504023779) (lf 15504023779)) (lf 3457383))) (node (node (node (lf 1335443) (lf 981884783653765174) (lf 1335443) (lf 1335443)) (node (lf 56628540153895) (lf 9150503894947532996662) (lf 56628540153895) (lf 56628540153895)) (node (lf 59928551661581) (lf 91268592222216) (lf 59928551661581) (lf 59928551661581)) (lf 1958119)) (node (node (lf 7527046280383705464964) (lf 116558433779736) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4228243495) (lf 9150566955237920948296) (lf 4228243495) (lf 4228243495)) (node (lf 14295916739) (lf 828747003763834900) (lf 14295916739) (lf 14295916739)) (lf 134156258083004)) (node (node (lf 954846693886673028) (lf 1117004865827602472) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105015911276699) (lf 1103464382010146836) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510321749) (lf 7674755346455666966554) (lf 6510321749) (lf 6510321749)) (lf 3440955)) (node (node (lf 1279072873453092876) (lf 116560715481146) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 125908377182341) (lf 16443064362) (lf 125908377182341) (lf 125908377182341)) (node (lf 130307497681061) (lf 108863462883376) (lf 130307497681061) (lf 130307497681061)) (lf 3473785))) (node (node (node (lf 11074084997) (lf 123154631229504) (lf 11074084997) (lf 11074084997)) (node (lf 26940786663433) (lf 8043681238323460374586) (lf 26940786663433) (lf 26940786663433)) (node (lf 8707854107422429315212) (lf 891787498916200456) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 15973613744)) (node (node (lf 1302663) (lf 900803493190172696) (lf 1302663) (lf 1302663)) (node (lf 11879702701) (lf 8486484170782192386124) (lf 11879702701) (lf 11879702701)) (node (lf 1098999269653364932) (lf 7453367392674450538516) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3211529)) (node (node (lf 12282175639) (lf 136350985551916) (lf 12282175639) (lf 12282175639)) (node (lf 105015911309487) (lf 1103512760522489876) (lf 105015911309487) (lf 105015911309487)) (node (lf 15101321435) (lf 104464342564896) (lf 15101321435) (lf 15101321435)) (lf 3342663)) (node (node (lf 14966595743) (lf 112163608428616) (lf 14966595743) (lf 14966595743)) (node (lf 15503777987) (lf 16443277380) (lf 15503777987) (lf 15503777987)) (node (lf 127008828350631) (lf 1507416) (lf 127008828350631) (lf 127008828350631)) (lf 10201653272))) (node (node (node (lf 1630343) (lf 1026932874555457612) (lf 1630343) (lf 1630343)) (node (lf 8633913991695749628042) (lf 1008916274136809536) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16040730831) (lf 6272586616372495335436) (lf 16040730831) (lf 16040730831)) (lf 1859795)) (node (node (lf 5436219409) (lf 9150503878454858579992) (lf 5436219409) (lf 5436219409)) (node (lf 11437512784544503578646) (lf 9150611997831264501844) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332287332377) (lf 96767089967126) (lf 53332287332377) (lf 53332287332377)) (lf 3227927)) (node (node (lf 10330573015638421438472) (lf 8412616112101741101100) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 5033746499) (lf 134700509888538) (lf 5033746499) (lf 5033746499)) (node (lf 53332287299617) (lf 999900283352629284) (lf 53332287299617) (lf 53332287299617)) (lf 3490139)) (node (node (lf 123705863905425) (lf 123159530176596) (lf 123705863905425) (lf 123705863905425)) (node (lf 114912455598217) (lf 1007704) (lf 114912455598217) (lf 114912455598217)) (node (lf 131407411962027) (lf 111063962566726) (lf 131407411962027) (lf 131407411962027)) (lf 94567328645164)))) (node (node (node (node (lf 77978150488493595035746308) (lf 15301640199) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528357437477) (lf 954863182198341686) (lf 55528357437477) (lf 55528357437477)) (node (lf 8634058124478226456714) (lf 5903651732698609958920) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 1941709)) (node (node (lf 1269899) (lf 1008889885857480728) (lf 1269899) (lf 1269899)) (node (lf 8707709976289488486564) (lf 8633995070778330677320) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15101206733) (lf 936849886958714892) (lf 15101206733) (lf 15101206733)) (lf 1007723)) (node (node (lf 10403111059) (lf 13422362664) (lf 10403111059) (lf 10403111059)) (node (lf 1531963) (lf 1103466580496564236) (lf 1531963) (lf 1531963)) (node (lf 122610245001371) (lf 7305658335394219212826) (lf 122610245001371) (lf 122610245001371)) (lf 3244331)) (node (node (lf 120409073868947) (lf 109963377180726) (lf 120409073868947) (lf 120409073868947)) (node (lf 125907571876035) (lf 1103492970386636836) (lf 125907571876035) (lf 125907571876035)) (node (lf 15772475619) (lf 12349423658) (lf 15772475619) (lf 15772475619)) (lf 3457387))) (node (node (node (lf 1089541) (lf 1116992772475125814) (lf 1089541) (lf 1089541)) (node (lf 88859811084653856798556166) (lf 8486457137089800208438) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 121510062301387) (lf 882806691161735176) (lf 121510062301387) (lf 121510062301387)) (lf 1958063)) (node (node (lf 647185) (lf 126454038577176) (lf 647185) (lf 647185)) (node (lf 11879702695) (lf 8486529204579442917448) (lf 11879702695) (lf 11879702695)) (node (lf 1728659) (lf 828750302298767380) (lf 1728659) (lf 1728659)) (lf 1818814)) (node (node (lf 30238247673875) (lf 1117012562409111592) (lf 30238247673875) (lf 30238247673875)) (node (lf 855787295844155546) (lf 1103473178103300116) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 761941) (lf 828752502127362080) (lf 761941) (lf 761941)) (lf 3350935)) (node (node (lf 2214846487) (lf 126456320278586) (lf 2214846487) (lf 2214846487)) (node (lf 8412670170696942895236) (lf 134703463465030) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1099008066820260004) (lf 130853695766576) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3219847))) (node (node (node (lf 13221601413) (lf 918844280247222279) (lf 13221601413) (lf 13221601413)) (node (lf 58827831877675) (lf 8633977048683239768122) (lf 58827831877675) (lf 58827831877675)) (node (lf 5436465223) (lf 114358336749576) (lf 5436465223) (lf 5436465223)) (lf 974947)) (node (node (lf 1695903) (lf 1116976278525181976) (lf 1695903) (lf 1695903)) (node (lf 3959873587) (lf 8634085144969901506636) (lf 3959873587) (lf 3959873587)) (node (lf 1098999269653250196) (lf 7674755343157132083220) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3178765)) (node (node (lf 1253401) (lf 837764092986343468) (lf 1253401) (lf 1253401)) (node (lf 12819325087) (lf 1103475377260806166) (lf 12819325087) (lf 12819325087)) (node (lf 15101321375) (lf 108862389141536) (lf 15101321375) (lf 15101321375)) (lf 3342673)) (node (node (lf 12819095703) (lf 125357748158536) (lf 12819095703) (lf 12819095703)) (node (lf 48933166964805) (lf 16443293766) (lf 48933166964805) (lf 48933166964805)) (node (lf 127008761233574) (lf 7674737351848366751806) (lf 127008761233574) (lf 127008761233574)) (lf 900803497686532120))) (node (node (node (lf 79790579942186610048679940) (lf 1117004867103031372) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 24741897609229) (lf 954875276826345536) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966972615) (lf 693631314334793740) (lf 14966972615) (lf 14966972615)) (lf 991349)) (node (node (lf 14026940557) (lf 8486457120597125791768) (lf 14026940557) (lf 14026940557)) (node (lf 105015777091735) (lf 8634112174264247173210) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526963769417) (lf 104463671476246) (lf 66526963769417) (lf 66526963769417)) (lf 3424537)) (node (node (lf 88520954929289) (lf 7822338316140471222316) (lf 88520954929289) (lf 88520954929289)) (node (lf 15235326147) (lf 1103475377931894816) (lf 15235326147) (lf 15235326147)) (node (lf 12986944727638820388896) (lf 114360215797796) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3408225)) (node (node (lf 1008894837821472912) (lf 136353669906516) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 110514207752328) (lf 5682227753418909384712) (lf 110514207752328) (lf 110514207752328)) (node (lf 1071986469458690218) (lf 122059079008326) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 1053936880133685292)))) (node (node (node (node (lf 1335429) (lf 15436177510) (lf 1335429) (lf 1335429)) (node (lf 94569074278532) (lf 8043681236124437119030) (lf 94569074278532) (lf 94569074278532)) (node (lf 44535388921925) (lf 693629115311538184) (lf 44535388921925) (lf 44535388921925)) (lf 15906480301)) (node (node (lf 5167751181) (lf 7527046284777389129752) (lf 5167751181) (lf 5167751181)) (node (lf 8707709976289488437388) (lf 8412670170690432434248) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 123709085524113) (lf 108861046964236) (lf 123709085524113) (lf 123709085524113)) (lf 893021)) (node (node (lf 7748434236364146507923) (lf 15033172008) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11585104751532957909018) (lf 1103489670241091596) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 999920078253801626) (lf 101165405241370) (lf 999920078253801626) (lf 999920078253801626)) (lf 3178801)) (node (node (lf 981886983751221386) (lf 123157516910646) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 117111747322053) (lf 16443015204) (lf 117111747322053) (lf 117111747322053)) (node (lf 15772442787) (lf 111062083518506) (lf 15772442787) (lf 15772442787)) (lf 3359091))) (node (node (node (lf 4630585349) (lf 1008908580441292858) (lf 4630585349) (lf 4630585349)) (node (lf 127005875364007) (lf 8486484158687564480566) (lf 127005875364007) (lf 127005875364007)) (node (lf 112713566560397) (lf 12349145096) (lf 112713566560397) (lf 112713566560397)) (lf 16040943823)) (node (node (lf 1187979) (lf 7527091320773662916632) (lf 1187979) (lf 1187979)) (node (lf 12819226795) (lf 9150639012831959007304) (lf 12819226795) (lf 12819226795)) (node (lf 48933972369429) (lf 90169885884436) (lf 48933972369429) (lf 48933972369429)) (lf 3252619)) (node (node (lf 10256632912558071889926) (lf 11543248940) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12685099180) (lf 1103489670777962516) (lf 12685099180) (lf 12685099180)) (node (lf 14832853197) (lf 855785095008075808) (lf 14832853197) (lf 14832853197)) (lf 3506497)) (node (node (lf 4228112411) (lf 13690830912) (lf 4228112411) (lf 4228112411)) (node (lf 12027628456416746422278) (lf 2007224) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 56631493189671) (lf 909834889216999492) (lf 56631493189671) (lf 56631493189671)) (lf 3441021))) (node (node (node (lf 1105927) (lf 981894679258415176) (lf 1105927) (lf 1105927)) (node (lf 129204361732267) (lf 8265123232001670463546) (lf 129204361732267) (lf 129204361732267)) (node (lf 6375989323) (lf 828743704692031500) (lf 6375989323) (lf 6375989323)) (lf 1007699)) (node (node (lf 1140957193) (lf 8412616101106624823320) (lf 1140957193) (lf 1140957193)) (node (lf 12282388643) (lf 8634112166567665778764) (lf 12282388643) (lf 12282388643)) (node (lf 14966907031) (lf 130851816718356) (lf 14966907031) (lf 14966907031)) (lf 3162383)) (node (node (lf 18143619768329) (lf 8633913990591875072044) (lf 18143619768329) (lf 18143619768329)) (node (lf 35738356162593) (lf 1103496267982045206) (lf 35738356162593) (lf 35738356162593)) (node (lf 14967070927) (lf 122056528871456) (lf 14967070927) (lf 14967070927)) (lf 3473749)) (node (node (lf 1318945) (lf 116561923440716) (lf 1318945) (lf 1318945)) (node (lf 48933166964745) (lf 16443326538) (lf 48933166964745) (lf 48933166964745)) (node (lf 61030211084363) (lf 12751405118) (lf 61030211084363) (lf 61030211084363)) (lf 1053925885017407512))) (node (node (node (lf 110511187435657) (lf 1117009264881107028) (lf 110511187435657) (lf 110511187435657)) (node (lf 97318390292645) (lf 1008922871206674496) (lf 97318390292645) (lf 97318390292645)) (node (lf 53331750395977) (lf 720652912099065868) (lf 53331750395977) (lf 53331750395977)) (lf 2007269)) (node (node (lf 11879587985) (lf 8412697165899917639704) (lf 11879587985) (lf 11879587985)) (node (lf 105015642742935) (lf 1103469878763061256) (lf 105015642742935) (lf 105015642742935)) (node (lf 12691792317210304249880) (lf 10067050518) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3440925)) (node (node (lf 101715631349909) (lf 8265096202707324796972) (lf 101715631349909) (lf 101715631349909)) (node (lf 14161633475) (lf 1103489671583268896) (lf 14161633475) (lf 14161633475)) (node (lf 123709958095056) (lf 7305703377987562766374) (lf 123709958095056) (lf 123709958095056)) (lf 3539297)) (node (node (lf 2886000675) (lf 128657491050586) (lf 2886000675) (lf 2886000675)) (node (lf 58829174317131) (lf 5534689829625983565832) (lf 58829174317131) (lf 58829174317131)) (node (lf 1941613) (lf 122059347443786) (lf 1941613) (lf 1941613)) (lf 12483387450)))) (node (node (node (node (lf 1597575) (lf 16644137080) (lf 1597575) (lf 1597575)) (node (lf 1026915284114751620) (lf 9150485880549023481910) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 42336231399437) (lf 720650713075810312) (lf 42336231399437) (lf 42336231399437)) (lf 16040943847)) (node (node (lf 112711552868493) (lf 102264782405656) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449485359) (lf 8265123239698251857992) (lf 7449485359) (lf 7449485359)) (node (lf 1728595) (lf 5903633724897170210836) (lf 1728595) (lf 1728595)) (lf 2007229)) (node (node (lf 117108257235091) (lf 1116992771199516712) (lf 117108257235091) (lf 117108257235091)) (node (lf 105016045559963) (lf 134699570364428) (lf 105016045559963) (lf 105016045559963)) (node (lf 6510321755) (lf 7453376403172240179226) (lf 6510321755) (lf 6510321755)) (lf 3424567)) (node (node (lf 1812111373) (lf 136351656640566) (lf 1812111373) (lf 1812111373)) (node (lf 125907571875973) (lf 16443031590) (lf 125907571875973) (lf 125907571875973)) (node (lf 13134604257418382426148) (lf 12349472816) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3375481))) (node (node (node (lf 2483200005) (lf 112159514787904) (lf 2483200005) (lf 2483200005)) (node (lf 1035927981531652230) (lf 8486529194683838267446) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8707854109071898132676) (lf 882780299661443080) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 15906513073)) (node (node (lf 1695889) (lf 8412535036313332006936) (lf 1695889) (lf 1695889)) (node (lf 16040583343) (lf 8486457149184428113996) (lf 16040583343) (lf 16040583343)) (node (lf 102762974726246480931749908) (lf 882806691967041556) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3514795)) (node (node (lf 100615582834835) (lf 119858310889516) (lf 100615582834835) (lf 100615582834835)) (node (lf 35738356244511) (lf 134700107235348) (lf 35738356244511) (lf 35738356244511)) (node (lf 1008927827197329612) (lf 101165807894560) (lf 1008927827197329612) (lf 1008927827197329612)) (lf 3211591)) (node (node (lf 6375858207) (lf 15301640256) (lf 6375858207) (lf 6375858207)) (node (lf 13490512067) (lf 134702925807678) (lf 13490512067) (lf 13490512067)) (node (lf 13208400242012121219110) (lf 13289062470) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3383707))) (node (node (node (lf 581639) (lf 1117002668079775816) (lf 581639) (lf 581639)) (node (lf 102816082649251) (lf 9150639005135377612858) (lf 102816082649251) (lf 102816082649251)) (node (lf 7449862223) (lf 7674512144379207122956) (lf 7449862223) (lf 7449862223)) (lf 111830139851395718072385586)) (node (node (lf 3288473609) (lf 7822338305145354944536) (lf 3288473609) (lf 3288473609)) (node (lf 837769598262853778) (lf 8486511196778003169364) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14899789974) (lf 828750302432985110) (lf 14899789974) (lf 14899789974)) (lf 3293455)) (node (node (lf 48930482233365) (lf 7527172396562072010796) (lf 48930482233365) (lf 48930482233365)) (node (lf 175926222913568) (lf 1103472078994309146) (lf 175926222913568) (lf 175926222913568)) (node (lf 1843297) (lf 93469494558756) (lf 1843297) (lf 1843297)) (lf 3342681)) (node (node (lf 6510092321) (lf 126457528238156) (lf 6510092321) (lf 6510092321)) (node (lf 48933703852041) (lf 16443375696) (lf 48933703852041) (lf 48933703852041)) (node (lf 109412288176133265261609034) (lf 108864805060676) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 123154362794024))) (node (node (node (lf 900803497552822404) (lf 1035947770391609434) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 95119232770189) (lf 1026940568519524416) (lf 95119232770189) (lf 95119232770189)) (node (lf 12396644407632368042000) (lf 7305658327697637818380) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 7986798647)) (node (node (lf 1543675923) (lf 8634085116382599184408) (lf 1543675923) (lf 1543675923)) (node (lf 855784546461073558) (lf 1103486371437723656) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 104576584825608357357961290) (lf 7010483408616565243930) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3309861)) (node (node (lf 828750302635278484) (lf 8486511174787770613804) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 55531042021443) (lf 1103503965234642976) (lf 55531042021443) (lf 55531042021443)) (node (lf 123709823778976) (lf 855775194571587622) (lf 123709823778976) (lf 123709823778976)) (lf 3457381)) (node (node (lf 15235063971) (lf 128657893703776) (lf 15235063971) (lf 15235063971)) (node (lf 120410416455883) (lf 666607517547266056) (lf 120410416455883) (lf 120410416455883)) (node (lf 7315693645) (lf 14898937944) (lf 7315693645) (lf 7315693645)) (lf 13422911560))))))
set_option maxRecDepth 524288 in
private def p25825 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2aa053c08d014d16be33b85ae8473019411c440d81261032208c093082108f6032823c8477019411d423f80ca08fa133c09104cd0986048826084c7024413142658122099270bc0911c2d132633c84c88793019c1e4414d80c6053203dc06100f502060308080814b023405240a3811a028a054c08d015116b633b85ac8b6719dc2d945b18cee16c2267c679099d132e33c84ca898f19e426344cd8cf2133203ec06100f9382e0478e0a8327023c0c94191811e06420cbc08f032d38ae0238e2a848301941204f0d857e116a785c063038605c40a647058386018c0b487049da31654016471781be1c5a3cec04300c61e726bdc1b700ba0b8c76846b18c421ac2396c76b0e5933a66bd82e319d1394e0238e5280f3011403c4f0981fe05440994f0780520ec2782c68b06093c0e0e180d29e0300ac1d84e1983f2087210dc1f904351da61e184dc8dbb024470c454580c2011c03e40b58a8a02d436e87689dff11943224efd8386071c26d479d82e61e7277dc0471c613be607d846301a53bde07d8ee188ca034a367c6cf013101e60b580788daf02d477086d69d1b0a847464ef581220ab4069440f8126103a779c0f703d13bc616480d28827024c2094eef80ca0abc0694eed88ea1922775c48f0c913ba605f80d10595000e17180029dcf00c404c4ee582e207a2771c6c90e1d3b863d6874b08f53b7e07686489dbb124c069413580b2055c09a4eb3817603341654e8f8dae02d2117ce8f045d1e663da87990cbd3a5602c8245006a01ba383c56508f9000e02c8eb30ed61c1c116800900063a52759c0590d961bac75946fd816a1bf40f14e9f801e02d474f86b49c73014471c4edb83f60a4a3a3c72f0e8d1b3e36780b49db3013413f81fb042d1b6636c80b49daf0acc3204e9183f23a4276ac17706193b4e36486d29da30404099425186220942743c0651d0d3b3e04482509d9b0b0c1af47258f6a1c92765c74f0e5e1b52764c05102453b1e076828505953a5e04680ed050a3a5a762c7a30e693b0e34287938d321e843da87b28e131e5438446dd8f261b72758c0bb018e3ac2343c66f094213b429086868d7f1afc3ac4e87855e3a1a760ce590ad51d8e3da87628e4719f434246c38d861c8a3d1c7a50f451b7e36f80b49d7f12542bf47538f6a1d4a22dc46701a50b1622d82c49d5703a47554ebd80c6073c177814c8e171eb4385479d81d201e2118c1f70b7208c2381c79d0e051b263ce86c88e2f017412387169d77016c09a46b780b61ada75cc7bf0e451c5e019806e8da31ebc36842c58e2e0b1270dc65f0d32386c3cb470d8f5e1c32367c6d70f5a1b3a75bc0d904e20b12755c08d1d551b6e36d80b48e831e743a047458e0e1dac3a24eb582023aba759c06f000204ca38cc6d10f5e1c62758c04500f13abe75780b48dcf1e743734eaf8dba390c09946b7816a1b6c35b86e702753ab602682168dc71eb43714eab8086028a74dc05b1d353a2e02d803501ba055c03780b51d161b12748c2bb00ca0bb411c47019d221c02754c1b502653a9e15d82fc9d4b1eb43804ea380c201e2750c0b50db61adc3a083b69d3f1ebc36c4e9d816a1bf674586fc9d37040474cc0b50db61adc37381349d2f01340514705820e0532374c6e90f261c1274ac13300de3a4e3718e918f5a1b12370c7af0dc1088604882209c77024c71d46b98d721c1a3c5c7b50f153a3e38380b50d721b7a110c2b704c9086610c80170441065604781949d1b07dc1164717816a1c5c745c7ad0dad3a2603282bb1d0f07e411c407f80c201fa742c065057607e411d4e8380323a0601582169c47012471147b18f621a620ccc08f033139fe31386ac8e4319e41cb853d098d1b0636087208d1b19e43464203840608143364687897a1d6434386bf8d7e1ea2738c52b1ce139f60a382fc9cf719ec3414e798316068a73bc2c106b11cc671e802c8d871b0c398835a9ceb0d6c17387310e371efc38d4e7383be0d6a738c1db0ad539be30786a69cdb1bdc3aac7a50ea91d863b087bf0de51bc635f86f09cd7014410d47298ece1dd43944e698ea2399e3df87608e3f03dc165468b8cea1a2a35ec6bd0e3e0b9a732c66d1cc7009c01485989cc3082415c82629cbf0adc1304e5d856a098a72dc537080e10fa72cc7a30f4a1dc272bc6770b5a1a842634e55802a00a41d54e5380c203cc03c4e518216048a714c3711c51393e049846906e2104a726c1070245392e09180270439392619a83309c8f0f4c6244e458e86390e3c986e89c830314065802c9c7f1a643be87a50f6d38f60fe81ff0cd938ee23584129c7305dc0914e3788e6034a71ac53b088938ce33384da9c6303c4030817b00f138be29d844883e302e406381ec83d707c405d81ea9c5b19d43464e2b80c203cc03e4e29812611a42054e278aea1a9a710c09306d63882712c46300ce0f841b483c89c47018407a83e700f9388621684610815387e34c83590f661ed43994e1d8a461a441fc85fb09fe1a643b08e1b8f7e1ec270cc2b904c9385e10082609c2b19bc342859f1c271e843bdc7b50ef51c4e34c87130f2a1ee2708c53b0d4d383e348852307f21412706c51f0a01382e08a81929c13199c2e785cb057a08e2703c66f0cfa1a1a702c4a7095200b2701c693059e0cec18a424184020ad4120424b844e092a341c66f0d05) (q (ReplayFast.packedGroup 6 0x80411d5045855e40fa821c5fd049e1ec475c8314a083081c104866ca07f07e411d503d8116115c3ba4211848a07cc108503b82b604e281cc1cb0652064281bc0f7206b0714069503381ee071c0695031855a09dc817c1fb04c140b6078870ea057011c03d50299c02361c2dc8dec9c27384c3425027877e00b2810c0632041168e2c185a2a04b4064069808f0661316e20d841718b5408e1858303860638b2810c06709bd407e23886aaa03b0144093501b8ee61eda30ec5dd0c39406604882b701a5405e30485eea02b1ccc1ad4e9980b63a62771cee31d9d404e0fb8ecea0230154016500f83ea09bc767500d8b2219b2805c09f05253fee2348ffaa0130ca472f500781da029a802c5810b3d400e29c86a6a00314e4263412b82120642092c12b002a04927ffc4a50e413ff630286a69ff70dc41e44ff98efa1e327fbc60d0c910ece30686a687530ea400c83b29feb013c21b836b07553fce3ac87b69fe314d425284c89fdf1d4c3bd859d0cb212ea7f6c4a509993fae1d084cc9fd30e6c7f3c4a309953f963cd87870bc50db633385af0b5a01541b683aa9fc714e47f0c4a309913f7e0a382fa9fbb09747244fdb8b1217b27ecc537080e144a7ebc6f90f6d3f560a384da9caf0e6c72b4fd38b1a00b27e8c6a30c813f3e3aa84bc9f9b1dbc3b887530f4612f432886829f9716342c5802c9f93194c3414fc7894a144a7e2c4ab0a293f0e2a586210d553bc61638ef09f830cd43534fa58a423e927dfc62f01a53ef6762835a9f771e1c3cd4fb986720d6a7dbc25d0bdd3ed62aa86ae9f6709741954fb18c4219027d7c6210d593eb60fd82629f571e4c3414fa983be06927d3c4650936034a7d2c4a10a093e8e04584590ee93e8604680eb01a53e7e00a82169f3b1a8c352843e9f3714dc28c4f99809e0292717c40f08260dac7174f9780a208727a6c0f91e993b860e380f91dc13e5633b821c9f27163c2f64f91808602927c7c01b03253e3625585129f17072408781909f13185c2234f878a1a382a7c2c4ab0a66151c2894f83821207040c84f8181b600f421180989eff06440ca81150a253b9607b8ee48c7718ec3534ed18b2e3b422e1c5c30cd93df631e86aa9ef716643364f79848a3a326bdc0cd03d10dd62a6857686e70dd41b9866c8dd30b8c6bd86e9045933a66748db09eef0dbc1d54f7588c60f227b9c4a3098d3dc6345830c9edf18b43554f6d85621c7a7b5c4a109fd1c060f98e950e0208b27b4c063039e034a7b3c2b105953d962a686ae9ec70f7c03886cd0e9e11f23dfc0510f7d3b960e18ee49ec307440a64f5f8c1217ca7aec6370d553d6e0798f309e8318147a04f598b1216b27abc6051eab18842f84f31808a3cc27a9c51f0f2d3d4615982ca9e07018c781463f8c7e1a9a7a7c0f7093a18fc7134f4d8ae607b27a5c53d0d4d3d2615881d31ded3d1e0e98e369e8b128c3904f438c46034a786c1cf00c63c3271bc2bf1c6d3d062c485f29e7f18142f94f3d8a7a132279dce3d04390a2e14582890d4d3ce6077843b01493c5678a86c49e6f0da41d54f3580560eb2799c6a30c91197e395865e9e6305e47514f2f803a085a796c3131c353cae71e821e9e531c047464f2788e20da41e44e4b836a392a387c0471d451c0e381870e9e4b053c0f44f2386aa0afc3554f21820e0532148c4950c910a3614886a305193c7e24686489e3b0134075828901453c6e30486a69e3338fc2d14f179cce13fa78ac6e302693c4e0778439014d3c461b483ae9e13182c1494ef98d321ce41ad4ee78a7607b21b7c36f06da19b2747ce931d513a2e2a686aa9c971b143718eba9c8f03c40ba8e0d808a3a8a2b4c7b70ee615a2381c7031d191efe08387bd82da048a3ddc1571d511ee607780a28e8b1d141dc413b820204ea367c0850d9d08be02e822e8f6b06bc745425181120942383c4510e0d08c602f82308f67014472547af835e3c223d6c0671df104d60d781348f4b0214773479580a2085a3c8c3df1c8d01ce02c807280df0164037407580b201d2038c05900e1178e34785e28bc31a3c2f045df8d1e177a281c6910a0513fe34884fe8b4319c42d045a38ce2168a116c05d04590266042809884a7022412943b980be0ee21dbc05f076d0ef602f83bc8777017c1dd413b80b604ea09bc05b026d04e602d81388267016c09944c18ce6130225fc673097d12f633984bc8d0b19bc34243158d260c52282c6910a09140634885008f1f1a44706431b8d260c6a18cc69306310c5e34983168d1319bc34444bb8ce612ea2d2c6710b491676338859c8b3f19c42cf407980c601e2377c7a50ddd1df63d2877c8f131ed43d947118f6a1c4237ac7b50de91dd63d68e8e8e771eb43c847398e761ce2395c73b0e551c5639d87148df71cec37d47738eea1dca3b3c7750ecd1d663ba87588e931dd43a446f98eea1be23c3c7950f1d1e163ca87868eff1e543bf46bb8f7e1aea3b6c7bf0f111dae3df87848e5f1cbc3b6475f8e5e1d7a3a7c72f0e9d1bfe3b586fe8d6b1ebc35a473d8f5e1cf234cc7bd0d311ede3dd86988f671ecc34c479b8f721a623cbc7b70d31197e3cd865e8d771e5c32f400f8d76003a35ac6b5001d3a3602e8e8c9d53040402d8ea89e1f03a40218ea29cc302447304e5d8122397272fc0911cbd39460288e508817024c20540ab811a) (ReplayFast.packedGroup 6 0x4082000c0df048e0a6c3ba8e990d8a000403750bb80c242d47c783d3189d42e66ef83dd1bd942de1e883d71bc92f0e5e683db178542d61eb83d51bf142ce35486428e03091438050b18582091c6ad50af866a0642856c06700c2312662483cf188142ae2519000a14f151c0c941e382b206bc0f150a1803e004433c8677075d31de2908c7698eb007c00883af0c260eaa2ddd09518ea16ea616c3d11bc9309e29e8f728dbf37ac1ef8dec8b77428485385ba8d77091c3ef45bb80c23002002c7430e82390c36d80051d7516de2c185f90b3d08be2c385ae825f199c26e4105985a309a081c29b00ae1b6436f822f0d6a1ae42dd85b70206041411686bb025e1e7c34187d8a15316042ce50a787ae3352850c06719993fae29e8fe09a030f446dc4c7580360044094447780ce428423b8dbe98db31b4680819f18e931b60d0819b18d90ece33b83b29947055c651486d894614f47f5447788ee0f7c850886ca14b14ac2b550a3850e0b2a436c0671bd911de85084770d16019c03090a309de138c278856710da21dc3ec8c1b0a7a05dc7f050a3a14201840338c46a1430f541e98f8f80c23142607c01f0022183c30683ac97e3031c7c74bef97de2fc40cf8c0e97df06840cd8beea13f36d4618509d8d520bfa84dc4150761426630685ac82630e2c39e86c6825f04c40978e9e9b6b0f541ed8db49aef18543534d5b80ce01940308c251ab609246bb509780ce018c26e509580ce018c849c4a309b9424661a81591809423e0a88c04a11b42340ab815d19414236657815319bd422e06580b90c1e1272616c2431859422603380650c4e1742833d0670f8d421e032806306960b5417f508580da3062841c245189d1f9634f87e4a10317a42f585ca845f0a6c117507f866a0cb283ec363079e0eda83dc04301d201ea720ce41079141e623883c8a0ef163c2fa507586d6102a0ccc50d033104ee0da813aa0e703ac0515071895a0de4336506f802e048a836c0e900f941ae0f08f0b9f7a1a222f2c46d0bca0de420645c38a9a3a2c7b28fe3209a3c2c2bb870505e6128c33c84d9098e170c71250698f361e1c2ef47658f0e1d92833c11b10051d863d0877b0b39069628087610349415e04b9056a0cb189c3555063894619b2830c5830b39417e1c28feea0bb101c223505b8b0e16b282cc38f073e00b282bc1a91cda12fa783c0151e0d02ae02780aaa0ab089c6be50538b0e41461e185cea097189c32050498a8215b2821c3391cfd406e19c86ac9f9f16043388e1a9f770a843ba4f55a03615aa3f7c53b0fdd3c2e2518ea18a9a136a414c6051051329e3ac84ba90cf180c4334c57995e329c0ce8c569a0714cc6814d1586723d923f7c60f1a291fb604980910bfe17ec3f68f410fdd39d6298852510c534a604680130122008c10e82949a4f02340488293051a1854644482b8cfa19ec4154d158126023424784449a07024c047854b0a2d219e04980910bfa18044334cfb89ce31de25084bc9093024c0478535109121363e5811b100921262528518905b004c413c023042d0b9e2a085008313209c0c487f7004203040a680c306aa0b9c716808f18b222040c58d1485cf05c40b682e6904f06243fb868b105e0cec42647e59f2a0a521a0c79b0efe16720c4cd030fee0304413834106721474350866f0d2602dc62c8f650d5a39fc414818903da3a8430c818b0fca0cec425884918ee1f9a410c7870bc11f96048808f0fca208441681df049e33ea681c08d104e1a843528091052603043fb8341067202dc62c8f650d5a20a40c481ed0c7a062c681882d0676212a681cea11a06023c1fc8d270a7a3f3c6964d27907e0cec4114d038126023c6948d030ace349a658c5870cd932a614a8c898026008c10e4c778b0a17f41278c739f76178235ec2cf0cfa1af2433c86b1e82219a62cc093011e1f02420c6930f1120a604980911ea91c76349904286831fcc06080c306aa1fdc010814d016e024c046882903123e140f682e702da0d040478d1485cf0234047871d18ed06260c482e6905319f4167812d20a5209e824904b10520b9a38ecc591962067c63942e78fee209c33e82cf025a030c060808d06aa210c19d8e7505ce316418b87250e3920a6060904b1fc21fdc061835510823d9406080b703da20a2420cc8910823d947e74841825a062c046808f195231ac0d08e751eca2102644c021031641447858c8898ef31dc67f48299052062c828c08d011e414465546c18d821eaa829c18b0d7b0c5c35e8726a0a334140d08c6ea097030406183552095413e0108013025141362a68578a09741240c487f703160084060814d02da023c68d41898e0a0084060814d02da0622824c093011e3fce25585188313209c0c488429da700c40388ed30f49211e43284e510c120a641284e51051210642084e5108d3f3e75084e510820cec4124ea1908e0cec4144e758cfa0b3c19d8e749a833f3c3cb4d379fe612ea648c6210c893226046808f192131de65481a118d531660cd819d18b120de0cf8c768f8312ac2aa851a8313023482483410676062441a43419912067469b4189a09206243e08093011a020c1a08f65106e077c6388d3d033e13f46578d4102d6135c60c8d3f1a76035c277836708aa3a82824c08f19fa34540ef833b1eca20da648ccc11a2e067c6485047856a))) (q (q (ReplayFast.packedGroup 6 0x3412422c53909911f7e29288e88fb303ec07b857c8f23161c2e546df8dbe313c3c88c508dbf42d436f4199822a06623e9c06101d238da3e1c3df0ace11f23dac0e91f211d8625285148e7f0734095472f8a4a39e2396c66d06de1c5e2c9802c8e17080472e46d98c220b2a35dc019024516ee12e828e8a870abc11d4389809e028a01ec3d9084600f406d844f06c641f439f87410e7a1d341c484e708f111de0438101036a3a7a144c5ff0b39089633d85810ec21a12001c5ff1c29000603185bb0006000411283d719ed08960318061023230341e983cf1816301c1448bed044a408403180610ae6068460143bd8a7a1332187c521094212ea140c50f032504d610b85b08003000409a90bd0a9a0a02145c1a1033631ba140c00307ae37fa000c001026a16ec0a9811900c6018434587d903e205f2000c003051601842dd811900c604d40a987d302fa075c1e5828107ae30b418787c30d0219bc033806517ce361c6fa845506ce422444190290cf618f43418dad0f56000439c884503760d6a145c281000604d41eb85bb07aa1a243d48773216e0a2464e81a10a5615ba140d0bb000508961e5801f00220a0484a83aa826b000c85d85bb1f1e046411281350796032c05c849d05033fac345872f09c613a4442422582aa0464033806300c205f426f82810a8e42b41448bf104490a063e9868b09de1f62112c06117dd040e33582fe80df06bc02bc0ff1d75000e00181030b76019c0378da7044a000c2dd81030502054c06f81190796031c033806500ae1b7c1878d831bce0a6c38b86c51e9a0a2c6f7430f803e00442168e211fe20eaa145c1bd20790a2605c801108720292112c10300ce42e209ac573204101be112806f026908961e58067181e42e209ac06702320f2c06580b9003e004409a86df217212747a783ab075a15d426486670b5e0a0c396413580ce031c05c86df091e07b2037c067179d000e00180671a9d000e09a81030b76057406e80c70172019c0328063003600440d0819b00de36046788c951a4206bc051819104d20c3c0018e9704f635ac6c98e9503e60a8477140038036031c0c8830f00c6019c67880651b0236941128717048e000c3628dcf0e1640e48098d9280df019c0318cf300ce01946c185bb05120684033806f192d032629b844480df031c00d8193019204d408185bb0172004405280a300de3a5c13d83db00ce11dc2a18437077a35b46ca808b048a0a2a2a1c3db00ce377a23bc06708a211341de84370a1e37721dec0671bcd01be0d7801b018e0644187815d01ba019c1128477077a01bc2268de688ef02e400880a50146185c063801b032614dc033843717861a9a1dec089011636446d18329048e000c6e6422580ce006c14d82a70542368481c8d8a80df02e400880a304d206bc07f815d01ba00cc03380570eea1b6475786c50e1a01bc38b8871044a0ef47678d8a8513066c0338d24819304d42dd80670d4a03242bd819b05123492145c2a10f690a262a38bf0819304d406485bb00ce31b406486a50d3e040c2dd828b051211dc3ef887510e10a26033819b1a410326081806700ca0a242a18c9518fe11dc06486bb19090326032806718fe032405c87df059609141418c7a8a8706842dd4289818e02e400d8011215e028a140c06300ce33ca09ac5bb0796032c06380b900ce006c144849d211604d414085430d4e14dc0c98c6c8a87019c0d08b188503032c05c83cb21161274033843b179e1a9a09ac2810b76019c0328135034231fa09ac281020616ec09a8067048e09142a18da7050635b22a1c0670e5a150c6b0413582ba0374019806700c601bc36286e30342318c07f81348503032c05c83cb0512127408185bb087210cc1404875819202e48514871a162019c6ad82451ac120ce0338011003a3e545c6472d80223cba2a1c0c901720b2a144c0670b76040c14481a1192d0a260cd80c70172006c00880a5087210cc14483459f0a064a144c0671a3a0f74691428181720044051819b02ba037401980c700ce0194031805700360a0414483350322347c6858d111a3a343c66c83651d2a03fc1a286c68207040c2dd43bd8172004413f80a2868b02240fb86b48207019c0308c4700c2019c0318c090796031c05c801f0022055441984b509c612e461d83ab068a3b9c081434580c2019c0318c0902aa0464063801b02fa30a43e98c15214e137a081cc7500c2019c58086a700c2019c0318c0901fe019461280c70036150c75d86eb0e5a040c60a8191077a0c3c61c82a705c60d12081c06100ce018c604801f00220eac0328c250172021c0cf8bf31fea10e40518c43188a0a04143844d1856040c0738e9a906701840338119018e006c43a883303263052419c06100ce046443a887717e62c0405c8011014a028c86286171fd621c40c58fc1106543160338061087610f462283d9187530a603080670336306a43bc06100ce2fc40cf8c1490eb019c0318ff109be151c345872f90ea13bc43b43bd818e006c1de454380c2019c0318c09018e006c0dd81b5187230541dec31f03210a2e008801d0516085a114c53d099d040e14d82a1185101ae13880988013150c39786ec80030a6c12380df00ae000436d814f00d61d0408183bd001208a435b50c385521b3a860c24f1c051afe35f8688a17f199c27050bd8a82) (ReplayFast.packedGroup 6 0x42c630685b2a0e311847f24d6d8a5635b26efc01f2162393c8388ddf082141c633c860f0a7a434c209837720e142c600f84a5216210cc26c50d39f82434a858c01f094a14d428a86790c1e1a9c19087212162443c1d184a50cf2024c84a872d094a43a2575c2af0c852b2e56585230a3e2b42565caeb0a522b2a88ec5930cd9446e29e84c6a23314ac2928aeaa22f276c29189f0a22b14ac29289f09f5719bc7d54dcf83be373a889c6690655444616a8c6ca21f129429a84c6a21b183482d510b8b1a084c2d751098a6214ac568510788da191a566c52b0a622b32882c52b0a62276a881c53113b9440629a84a521ff015402884cc826b183409a4abf95b6148c55f50fd8c1a190287dc67505aa19b256cc5250a562b6270bc2d50665384e2fc8e1320c1007e00f8e4f1ede385a87cc6010f11329e6538780a1ef38fc83050f589c60e1425d491988c22462879c055075d2f9e2508d369233123c207431f812e06a200fc01f0c1e42f200fc919217a14dc355861920ca007c1fa893d13da27ac2fe85850bbe1e343be8be7063e27a25f3d06513d62f9c4894919a17a14dc48c831f8cee0c7c35350c78ed61e7a18fc875063e1aba48cd0bd003e24626e6c5810cf6385248cc5371a1641948638a05133a282448c86af1b9a0c7c43a49198b0219fc4a28601141a38541078918a18f14bc339906507ea1aac30c90f120d2431a878c5f90bfa250a877c67b133543b627289fc9fa716cc2d783a51fa539de19c8e76a1d714ac53b4ed79dae1922874cffb09b134de3398d36a1cf123c2bd50e58ca61a12871c66b066543861af81df03b222aa86fc48d0c81437625584d8a1b7123c32050c78d1e280c2c2879b0f0e431a86cc67b0d09435e30c8644a1ab0abc07982ca92e717e44b941358056006409a50d381a202fc8694ad38bfa17ec49d498581f60b2a4bac9850c0217fc4ba4985930a180c56949738bfa17ec4b94d6b9ad6098a869c2cb2169434604b87b70e9210aa09ac37906d604d255dc52f0a5614c455d50cf809a0292537c53114dd43362988ac0a197077c77c50c985820a3a863c5df218b1864355401f803e42f62198876a17711842bb50b9851e0a4c02680a501de192285bc5fb0bf22b327f2cfe5081942d6230846d0c8942c6259818f0a29402e230840c9d9f0e1c691c5ff0449342e1a586ae88d317ec767443386e211a4206401f8866348c00f80931a1610bc19a86af069e3dbc80550ad8bf21e22685cd23215a033c20983770866393c68590af839e1382685c335019e104c1bb8e4f1a160cba856c335086642b419886651f8142b6691819300523dbc20950a78d1e160c2fc859f9c7e167a805cef120160afc3224d23866a14dc1ff8433012638dc357834d1f82198c691900aa0d31a3c2c185f920d1402e778900b01a5428e25184d884f309e4322505d8a7a4172845c4130906112283ec10709b539662b58e590d0541b6049906d098d41c61b584c6a0db0dac0168109099141ae3378671140d3e0e7c18578a0c70cec6d0505d8742131a065c0cf0299007e00f80caa0af0c345c340cb8196104a81ec34b0d6540de7788644a05314ec2478576a0271d643c050058316345a7fac4131fcb0de41b585ac9fb708240fd85ae9f23186480d4d6b855a35aa7c7c46d0c813d3e257802c9e9b051c26f4f39828200b2797c66709b13c7e17d8ee78392043c0c94ee388da41c42094ecf8b0a1ff2219cf6f08653b1601682dd1d3f12bc3364e9b895e05242704e95829212bc08b4e9380aa087273cc6190c81398672784d89cbb0c943574e37869e1aba219c4331c9e385e2098ddf86ee13626eec0e70dad373e1af8ec50d09373633a86a68d0f046c3434da5803208726d1c3c310ed10ce29b84331f8936867de8e069b270e9410a85b09b2319bc33989ee9b1707040f44d618382034a288c055052d10ce219809307fe14446b086ae8ffb1a3c7f2400180021ff26c1c7a10d05360610e82969ab719c46ad4d6d83be068a6b5c2b90c85344610082b504cd144605e80bb04ce009c0c844338866144429b83ff0806024c19a818f04b2348c6b5802d0926112402a82c9052d10ce2198d109ad709540c680d29ac30adc81c81cb0036034a6adc68f0bf2160c7f24d2380c6019c2704d218f261a2268fc2b90c8d3476349868f1361344613d86489a1f07040f64d0b8392138267dc305176933c627184e513a9336627284e7116532562979056834b14940d24c8589e641aa3e1c0e10f851f9634d87e498ff12ac7ea46e9854e1ba23e9c0f703d9168e2fc85a28b7702343e9406b8c1616ea01dc03b00d531ee85b90b898eb148467d4c6f8a6e4172636c67920c5084601a821098c70ac481b4c438c1e3c7a128c2a304a11c1e072870684630a941184281839a0a0261cc0ef014930b60e38f4c8f5f016c3d747a581ae1e92615c6071fb506660e681988fdb180c3f64c29808641b2612c04b1e71179e2f38e60982b0ad470b4c0f881e1034252836b0999302e068840c980f11cc15c80d297e71e8c3424bf183f208e25f7c2d505f12fb6252900097cf083c300900497870abc11f4b19804e005410e48e983f208f2442c5890c0e16ba441ce9300e102a607780a890ef12ac2aa84d890eb15547e2487180a204a241bcdc31b9617746c745a3870e168a145c28b106e)) (q (ReplayFast.packedGroup 6 0x16242f752198c42190a90bc6210bdd1d8629a8760a2a345442b5488381ba1ebc0198882a42b163c71752138a521e22115c22b0b7d48462f4840c85cb0b3c172520f87364262760c4ef1d8239ea906c12902f9482e29384e51cb14826255855509c1481e33482fca40b0b3c19d82e49f6f18846154fb3866a3eca717c60b1f6d2466207860f123238ba8edc5c911e501be0a8806ea33f18148ec50618bf2467a2f0c5f90bc12b662978ad89b27185c6c945bb8bf2418206cc1d30b7501ae19a806a8077036401d4c6f8c1231ba885c53323b53abe30a910a8e4719bc391444380b63aba002c05b0009110622186a1088143e633890f88af715342bd52038a461e5a2e1c5390b8547de29991f6a40315342be46398c721ab28ffc60d23fb460473f51fb80a60eaa22dc0f908b5124635682b909220cbc08981929f7b3ef43424fbf8c5a3efa8fcc3ff0a2539b62a88f6e897b1494250811b097a39b43975033856640ca8fbc54b0af542960ef90a4986b330461a815319d547d60468093088d47ce63d8c50a3e3052409751ef829213748e184daa3db052417e4e9f92f63a7a89ec1471faa19ac17d40a781d2029a88bd13d222d47ae2c583950b5947a6290852d10c52f9e2908be68f9f47a427784f30f9d47a63ea84f510b1479e33482fa93032604293852d151128c60a28182943f287c518462b8c560a4a8f2ce05237d3f6e7ed82668c57187c3158266a3c7163456951e19ae231441228d86a3bf0a5414b82c704cd47761278272a3b7151c7e2508f9ad2324c1378d8ea11b423460c908f17f9476630f85eea3af023c04883309947024c65151d583a60cb2883c483220d474e0bc830ca3a302dc06182caa39f0be48a6830ca39b12ac33651cb826a10328e4c2ad056617ba8dec5890c1a08bc30f90310bdd45d612783149f3f01542d641fd8cd207f48ba41c98392043c0a64ce1804e3e7a659ce550b59328e1b5802c981b303452484e914a5303627291bc97ff30346598ca317fd30368e38c0d02ba33828e3c15102a6307a79cc17d00c63ce28dad1b5128d451e1bb840a943f451c2778a1e9cfb051c73e82fb238b0aec11d51c388de0f228e0c2ff06093c4e2c4860d185617cc0fd8f12943f285450c84e5143d46de32491b70c8546fe4bd866ca37b13bc52251bb83a6137a8dcc2eb09b946d64d9824f14193c4e2f9862504c1260e4b284e512c125ee16b91b492db013c78944e392da260c271897aa36f119c24e51b585b200b2570c465093923ce15e823a89e313c446984f3152913c627684e511a90c466cd8dd7062234b2275c4eb11e613c457051b3860a371a8d8cc371b3e091c6be51afa0b246b625782d90cd946ae0a38fd509be12b41e45149828605f251ec66b05f128c651e8a3094f745245368a7b09c62a0a8a4d14909d2139453351a985be0dba8d3c053024d46960a584e08217042c086866c86f712b41bd41d5829607528d1c11109b923c6258840c87fb38d471783fd1c75236e47884e909da236a478ca9b09ea23c2218c4310d4d46861c290f69ec313747b084d8a33f160c2ef519d869639fa8cdc34b1ec946661be8224a3270e1c8c951978a9a41928cac9d7070627228b3d1670f61464e1c28a90a2630e1c8985191869a463e31786aca2630e145434491869a44c419544818922120406940cba2de032a3b2c5df0eca140a896c68f0a4644b28c6c66d0e2f164438b518b872213328c4c0e50dad461e4db8f45136943162a090c4a30b015479551838c1e1122388c7110e65262630085f91311404e3079012a303189c83286431e9219028bfc55b0d55404e31390de8b47404c2d14f179e2e1de22e8c3c30ba117862c185e0a1ef1a3c87b517d841e222a8bdc4e3070a0c3a410c79b0b0620828bcc2270b7d45de2ad83c109bd10a61fc842892eb1584214497392e625d2853c671214d38fe34786731c7e168a8bac5ad22e7015410b44f189e22a728b8c4ad077e0dea8b7c46b081d45b6256866ca2d71184207516987ea0df421f51679cce1402564c6910d1e2b2289ac5412269459682c85aca2c70c047164e819d020eaa8b0c46b0819457e2c39152a2bb18b42438640a2b7172c8acc2bd0471455e1e183f0a2ab07ec89951538786172a8a8c5410d5d44fe306822e95a718342d74ac18a8241924bccac10c0617ec4bc4ac1958217f44b7494595a644fc4a2514f89421e3a8a6c14705fd383e2508e0e9a6f194469b4cb18cee32c24c0ca850a522a524b8c9810bf617f44b84981959e180c4c044eb89d623ca556c4e509d213b446a44eb89ce13ac5564a3d947a138c50f5149a29229da8a5c2c306b133c667889d51402138c4f74cf1a29633c427789c8a297273427489e6a29313bc5315147945613a450c48f39202237427188f29bff37e46aa85651bfd451689b832aa2871a4434789f6a28319bc690513f8c06278289ec5290a3e276289dc32d065e024489b5139811e0244197513785b60b7401642a7854e1c02065ce4f081e032c270513586721aba845d08b088d44ce1568262a2630ae4356512f8656179c336512d8f62399c707512b86d61032894c67705b616343364eb580b63ad2893c58d0b0e3902892ce3d042d448e16a834b0659448616a834b06552f9e3488be6a23f0dac20850e99cf6419450450d382323f827e0c6111f81) (ReplayFast.packedGroup 6 0x8c439485d90ba21e44344831a32e20c2425c5fb2259210e0ef872e9063161c3139065259a172a3f3c8310fcd20fe0498091011e0cbc19986a50cd6146241cc61310c920c64258843107e20c41278093011a024404780971902319c1fc818b107121e624692ce90b3148c28f88530fde2162432c53d074247d241ac6910d2620d2431c87910ca147c43148798a4614a443c4873842e44fa430d1e910e6148c43052d3861a0bea968c39b1ee54b3e049808d07321102966c5870b9a030405b8e7f221a183489f86410c863a441f084d71c5607b40c150df8c1e437a965c2a3088541a63389068a0ef024c0489076a19714ac86552c9818603041aa52c78c1a190a962c611066a0a4a961c091011e4b061a58e16a57f036c20d847aa57b02440478335065d23562c788d4a57712ac28d4fd38c263f4a13cc6a30c4209e490b52b9805600a416f52b7823e05040c0524b8d1e17ec29887889f3714ac2978a52896300a42588f9b2496144a95ac33504f60ac419881cb01a54ace292852b14ad29f6295852514f944ee016818f22754ac604880931e814abe12e833500d64ab614a92ab81da0292954c5550d554a8e2958788a5171a742bf4ea1870e16ea1a2cb09068a2f7a56fc67b115d1d7626d846f09b90d161ea8bce81bf2edc750834501be2b7c3e940df868a4a2c0bd92a92546053c33a8b0916b62ea401980ff01be01c436286e30eba04da8e0c6650cea318c77791c0a5533a8433a8679079633c2953c0ff026d4a8622783ba9d430d1494592a10cc63a82952c305176d4a8e1a2928b254305c45db529f922e27ec1078940a53b051c0be475d85c20c121a2d28b02320d140be81850cea051c1824345a5161a74331834509722edc5e381731c4615fc94683e309b90d165c0834525161d740b98bb68ebb4a7c2b3866309ba4a74614875ca53b0f945ef44f78cc613721a2c69d0afe03d42bc855f170213dc1a2475d83422c8a27bd28b029e0f2c27b8bb70eba05cc371806f16b50d16614807d002a0d145ae528ba516057c5c0929d01e22b7c0f4529f8cf2279a94ed28b02c22c22945d28b0cea19e44538cd90f8e116c45547938f26436222dc69d1eca3a2c1ba904d057e2b7c22d4437886e0ec294dc4391f314a660dd8056a52f16041a052959bbe144a87bc5f921ed4a4e332869f0186475c1aa51958cee19e48ca89e8a5233efc7454fbd8cfa3ef2947c55b1edd118e56f92850cc6118c06951d989364762946c6750cf233c277ec6770cf23c4256fc6631df923be56f84f311dd23f627284ed11f94a2e33c884ca513198c0a284db038e05f2943c6650d3e0622942c663212d06268eb8188a5071a6c243864108e20fc2940d0330c8149fe1f28c28a4fb126432451d983ce15fa3b2c5fb07f2148c3b251d58c16163c2f751798cfe45e2864c60d21fa49d43214fefa46e2f0c3214f358b1e47626c1c33b1c060d6412690c886ef0ddc285841291eb1cfc28948e39fde360a46ac6310b95232e00b8f348fab49f447d87d51016235433388cb06fa47f4350860f11c60e1c8ea48cb911e23542c788ff1cfe49f447d87d5101616ec3c18739119623d444c525ba4b63f82465c3392296232a46ac8d50d16240246ad06524fa23ec93f860f0c0a238c47f88d522a7189c8a9527f90161f548fe48f58c2247f246ac8d5070615043388e130ca2155470e88f4a4fb1f5440591fea3ab131c4754e9f9d3e00b2819c473206535e62ae86ae9abb07348ea4c238a6e144a172c22705c904166ae8105184535766ae8247048a358a6aecd5d049235e267cc1b5037233e2604c05900b6017c604527b894649e60a384dca4ef19e429a86a6a4eb1aac7a486aca4e714cc0c952718d421a9414940a78086029a3dec4a31fc21ef4263526f89463f5278bc5210942160c1c3828907f23c5a936cfe30a72496e02984c6a33f182c12e832f065619a408982810be5344e2c7919e98d3344c92d8c68a4d7184c2d952698c3e3e4a933c0910572116a689c1a118d10d9604480871a2504c601b8365083e04c4039c0d700e5499615c8266a40b19fc1139204a4c735a46cf82431af949861c18288a4bf15dc07c8578a4bb19cc297878896bb49745ae81a1161d49760cf819b162131a6638819b18d1496e0cf8cfca4b3083c50352579332083c49a5091806a01c2675d09102c6055c6755255840608ea929c02507591ef608380530f79397e66983d519990ee68208e5e868b0a040e6834486cf0d9c22a83b8a4a300c4038524f88c244aa44dc0971135491e00a9246a49b0b3c18b524b839a0642916c055005a0e5491652498b5248b2923c029075946a6015802923514916023821d042e490e30a85aca483080415a82389d63041c758814ca47f2fc402380bd1d4539360228e4ca47b0114093521b8c0e486a91dc4071f3548e6299854b0a2948de15e823ea177152485d8512a46b13b42978faaa46714d443a5231828e060a917c44d08f548b602a821ea45714ac7aa45cf8b220f1c2e7522988d6102a913c66b09b548962c785cca16b42d431185eca44712bc26e4fa9859e14ac7d4833b0de63ae418b4d218cde14c46904e619c763982910c055194520863388820a43f16e46df44639dc2118c26c521d840608f23edc091011a0a343ed426588aa0d9c1db426184ca098410485eca437)))) (q (q (ReplayFast.packedGroup 6 0x19e4164841b08462e3c5c5836b006e0ec45c68053089e2cb423e819f0abe343c5af41438cea415a01bc06708ea1d7458980310c221a7c14a8091003a01a416482c7006e19045c9928320663c0c5ca8b4b08a215840ad85c8806f11d40a1401d858e007406e80d716d63b1c588401d805e00dc118813d0cee19e41638269003a2e445e28b7b1d8e09dc02a8745163a1f9484d8ed2803b00dc09e8679086e1eec00e8b77162e06844388b36803b09dc3f286770cea19e413480550762105400e8b1108fe3b4a00ec67700aa087400e867904ee1f941d88415027a09a43a288711da62c2c01980710d9a1d3c3e1819b161d1f0e383847b164207ce22581cd03e51eee33c8b6b17162c4c0d08b2d0dd3014c0944437806e19dc33c82851716013c374836b086d1ba601b82851716013c5b586e9027a19e45c787bb00e200cc0948b2c8f771134366874f0f862e4a01bc0370ebb0a145cb46e98cea1eea369c04b025100de13482c704621ba401b837d027a1a7433c861108921b4c58e8b1307b609dc3a287e500e21b343a7870716421d742398b031636102c2878b0f033621c45854b03882e48ba3aec661164a17bc229916108f6105c58d46d3827a09a401780370cea1d745c88f810da61b2403887bb829e415a3aec0370cf21d1403886c703421b444388f8116791d1633c814f02ba407457d46e9806e19d45b58b7b1d8e0f6c5888f810da61b24038847f829e0c345b84231970218f433082c7046217345cb8ec703f23e540288363964606845a14231846241145cb423182ae00bc31e82c7172e3b1c13b87e5046211fc00e80111f2908c67ba8bc7254a2fac5cf8ba7179e0b841b1845d046216e43a2447f8c7a18443308157172e09dc2f782c71d8e1f9402c8269091a121c20681f303562f1c5f58b2317ae2e7c01b841f08b2430a0abc67702ae11fc7498b9688ff19dc33c80171e0107ce33b869f059218447788ef5011a32a20abc611091a10e496a8277172d04f633b8b19172e1d7433a8157061a05dc09e8029002a19dc33c81f31e0e0ebc246847f01c203745bd447f8cf219dc0f98f07002a00a41d7848d0eba19d40ab830d02ee0f2c20a830505c2053c083813d01fa1ba484886c50d9a1b8c3a7813716922d5c2b3847e83e704f433a81570eba0c340bb87bb03e62f1a3ddc0dd170107ce33a8157060a0b84186814f0eba05dc0848107027a07cc374c67502ae0c14170830d029e1d740848107027a2d9c0178b591d1e42420f9c3dd21221b143718b8116b61eec5b44157827a005400d8021059207cc778815701c2035c5d98b15090602920abc75d020e2d4409e82c90cee2c645c3803503e6006c0108ef10dd22dc40ab80fd1e2a2c0a374c44b0dd2053c0f68bb50abe12242e48bb28dd319e409241f38eba19e40f9814f024907ce067813d0036008416380270eba041c33b8b19170e04245b081f318c62dc406e8b5101fa392c58141f396a2199417d8bab04722e6c12281f30dd12c0e01790908ebb1d745f240ad85c202c405681bb0e022efc1768b9c960319d467d475d827a01a400d80210cc6037c57d928902821d747784afb8cea0c3459945c981c23d8a23bc0df166504f61648015161201f423b801b00421984163861115f61904580862901a64144320813d0cc6172426e4b01858e0b2400a84771612009c332823b254a04fc17e8f5b259d2bfe2ae84da95f7005403e801b0042198c1f2848701a604f426e486982ee1b5e58380df15e912c633a830515f911de75192d6868b106c0d08b788287184432086770cf20b2485083a910d2050c1d7802b00520dac7ca81291dfa009420a802f0cea0b241a28ef108962c245ef861d01c211ec3a686c9212201c40198b2c868b184434e844504f60d840148025082a190401786650d3e0b2464084b1032e0d14357835325490d160d58f4720660744604834508ee2f7c5d383651782038422782a30dad11de5e68bcb16aa2ce45b18bbb17462e34070844d00660a8c0fa8476868b2c145808b0315f62bfc57b844f01160a8c8c441438cf219dc1d490a10d3a199434f82c9058e184400b801300aa028414a844508da17a4069922524c900be1a28bdf25b22f1c01792a5079619dc33a86790592184485083a9090610e45db830d25aa3bd40a184f6a5ab19dc34f8679052a1f9487952cda08e411414a402fa5aa4b641a283cb0cee198434f8679058e18441348bc717be2c2495283a91dfa4b3431e8059082a10b400b8013005e01545918beb17ae17b43d6829501ae116413381ab0d9e0d241558bc0a5b34b641ee8be4a5b34b5458452d78cea0c3457e52a58cea4a923f2c02b00321f9296ac3cb059201f402292cf968647a606f8be4868b0d141ec8be4868b0f2c8f48c29068a2f1c966c04f1df90d1623a8344a3d3184423a864107961a7433b86650d3e19e416482c7178e0ea48f48445052a17a4850836b08da3bd41d7801704ce48966ae8ddea3d31a7433b867907520154222836b075d187633c814f024a07a41868b7102ba2cca152c2a50c3944b630f922480173a64002800b076d39266b48d7d048a30da640ce4903960caa491c1e50af9223e0e68509032907f60fe8218911b22340ed81d91245223644781df1119091e65e8c01048e32e2633c113032121ce2ff895e90d3012403e48658026) (q (ReplayFast.packedGroup 6 0x7cc5f140ad8baa18f4246900b17d217745e940698cee3862017c02f00d201d600e8071a5ae051c2584069805e0b2403c804302e62ccc01782c900f2010c0b98070808719d41868074805f00bc27b4035889e159c1e9847c805f00bc00e86650cea19e4164861100ce00d4186830505fe01a457981a115ea413c056866300861902056c0670cc63d247ea4069805e00d47ad836280873d1c7ea4037963e068459f403583ae007434e86650592184417e84b1162a0684599804500fa2ed475f83e507c62ecc2248bad0ace108c511402f89ee1994330828504f6082c00e8611005e190493f8b08805f184400e813d0c7a2c24033808d0d3a010c61483e3005a0dc421f87b4803f2e4c06f8b2c803b00d406e8bb70cea0c1403482ef05da0b84186814f003e09ec00e813d005e424436286e31d4a00dc38080b1048a3a3409c8b4e806f19e45a687af0da62cba01acbb70cea0c1403482ed015a0b84186814f003e09ec00e803516de2db41228e8d1d4a1b1401b4069815a19d45db8305061a007c13d801d00d204f433c80af01c21b4c0be40e185c2053c0b682f116562cc459a8b2f01ba0a8c38040af815a19d45db8305061a01a408c929c815b19d45db830505c20c340a7801f04f6023400e813d0cca0b24134817702e202bc0f2816903560bfc777844b0912037c5ac80ad177e2f6c07f80e1174a06f604492ca83570bb421b87dd1cda318a0b4c69d0cc62cc459381691652064c85d9285238105a60fa82e11d521b94375870d0d7209440d540af976e19d4186817102ee0c14170801f04f600741648269015e2cfc5988b2703ea05a20d5cb3505da3de459741698fa6343c0d581c5165240ec59a86e50e1a0942057cbb70cea0c340b8830505c2053c00f827b003a0b2413480df174a2d640fa80ff015a04cc372870d0fa6343c0e28b6704a22efa03acafb00e3037c5da4037805e01d200fc01d006a00bc05780e102d201c436286e3003e2c5401b8b0b01be2c7a01bc675060a0b84152816d1daa2c340df8b10803f02bc070802f003a00d40b480710d8e1b4423a86110d3e083414a813d04d23b4c7c0841508360a9c1648169005e09a40de80af01c2007401a80710d8e1b447c08ed30d8a1b8c308869f041a0a5402c813d0cea19e418282e1003e00dc094816d1daa014c5bb8b53037f06bc09c403782d200bc13480af01c23b4c20d8415003a00d403886c70da23e0423a86110d3e083414a813d0d3a19e43318b3704622cea00fc415010a1a7433c86630342067c01b834516ba2ddc140903906d62dfc5ba801f08a206fc2f4877505562e0a01bc03701be2d9a01bc09120720704687803703250a9e34e86790cc618445d68bb104630dac00f85e90c8106f633a8679061a049457d81a1033e2dc46c58b6082d30b240a782a50cea053c18686790c3a049457d81a102a62dc40e18b50815f19d433c80af029e0c3409282a8815f19d4057830d176d02be01786110d3e00741068295012204f433c82c904d202bc0b48129002200640298b2301ae3b4c92886c5037a40e41188f491ef908c65bd819d16c906f620a80d7010a016434e86790cc606f45de8b7b08fe06c40ce801f16ca17a41408be117ba0aac22f8774837b18f4356416982ee05a411886790252004402981bc8463199417d924116a22c545d58b9b01ae0b8c15341bd8d3a071480c81ed09122c742bb80d71da611ac23f40af805e184434f801d041a0a5402c813d015e2cf4585863d01ae49445a386c5037a2cac61686aa837b02140ce8b2920722cd40d882ab0eea3e8c22f8b3b05022d02057c6110d3e0074106829500d204f433a82c9015e2edc18281bd229218f401786110d3e007410682950122198416482c70f5a172c9668231090e3bd43ee8437848a2e7a118c6610b9627445f58bcf0b722e7a0dec09105920b1c23140af81222c740d0819f16f62d9481c81c10326343c5d980378d3a199433a8663060a3b9417f90bb1ddd0076017801d0eba2c8a00ec0af0eba00dc13b87e50cee322400e813d05920b1c1348231037a108c5e341bd81c219d433c8ed30f4a053c36a830d203a06f2118c0e10cee19d433c80550762105476987a5029e1b5418691a7037b2bec3a7815308f62d442258f02815f1d7401b82770fca04f433b86790c2209a421b80af25aa01541e583b1082a123458e815781ae3b4a057c677006e32243ae801d058e00bc11880af163a18f4592845f08ba2c844198ee0815f00bc11880af027a007401b84370eba09dc3f2826902ae3b4c20a81bd08fe18f461686cd17b2117c5ea46cd88b2107c5e4447f978a107c5e842318eba2c8c09e8037086e09a406b82311da510de33a8679029e0c3480e82a995f605845da42318eba08c459142a58cea0c3458a4231882a1d7401b82770fca04f433a8157037a2f5c20f8bc5174218f45e48231029e0c345d64231806201c4362873b054906f634e86790cc6007a0abc2770cc218442f7863d17bd007e20691610822033c00f81910a2900de3ae801d00b21a7c16482c70c2209a414a8b130122021406b8031005e050c0a780711da61b1401b8b910c7a055c6168b9917162e5420f845f171e11847818b4b037a1dd415582a917122e140e28065203100de3ae8b13006200bc06b8143029e01c4366874f04d23b4c20a801d0cee) (ReplayFast.packedGroup 6 0xf3c61e46db8db623341ee83d9188923366ec83df18751b6e36d8dda9163427c6de481b8a76184c2458399087d20660ed81df119913fe294838709ca238a20ec66f09ca12843db8be70ece107427f4687968e1a2c506868713fe270c50483391032274c2778f0a90331a2c506868713fe20644f684e514120ce45a38b289033282419c928f168e1a2c506866f0d0e27fc4e1881910363d1425189e1168214a48a189f71f7a32144ce88b11faa0d4c1a583510a8226c4069818b140a1a64598872b1693197418b4a09a51e2d1c3458a0d0cde1a1c4ff8819103635e43568e7f0d5e3efc50485410aaa19ec8a189f70a3e3b044e98e5909ca27b47a28ec3140b278440c881b128a17fc7788b3b14092d1e4e1868703be27fa5a0c5550a6a21dc2198fc6967b08ec822858d0b5d2cee306927c966f155c7b74b3582420e742654b33a2460b541a58f1e966314940c591668dff19cc37f4b2f8786428a128d10f04a23f1a595c6771aed2ca678589c288cf119c13846878d0e1a2c50646878a9a206440d868724be15e47b281c525212c9e59081e503ce3efc35546878d0e274c2a685390a7614cc4f689e113ee13a41c0830f0eb21ea48744687892a153434386a10aed1a1e3458a0d092a153440c881b0aee15f429c853313da27dc8328a090cf60a4432080f71f7e079434388b0964b11c40b7c3f102de137a591c67920052c8629d90e6963b027c1fe46db8db637a2389d1011e55053617c814c84eb025c298871304e917d63188f930bea182c60a4b1b8ce219cc54b4b17852e0a3419a9264962b0e6484c472da5021922382c4a5109219e47f1854722163e1493681092042094426d857d0e0a3e2c26c82d50e5a3fea589d2b906e52c4626e81071ec12c3e17d82fd057649523f2c5810fc92c3610188f2961719f4583c66f1d852c1619c924c89e3181c27847c386721f0a3ccc693059e1e62581c55518fd2c062aa84ab1fb12bf67688f3e95f719a416c82d720b2426257ac6bb0b32398c8374af38bf24682577c39924d52ba626d84d90292409a3aec46b0eb92b7605e8d7a8827112429b84130881290679186ae8cab38a423083ea8ad329240f08a4088c31184205441d882e10742b4459d8f2e19542ce48f591ea3fca56dcfd70e5d2ab60258c3894b703ac52cc04b014928de2038f5692fb13947d548fd808e01fa477c1d31cfd21fe305825d066a0a521bcc379082121f63078e10904317e4410486990d234c46b985651add21a6434887d048a34cc2b28d8890fb30842b28c5290d3420c6c248338c3e4852312c6251e851f961c38288877b0e8c1de47dd8caa38523e9c4a31fc249ec2638121023e0f1c4bd872c8f87093418a47bb93e21c063808e8a8f5b1944326852f1a811c0631387008ebf1124222875d86d6104a3a2c1e70af91cee32691408dff14bc37f47018c4219ec574870115dd1c7605f8f6506a615342be9177028e07a2380c67b0cfa28dc2a68d0b14b23d941a983390b862b6c43e887f0ca619bc948849b0a5e1c744be82c90c22192237fc11b1a811aee01486ba84db046c4f2426b91fa23ba0b0c26d190e31f41358c8282b730d40ad8ca102c230120adc15b02aa2ff2371c8f30bdd1b6e0fa83db188d1b5673691d901a505de67581768da7128c82e46cd8c064342114c39704511b2e305825d0be50afe33482f884e30afc81a426f8212064a136c26d1b1a09bc6b1426d84e209b46af46b583f2411410c91732219187620086091f25170605e82388b7307e415344f98a12064a27bd2411d0e0a52005c6ff0d95001e0248ea2800b113c0d7815907a60014003800a800b05641e981af000913c62c485b089d7150435544b18826103429b851488ff099c83f826288fb171c336410f85b2043c17b847688f717143364477a0fe1c2c19942ab88a60aac36d43b78b6a0eea002c005076d117e0e58d788897410413344378d421922216c1cf23750dde376874707750d8e0dd82a8806b03940df80350e9e1bb21b0c37307910d1603080f301a50aa604482a30db50a9e1b79010854b071477942818ebe13e213dc46b06ed0946216924e84631d041dd420b81a63efc77f8f6e83eb07d461f83d51bc107d61e683d1189900fe347803e83e713ac2788aad09ea13bc47541c189da13cc56e4169a1b2431c0b441ab98d2315a0bbcd3f1832056c66f41698b02170209ec15b02c2058c64f41398956136a070c335190102c600e8eb2815f13944de407592f60bea021c893023624f201fc6910d26296a01bcc5b199100be0178ccf083e317a017c423082e317200ec01d005e00dc96b8af710d2007457e8037806e00bc33a803f061a05ec59580df16f900fe5da8477006f00bc09e867905923cc491e817516e100be00e813d0cf200bc17084b1007e19d401782e1060a2ccc06f8b00805f04f4017803700ea19e491e804280eb00bc01b82c900ea01e4056c477176901d60eb802f006e04f433c817f007f0114094403783ae007496b8075030500be01781d7027a1a7c33a8611061a0c1417882ed006e05f401f8e7f259900fe33c86d2806f3d6c5a18f5b0cea0c340a7802f060a0bb4178806504d2037c5ac8037177e016c0d780ff0f5e09ec1428c290dca1bb45d28b9307961c343a7808903ea0a8c1298251007e1ad45b38361015a2f6c0728707037a))) (q (q (ReplayFast.packedGroup 6 0x75c0be8c29051502be5ba8147066a2e240bd801b0d0221b46788287015e445435181e1023a40120bdc197022a00a45af411d8316053c6828cdb02f603fc09b8c170dca00cc3708bd30239078688a89bb173a27c20d2c86d0232006c0d2806100c607c40be9066834b12dc00d886d034a10945c491151372229c0f084f314fd12de00d886d034a10945c491150d02336408d8b9d114110964f3811b115506965ba886d00362e2488a82870cde1a943518bd517ae06944f384b70972062c21290d913fa1afc1e189fb1e9a1a1487b85410ca61a1c28087290f8510963d087a70e4a1d8c3c285010a823d3435786ab076a0f0c19c861913fa0c5c33d865b0b7906960a3866f09ca26e45ec83390d5a1abc30c81a5093e19643288bc509ba1da43d383b513d61e142de41a58a82077c0c586930a022cc40d28763012a1dbc2b68475084a275c310875c97b3077c0c5835b0e661cd439287a321ca0c5a5ebc9f109ca27925eac86d00362e245eb89e717aa27c25ebc86d00362e2488a8bd717aa2e744dc4bd780362e2488a8b9d13752f565ba814700362e2488a82870d46062c5e9c4a10d26450434487a10e4a1d8c2808fa50a820fd43578e3306720c6412685db0be61a1a5e5c4e517392dd6057886d13262e2400d898d132e077c272911514fd2d7e5af81951dce033c0e691a503962dd41e44bc98026494a5e2c6510d092ec60ef8d428d7f1a7c3518eaf20b6161c8d745278d7e149a3e1c6310d5a1f0c8ea4b9d83be29fe3448f0b0f520ce43b9915094fb1e8c344475d88921d742224a7993c22a62143c1190d4a3f841434a53866a2e2400d92b31356227c19a87f70d46294c4f089ae94a70cd40ef89a31d8244d4642428794a60cd44d08b8900364acc4d589a9134e077c250828706fa12ec3ad87530e721dbc852854114ef3ee43574287866a268400d89ab03be2e2452992b3050e26b488689af0cf6396489a8f0a850f0cd44d38b891352128400d89ab14a6268414389a30a4e1d643a987a90ede39ec8528ac1135d0a1e19a8b8900364acc35289a114a626ac4d489a703be2e74057898b028e29dc2fc86870bfe2694351848d08920a1c6484a778d2219bc5f387971eaa0e143d18541134639ec26f83c3135d29d619c8fae94a71a9419a801b02323f8453a89a689d7188486f40af80360cd40578a5309d629d627289aa89d70cd405789a1003613ac4d54a538d4a19f408c8fe114a61a12538c6a31761294e057801b066a26845298b8903be4acc17086a30f521eac3b987391ce60d7c19c82c11af229042a087999dda15b22ecc58522f113ae0ef82e11c0e36843d483390ee635e48528541148102be00d8bc502321a942758fe1015e26e2275c01b17122f142758a7d1376062c25082cf0d2619f43378fab0d061e843928799249a0c6c19c85d91f5e1a1a275c01b17122f1435284ea90db1a9486944eb823221b42758bc91fc20ce47d78a7889d719f434187a90ee629f47f08a7714f215ac31084ea90db046433e86830f521dcc3d0872514fa1a4c7d585f90bf62f2c5e9818b14ea29c44368a7e97a729f492683391fc2454453b4bcb823229f4349867d1f561a0c3d087630e4a0b3c5e4819b067229f418d85db1fc229d435785410a052f2633e8bc90d052f1619d8fbd06762f145e54bd1860a05fa5e5c7a10e452f263d08bc58e4a066c9264bbf88da102a58bc9ff162d006e00d8335177d2f067128f2e977f1a942a686af209a07160e28a408037465c5df86a5028e052c00d4bbf8a9a2efc26f415982b22fda5dfc6a50aee136c24a84ad1ee92e9e5d385ac977b1cbc4fc4181831609b200dc54d17310046008801b00c206025d6d1ad18da048c5d6897a977709346894bb3a38604ba5d8cef10c912eb61b4927a9757042c3984ba79f9608542d94ba59d5e4592140c2810dd901d6061897b00e906060948180974715347914ba1810e13f422b80b4973f395437440759d4e01d2136c26d1151116622c86b6973b227c08d89a6973707146bc4b99a4be07a42bc4b958946136a5c7c6af06ea119c8264b8d98ee062c3a887591d721ea47e48316971722cc08d89ee8273442c7c5854702712e2619a8b6e970b13cc7aa4b8384064532146c09505820a325c0c33b24992dfe6338e6503212dee29790ea96f319a416c916496ef27ec0ef89be96eb1a7c23e82fe96df1a945b24b6d8a8e40a25b2c4ab0aaa2d92540c3df02ad23fe05081229033206454081d911fd2da603f908c96cb2d947e24b679c4a04ba5b2cf8b09b52d8e31092a888971994335844a96c3156c80f4b5f8226065a5aec11f024200b22fac58f0be9094629a825088cf03e4233400581ca00120dfc159037d149e29390f488b74a1422d4b5b866a467a5acc5fd23b92d5e30290b493c3278473f4497892e1d12380c55f0e012d5629e918a818303049494b5382d639325a8c1ff24912d3e06b9250969b05ac7584073806201ca5a3c605242d2ca629a8fc6941b181c7ac4a098c0a49a2502c4a324d927fe077929a89230d3424849f78c22477a4f6c5ff1c7d2786844918093a705548e349c38b16449a4d8c5591c6d267616b911c80af17546ef40098012015a471c0cf03d923360758f988e63014439846db847a08ec1708299088513e60e6810909f10f3e2878e3a83eb1b6c0fa83d707a6) (ReplayFast.packedGroup 6 0x64c199456f80ca00b411d84b3196115b623688f320ea12cc23d456388da4842087c0932482411c4bd90811a221044087818f0966045a281c091180d14062ca859716b912f633c8f4a8973377c59444b799ee159c67a443f976638ca213c4e909ca2592210c4211aa615846ff44258b8201f2210c5631bfd106635690330d5d0e2630a8ba71d5e41620ccc1990e7e223c264435d888a0e2421f433f9312261c2fe8af0867b1a8c89f82830c910c6e2369074862f160493042e78a961aba171c5411c390a3670e83f912e90a1e0ed84e7097908463488693135107860c58b80835326ec0c589a080171a2c0054095a2c6228a00dc67121ed002e00d8b8900160cd43528a01138a27e44d981df0316084404a86f50ec62ef48a781191fc227ba04ac1e10016282c3518b89003644544e28335136628040ef89f90316084414386870b0a207c40e876f0ada11d4947809506721ab46bc86191f7e1d944f1809f0515025600586a3066a2e2400d821103c2282c88a89c5136628040ef89f903160a1c343928f0ede15b423a90a50e66161440f881d04d20d7416086450c3218bc3b289e303520a2c04a809f1f52082c1a9899e85171a94351875e835306a46bc81eb03da3e840788195029e31ac5408c12850f27e45008a7503ba1ccc3b7835d0ada0b0423a8c908423006c2a0800b171227e450086af067227140ef9115202a0cd44d9818b0e4a1d8c18b83190c96197412688410a0a0fd414341e19582002c345833513662e244fc818b138a006c50081df208640540eec7250ec60c5c32e878e835333fc6a281cd0329069e19d86c3170106961b48b61079105a630f90de807700ec38c8eb682cb0e64506415786d2470a057c4a31fc249ec5ae8369098d002e057866f00362e2419a86a50d3e44540b2800b135626843fa89a90fee077c3488157134e128c7f0811f098e05a427789a31e8a4b441c689a5135a2d742ff87890d321ccc37d835f03521cc4820828c82d3077c0d2835b1b421cdc4c5877302d249ba0d2c7f70fea0ce418d898b1c0e05ee3d486af0ee605a62a090a482af077c27281811f9a42943ad85410e7229da005c16500362e2488a8681015e19bc19a86a50d4609a4349800b13e2062c0b489e70942055c0bd86f30ea21ec40d38c77097e0254678842713b61234224417b84d21a8c35283351712006c0578165001626f40b4815713e2279c250818b222a19bc7338eb91f4a14045c083f50a82265c0bd87a10dea21040d3809508423e244ed417b834a05ec7a641a58d0233c473d906513f905ee1e181a482af27c44f384a103161a4c0a791150d0219bc1be84bf0ea21d6c3ac8e670df61edc7d28501034e0fd42108541012a276c222817b03ba065c6558cf109d2055c1f38bf883bb12bc0a084da82f71ba4257907c82d3006c5c4800b13e2062c40689bd1016059488a86a50d3e128c7f0811f098e04840b4817b0f4207745d68723132d0776406880b0e2e069686c89fc82f71c943b1924d062e265c32e82e71fa905a6406880b06720cec18d89968017059400d8b89222a1a9434f800b1376077c0b4817b139613bc0f0417b8946131c1be8fe11012201c349866f1e8a4b441c689d913e62d7469185ff13ea3be44ce833b132905a65c4800b1376077c40488070036445405789e517ae3f342b7856b08ea15043578339251e29c46d083531329002e0b2801b1712445405783350d46062c0d281df0516002c4dc84e518ee39a48a7400b866a02bc00d81650d462e2488a81a50516077c3fd87f903ba062c0a786a50d3e09a42518fe1023e131c0cb817b06720c6c8d48b5d0e62080c0b484dd0f7a2d4c68b8d091a1a30442778211001642420b4c69f09461fec0b286a51fc21fe4263833906360cd48d48b5d0d5e1ab44c68b89023e065c1da84d71d5e26fc0b48627138105a633e816905c6337218dc121094649ec5d683690cd22e0c5ae417b89461a940b284c7066a2e247f0811f032e1fec3fc818b0d3e0c6c2ae855b067a137419f898d0fa605ea19fc18b0cfa49345f98726867b04b40a386bd13190c6e68c816d09b50a2e0ef85410ac61abc19c8b8d1372128c93784db028a3c8a0d2c18b0d2619bc3978adb0dee1bcc37d86f90eaa399c75c87770e6e06040d289b905161504937898d160a1aba145c56b0a0615b42778419230d06961ad835f06721abc2a082c10f31059600d8b89222a02bc337833502ca227c3e287c9115222ac45086930316077c6b68adb0de61bec37c8e670eee1cdc1ad835f06720cfc19e86af0a824294281856d09de10642268ddc82cb006c19a81a5135626840ec84f302ca1cd43b8835b226a39c20b2c335003606944d584f3134207645c489a9015e1e8c37787550d06059463a8a530cf604b44d389af09461da20d2c01b17124454057866f0d2606944de89f103b2062c3978adb0de61be47338eb90e6e0d6c19c86af0a821404281865d07ea0c6c12682878bb63d5c34341a580362e2488a80af09e6076c0d28a7f137507c633d89f4834b076c279872f14fa1bda0c0c4e518ed05ee7128a70823b03c42a240af90da006c5c49115015e20343fd8bcb100902be5ba886d00362e241438681066a0694678817b015e07ac21281811a0a076c0ef88a0815f0cd45c48b75034a05ec00d868110da33c408c8147015e)) (q (ReplayFast.packedGroup 6 0x16c07885ab042e30a407f8f7705aa039a07fc061008e07e40348005084a01f405b80bd207e00242e2821d00b60e4c74f40f1872a4792073c33d0c5500260238005001201f2043c0871d69038e285846b228d02ce19a832a8133113420d84791d96026201ad16d1d3d001600281f9006a02cc02d81f9008e0184474823b027e08740618fcb248902ce00281f901660f9406cc12f248902ce00281f907d2476c323805b208902165ae84ca80df1da42568f4e80b7011c10e8587248900d60238ea3017a40fc00281f9006a17149224035806a011c7518009817a002481f4035808e3a8c05e903f000a07e42e39244801307e43c8821c800b011c0fc821d001202140028035011e023402d8ca519ba067c632405b808e02dc75182bd028e2fc201ac009057a2fc40fc804700d2018482c88f30b8a46b2004c04700d207e40308009021608ec061821d0b5246ba004c1f911d20f8c023821d0b52172a002c08507c6388c1e581f9000a00249208e87047248fc74488e9057a053c01a8d4f1df636fa01ac5b500b602cc227806f07761d0406c8cbb197a00d466240d9a532351c77d8db28167334c6ea8dfd253211741bb4009810a0f8c71183cb008e01a40fc806105c200246698df91bd60554953821d0dda0e3c2d583990e8e09946f9809319462de4087856d0f22486c605823a80130b841f183cb03f2011c03080090a86411c11d91c511e6030c05e80d11d46053c10e838f0732486c82c840d01fa02cc6f88da71b2a374422980e7037606f2059c137089e016c37686e70e8e09946cb8da91ba600d6073836280130f2c2da8009006a01be3768747254100d608585c505c20014042804700d207e4030813b006a40b40a7821d254e01bc6564035996a355407f8155026d002608585c5046e16d41708005010a0f8c1e5804700d207e40308d4f1bda33340788efb02aa08741c785ab073200d40378d25016606d475486ed0e9e1d1c6f3844d001102ce049846d08162de42b7400981fe37b40aa80611bce00246f784730166071c7d0815101b6325a059c0d9257e325a004c155001101be1c7808f20b204548df403587320e3c0aa812d0122158c5bc9059237e379c17d8115089a3d1c6928cf91bde002627e85610011001604283e31c460f2c03780e305c2001482385b5006a1ebc37687470166068464b827f1d5502ce2da92a0806b3354666844f06ee06fa002c3cb1c460f8c03780e305c2075c096808503f2011c002903f0b6a042c0598e530d6a053c10e817f071e0e6474886bd0c5246f4206813319aa00d4666413381ca06bc07f87af1c8a0542059c3cb1c460f8c03780e3000a40fc2da82e101ca06bc0eb812d010a011c03081331d46053c0bf8e910dc203fc3d786ed0e8e02cc0a8d2a11b2a37446f3844d037904ce07480770d160c34086cc930342330a085c08507c6011c3c886bf0b96086c35086170cce164426483b0800b0f2c71183e300de038c17080e5035e02140238061017a0a6415e82bb055e3a8c14f86e1029e02cc00280ff1bea37b46cd8dd708aa06f2071c0e5035e016c0fc92411d0e08e474488e905320af42da829f000a37b46cd8dd71c02113c04482310555001607281af00b6159c0028d951ba237c4044835708a63a740f1406f835e02141f18e2303f2334c6f5815101fe01bc9208e87047236646d58299057a02240718e9908ba37f2037ce2307960f8c6f5808519a601bc376874704ca37cc0238061016707e465182d906d601a410e85a90732043c2b6866d243612cc88f40859c461ba40598021005204340858085026605e46e24133821a0b640fc80471d4602f40d8903e8217011c03481f900c2053c75180bd1f2e1e5481f86150cb502160598109010a042c37483e3079607e402381331a4a067464b80e914b20e6410e413381fa06bc17081330dda1d1c072810903f2113c1db904706ca1b6a059c06103f2488408586e905c202141f18e230796011c14e8ea3029e1b0c04780c3207e16d40598deb1be6115422140b38166020c04780471d46053c798810b0dd20b8404283e301ca0ad46df40b3818640fc2da808d011e011c751814f02161ba4170808507c60f2c05982e908870eec3a18e43037e3aa469642e9992e067469242b5835e113c0028443020234b214fc29f1b4d0a7602381f900c20ad2085c04703f20184085829d00f2041c15ac0b70d850a766738f5b19d906c6658821c82171ba408581b119de3a4467641b1808e01a403081b082171ba4023806900c2042c0d8c079020e0bd405b85b8821702141ab829d0362038c37483e31c46011c03481f900c233d4679844f00be33b415a8f971e6240fc1748587016e042c2dc42b5808e02f415a8ea300f233940a784b701121bf2374c3e303f201844748b4d1c121da214fcdab000a36b2042ce47010a05e46a1408587c6391c6a78e231aa6113c023806903f20184729923f1d463c3c69a82e1016e02f406a8c79207e021436180fd05b2041c084810d19c6341c23d81b51ab20a7c35b46c3a0b2087235fc6bf0d851b866628cd519a6333465e829d00091b0e0238e188d7f1e441f1905a8d7b07e40238061257a0cd48a2832b043a00a42c582d50c2a2e94212465b845e161c5d5464b821a21c221ec43d1f31176e365846d1c5d094e026821c83ef07dc15082528b83) (ReplayFast.packedGroup 6 0x12d60008f46896700047a4449f80023bda069c00101a500b6000802c88d30004702400f93aa00040079191251e061c58d849f0c1e273c29784690c0217e4343862110523ebc1a780d3092619141648938893f003c58d8981139e11a423cc5ff138d068e31081a288d308c43cb87890f461dbc7038e7b06ca15048528a19233a2aa21b2d0651a162872189c61113c1061e345800f030e29a453683130002123c307928f0a9a3d94745919116420d3c3108fa11bbe38d2189c83d06261094463431394c20e1c189852f09da046c26087570efe465c8548a6a830f003c0c3836510be1096000842486cb2c6c007836505a608c429783130f121e848cb90d913a10c4e167836b0c423f0c0d1c25d00821aaa0c3c365030e237416991970345061e16981868347234476788d8830f0d940c38375059d061e2978b1b04621edc37c875906260ba408d81d9097e068c24f84a1030e48e455343138a5e08c42768fab0ca20c4a1b2c001001e216c559836511ae10962a68f651d160d3c7df849b0e890d9627681d90a9a3d94685833906c90b4608d88a285130e1c46841398a4214b4543400f801e04e433a82d10a6e12ac2aa8b630d5e419414490bd0a350b465b2800e8513072c0c884b316fd05462a5923911e2145a09cc00f027214dc5b241399346003c58d8139152e2a142ff8a9d0462298c29882ab152a077c21282d102a104e6007852f0272273c144855520ca08c458d82cf0f2e1e8c2348b1b05d243dc55b4469846211a4585815088d339ec546809515510dae300887286cb368450d41398272003a167c5ff0bf22a3a144cb63001d0a1e7bf851682a307cc5818a1e812b14b41c381510c9e19446538288801f27241b2836b1346003c4e589cd050e0252007c00f0c1e268c23489cb136a128458d8231139e062c4c789d10b020b3a234c00123fa4b2473f42cf859e19fc32f8b8088bb29d41ad444380021fbc247860f0aa63bc43228621163a3efa0c0c5250f623ae40c590651cfe150419c8b4903010d961b289c8884b08c43cb8f550f46150473d906515310d961b589a3139e272c6788b1b06ca17e42298686883b002c7fe43b9800220a4310860f0cc200747d786ab168e2d5c32281d3056e3b721bfc26724ca0adc35640a386ba028c00c8e3a86ef18042fc896a86eb1884745436b85a6003a1b2c4a10462275492e8b310f42150473d906513a10c4e27686fe85a7123c29d837480d301a42db42d18676432a034c0690f0509960008e6d1f4e40da11bc2b704c20dac1dc400f8d16003a020cf57046e2d1a007cb1b06ee2a1454384a11516290c118800f20ca15041b68a8f0bf22cc2007ca91094214845458851109e08c454685810cf6107454785f9214e43dc3db87b11f9e0d94189804106fe1d9c3b582d305a2186400785050b7a1d1c132441d90a60ede310860508490dde58d823106ee2a845498aa7226217fc29687970f460edc87b8aa4876f18847458a9f09ca39ec1b68aa286ef0ddc58d8523088617fc22983b71536215454e83f90b061ff4127896108ba184453c43b7963611a42ff83b720ca15042918231156e10748cb8aaa88d32c6c1c385ff0a4611a478b90c501e111a61189297156903c61fc80f088bb08c43c94453800218143108641046a20a43558f491f5d110e2918377163608c454b8ab30942110c55885fb07f2212c70e854120ca2abc33d85851e5a11a2221c6050c42216c212c235077719041d8c00124e90dde5258a51148e29141c3852d0bfe0ddc52783f917ce0ec48344377948e2914310837717cd0c4e2c1823106ca386c30c831310410ede1c3852d21ed0ec630c83779d1630321b6c8d5225a38a42fa436ba28e038c7ae4365846225f47458a8886c719a435485ee8653000491d818f1fb2101c302832915fa17c47a38493013a032219ec25d22261b2a18ec36d0a250aae29982aa846308c4180c68f0d0d08c65b1823085d32a748c98ab285cb39fc18e8d12856b19b40008ed0855700042a58d03171e0a7e2a586aa853b4124358423180021a443478aa50c0a0a7442b810f04610a76348868f0c422a9211bc595245108d6302921884631a4c4d1421b8aaa136a0f1c53516c9077631886aa830314948b340b98722446a033c2350b99019630784bc80c734bc6b385651ac901862998ffc802314d47f6400180223dc405c80110602207403090d90f421d4c33d80b900ce019403184df24f6425c25585410cd60bfc19c80011016421c3fa8803100e0774905819b0301018684488148003018400041bf8d0e17ec58341bd8d52137a0ddc691240506c61be910e80c312540304183a26a36820bfc3390d6105462ff84fe80c3019c03083f081733c14008c0b90022054484a87d082a3018403180010306019c031806109be30b41f8401181721f1c25a8010818f0cec1ad401180c6004205cc06300c205dc06380b91e4904fe29c8576826f163c31885d28267411c5f7412d8b1a07e42d7411586a635e2087d1910d5a190432186ab069e3bda085c33b05ca1b0486c40ff86963eba078c5bb1ff24182073c08f1ac101a638a8b5880b7355c2b38dfa80130ebc1d58613045d0016030804703f201a4002807d084a02dc05e903f0012171c02d83691d3d0026030804703f201a4002842500fa02dc05e903f0012171471580f5043a))))) (q (q (q (ReplayFast.packedGroup 6 0x357228cc18d0a3125d64b2896b81a63da457f496992be064a4b3d0bf213125966bc85b90d590e66306848d15de0e6458a8c431d2e162c209476f8a5e1dba4b0cb9b1461257e1a78d7892b319f48774957917a13b451548fba41e0e6c7f4858d0f2a42c2478d0ed13d51e3e51d84e5145d07060e0878e91db0f0c2518b111fc1238e295853114451cfe2978a6e8e6f14bc45c40a98a5e14c451040a78152029a1bbc7370c5e0ddc247871f05962c848fb873e91bb05043e148d993fe0a5a46ac5fb138d23460758292918f231c4af85fb12d5231e2fe8603151d227e30b84bc8d7f19e435f488f8dce3f82439cce10325184e33b86131c21195e0928c608977195c25d47c98f920a3a436c4f509d223b242fc34b0b81216e40d853901561ad242cc6930d1e255a42ac4871fed21460768a58900f411c403484f8a5e14ac4f3483d8c5645b23e9c60d162a0e642c587d2904320542f292a8903b12bc8f7481b86a2463a40ac5551f191bbe7c284330ddd122e1cc848b1036283472783e88dc31854370480b8b5200d2403c23b055e0a3a401d1ef02451ff675785b3110a2c5a371c6770b1246b2156d0470dc5098e13182ad1a3d1fe611d88f315d51fde4b884e512f11fd62fd86868fa711042098ee9220d1f468b08dde8f93433c14947c78ade31b23e2c39321311f0e2c5843e8f7b0abc92a47b18926120c06947af817e238a055c3530aa61aba053c0ab014e0fca3d6c5ff0bf22b5a3ccce6323591e4e85291351ce51e4623286408f1f23ec27288ec8f0717fc90947778a661a9a3b8c4c10c911dbe2988abc8c671a4c319426184c217c23b6c60f0c851dae252853511e91d9e33385128ecb3e2c95d475f8316212a3aed25b0059121e243849901a51d6e07991568eab0d4406947518d46190a1a3c3470692034a3a7c00b05291d1e34d86488ac7496c2b144cf8a7a133c26484c707221b9a267c53d094e11a437383a3099d094e14782530525172e33384d10b951d1687886868e7f183c1bb80ed07f91cde30790da8e630524091472f8d42278221bc7d9093610dc92f472d89da13a445144798c1e123c23c9028827313a409c47298d42190a31ac4a50c691c4e0e980d28237046c3d6427183ce09c237bc54d0dd91bbe2a390dc84eb180c13a46358cf21c4a319c68f14b915fe1e1927a88f31b541b243778c1e3baa1b5c5390af10d96247853b0afd0b9650a84ed11690b3e319863501a5074616a81d1039a11dc17f429d8ce20d0211bc6210c0a08dc7d741818d16003e4ea89b503020d942fb8697001e0cd423c860106d60ddc31082cf12ca0a741728968853b077c310867b21b2373c3d487ab05821dcc39c86451ce611d419c829c88f306041b2800f066a17dc42d89670bfa2ac4310810e859f123c7e8400f8bee003c25e927708f20dac0d182ce88f3003c2fb9277097a2a2c30185fb12ce068c55843658dde19bc1b282310cf627342958b0686cb08c44e6855113a106064da800f139e06042fb83650e5a0daa1b2c5ff0bee11e44e34181801e0d943978679066e1bdc33782310f121e8486c866f0e52078c0c0472f86ca003c337867904620cdc38b887d0e2a1e243d090d90302268a1b2c00f06ca1bf4308872f001649da397c66f04621e243d090d90e52060611881808e5308c45248a4d0aa3410c8654365801e0d9438b872f0e521c5436d84438aa2110a397c2310cde1e243d0800f0e2e43644d18181939606044e8472d866e12f21b2c365114511e600584bc86cb275437786fd08f21bbc007872d14d2299c0ed84f306ca1804398800b12b11cb623c86ef001e19e40ec89cf0e5e1cb47e085f90bfe14d429e81a3151d1bde28e8e6f0ded1cc62fb85ff097a29821b2c66f046248ac7d585410cf619f41b2447993aa1bbc00784790a56149437b8a9f0c1e2dbc25e44798dde003c4e789b503b21cc4308800b0e5a12f423c473183b21cbe396860106ee25947d7833919091cb633782310f123be43d0833921b239fc3578aa90a822e122f0c24f0bc11ca6424885910ad08de11b80408e4f2d8426c47238ef21db42f047199362152c5cc46bf89461afa376c6ed0d551c5e29c84a51fe248e42a58f828e2b14942988a868dff44bc35646fd8a56273237bc5310a562a22359c6310d65108e2ad80d2882f1bdc211841b082e322a211cdb70846323237bcc8f1b82107c6dc46f5a3520eb2379ce3d1d251bbe2e1800f9392003c4da450389564a520c3c61922f1003e345818719e2003a000c0010a05039e00080e6821f000408746ed80022e3a01ac00100690216000808480df0004037450180021402057c001015d1ba600087308833000420c46e780022d721c4c001071101d600080748dc300045d244678002119a36dc001164d1b56000872c8d87000457d46c180021c5a35fc00123191af60008ae88d6b000436a462580021892153c001054d1ac6000922084e30004138420b8002082a33fc0012569197e00091be8cb7000489d462b80023f2a314c0011d8917d600091fe8ba7000486445cd800248b22e3c00124cd171600091448b7300047df45ab800240ca2c8c0011945120600084808adf00044bd456d800244da2b2c0011fa5158e000906c8ac3000482c454380023bd2285c00120311416000902489ff000463144c180023bc225bc0011f41) (q (ReplayFast.packedGroup 6 0x123c36a90288baf1b6c114842d0e7e1b4c340867d10624a3c2eb85d90d060e6453d45d98f4e1e144e085d91219175e5bd86190d5615044dc868f0cfa1a1458387a10bae1d8c7b589ba8e7f1b6c005842d0a6e0eca36dc2290a9e11e623c8b7b0d1e19f458385f9137d10b621682290db61cfc347854d1eca0ce47de81d7209a15f428e84951616073c2fe85fb0fd11cfe216895b0d1e1f54585442d8e7e08a436d867d0d0a1eac39c800b0a9a3d9419c83591f7a0b040eb8d27085a15f22a7c00b08b6153c0e7445b8c2234a2216c495039f39b48cb8f650a9a109422d8f23039e0d84216454f892a153c308800b1d1615347b28e6d148218bc2be84970a16109425b8ca88e7f1f7c39f868f0cfa2c1c412c5fb136d1f7e36d84790c2a1c123eac531136d1c160058b228db71a3c36d91050e091b6e3e9868f0db62aec58585fb0fa91b6e3479105161617ec4ed868f0fa6441458585fb045213bc3ef89c70bf63fa408f86da8fbf1a3c33e86850f42441458585f90cde25223eac9d709ca276a0c3c585030d1f4e34091b28f9b2124431461b8fde186a39bcb15091a2bbc2c68ead0fa51c164a28b0a8db720041c442e5866a475c17286e68c37110c36d448b866a0b9223cc67d0d0a1e84347866f137e17e4709878906fa149488789ba860f1a3c30d42e585b6096419880e104dd08a63438a4904520b94183895708f222fc39b8705117213a445a89570bf6122c45b47058f9a1a3c3378b070f36193c3c38e8b0dee0aac30c853b1176177c1fc88b688f30b941148a49060e22e44ab87cd0e6e006c1c38479116d0c1e11482e50d1e292418386d3116e17ec2988b070cf623042e187d5116a0e6c4e2430784520b9452488bf060e19ec46085c30faa22f445a852b138a1a561be801a860f17e43478e13160e0df4292869485cb08a452484f509da0c1c507895705ca076438285f90bf628b4510848b96da122a382c8250d1e1c1438cc51d0ded1c163378d151df10c1e52484f309ea08a418385c30da61a3c50c88e314460e6c2fd89c5160e19ec51d4307949213cc27a82290b861a3c51c8a19060e17e428e801b160e0df433d89c514750c1e51c8a190bf223b47b99199147508a6347866f0cfa08a41838705112e1a143d088930bfa2c1c297851d0e4a43042fe868f11861f7c951871911d5225e3828307119214bc11488950bfa1fae33e87158d1e2c1a382c307045219f43478a4909da1c1434287a10fd61c542fe88968e2b19bc38a924b0a7625ba44bcb070a3a23523f5c67d0d0a1eac39c84ed09e625dc0ec8ecd12511c563f586f68e0b292427689b9060f08a433e868f0cde0c1c38a86850f421b4c44b8b0b16821c1244bc5fd0bf6225a38ac307045219f434287a10ef6128c38a8a4f22351c5633e868f12e62c2c34287a10cde2394709837d221e1c16925852511c10c1e114867d0d1e292427a84f3060e229c29c90ab0da64b4446387050e2a2c1a453c67d0d0a1e84347866f0da625c4453924b1511229e968851d16150c1e2e18a4d149108a633e868f0cde08a418389cd0d0a1e84453924b0bf2002c45286131159273633e866f0d0a1e843bd924b114a42ac3698a4e860f08a43408307149207ac4e688a114a62ec447549cd8d1e294428e853d161617ec45242298d1e292427689cd0452235428e853b161617ec4eb48d589da201437b4229939a292427a868f0a7208a485592d10da61c1438a88d5161508a633e86850f421dec33790ab06fa16ec4e782291291273652484f309da279c52484f30d1e29344e6851d0a7a2c2c2fd89da949b13cc3478a4d0a3a14f485b8b0a94a713944554a518cfa1a143d0877b115613bc25188a3098e0e6c527c37d0b7622b24e6c4f309ea4b444e64a4d89e619f434287a10ef6128c263837d0b7627ea4aec1db12b9229e92e88a6949738ec6ef4a498d020c2c6e342bb847e48dc15d86ac8897184405e82c908960a3a523c4c1051d2916295914094871a3c8a04a3f921a083c49b495b8bfa17ec4ad4a3190ee3fec40a4a2f87ea20524a4d24b13b9108e2ae84228f8717f42fd89488d2b443c45d461b8bfa4a8a115c5850c3608aa1a4c5870f8507461a481d0812b139404a44438a96110a085c67b0215164e32686948acb1f142b240678b26019a19ec3350679153e2a78922906320c42fa47c58b161f12515c4a716a923d63478c728b3b19c42ce46cd8a621b3233fc08d0cfd124606684908fbb0abc59e46958d2a1f7241fc4ab11e9196e41f865a9453182c957446381f2118a271c42709c527b629689ec8b8b44e42e249838a4a2762213c983084e13bc4bb4a1f8c222c8a0e7cf650a9a2e8c0e79226943b0ce478548df870a0e0c46f4a1b8786128c7b044c38cda0dbc26191fa942b14bc2928a288fab13bc27a87d48a0b0d3c1a68504838b071435749ff8a5614c456749c58786128c5888fe6823719bc08d92348c730d3431c49b5a0a645648af4285850a401a4d8c541165d268e48b84e51225255e4ab84e509e622e24cec525157123fe4cb84e513251c86297853113ad12a629790cc872f0f0c757858722b6414a114c3970a7a185c39082291ffe129c25488ff2115239629888e492eb128c4ba4995873642c24c4c1cf0d5d261e2ae86aa930327ec27289e892fb19f433d8a3e92f7063428c85170cd6) (ReplayFast.packedGroup 6 0x9ce1398711229516de39185b684cb184435482648f8703840c944f9a0fe13e4357479f9c7a3dea142c04d050910ee820837e856f184405e82c7056e1f24149843b0c89090e6c38d7123c2090c7ad8dac840b08f49208205168d05fe85281df0a8205fc1ad43998c1a45741cc47978f62191a240c4811c691e3e3d8864883ab034c211835303a91d8e05b807a85d3145417447458ce23c6239fc4af1cc91cde12d851a8dbb1a4c3478a5e84431b7411086ac8e3717bc2f885950815117e25784d31d7a1aba0cac45f03291be6514804b10fd14be254852f039e1e8237bc2a3054235fa377c0ab0b711b6e2a691aa8d9b18942f746c1804a024c05b91f506ba12341d746b5855607cc2aa84ab18b21af2290cabf0a4214b456345518c9e1542060c5550182262452041db8d261a445b988c503b6295a11bc621046e1aaa34bce5f1801197e55b8a9107f22a9a31bc32b03960cc230dcffb1e4e17b2309c53d1e350a26469828911ad176624d86488ad730642b58d388a374ab414745158a2a146c57345d790ce1fb43f4451b87020e1456a451587060e1456144b18fe2093c41d43438a2a146c35083431f1e12c22cfc1db03b22a0a2cec90103be233a2b5c3d11a751496292852b15891546338859e8a9f18dc8bf4405880a3d7a2a5c37309b911e6049808d082e214a208ce4f1ec200a473040cb819600a4208442d8b1641e2213c29f12650c7e36f8f3707b100de18f91f2805f00bc01b8cc687b7163c63643d987b6109c1ee83d9189d109e62083df1bc5109601483ae87fb131c35085b087b737946fc83db18a10f36306858d0b610e5e0fa818086ef01541d6435f80a60eba1a1c42f20150cee13b9154863f31ec624428d91620a346808c3285cf30dc6e283d51b7d0a7e49383f9125d0a366da83cd185d0a1e3388af28457471417e41398dde04e2114c62b0f8d086e45285231151073e925899c830f14ec05587ef10361ad20a8c53113050356055853301aa152c14f828708da10340a880290321060e297852513c903561a582e681531dec3c585bb22d24182051d00d0d82197a02bc6870306073c02b80a3043602a2051c2290306028c02b818706ee1f0c34780d4830f060c114861b0452015c0c180a30d1e08ac06ac831160e20ac06a40a380ae060c05185c3030e086e5b68a14830f015c0c180a30b8602a2051c0570306061c0c180a306ed061e0c3868f0cde2c1c3cd864f0f0e3a2c15586190e02177c1fc8990839f170c0c1c18300ae14ac4cb41838306015c47f87d28307060c369818300ae073c10d8a3900360df4613421b89de3d140c041cf80ae1a3c8a085f91331060e02b88e303061a3c02b81cf063e086c2fd805704522c1c33d88310f1d073e02b81830d1e0cec3e18b07228219444c681cf02323fc47f48fe706fa0a3450984ef14450a36347866f051a252c51983f90d99073e33787b70df2265c4c881cf12690cee114805703060c7c1a1833b144613bc7f48a1286771a3c2fd833a851b1a3c33785fb0f6e1d24277828d142d0d0e347811f067617ec511882309de0e24509433b960e19ec4cb899b09de0e5c4c7431f80ae1a3c8a0822b8bf626420c1c05711c6060a10dca2109ca288a0e7c1df063d060e02b868f030e060c33787970f461a1433d89970aa2266a0c3c5f90bf628920c1c98d00af015c34340d5839e10947b2854d092a248c79140c78d0a1e843d1877b0b390306255821a814714ec30b800b1c223d9406086f680af19f405186850f561ce4216822901aa1b4c02b818706ee08ac063867d0d0a1e7c38d8831030625544bf92051209031e4bb895303be031a115c67d0d0a1e84392868f0bfa43047cd8b0a830f08a421680a301aa015c0c3800b0c2620c433e86850f3e1c6c0c189ab13fa481448b41838cfa1a143d487730305061e00586d30cfa1a143d387850c2620c40c38fbd03be279a0c3c33906761ab452a81871241015e06a842d014608ac1a183770da619f434287a90ee61a3c02b8b070bfa060c4a043438da60ddc33e87370d0a1eac39c87a90ee61a3c02b8b070bfa109c3c9897680af147456c88150aaa015a115c229085a03541158677001621f4307867d0d0a1e9c3c28831251e257c8c8891713fa20342c284c10f62435c8bc422b885a028c06a8681045613948d943079bbe12ac61142c58122023414a422b8cee002c43e86d313ce08ac34b8677001621f4369860f0cfa1a143d587390f521dcc340895f2322077c1ad835f06720b0495e86af0416150459d8cf10ad508ae005868f161614741d940d5885a03541bb867d0d1e08ac4278745160d08ae33e86850f4219bc613837d1c26250c18389fa81ab08a42a780d5085a08ac051418389ca077c0c190a4845719f4347822b109e2c1c2fc89ad06762ddc7de422b8cfa1a143d58739184e0df470989ad16ee031a06ac2290a9e10b405183fd109e11e42eb85f90016116c134860f0cfa1a143d587390f4e1e14947895f232213043d880d30c8a035430c862716ee203c40889fb14060d6c1af920b0b0a45e411585bd06860b122ebc3fd109e1faa23cc68f161617e44f443fd8cf214f47e040a3885a175c05186d30e6e0ddc3408a7b16f61a3c49b85fd2281028e2eb842d0c1e08a423c853b06ca123c5b6902903ce028c1fe45d7885a183c2eb83650fde))) (q (q (ReplayFast.packedGroup 6 0x3c0d489b71002276c31081df0d5a0ce41ad87350f46278486c89de8353170c06ac00f01aa06a44eb868713b61a3c2fc88bc8353035400789b713ae276c272813783be28747d740d58a4a0dd409b80d510c21c6209bc525001e0dd440089d70d0e0a1c05580d50d1e17e44e3811b114a3d94745854d090a1c44138849706a2075200dc87f14523f747d9806b0a8e00540e5819324e6176c2a484090ecd003e29885ff0a4a031c1be801b001e02561a582d51ee6025427c8fe6812b19e41a582d509463dcc35286fe80371c840078525069617fc06380ff0d0e1a3c583867b1cfe0bca007c1370a4a010c3438d1d012a06a4007910501aa0542007c5ff0d0219bc00d8b070d3245041be83830ca219ec37d800f221e0a342e186b3046e27c4279857f11510a364d489af046f26c470e41a98bfe19bc390801b160e0e1c14686510cf6269c1798da30ebe279204ac1370d0e347429280430a6202544dc85ff0d0219bc00d8b0706fa0e0c328867b001e27048878b2f05c626ea04ac6871d4202543bc89bd1cce03540d44137826e1c5c39041378a4a04dc11b860b0bfe010c340866f018e0df41c38383001e1fcc17a8693160e1a6432986fb0e56170c35986311e6a093480d831485eb0bd4583867b135e443c7f3857f165e49a435d92288fe7031c337880511761e8486c831305e51c5e882871702a11ace887867b13fa27d47f3811910850bd68878210846f0cdc17a82370bfe1c8423c80c7041e0e1c49e42f5866e08dc2ff8721018e0e1c48941378a4a010c2ff8681134214c434980c7160e0e1c1c1867b1372003c4e084a307b60f0c3b482f5026d08de33c860524ee08da292c5250e42170c88245258fe61acc02b8681060a264433e86850f421fdc292887f00d620cc3da8bc31c91149649d86f90a491fde392805703c23f0c1a047f38a6217fc35980c7070e11e434083050fe62ee458547f380ae010c3f992571326182c25d898b0d262c1c4f089588d67244429885ff018e0df41c3890912262c2c348910f122915062a083390d650d0602b89b71322276c0ef8a751f79031e33780c70c9e19341a047eda21e27620f0c9b7132226940f089d88f9f22c4272857f13ad1f0e5dd86868f7b1fd44ee4097812e0fe464c4793915a13cc4fd472d8f6a3e641f5428991be0a2238ec53113bd1be630085ff12750a362cd828c8dc700a440e4485890a1c72253c6790c2510162ca84048173129c05c46b5a51e25d233fc6150ff9179633c847c837306e45d045518b0e23721b1c32506c5021e0da80868a4f139429344218a8210822a3c0ed0cfd14be3de82fe8a5b2d6c3574525841e11e2270c7150cf6280a25dc25d1452218c37c80150032004425486690f863f72254c6cb0bb6102a23cc5930aa22c1a179c9df070e27aa146c383030109ae04780930a2d078e2ff86031285076e1468478814f473425580a6839f14b4274838104d5010e89f804282670524587409981b60262021c133039e224402181e30b861a044ca83fd03d6200c352851d061a2ccc0ed8b070cf6229a099c1cf0bee224402184a90b861a044ca8115251e0ff446087cf00160bcc260830d079a3f9c14b81330973012c40741e38a6a078c2aa88152222179481e41cf839e224402184a90b8626541fe84b9097619bc34485250f4112ee3378689112e12ea25cc1e30aaa12e225dc1eb0d0227fc40c9141061a2dca0e7c891008612a40e788910086170c25486890f561ce43d4877309760bcc85844bb8f2625c2254d2b109e21b8c11442f38016265430683a70a360244461426d89460212099c335069604cc89041a9936e06a470789ba84d719bc13587a10d06193469b426b8ea612ea0e7c8250d0d029e17984e08087010c00588910c2a19dc44280a7022a4a3c1d9853f0aaa12ac62c8d0b027310ec52340a78d022314021800b110a0c348f18615112219dc3bb881b022a3a2c599826713ee146c046809b0b71010e0218abb23c62314092888511221a04053826b0fee07cc33d90b1073e2c1c3488b450d6a09b2053cabb128a12a2021c60d110a19dc2a391e3118a1a0409c87d3014e44cc18680428273073c3f688db0d1e04e433d872c839f251433786890a5e073a2a3c7770a8e3e146ef8336918b22440a386770c1a2b4c85886670cd238cc5b38ff70c821ef484e44a9860245020e7d143228104e63378685160e1e842548139039d010e092908f0086330a461c4a3072a47bc114c3a7072a08a21fec4a324de49ec0a391c306920e541fe48c192e213bc463480389463f8492d86bb100522fe0a383488e2b1c5434348bd89ca291245dc841134d22e60798296916f188490d48b58c2a0a5a396c72d13d522c64ed84ef138d229e4e884ef13f9225e92587a08a4b2b2429287888633062c18c4891910a015a429c4af10a5219e352829690c728a4027887e90a7468c336442b8a6210aa41dc1cd01a520ae0f281e70c49208e1ba8056902319345f944bb89761e22407c51b14b202f4133411b89da046a3f6c8c709d225e2187c4e9061d07d60fa83ed0301139e498889109ce24aa3f5c36f0f3d1f6e048808d0fb5117e51e845f05fd1fa629b8e6e8fbf130411a47db82c204143ed47d5804600942cc47d38c1a0a423aac3530ea91f1e7878e5305251c8e47c83f911cd1c467058ee709b5) (ReplayFast.packedGroup 6 0x5be81480330afa0254007811d07b1026601987ff027e00cc04a857d0132175402b84370ddd0256345809481332724343882b05a102560b78099041a00cc2bb85330a3a04fc81489f913c627bc4ea8175094202541b187570d0e1dfc30f8317141505be04c80330aee14cc09f90290afa075c50389f913c627bc4ea84a1070205d464a816f128d05d681489e3027e27bc01989d5070215dc29989f909421a4440f8d910a3a15f45c5882b0d0e17ec1fc884b0f6e067c3a4842a82df085408e831e813302643458a070afa40a409f85770066026434582e90a66186440f89f913c603c4343882b061a176a04cc0330aee1a8489f90b10b5e3c9c79740338aee15f404c81e70d4205bc2be8577205205d44668099124600cc35286a1058a0a5c59284c082eb15f404c89230aee40a401986a50d420fa40f3847102ea0b1426080d3057213820bac1e702df3d441484099a05204fc0928033001e1a2c5c5830d198500ce2bb8533205215f430e8175063600cc15286ae8067248c2be81750c3a1f6409f855f029e3a5c159871f02de09a41e5847107c6039c069802110e202646308c99193632745fa844d0065026601c809919a6067c6954099813237d46fb8c4b0be2172201cc031007230020bac61d0fb23a5c159857d07d20fcc2388e53008e38c40ba80e71986346c0cf8c928c3b15dc35082908be3114422b8df2806700cc2e4445d88ca1c4a1eac67108b90f4e2f883d5183a0f4c60f43d587aa0f5c6a845f19a96306c1ef8d4c8bb704941d4800f05d22e2c65f45a3923649644a3457f80261d8a2abc215042600b2297c6690a5d066e6618d1b0336350a2a4c33703fa0cca2a3d0310c8514c67d786af0aaa45ba075c0eb219d0fb629890990b16162480583ec8a6328342194431947e26fa202d0791eea1902070c677026e162412e8d93080a15b47ee80e11c1619b2217c00b0c7e0a5a14ac0bd01760d520afc0891f7505662178430827b2ffc09e815913a6057c6014159827a05645fd425784ae0a52139c2c304e502063088080884b005421240819e1e22e4040446988d2132a02fc05900be30c21d8c63d076112c625888888a4b024c27dc091106e2222275c39f071e13ac2b0432ba08e471419544f98cee199c2c581338ade04cc01644eb82920ebc03a823a89c718542c682130b61138646887c8897f38f418744b9a4f60efc37344a98c1a1f72253c2d91d29129629c80ae892f26547f48ce11d91121681786cc874b129433c9101224900d62d685af00aa00d21c9c393074a15ba22ec67313d11076247828a88130cd489144018ce21e0a1dcd17d1125062e0c589f8875f0b648f643638b4602521a0cf3d075a132a19ec04d0f710ca62ca843e861f410428d42f58122023414942f38c2e045440d928f0f621dc2171c3530f610b3e0098025075e47d215bc62101aa3ebc35581d30f610a361a58bee850f0b3c30e4271894a155c8fc424b8dd2046e0158da48143182419a825d10fe028404f8405011a15b42e286370a0a189420085f080c3018402b811b1052092c12e852d1eae0d3c20087de8497018402b811b0772078e310800b1f5e261c7fe82b706a90786005889e8237018402b811b094e0cdc41486210c12043a0eec1dd1cfe0d8c1ed411b80c2015c275882300c2015c58086810b3606040f084e30d121e843a9893d023624fa0f0cad90d0218040f08cf10e750786300868503061e8487c80c70d220e144f241cf89d606020d3c2c1046904de20386cb067a199c19440618b36018208dc385061d01ae014819280c301ac030834080d701844db8057132219f400786850f421c940358d13049a380c4d28833043101ae4c8867d0d0a1e9c38487a10ef6015c007820d13be01ac2c086f90b42046c24a891104960b0406a411b86fa1e8439289c7070a275c8ca85391f82078427d87ec80d7003c1068dcd0e3a11e2030c5310bfe003c106847880374414583400f8036010c00789dc8037018402b801b001e010c88187bd0b8627ec343868f09c234843c984ef0afe273a030c061050e01ac007804316ee2b340ea845c80d7003c021806110260a1c00d8603128601ac94781150fbd01ae021800f097626b45bb8999034e418c0c58793051a27ca030c5c30037018400d800f00861dbc03586871302290a030c01b00ae003c0218137102627a434381cf0d1e273c030811a826f006c035c00f00861ef2030c4951eca3a2c24282708037010c00782870ede006c1ba81d516ee117200dc0430bee006c0f1800b08b6206c94781150982034c14b80ef01a9006e143800f0086180c00d89fb130204da00dc5f7001e010c4cc89430cfa002c34287a10f561c9439c8d83135a01ac00d801d00c1046e4f4811b1159006e00d8a290cd20064254428d8c1612ec00584a30a6a3fc4887883f24b6047c39b8590850f010c00789be84e309c490041a980160cda09cc4b923bd03563028c90812b0e1c25f400f8272003c0d480d50a4a4414063837d0129075633787330e6a20443c441398a4a003c06a8679008604e44b983351f82448c29a834b1cfe257c3cc81928273003c07f8524801f003c0d485250272269488289db0d262c1c8a0867b09e6277c3e788a48273035433c800f0a4a010c2fb85f903aa25cc43584a3001604549478138846f19e420e41d58bee)) (q (ReplayFast.packedGroup 6 0x14dc33185190a2604fc06484830926150c0008642827f198c29b85130a3204fc24184930a8600043b6413f816614dc30781379dbe0d72059c60f0a6e0cd409b822d12f60ecc353845b003a02cc14b828f013e095400087b10c8902ce116860f0a6e0cd435383b308b625ec09b80b304aa09fc09f40b3803a199419a845b0c1e0a4c059809f096a19142418504845b04dc19a860f0a6e143c1ff824b0d4e0cd4332801d1aba41fc198850b013e124c116424b826e100c1ff850f01260cd43078027002a0b7432d8d5d0662142c260809f052e14dc1d98b18826f14dc1358137060d08b619a860f05260a5c8c182590d6107be5c5865683730c2482a417b9c261a1a0a7c1df1e161a2419c817a8263183c098814f0c9106de1a582d50b81053e3e5814f103604543d841899036183c32282e30d5904c60a7868b026222ca0a7c14d060622ca0a6c45300ad04c630787cb13c222bc33d86850f561ce4450813105824382098c81b0f9614ec24780ab1cda034c07b857a825f3fbc8d8410d8d021f2c186810d227e35a44568313077104363e5810d06260862086c7cb0be903f6711824a80e7199c2d484cc80bf008c04880130126087c30585f2809b121c018c4c11fed0036018805f1afa0b8400383cb186e04340068c93025e363a018c00700be041407e83af0cee013431586e11d06085c2b78e3d05fa13541f8896d07dd00360868007186e017c829810501fa35f4170859b079607ec76c84eb192628346dd803100e60cec09886c50d8e367c6e18ea50e7a0a6c116800d071610541f6410d829e052c0a3805f000e46c408280fd075e1b0c1c4814d092e0a9480e8e97021a350a0a7c05f01fa1b0c17e40fd80be35f417080070796023c0488083011a024c6498c371b1e370c68d80d7054204bc8d880fd029e33b46e581b502021162097cf2900e503f60a383cb000e017c829812f1afa02446c782a1186e023464980d7011e346c0498dc32562017434591b1029e03f4292883709ae1f5c6e38dc909e606e20a7c0931b860234649863d10f2371420d8800825f024c6e1808d19264ac404887e1110e46c441b863d10ba106c6e2405f820a001c1e581f9025e16d41e189b505c2017c0a7808f012202340498c93186e363c6e18dbf1a36035c1b384550e861d04721813b19da0bdc6d981b70551053e33b812f0b0e04140fc89b5235a1584886412f820a23a481f80c303f213ac84c810511d240fc06181f91d0a411433491e709f23f7c0a4804d00a2033405e88f30fa61d4419581ef032206aa082c12f15a61634334866721620e3c1cf860d227e2bbc0218885000e1a2c947840d0ff23924082814f0c820624140862b02920c3417f82d18d523f52140c091011a22244378c5911024b0c3a783f90962365a0c4c12f000e183489f8ad30b1a1fe47828e48829f38945b3863d1e5e21dc35682ef035e12ca097c68b15de010c48d40db820a2c346d78c55049235d2043c1610fe101de00588b4800f01dc57780430d1619dc8588ad3227e26541f1839f0cce04bc003862b23e20504083921d06123a8c0798b8b24c61f4c2738cc0800f01dc8588ad307c604bc3068aef00861a2c0488021011a1d3c00387f102e6423a03bc68b000a011c0c48077011e02440468093016e21e49588ea3029e209c62c800b1a4e2cac31e81af05c2051c0438efb02f248047f4853e810f35f46e28dc31926363c68d8ced089a036c1508086835f024c18280571b86220444483f910dd016e210805b1bfd01de03b80f3167501de03b80470c5642641f386e103123d447fb41898c1a01dc02381890c5642641f386408313183402380b71d46209c005818907ca19020c4c60d0c82388c84c86670cd204bc93c818881fb487c6e540778cee01dc1f185a910a501de00283cb141a01dc1d782d1029e050402b9099025e38cc1f2831701fa371c6e28ced1a86159c0d78280862f0f9430680210da90a061408eba85a3001403b83af141a00a482980470d163c3c75180bf01ea338430a8413081a3c3c02b80d9941635f420b8927044e289a03bc4af005200840138005008e1a2c06c83c107ca0b440a4856f0d7a0bfc0e986a9061a01dc06982b10c8d0b4634582d102820c22168cefb0d160c2c8e98bd081b3009c02383e901ea3a8c0a080d8800f16cc2d7839f000e02dc31542b98ae62b82148c2b10c89092e7fb8e2b15a50856644824a82eb04b48ac416f96861a9a09fc7b10191047640d80d281d70b444e44099996e30041228cb8812b00743a3403d8c221c12017c16f013240a42bb8095001e1a8409f8ed7086e00bc01e80eb01a611c466a864b09b103ae010887119a900f6340813f124604941868cc0805f10dc2bb86a11dae14cc814857d005e024c714846d02ea103a017c02f0aee1a8410a816f00660604886842d0b5900be2bb86a1086e3b5c10a9029012a003c2be802f141a32240ba402f8afa40a409f85770a6600cc04a800f023a03ac0b78099042a10dc2af802f024a21c449180210b7100be6308ccb005e33446698c01007233345438a8f07f600f42e4421582de02642be90290aee025400780eb00660474299813f0abe2e7c02a831b075631841b48cd5199a33446698c010072113c20d85c909da2a120bac6231e06137a0b7c57d006640a404a800f023a04fc0b78055063d) (ReplayFast.packedGroup 6 0x19bc30890d90f421c9400d89db0086492c34385890c4222dc7178c2b049a09f44d5853124ee0ce418c89f080370784000c0010d162802000c94100d227f400d89fb0c0204d4343813f0d1e19ec6e68b07041a44140009114826b006c4fd80611282180403489fd0cf62034310860501fe206c35682610d5626ac1a9846b0d262c1c11280d3220a44541be81348037006c034868102b227f445b80ff0482057e4cb8917060a41520acc01b00d227f433d894113560cdc34980cd13b644143018b06819b19dc31088b7076630ac0ac843501aa40c4278401b80d227f433d89410d0e1a3c2fe801b160e147488a80cd0765006e4a086870bfa1a3c03489fd0cf6006a034c15f13f601840af89fb1282245c94f86011cfe26f419c834b058609cc4d580690f85057e40685f4827f19bc4a08687135617f434789fb02be1a643cd8b070e561e1c329813e82bf213c88a89fb0d0e160c4a089ab049e17f429a815f0f1a28bc2f1415f8d0e1df40d885ba826b182472d80ef18dd03461a582d5225e3e1c89140cf8b12181c78981350816034405f80cf0909057602990b0827f17847c89174826f013c4fb4131860a35f2086cbcf07a22f1a072c30d045502d66a78d4907a2308204bc0b3149502262c4920e810f04c404488ad010e1a2c4594089914a00bc45585290f9617d4457860d0d1622cc021867b012e0c347578bb90ff202241468b070bf61a1c31080c8812f229444986030f9617d4457868b116619ec01788ab0a52114c38a408ba1f60d2c16a845e8113222c0dc889c810f1a04043808b112618042cd81310112096423c408b96c622a43488131114a086c0d185ff06da2b7c5834089914a14a410d88ab1f861a2c043c8b3010e0434457408791661a1c2c185f90cf638541068131001d00be04b86770c1a00bc3bb808706ea47dc7c2800b0912472a017c68b005d00fe0758246805f021c2a6857d005e04dc186402f81ca183404b837520e200bc09b854d010e30dc6a18dc300b2057401f8cc280b31c8c481403f86d60492017c02f1d5e03941ba8097026e1534043860d0abe465c09f87f91fca183402b830d1036342c61b8d431b9235f46e181951fb601640d980dd08ae022c68d8d8f09fa0a8405a402f812e0dd42a6919700ae342c355803f005e126c37785d7102e19ec73a8b06805f15341ba860d00ae206c8cb8097008604dc072802f010e19241428e83061a10141738088827f18b42448640826f183409f815b0a9a00bc00c813682b73e7c2d7413f812e00bc306854d010e15e429c80e50cee04fc2d6868b07562e7c0be8185060a0bac1b7413f805e1534306858b026f161c2028f2e81cb00bc2a68097010e183433b80e50b5e42c4334804906d63dda072c02f0c1a38ac0238649093601f2044c0430676394c6e28c371b1e350c6498dc901ca1c1c02c808908a206cc3a6874b0eea1b240af82a3169e35f46d9817705ee2fc2017c54d092a183401740e7930a190204bc365010f021c3068677012e15cc2b886d50c92190431d828323a1025e1ba860d205200bc24a857520e2063409b80e7027e119c19c80871e3a1a2c0eb83751cea002c2eb809700ae056c0ea835a82b7342c3f340978fe222244378097110104fe306802f026e039c04384370c860a0c7b341378c1a19dc713402f805e1902073c13701ce05c489e413781ce0794306837520521a942bb8495031a021c09b864306760a0c4398548826f039c345860d06ea40a43528577092a06340f281710a6210dc04385c70c7a015c306854502ea46c448f8933053e33a4773800b0a91039e0058337010e1a942bb8495086e40ac0b884891e3a40a434583750c1a19dc7e08add03d204dc07381c30666385c3358e5100ae21140ad813f03dd05c6345830d010e18341ba90290d4a15dc24a818d03ca05c400581a9244e38cc5ca8137196617020c6c2510319021e3458086819b02cc19b40878a9a021c01786aa810f03340f281e70ae615d4247804309121abc35586ed0a1618f433f808d010d07162c585b0831b41c418e40cd861a033489f860d0ae616bc5e090b0819b43f40c682a50c1a063406685af227e0acc30686770e3e1f747798fc1057e071c0e2418d8c1a17645cd81e8827f226c47340cd8ae200ba064c6050a8e486a059c5371602140c00080b30a6e183c10c83b3019a032402a8217043219dc2558e3c819303247ce40cd8a6e0004059860f04320ecc5808e8301260f3c09b85490d520334320413783f635aa064c33d088d000600080c90a6e21d2064c18f011e1592000c0b3000228dc09b80c900ae08b2064c001146e03246ef8403079e4b0209bc001146e03246ef8403079e4b0412540cd8d5212cc32140c98166000409f8537026e08cc24980cd031a032422e8516827f183c29b813e846704dc3d886390a6e183c7f982330cca0c843534259877222b2119c60f026e124c24187b104b20d1c119825e84d74a7c0ef843084bf1a2c8e7423384661fe212cc001146e02cc02b822d04973c146b4422d8d16168a103c5a31ad104de3078537088a02cc09b413f8026212436040c9831a438c28c40b981721d72000c001080e03242878dde8193183c0598001080e35ac12f8209040e02446ef827b0c1e15643d886410d520cb434f866c8003183c29b80010d4e0c8c7f940018c1e)))) (q (q (ReplayFast.packedGroup 6 0x19840a48027095e1da400484a709b60b6403790090d52405a037c6610d360ab417f405d829212bc3b480390012129c26d81cd0f3201747f081990d4a0d2c29680d10d59017601c8f07029212bc3b487990796073a01fc3e3244500e601c81048063052416c802701ca4b4a004c0310012052401384af0ed20b6401f868b01c900fe0a482d91ee20bea01bc59f0b3900c6004802900620d7c92381490cf2488c29e88031ee200d625782d908fa0eba018c6770012052416c812507420d2426140098052008401386e7006a39542128009002a00840138030806b00d401b80398cee16a48d64037804e005410e80358292488c8b183e1095e136c0108027002a01bc01486e7020a3c1c01a82d9239e1aa486f40358476476c1578646801300a400a80090dc500c633b83931015009601c928f00ba00dc01f912b004a15549048d0b0ec9009601c805b004a00dc306803f023a00c407d80ef006a01dc2fa81150116190a03bc0551d06338411483aa806b19dc00580771656084c93885a9006a0b541bf4031804a04549478031004a045402d8039006e020c2fa860d0c82022e56986690b1a179c045868b074e0ff40ce408b9caa14fc1d9885f066d020e08a928f0cee01542d48ff7235a13041148e80807f4a3c5b190751f6d00de01c80250bea206c01f80372162022c5b18082811742c440d80250bea00fc3068115251e1a2c045808f098207f48e7408f804a206c2fa803f006e3fda045c81b004a17d401f80371fee0d2c0d483b3004a00e402e868b2162047408a928f0cee05ec26080ed1d06472c67081910f8214fc251927b0dd20c340d540838b1203fc5a380d504ee033a03ec58b06f500fe11d903f079900de02d802500ba047407d80f50c1a19dc03e80830d5e453417f84d3029242642d980370b161ba44878fe7007d020e012805d00b6047407d80f50106051c0a48ebd236202d4487408380ba020c35489668107009408e80fb258d01f6334909880bb00942fa928f00b606941e4858b213100e6012881b022a1ec408e85f50c1a4a3c02d80e10f8a3fdc32083c901da1f7420983930072051c0de914c8073009440d81150f624a3c7fb85f500b61f141e483450c1a038408e80ed08260e8409287dd02f60bcc01c86df01d500e60ac8099196a330c34b8fad16a220640b8830d114632ec045824f0ad1009608a881b00b6023c011809100260084012808d012602dc9588083082a20e4066826900fa07b40948195109a32d46308c0119a232b465d80dd103206b401c85dd00ba189c66b405d9c8208ec65c8ccd00ba115415086ce832b00840098083107204a408a80b703da016c03e929c819b02dc00980230c1a206c02d807d105a0b2c117823b0fb5020e04180b7251e016c24e860d0c82189c06640838d16175c005860d165602dc947805b093a316401286410c4e41e429f80b700260084047811524f607b418681230335016e345805b01060ce443c881f0362067c2eb800b1a4e0b043fd83590e6a1e8c0ca86848363161c8a9408380b64ac4046868b1cfe183443c819f0bae002c17a92cd239e19ac33480831cae1fd4423886e833f016c066c68b18b24b0c40f80cd106a2c1c0cac67b102d016e02d90b100b606541a88353090e001c1f94195832a19a42c685870b4e1a2c3fc91ce833b0c3427c419580b642620c6c0e907d5016e1cf838f0ade016c3458d791cfe206c2438ff70952473a02dc05b06a60d4442a405b8cee06348d6839f071e15bc336835115a6155c0038f6d130a0fc4268805b000106362d4810482af128c7f384dd02ae136a0c2c027002a398c31441018202491a0bdc4ff083105d62dc80d305221ab20acc1eb02b2243a0b8c171112a077c44c417183b2257209dc3830e8904060138021099e109206bc08d099e1ed2041c08f011a34b464e8083033e3352041cdc7010633dc0488d9b05e20bbc37b808f0622023464e82e10f7e361c6b882430e06403a041c08d193a02446cd808f1a5a00846e382e102761b94386817119aa020c1768dd706220a8c807819d1ae238e46aa4083811e34b409d86eb0d721b94368870d036a04040498df5011a32740488d9b016e020c0118d8705423a3412187951e6209a462881f701ae1e941fb86b682e3023c696808d033e327208ed28f022a04720afc177010d056644683d2816b07ac44680b4812f025c3e8415382a6220a09fc60b04ad04d6062828681f3163c19440698a4601a2071c0f9057103863028fb0819b1f3442740c98aa60992040c4ad0a9501a62fd842880370324442400391fa0202000c80d0002000c18989fc80071a2c500866f0cf6000c42789e70d0a1e843bd87250036276c3f289fb00d20334343868f0bf61e22066c6770b12188445b80ff1f5e30ac355824d13560ce40718315059a19b2034ca010b6a015c102815e803726f4001884f140219ec0008611101a1a143d087ab0e72006c4fd80690b12038431088b71602033413c85ed04fa38842784069901a280400082f300ad006e33780611036010c008c6870d1e42b2001ca010cf619bc4de8001101a006c4fd858100c2436440d87a10f561e2c39c800300ca14f419a89ab00861a1c0bd85f906fa210488a827100221dac1fa85df0c32062435683530981010e7d78e77056d000e4ed800f041a000a00dc0011402) (q (ReplayFast.packedGroup 6 0x21440078073006a03ec706400d80163dcc3508f451fce000c00482970f6a296452d80bb1e42408c0af40099e8a002c251867900123dcc7f3910f0d42047c006804500920bd403a826d09c6122c10a805a80eb1a8400583bf00fa046c14b8c25031a1cb202fc7e320aa20ba024c4a3166a3d1495580091ee61a84001800b09ee017c02483c31fce443c006804500ae1a2c039c30501b1017e0068009221e3d1400180fb0d160b1c0d786b4809300247f3909302d60fba022d16b1c5245bc20783eb0073137c05f8078801b002c044845b001a0b1c16486b4801b00247f38f45221e0034044800b08b614041369171077e3dcc35080390bd23c243e48c25031900e600487291ee50036015800c80130024414868b1e8a0e3400480390a6a003426284a3166a000c016814117a20e342518b351e8a002401c8535001a00b40a08539000619e43d79075008a09740f140458c16002c79f871b09c216ac719400d8c16165c0064039846e0022018c60b043a07fc006c25b00e900267a2800d0012128c59a800b0cf20202006c38d0736002c006845b111d0036004838d0736128c59a8f45001619e435084c5058a146c03981410ed2061435091df04ce02f421e40098736128c59a86791e75000e004867900620114001800d0072012425186f280933f9c0288c6d15ea128c3988768807319e42518031008a000c004803902361e7a01cc4a3008a19e48068009000600e429e83770006002400687b31fcd00e633c8009094638f400190ff043900360048003008a003401c927b078e128c33c8e3d19122c64153826c807349bc93d846f0cf20d82006d27b028e002400180450062128c33c8769077e1e7a004c003008a00c400584a30cf200340a3800900f601243b48039166a017c25c80818c220c3a03dc009001a051c022800b094619e47f384c702421a84162851b01024104373404980120034937927b08de051c00180450016128c465924717920da405786e7005a470c35085e5009e01248a6829709fe05f2004c00d028e128c7a28617184e3cf41d1800880bf1f5433640399e8a000c02280310016128c33c8fe100be3f9c63686a1073a00e416286bf010501ce0058fe11fce1a841ce82c5005900360068fe30d1601cc29e81eb001e00dc1868d4280e7128c264800d8c22003400180450062128c33c8c6d00e601ec101859908fa137203dc04518da0034345830d240d01ce022800d0cf20202004c00b058a011425184dd09b60da48e184a30cf20024051400d801a014c045405b80f604e2006c14b001600c4887826f0e62005c025840923bd000e0228c6d001a22fc7b88002801b128c1cd900100b5000e006804518da162c2c684a3196218543458031001619e45878e7d029201cc29c853d0a6a0de404781330452155c40380030126012c01a409380160114636858d094632c473e8679161e052403985390a7a023c1148fe6811f185400980b7018a15fc16289c3093a16a40ed40738cf201142518cb1161e052463686150016023c2668073058a08a2047c679008a128c6588b0f029231b42c68e7d024601440ae408b8012048a041c5990f3e01ee00b830e808b19a40229243008a0b6416b82d50062002c2518679184e3f9c26382150d4204e2022c04505ae0b6403d808d005a08a408d839105aa00c4005844b014901ee02282d905ae002c03d8fe30246129405b80c31a4e1b64591407b804a0b5c01882d5001627dc022821c80ef002c251853d0c2e02e441c8c8923bd011616b82d50062002c02a8136806300c416b82d9008a01dc03d8093005a0dc493d812280f7182c01886690c4217b203bc0450c1619e40298051009601dc29e842f089101de345804500a2003c0908a05061a01be0f580371a8501167f8806f0062011433484a3077a182c7148fe7073a282430d406f808a01bc02a8fe680df0114037804f1fcd01d62f78bbf0be501be2518045077a00c400780750c16002c09f82971fce004c251839d0092275426c84dd02960bac24f82e680bb130414b404580620b5c16c800b0c160114162802d00ba0da403a927b0cd216442f6805f14563f8c00781eb13aa00dc0374075894646e4346406f8c1601d403783d280eb18f446c406fa0f622e403d405d80620b5c005860b008a0b142344045806219a402e804480bf0e347f3405da562017a022c03105ae0b6402282290439011601882d708d100c60188c6d0b2a16242cb860b00163f9c022814902963a4c162802d009e0a5c2a784c0808b00c42518fe718da1624005867901f200e41ce845b056900c663685970b2a00c42c483db0c16002c2518679042a201c16286e7056a014c022804b140a446c3a785eb0d1600d600781eb061a00dc6be8d391a5e306469e8c71048a107c4934031829231b425184db244611bc010858907b619e4018852f05620b244b54031829200a40108027094600d401c80850ed21a2c01840358d160054013802100520174136807f215607ac58c814905b2128c33c8031061a00d403a83af05f63a6c23d806f001e00dc2b5818080df074c010879680bb00a400a84a300120d0201fcb8b195d00e60a4803f007212bc26d8009094e00a400a92230ed20f8402e869b0cf219d434e8f0700de0f3c222809520e605f4018406f80ba052491183e1012a00e402e86791e0e) (ReplayFast.packedGroup 6 0xd0c7fb818f0aae19fa045c3bb0c8502267da91cd064e1f02042c0090a7d020e50588e9060a35f4040c99f044e246a03fc5590d5d00664928427003101f63488f5280ef15748578d7880df00a403980571e0a38b403b806f141635f403e8227133d01f602b891a80f701d406985b90c860ac4356407981ce190a03bc60d025a1fe4037c8650be90146039802f004a015c345881f0c1a01440378395038901be251802f004a17d447d80510d164a3c1e4806f16221b9c1e69129098a06a41d9406f91f617d40288073005e009402b860d1fce055c1d3806f028218ac2d7406f860a01ba028c4a30cee38f467080510b9a3f9a03ac62d0f223dba028c051224901ce95886210ba501ae059804a80bb13bc4f3405b80b600bc34486850cf619343278e6d0556465c01983750a9a170c36d8181205221b427a852105121eb414e405b80b6000401286890d0a19ec277818111e2189c73f9065078617442e582f709b9016e01286890946000c02d800109de06047a2800e80b719e471e91851cd6132a02cc8ef20c90156307878e8037006c024c68b13f100fe317803e808b3abc3068fdb24ca00fe163864280671254745854d0065006e01f8045009220244ec89f3042217d401789f5222e19ec0df8621003501264d4869313b217fc024870102a22c1a024c9d90bfe202400a9117127e2c1c18981f0808b00fc02481810c1e123440489bb13e608444d489e1008a27d440d867b21b21e843d5873900861a1c2fc8b070a3a39e4054404580ae018451a816915da042c496403f807e0114024c0591395011602a803f03021a04024804500ad015601f80550302012402b89f32336005449f40498d0205a407f820500c20c140244055807e015402cc16507310156017885712c6299454f85f5154619ec6e782c3121d00fe01f804b009f00a40a6404b8432003a024ca3515da4154496403f8d0200fc022c33522424b0c16a834b0626411c8e7403f8346015a01cc465107500de186812503d600dc01f403580ae00a601780248043141c6ef40199b6234f41ab8d9c802b180400c820f002a031c1be820d002a003c61389a322821a4434989150166242a00cc60108f200562958000801b29cc0ef8ad0801319e4001800903c6002400586790c2619e42518009097638f400685352466158c40a400d83460026345800300ae207c0068021006a133c5a080090592002c2518015028a1244211872701a5005625184db0aba156c2604009801a008401a84cf168200a400584a30032002401c84db0aba00542114039801605140a0802d002a108c06983c509b100561a6825500290026308800d0052008401a80190012133c5a080bf081e00e40058d80807300d400c8141005a002c30a862b072a01f41498c6d09ae3972004c00d0052008401a8019099e0024251867909ba00e41b4856d0c520eb4658843e8073128c0068021006a00a400c800b098e0214350829723d6087200cc00b0946006492d826d0d421442014c08d001a008401a8049001219e401c80450052154431440458c2a023401a804923d600b201cc00d0042023401a80490012011401c4049811a0064027826c808b00a4080826c807302340068021006a133c05280ef0012060406b802d00720da41ec4039801a0084046803501ae133c05280ef00121b7c0c040358012128c00b8027005644a416d834105ca1afc29a8a308043003400584a30cf200e401a8017004212fa01ac00301820124022808d0072002400584a30cf2035c267804b1fce0214556805b006a2c4c1cb404b811a133c06b86792352013c46686e71e71012625186790875011601c80090006002c25186790e9e0a4c71e8e2b008a3f9c7f580550dea16a41828c6d256e0b7a01cc6170071011608f8121094619e471e8077043a00d633c84a30006047c71e8121035e00d201cc0090006128c33c86a10c2a496c37a84c6806b19e401682df107900562e2806b065d00362e180090006002c251830b03d600340e4801503c2184401c92770212032c5b48034802b005401cc00b0c2249dc4b48196801b170c01b81eb00060c2c9198cfd001a012402280388093004c00b800b00a2012c4fb895f00161844947805c808b003400985c303d6000c1858611251e257c8c884c10416026c0d54039831626ca006c679094648cc2e180030012002c00680218a7a39ba006c03703d60c2c06580351a7a197c03f9085084d00260018009001a286c47680210e5d00c676d8296801b002c50f8031000600341cd8f450cf200e40228057140d01165b181a303c500e67a2803100720114006839b0016116c308800900060c2c1ce838d094619e40f580371a7e01242628caf00b2078c208843b006a146c0aa8e3d0fd6337c088802c80b31844005856d0346020c33640498016184433c86a6808b002c30892768073000c03040318012000c181400d80623f9c00680090f6600e41f98b3b0e1d00e6004800d1fce1ecc0288123020e1aec0018303061642ac0f5910f1e8a1184044803502ee03d438740319fce443c004800d04ee394c028800321563d140f5830306161aec0918655020e05dc01a8f41006100d618581eb00ae016401b8d3c801b00240018303000600244e28f730d423d147f3800d10a21d3c12090ab221e1aec01a8e292452102c01c8654806b))) (q (q (ReplayFast.packedGroup 6 0x8600285351f8218d200fc00501fe0d2c35781d125861ab42dc862d1cfe206c16a860f016612f43d8828b1dc602747ce8391000a4b0c16a873f222206dc104802c803b004400b806100ae2844302801d001e02844a6891d05860dd451c81dd12fa373a00ec0110012086200bc2e100c226fc17080570cfa004400b853d0d0a1eac39c8005105239bc7d78043069a06a200bc0110012012a002c03b003a1a6c34f8bb7004219dc10c80471f2a198c00b80310f3a136c00e8bb70d361a7c01086770432011c7ca81fb0f8e05e400b80310f3a03a46448efb000a199425a82ff003d00868f486790082049434d80170d3e013414b80390cee19d4010404d80823c3c00e4041976e007434e869f0d3605e40b740398cf2004200fc01d176e05cc33a8bd0803b007c00e80170d3642ca00fc01f002e1a6c3248499007219dc4b28c890fb500ee00b869b0c8500e600b869b0c86007c02e8499003a199415e86a90076024410090470072187c23f403b802e1a7c34d8053051e2e5c33b86750cf2013200fc04100762f940038b0907ae0f7c00f848f179901065f28b090082017201dc0170e8e2f94331801d000e2c241eb803b0082137201dc0df0cf219d40f984d7167205b45d7401f800e19dc33c83a90219007633184d900e2017c02e801f091e001c33b86790752007200fc05f00e2001c00f801d803a2f9200fc07500e2017c02e869d0cee19e434d83a908720da420a82cf06be43cc039801f251a2c7c59f803b03420a642318b7c80eb005c5d4407384922e5a038c66309b6005c34d805d0c8612645db86af05de4a1c786405f8cc601c426d405d802e1d1a029c0170cee1a7c34d81f900b9010634e869f0d36001c00e804100a6037c0b7405d84a60862020c6770cf20f84788401d87ba2f1a00bc017003a19d418286770cf208640268b86802f02c43328675002e0ac415791ce802f19dc00e8ee9130a086438f91d1068a4a2c00b8af904d62bda00bc01d0e3e474477483450082051c33b82190cea19e400b8b6b009b00442d140178cc6005c3b480070cee08644c2804d17220f7c5c9404d8e3e2614945867704d5010633b82190cea0c3496b814316e2017412c40178cf2005c0088040802f005c079869b016201ea010c5a31659005e00b80210cea007433b821902864b5c18685a304b2013407b8b7100bb058c5da404d8cc2199434d82cb1ece472417c80568043008495240418cea207a010c01d0cca005c8a682b10d36198c1688078802f007486a9045055e007433b86790cc608fc11d82e1002e009c015802105e21c7c26d84dd23860f2c0208127027a1b5c12c8b6b1696054c59640418cf20abc010871f05e24832010c6650cf202b409392311eda3f7a003c68b030200bc37e89d50042001c33782310082016c3d087890d0e17f449c404193aa008402b400793aa0604010866f0462001c02d87a10f121a1c2fd89c70da600444ea402180e60602008c0410042114c02b805b00221e82010c453006a0104010800109ca01d2010c45300ae016c3d587390f4e1e14010804113ce26e45728ae31ce6161433d83390d5a053c30c81c10b7e16f40a38223076a040c26e4021809a01cc026804100410136020805d0302013402f80758002053c4df405f80be015c02d87a100820046427866f0021017e02e818100be01dc02d87ab0e721ea43b98041009a213c000807500b61eac39c87a10e4a1dec318907720be0e1429385f70cb2197479a85a110363ebc07f824d041a0ce400783150086268203bc05f00b61eac39c87a90ee6010402e8181009a00040bf89be80eb05fc4dc405f80c2010402e8181009a00045bb899913d226fc33e8da10a82482a02ed013001e086402e863120ee0c4a02ed013001e010402b805d00b61e84427866f06021e2202ec97319120c4a026c4e900b9011642c80150c6501064118041015639b440d848f0fde183c29d82ab06ea15ec25b89190901010602082ab008a00bc0308057001e083433789f31286277434881a704e9011615581830082016c3d0919b1d1601143108944808b19bc108878880830104017804508b64b0c0d440458c22010440d8e6d015613042ec80d280830aac02b8faf1cda20a431086ab0aa603242218041017a142a01fc219040d009635784730d5900860128056800f015c01080191d5e1854182804d141608f402f86af052a01ec00380770cce12bc25685570b5d001e30a8eaf0032008402686af060a015c11e8a0b00be0a5403d81cb251e00fc7b48009008a19dc1b983c90712001c257811712c20492022ceaf0cd6011416f404d80424192022c11109b5008600580191d5e00bc30a803f008a00942ae928f00ae3c1411c83551c5a39fc505805f09820a3c02b808280330cd401786150cee00fc7e08021003219a48eb8075010a1abc1a7804c810b0cd48eb86771f82185401f802f1aba0136260805501090066010802900ae185401f833524863c144af928f1c5a3fd4044808f0c4e1aa489c804d098203f47fb8055025e038c00c408f9c5a13ec087408980523c14716928f12be185401f8eaf0472056c92183350cee1abc8328a0b00be01ec26086291fee0dbc07783250525008633b8fc10042022433b8fc10cd2023c83f85090d5d023e30a83350cd2475c0458b370b16199c1a786a90982) (ReplayFast.packedGroup 5 0xc2006c00d1c5a00fa006c03d006639fc19c8627005e08d439489730d160194343830d060a1a3c03382ed0b9e223c006403d8d16013c01e8e7f20ca12cc4f082b10eb61b6201ec627255200dc2fa8007058200cc73f8339005e005c348804d0bee1814308868b0d0e019402b800f20d6160c09d803c809b00dc73f90650966412a01bc68b009d00ce73f804d056200cc307805920ca00bc345805b0592002c25e884f006e20c4007845b0f62034c235813508821a54343405b8c1e39fc02682b10c4e01e2026c60f0c4e190a019c60f0c4e0234045402f86ea1a2c017800f00661a1c003859b05563a2c2e180170c320b4c02d80f1009500f670f803c801b003c6c8884f001a27b44f390cb137100360068ef90079007670f801c806b16ec3c087490eb201a4026917b0069003e0078a0680e3003c040403f801e00fa01bc00f006d0036007800c80db003c500406b801e282a032c00f0b45018600791b480bf003c174405d801e1b7202dc00f0a29015e0078aca80a7003c88c4051801e4422027c00f103d01360078ac28097003c4f1403d801e29ca01ac00f15a100c600787f0805b003c483401d801e249200ac00f00520cfa008c6211052022a007c04f002a204c1db803500ae004400e802d0a7202ac018800f007a0862018ce6d0556183c018848f0fde107419b809f02e900b60008011001200b2022c75500fe034a016c05700b61e8c008866f005a005c03e8051002225cc29e804c805b004429a83a5001e0144035804a802b0054030800300210056030805b005a1e84029833700220054349840100ca017a00ac01100a60cdc030805b0f561ce4016855f002a1e844a78e73067201947d780530b36005402289ab08022542016c00100ba014c19b802c80bb018402d87a10ef61e8c007820d0b26017c2ff85a5070e017439090f9127901762ff866f00b9017e030800f041a164c02d87a10b3624ec87c81510c6a1c8202ec37d03762fb400b40538b360072026c01d00970cdc01840498d42219a002c0050fd1011e00280d08087001406d4041800a495201dc005014d00e6002843a80630014737402d800a21f2010c0050c75007e0028fc08037001433640178092004400b801b001e08340a889d90bfe11e200dc01700c2008400d8187010d005e010802f0042005c00d88f710f6216a00dc01b005a007c08c8fe30041007e010855f0d1627e43dd84f513761a0c3d486f103b2007c0b3402d8d1600444fc40218d1626ec00089f9029e13bc00d4017802e018451a401f80da245200ec0050022007407f834b0d5e0b543568e7f03a2007c00780210e7e444400485e7036d)) (q (ReplayFast.packedGroup 4 0x155400980050c1e181435086af102a2084219803a80232cdc40d8044800b004c01480150036006400892a9001612ac31e8005007242e200dc0150032004c008800d04424aa408a8c590956186431e807b01de03d410c80430d16058401640158aaa004c59b864918b205ec00d802907aa0b04008802f109e206c3578353068a0074176868b0029007610c8e2d00da019403140158032004c01482190d5e0ce4017805d002a01b4434801c803719240098c5905922cdc3aa807f0981006600d803100321844320862d0c92257c260401b80de086400d868b00ca0c146b4401b80320384006881b00520d2c16a8d0b0d5a074402386a30d4a3ccc00d8027003e1c2c23b80410a1a06da00fc0192586206c1a5802501c2342c0e880d301da00ac04b844501e60b5417f84d703ea0fc4465401b869600640708d0b03a200a400682631c2e3ed400d401992be46440178037090e1ec422980350c22006400f83b1236e190c0778619258a0124126820d0d161a1c2db800e806b1a2c01a401b8326382c089801a806b00bc01b87b10d0e01bc0288033801e019485340319052006419a845a80271a2c009401b9cc6006a011c05f0069004e00682bb001a01ac0388130801b189c01e92c7001a1844321400d801a008c009821f011a024401e81610d16) (ReplayFast.packedGroup 3 0xd16001400b802f0002147c001801908a60184009801b009e1a1c00785f920d600340358585001223d46ad861907f2062402540038012004c00581150012184432484750026006c00784530d0e001400b881b005e015424380070006008a005c00b1a4d002600980290d1600440178009109e114c01986868023004c164800b08b60472004c45300121a2c0078005005e1a1c0328053214d001600c8013000a14d442480112552005416483370041006e0148012802b004c0028849002202ec40d80551f6a006400980052552212400880bb076e14d459b86a90ec22ca40958c0e800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25825 : (runProg 6 (evenMask 217) (s25825,get4 s25825 0) p25825).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h14 h26 h28 h30 h52 h64 h78 h84 h90 h96 h107 h108 h116 h120 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u126 (R u120 Z3292 120) 126) 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s25825 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4272 u26 26) u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z849 65),(R (R Z5401 u26 26) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1900,(R (R Z6746 u52 52) u116 116),Z1900,Z1900⟩,⟨(R u62 Z2790 62),(R (R (R Z7851 u52 52) u108 108) u116 116),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R Z192 u84 84),Z4644,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1110,(R Z5634 u96 96),Z1110,Z1110⟩,⟨Z2058,Z6976,Z2058,Z2058⟩,Z3071⟩,⟨⟨(R u1 Z398 1),Z4887,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1430,Z6002,Z1430,Z1430⟩,⟨Z2318,Z7300,Z2318,Z2318⟩,Z3498⟩,⟨⟨(R Z596 u108 108),Z5294,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1723,(R (R Z6342 u52 52) u116 116),Z1723,Z1723⟩,⟨(R u57 Z2509 57),Z7613,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4320 u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z5454,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1934,(R (R Z6791 u52 52) u116 116),Z1934,Z1934⟩,(R u127 (R u120 Z2853 120) 127)⟩,⟨⟨Z292,(R (R (R Z4786 u26 26) u90 90) u96 96),Z292,Z292⟩,⟨(R u7 Z1141 7),Z5681,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2089 57),(R Z7043 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 Z3207 126)⟩,⟨⟨Z481,(R Z5105 u84 84),Z481,Z481⟩,⟨Z1479,Z6090,Z1479,Z1479⟩,⟨(R u62 Z2354 62),Z7378,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3579⟩,⟨⟨(R u14 Z663 14),(R (R (R Z5327 u26 26) u90 90) u96 96),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1755,Z6462,Z1755,Z1755⟩,⟨(R Z2584 u52 52),Z7698,(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4432 u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z969,(R Z5509 u96 96),Z969,Z969⟩,⟨Z1972,(R (R Z6861 u52 52) u116 116),Z1972,Z1972⟩,(R (R u120 (R Z2925 u116 116) 120) u128 128)⟩,⟨⟨(R u71 Z324 71),Z4808,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1182,Z5713,Z1182,Z1182⟩,⟨Z2162,(R (R Z7133 u28 28) u108 108),Z2162,Z2162⟩,Z3339⟩,⟨⟨(R u107 Z523 107),(R (R Z5201 u26 26) u90 90),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1558,Z6158,Z1558,Z1558⟩,⟨Z2401,(R Z7450 u28 28),Z2401,Z2401⟩,Z3645⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5347 u26 26) u90 90) u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u107 Z1796 107),(R (R Z6594 u52 52) u116 116),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R Z2637 u52 52),(R Z7754 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3918⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4516,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1070,(R Z5587 u96 96),Z1070,Z1070⟩,⟨(R u71 Z2007 71),(R (R Z6899 u52 52) u116 116),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 Z2951 121)⟩,⟨⟨(R u7 Z341 7),Z4851,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1341,Z5772,Z1341,Z1341⟩,⟨(R (R u107 Z2241 107) u123 123),(R Z7198 u108 108),(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,Z3413⟩,⟨⟨Z561,Z5248,Z561,Z561⟩,⟨Z1659,(R Z6254 u28 28),Z1659,Z1659⟩,⟨Z2459,Z7515,Z2459,Z2459⟩,Z3733⟩,⟨⟨Z777,(R (R Z5369 u26 26) u90 90),Z777,Z777⟩,⟨Z1845,Z6686,Z1845,Z1845⟩,⟨Z2741,(R Z7808 u108 108),Z2741,Z2741⟩,(R Z4172 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4284 u26 26) u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z856 65),(R (R Z5408 u26 26) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1911,Z6757,Z1911,Z1911⟩,(R u126 Z2806 126)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4716,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1119,Z5656,Z1119,Z1119⟩,⟨(R u120 Z2064 120),(R Z6992 u28 28),(R u120 Z2064 120),(R u120 Z2064 120)⟩,(R (R (R Z3097 u28 28) u52 52) u64 64)⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5073 u26 26) u84 84) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R Z6022 u52 52) u116 116),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2325,(R Z7310 u28 28),Z2325,Z2325⟩,Z3512⟩,⟨⟨(R u14 Z603 14),Z5308,(R u14 Z603 14),(R u14 Z603 14)⟩,⟨Z1734,Z6366,Z1734,Z1734⟩,⟨(R u121 Z2538 121),(R (R Z7630 u52 52) u116 116),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4344,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z932,Z5465,Z932,Z932⟩,⟨Z1945,Z6818,Z1945,Z1945⟩,(R u120 Z2857 120)⟩,⟨⟨(R Z297 u78 78),(R (R Z4791 u26 26) u90 90),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u7 Z1148 7),Z5688,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2119 121),Z7059,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u127 Z3257 127)⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z5150 u84 84),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1487,Z6106,Z1487,Z1487⟩,⟨(R u62 Z2362 62),(R Z7384 u108 108),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3595⟩,⟨⟨(R (R u14 Z678 14) u30 30),(R (R Z5332 u26 26) u90 90),(R (R u14 Z678 14) u30 30),(R (R u14 Z678 14) u30 30)⟩,⟨Z1759,(R (R Z6526 u52 52) u116 116),Z1759,Z1759⟩,⟨Z2596,(R (R Z7721 u52 52) u116 116),Z2596,Z2596⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4452 u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z982,Z5525,Z982,Z982⟩,⟨Z1976,(R (R Z6867 u52 52) u116 116),Z1976,Z1976⟩,(R (R u120 (R Z2930 u116 116) 120) u128 128)⟩,⟨⟨(R u71 Z328 71),(R Z4828 u96 96),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u120 Z1224 120),Z5728,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2185 u108 108),Z7147,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3353⟩,⟨⟨(R u107 Z535 107),Z5211,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1591,Z6174,Z1591,Z1591⟩,⟨Z2429,(R (R Z7466 u52 52) u116 116),Z2429,Z2429⟩,Z3677⟩,⟨⟨(R u71 Z742 71),(R (R Z5353 u26 26) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1814,Z6626,Z1814,Z1814⟩,⟨Z2658,(R (R (R Z7766 u28 28) u52 52) u116 116),Z2658,Z2658⟩,(R (R Z3987 u26 26) u90 90)⟩⟩,⟨⟨⟨Z141,Z4536,Z141,Z141⟩,⟨Z1076,(R Z5592 u96 96),Z1076,Z1076⟩,⟨(R u71 Z2016 71),(R Z6922 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z361 71),Z4860,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1369,Z5818,Z1369,Z1369⟩,⟨Z2256,(R Z7251 u28 28),Z2256,Z2256⟩,Z3427⟩,⟨⟨Z573,Z5253,Z573,Z573⟩,⟨(R u65 Z1689 65),(R (R Z6286 u52 52) u116 116),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2475 u64 64),(R (R (R Z7529 u28 28) u52 52) u116 116),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3754⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R Z5376 u26 26) u90 90),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R (R Z1865 u108 108) u116 116),(R Z6698 u108 108),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨Z2761,(R Z7823 u108 108),Z2761,Z2761⟩,Z4212⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4291 u26 26) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z885 u26 26),(R Z5437 u96 96),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1922,(R Z6769 u28 28),Z1922,Z1922⟩,(R u126 (R u120 Z2813 120) 126)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4766 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1125,Z5661,Z1125,Z1125⟩,⟨Z2071,(R (R Z6997 u28 28) u108 108),Z2071,Z2071⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5077 u26 26) u84 84) u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1461,Z6042,Z1461,Z1461⟩,⟨Z2339,Z7336,Z2339,Z2339⟩,Z3528⟩,⟨⟨(R Z646 u78 78),(R (R Z5316 u26 26) u90 90),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1743,Z6382,Z1743,Z1743⟩,⟨(R u121 Z2547 121),Z7667,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3818⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4372 u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z943,Z5471,Z943,Z943⟩,⟨Z1953,(R Z6841 u28 28),Z1953,Z1953⟩,(R u127 Z2862 127)⟩,⟨⟨(R u7 Z314 7),(R (R Z4795 u26 26) u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1163 71),Z5694,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2126 121),Z7073,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩,⟨⟨Z499,(R Z5176 u84 84),Z499,Z499⟩,⟨(R Z1498 u125 125),Z6122,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u62 (R u14 Z2368 14) 62),(R (R Z7409 u52 52) u116 116),(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,Z3614⟩,⟨⟨(R u7 Z713 7),(R (R Z5336 u26 26) u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1763,(R Z6546 u28 28),Z1763,Z1763⟩,⟨Z2611,(R Z7735 u28 28),Z2611,Z2611⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4471,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1044,Z5530,Z1044,Z1044⟩,⟨(R u7 Z1986 7),(R (R (R Z6879 u52 52) u108 108) u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u71 Z332 71),Z4838,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1253 57),Z5736,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u107 Z2226 107),(R (R Z7161 u52 52) u116 116),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3373⟩,⟨⟨Z547,Z5224,Z547,Z547⟩,⟨(R u127 Z1597 127),(R Z6194 u28 28),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u127 Z2435 127),(R Z7479 u108 108),(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3707⟩,⟨⟨(R u71 Z749 71),(R (R Z5358 u26 26) u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1822,Z6654,Z1822,Z1822⟩,⟨(R (R Z2664 u116 116) u123 123),(R (R Z7780 u52 52) u116 116),(R (R Z2664 u116 116) u123 123),(R (R Z2664 u116 116) u123 123)⟩,Z4010⟩⟩,⟨⟨⟨Z163,Z4558,Z163,Z163⟩,⟨Z1088,(R Z5600 u96 96),Z1088,Z1088⟩,⟨(R u71 Z2022 71),(R Z6936 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u71 Z365 71),Z4864,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1375,Z5858,Z1375,Z1375⟩,⟨Z2260,Z7273,Z2260,Z2260⟩,Z3437⟩,⟨⟨Z578,Z5261,Z578,Z578⟩,⟨(R u65 Z1698 65),(R Z6310 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2484,(R (R (R Z7562 u52 52) u108 108) u116 116),Z2484,Z2484⟩,Z3760⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R Z5390 u26 26) u90 90),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R (R Z1869 u108 108) u116 116),Z6716,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R Z2769 u125 125),(R (R Z7832 u52 52) u116 116),(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z4248⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4298 u26 26) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z5447,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1927,(R Z6783 u28 28),Z1927,Z1927⟩,Z2825⟩,⟨⟨Z270,Z4777,Z270,Z270⟩,⟨Z1129,Z5667,Z1129,Z1129⟩,⟨(R u120 Z2075 120),(R (R Z7025 u52 52) u116 116),(R u120 Z2075 120),(R u120 Z2075 120)⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,⟨⟨Z440,(R (R (R Z5084 u26 26) u84 84) u90 90),Z440,Z440⟩,⟨(R Z1471 u30 30),Z6074,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2346 u125 125),(R Z7359 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3546⟩,⟨⟨Z651,(R (R Z5321 u26 26) u90 90),Z651,Z651⟩,⟨Z1750,Z6398,Z1750,Z1750⟩,⟨Z2556,(R (R Z7680 u52 52) u116 116),Z2556,Z2556⟩,Z3835⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4408,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z964 u84 84),Z5488,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1963,Z6849,Z1963,Z1963⟩,(R u127 Z2869 127)⟩,⟨⟨(R u71 Z319 71),Z4803,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1171 71),Z5709,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2151,(R (R Z7105 u52 52) u116 116),Z2151,Z2151⟩,Z3326⟩,⟨⟨(R Z518 u43 43),(R (R Z5196 u26 26) u90 90),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1553,Z6142,Z1553,Z1553⟩,⟨(R u126 Z2386 126),(R Z7445 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3619⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5342 u26 26) u90 90) u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1788,(R (R (R Z6563 u28 28) u52 52) u116 116),Z1788,Z1788⟩,⟨Z2632,(R Z7743 u28 28),Z2632,Z2632⟩,Z3877⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4488,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1054,Z5561,Z1054,Z1054⟩,⟨(R u7 Z1993 7),Z6892,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u7 Z337 7),Z4844,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1277 121),Z5761,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),Z7181,(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,Z3384⟩,⟨⟨Z553,(R Z5235 u96 96),Z553,Z553⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6218 u108 108),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u127 Z2443 127),(R (R Z7488 u52 52) u116 116),(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3713⟩,⟨⟨(R u14 Z770 14),(R (R Z5365 u26 26) u90 90),(R u14 Z770 14),(R u14 Z770 14)⟩,⟨Z1829,Z6670,Z1829,Z1829⟩,⟨Z2726,Z7798,Z2726,Z2726⟩,Z4042⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4624,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1104,(R Z5613 u96 96),Z1104,Z1104⟩,⟨Z2052,(R (R Z6944 u52 52) u116 116),Z2052,Z2052⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u71 Z369 71),Z4881,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1389 u123 123),Z5974,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R Z2267 u43 43),(R (R Z7290 u52 52) u116 116),(R Z2267 u43 43),(R Z2267 u43 43)⟩,Z3456⟩,⟨⟨Z586,Z5273,Z586,Z586⟩,⟨(R u65 Z1704 65),Z6326,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2503 u108 108) u128 128),(R (R Z7586 u52 52) u116 116),(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,Z3775⟩,⟨⟨(R u65 Z840 65),(R (R Z5395 u26 26) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1879,Z6732,Z1879,Z1879⟩,⟨(R u62 Z2777 62),(R (R (R Z7844 u52 52) u108 108) u116 116),(R u62 Z2777 62),(R u62 Z2777 62)⟩,(R (R (R Z4262 u26 26) u90 90) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4274 u26 26) u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z851 65),(R (R Z5403 u26 26) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1902,Z6749,Z1902,Z1902⟩,(R u62 Z2792 62)⟩,⟨⟨Z194,Z4654,Z194,Z194⟩,⟨Z1113,(R Z5636 u96 96),Z1113,Z1113⟩,⟨(R u120 Z2059 120),(R (R Z6980 u52 52) u116 116),(R u120 Z2059 120),(R u120 Z2059 120)⟩,(R (R Z3092 u52 52) u64 64)⟩,⟨⟨(R u1 Z401 1),Z4899,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),Z6006,(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨Z2319,Z7301,Z2319,Z2319⟩,Z3501⟩,⟨⟨(R Z597 u108 108),Z5296,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1724,Z6346,Z1724,Z1724⟩,⟨(R u57 Z2512 57),(R (R Z7616 u52 52) u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4328,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z917,Z5457,Z917,Z917⟩,⟨Z1937,(R (R Z6804 u52 52) u116 116),Z1937,Z1937⟩,(R u120 Z2854 120)⟩,⟨⟨(R Z294 u78 78),(R (R Z4787 u26 26) u90 90),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u7 Z1143 7),Z5682,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z7049 u108 108),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,(R u126 Z3208 126)⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z5120 u84 84) u96 96),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1481,(R (R Z6094 u52 52) u116 116),Z1481,Z1481⟩,⟨(R u62 Z2356 62),(R Z7379 u108 108),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3589⟩,⟨⟨(R (R u14 Z675 14) u30 30),(R (R Z5328 u26 26) u90 90),(R (R u14 Z675 14) u30 30),(R (R u14 Z675 14) u30 30)⟩,⟨Z1756,Z6466,Z1756,Z1756⟩,⟨Z2585,Z7712,Z2585,Z2585⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4440 u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z971,Z5521,Z971,Z971⟩,⟨Z1973,Z6863,Z1973,Z1973⟩,(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩,⟨⟨(R u71 Z325 71),Z4816,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1193,Z5715,Z1193,Z1193⟩,⟨Z2171,(R (R (R Z7135 u28 28) u52 52) u116 116),Z2171,Z2171⟩,Z3341⟩,⟨⟨Z525,(R (R Z5202 u26 26) u90 90),Z525,Z525⟩,⟨Z1559,(R (R Z6162 u52 52) u116 116),Z1559,Z1559⟩,⟨(R Z2423 u43 43),(R (R (R Z7451 u28 28) u52 52) u116 116),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3647⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5348 u26 26) u90 90) u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u107 Z1799 107),Z6602,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2651,(R (R (R Z7757 u28 28) u52 52) u116 116),Z2651,Z2651⟩,Z3947⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4524,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1072,(R Z5588 u96 96),Z1072,Z1072⟩,⟨(R u71 Z2010 71),Z6910,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u121 Z2952 121)⟩,⟨⟨(R u7 Z342 7),Z4852,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1358,Z5774,Z1358,Z1358⟩,⟨Z2253,(R (R Z7200 u52 52) u116 116),Z2253,Z2253⟩,Z3422⟩,⟨⟨Z564,Z5250,Z564,Z564⟩,⟨(R u1 Z1663 1),Z6266,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2461,(R (R Z7520 u52 52) u116 116),Z2461,Z2461⟩,Z3735⟩,⟨⟨Z783,(R (R Z5371 u26 26) u90 90),Z783,Z783⟩,⟨Z1848,(R Z6690 u108 108),Z1848,Z1848⟩,⟨Z2744,(R (R Z7810 u52 52) u116 116),Z2744,Z2744⟩,(R Z4184 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4286 u26 26) u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z859,(R (R Z5410 u26 26) u90 90),Z859,Z859⟩,⟨Z1919,Z6759,Z1919,Z1919⟩,(R u126 Z2807 126)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4752 u26 26) u84 84) u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1121,Z5657,Z1121,Z1121⟩,⟨Z2067,(R Z6993 u28 28),Z2067,Z2067⟩,(R (R (R (R Z3118 u108 108) u116 116) u123 123) u128 128)⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5074 u26 26) u84 84) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1445 u84 84) u96 96),Z6030,(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨Z2332,Z7313,Z2332,Z2332⟩,Z3517⟩,⟨⟨(R u14 Z609 14),(R (R Z5313 u26 26) u90 90),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1735,Z6370,Z1735,Z1735⟩,⟨(R u121 Z2541 121),Z7636,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4352,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z935,Z5466,Z935,Z935⟩,⟨Z1949,Z6832,Z1949,Z1949⟩,(R u120 Z2858 120)⟩,⟨⟨(R Z298 u78 78),(R (R Z4792 u26 26) u90 90),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u7 Z1149 7),Z5689,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z7064 u108 108),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z5155 u84 84),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R Z1495 u125 125),Z6110,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u62 (R u14 Z2364 14) 62),(R (R Z7390 u52 52) u116 116),(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,Z3596⟩,⟨⟨Z705,(R (R Z5333 u26 26) u90 90),Z705,Z705⟩,⟨Z1760,(R Z6534 u28 28),Z1760,Z1760⟩,⟨Z2605,(R (R Z7725 u52 52) u116 116),Z2605,Z2605⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4456 u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z992 u28 28) u52 52),Z5526,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1977,(R (R Z6872 u52 52) u116 116),Z1977,Z1977⟩,(R u57 Z2937 57)⟩,⟨⟨(R u71 Z329 71),(R Z4831 u96 96),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1229 u84 84) u96 96),Z5730,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R Z2186 u108 108),(R (R Z7150 u52 52) u116 116),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3357⟩,⟨⟨(R u107 Z538 107),Z5215,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u127 Z1592 127),Z6178,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u127 Z2430 127),Z7469,(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3689⟩,⟨⟨(R u71 Z745 71),(R (R Z5355 u26 26) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1818,Z6630,Z1818,Z1818⟩,⟨(R (R Z2660 u116 116) u123 123),(R (R (R Z7768 u28 28) u52 52) u116 116),(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩,(R (R Z3988 u26 26) u90 90)⟩⟩,⟨⟨⟨Z156,Z4540,Z156,Z156⟩,⟨Z1077,(R Z5593 u96 96),Z1077,Z1077⟩,⟨(R u71 Z2018 71),Z6923,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z362 71),Z4861,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1370,Z5821,Z1370,Z1370⟩,⟨Z2257,(R (R Z7253 u28 28) u108 108),Z2257,Z2257⟩,Z3428⟩,⟨⟨Z574,Z5254,Z574,Z574⟩,⟨(R u65 Z1692 65),Z6294,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2477 u64 64),Z7547,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3756⟩,⟨⟨(R (R Z807 u78 78) u96 96),(R (R Z5377 u26 26) u90 90),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨(R Z1866 u108 108),(R (R Z6710 u52 52) u116 116),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2764,(R (R Z7825 u52 52) u116 116),Z2764,Z2764⟩,Z4216⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4292 u26 26) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z897,Z5443,Z897,Z897⟩,⟨Z1923,Z6770,Z1923,Z1923⟩,(R u126 Z2815 126)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4768 u26 26) u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1126,Z5664,Z1126,Z1126⟩,⟨(R u120 Z2072 120),(R (R (R Z6999 u28 28) u52 52) u116 116),(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5078 u26 26) u84 84) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1464,Z6046,Z1464,Z1464⟩,⟨(R Z2342 u125 125),(R (R Z7341 u52 52) u116 116),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3531⟩,⟨⟨(R Z647 u78 78),(R (R Z5317 u26 26) u90 90),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1744,(R Z6386 u108 108),Z1744,Z1744⟩,⟨(R u121 Z2548 121),Z7668,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4382,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z954,Z5481,Z954,Z954⟩,⟨Z1954,(R Z6843 u28 28),Z1954,Z1954⟩,Z2863⟩,⟨⟨(R u7 Z316 7),(R (R Z4797 u26 26) u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1165 71),Z5696,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2128 121),(R Z7078 u108 108),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩,⟨⟨Z514,(R Z5188 u84 84),Z514,Z514⟩,⟨(R Z1499 u125 125),(R Z6130 u28 28),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u126 Z2377 126),(R (R Z7421 u52 52) u116 116),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3615⟩,⟨⟨(R u7 Z714 7),(R (R Z5338 u26 26) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1764,(R Z6550 u28 28),Z1764,Z1764⟩,⟨(R Z2612 u116 116),(R (R (R Z7739 u28 28) u52 52) u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4472,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1046,Z5544,Z1046,Z1046⟩,⟨(R u7 Z1987 7),(R (R Z6881 u52 52) u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u71 Z333 71),Z4839,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u57 Z1254 57),Z5739,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u107 Z2228 107),(R (R Z7165 u52 52) u116 116),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3375⟩,⟨⟨Z548,Z5225,Z548,Z548⟩,⟨(R u127 Z1598 127),Z6202,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u127 Z2437 127),(R (R Z7481 u52 52) u116 116),(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3708⟩,⟨⟨(R u71 Z751 71),(R (R Z5359 u26 26) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1823,(R Z6658 u108 108),Z1823,Z1823⟩,⟨(R Z2665 u123 123),(R (R Z7785 u52 52) u116 116),(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z4022⟩⟩,⟨⟨⟨Z164,Z4560,Z164,Z164⟩,⟨(R Z1098 u30 30),(R Z5606 u96 96),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u71 Z2023 71),Z6937,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u71 Z366 71),Z4866,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1379,Z5954,Z1379,Z1379⟩,⟨Z2261,(R (R Z7276 u52 52) u116 116),Z2261,Z2261⟩,Z3451⟩,⟨⟨Z580,Z5262,Z580,Z580⟩,⟨(R u65 Z1700 65),(R Z6311 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2489,(R (R Z7564 u52 52) u116 116),Z2489,Z2489⟩,Z3762⟩,⟨⟨(R u1 Z814 1),(R (R Z5391 u26 26) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1870 u108 108) u116 116),Z6724,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R Z2770 u125 125),(R (R Z7835 u52 52) u116 116),(R Z2770 u125 125),(R Z2770 u125 125)⟩,(R (R Z4256 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4300 u26 26) u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z913 u84 84),Z5448,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1928,Z6786,Z1928,Z1928⟩,Z2838⟩,⟨⟨Z285,Z4782,Z285,Z285⟩,⟨(R u7 Z1135 7),Z5668,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u120 Z2076 120),(R (R Z7029 u52 52) u116 116),(R u120 Z2076 120),(R u120 Z2076 120)⟩,(R u126 Z3204 126)⟩,⟨⟨(R u14 Z453 14),(R (R (R Z5086 u26 26) u84 84) u90 90),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R Z1472 u30 30),Z6078,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2347 u125 125),(R (R (R Z7360 u28 28) u52 52) u116 116),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3572⟩,⟨⟨(R u14 Z653 14),(R (R Z5322 u26 26) u90 90),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1752,(R Z6410 u28 28),Z1752,Z1752⟩,⟨Z2560,(R (R (R Z7683 u52 52) u108 108) u116 116),Z2560,Z2560⟩,Z3841⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4416,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z966 u84 84),Z5489,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1965,Z6856,Z1965,Z1965⟩,(R u120 Z2908 120)⟩,⟨⟨(R u71 Z320 71),Z4805,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1172 71),Z5710,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2157,(R (R Z7116 u52 52) u116 116),Z2157,Z2157⟩,Z3327⟩,⟨⟨(R Z519 u43 43),(R (R Z5197 u26 26) u90 90),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1554,Z6146,Z1554,Z1554⟩,⟨(R u126 Z2388 126),(R Z7446 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3620⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5344 u26 26) u90 90) u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1790 u43 43),Z6574,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2633,(R (R (R Z7746 u28 28) u52 52) u116 116),Z2633,Z2633⟩,Z3878⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4492,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1056,Z5562,Z1056,Z1056⟩,⟨(R u7 Z1995 7),Z6893,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u7 Z338 7),Z4845,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1279 121),Z5763,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R u107 Z2238 107) u108 108) u123 123),(R Z7184 u108 108),(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R (R u107 Z2238 107) u108 108) u123 123)⟩,Z3385⟩,⟨⟨Z555,(R Z5236 u96 96),Z555,Z555⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z6226 u52 52) u116 116),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u127 (R u107 Z2444 107) 127),Z7494,(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩,Z3715⟩,⟨⟨(R u14 Z771 14),(R (R Z5366 u26 26) u90 90),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨Z1831,(R Z6674 u108 108),Z1831,Z1831⟩,⟨Z2729,(R Z7799 u108 108),Z2729,Z2729⟩,(R Z4124 u84 84)⟩⟩,⟨⟨⟨Z189,Z4628,Z189,Z189⟩,⟨Z1105,(R Z5615 u96 96),Z1105,Z1105⟩,⟨(R Z2053 u56 56),Z6952,(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z370 71),Z4883,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1390 u123 123),Z5982,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2295,Z7295,Z2295,Z2295⟩,Z3458⟩,⟨⟨Z589,Z5275,Z589,Z589⟩,⟨Z1706,Z6330,Z1706,Z1706⟩,⟨(R Z2504 u128 128),(R Z7591 u28 28),(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3776⟩,⟨⟨(R u65 Z843 65),(R (R Z5397 u26 26) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1885,Z6733,Z1885,Z1885⟩,⟨(R u62 Z2780 62),(R (R Z7846 u52 52) u116 116),(R u62 Z2780 62),(R u62 Z2780 62)⟩,(R (R (R Z4264 u26 26) u90 90) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4276 u26 26) u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z853 65),(R (R Z5404 u26 26) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1903,(R Z6754 u28 28),Z1903,Z1903⟩,(R u126 (R u120 Z2800 120) 126)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4666,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1114,Z5653,Z1114,Z1114⟩,⟨Z2061,Z6985,Z2061,Z2061⟩,(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,⟨⟨(R u1 Z402 1),(R Z5066 u84 84),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),Z6010,(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨Z2320,(R Z7303 u108 108),Z2320,Z2320⟩,Z3503⟩,⟨⟨(R Z598 u108 108),Z5299,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1726,Z6350,Z1726,Z1726⟩,⟨(R u57 Z2518 57),(R (R Z7625 u52 52) u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4332,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z919,Z5458,Z919,Z919⟩,⟨Z1940,Z6811,Z1940,Z1940⟩,(R u120 Z2855 120)⟩,⟨⟨(R Z295 u78 78),(R (R Z4788 u26 26) u90 90),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u7 Z1145 7),Z5683,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2115 121),(R (R Z7051 u52 52) u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u126 Z3209 126)⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R (R Z5125 u84 84) u96 96),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1484,Z6098,Z1484,Z1484⟩,⟨(R u62 (R u14 Z2358 14) 62),(R (R Z7381 u52 52) u116 116),(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,Z3591⟩,⟨⟨(R (R u14 Z676 14) u30 30),(R (R Z5329 u26 26) u90 90),(R (R u14 Z676 14) u30 30),(R (R u14 Z676 14) u30 30)⟩,⟨Z1757,(R Z6478 u108 108),Z1757,Z1757⟩,⟨(R Z2586 u52 52),Z7713,(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4442 u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z973,Z5522,Z973,Z973⟩,⟨Z1974,Z6864,Z1974,Z1974⟩,(R (R u120 Z2928 120) u128 128)⟩,⟨⟨(R u71 Z326 71),Z4818,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1205 u56 56),Z5725,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2180,(R (R Z7143 u52 52) u116 116),Z2180,Z2180⟩,Z3351⟩,⟨⟨(R u107 Z526 107),(R (R Z5204 u26 26) u90 90),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R Z1579 u63 63),(R (R Z6163 u52 52) u116 116),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R Z2425 u63 63),Z7458,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3649⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5350 u26 26) u90 90) u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u107 Z1802 107),Z6610,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2652,(R (R (R Z7761 u28 28) u52 52) u116 116),Z2652,Z2652⟩,(R (R Z3985 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4528,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1073,(R Z5590 u96 96),Z1073,Z1073⟩,⟨(R u71 Z2012 71),(R (R Z6915 u52 52) u116 116),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u121 Z2953 121)⟩,⟨⟨(R u7 Z343 7),Z4853,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1363 u28 28),Z5775,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2254,(R (R Z7236 u52 52) u116 116),Z2254,Z2254⟩,Z3424⟩,⟨⟨(R Z569 u28 28),Z5251,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u1 Z1666 1),Z6274,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2463,(R Z7526 u28 28),Z2463,Z2463⟩,Z3738⟩,⟨⟨Z791,(R (R Z5374 u26 26) u90 90),Z791,Z791⟩,⟨Z1851,(R (R (R Z6694 u52 52) u108 108) u116 116),Z1851,Z1851⟩,⟨Z2757,(R (R (R Z7813 u52 52) u108 108) u116 116),Z2757,Z2757⟩,Z4196⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4288 u26 26) u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z864,(R (R Z5413 u26 26) u90 90),Z864,Z864⟩,⟨Z1920,(R Z6760 u108 108),Z1920,Z1920⟩,(R u126 (R u120 Z2809 120) 126)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4755 u84 84) u96 96),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1123,Z5658,Z1123,Z1123⟩,⟨(R u120 Z2068 120),(R Z6995 u28 28),(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨⟨(R u65 Z422 65),(R (R (R (R Z5075 u26 26) u84 84) u90 90) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),Z6034,(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨Z2334,(R Z7322 u28 28),Z2334,Z2334⟩,Z3519⟩,⟨⟨Z641,(R (R (R Z5314 u26 26) u90 90) u96 96),Z641,Z641⟩,⟨Z1740,Z6374,Z1740,Z1740⟩,⟨(R u121 Z2542 121),(R (R Z7641 u52 52) u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4356,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z938,Z5467,Z938,Z938⟩,⟨Z1951,(R (R Z6837 u52 52) u116 116),Z1951,Z1951⟩,(R u127 (R u120 Z2859 120) 127)⟩,⟨⟨(R u7 Z304 7),(R (R Z4793 u26 26) u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1158 71),Z5691,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R (R Z7066 u52 52) u116 116),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128)⟩,⟨⟨Z493,(R Z5166 u84 84),Z493,Z493⟩,⟨(R Z1496 u125 125),Z6114,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u62 Z2365 62),(R (R (R Z7393 u52 52) u108 108) u116 116),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3611⟩,⟨⟨(R u7 Z707 7),(R (R Z5334 u26 26) u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1761,(R Z6538 u28 28),Z1761,Z1761⟩,⟨(R Z2607 u116 116),(R (R (R Z7728 u52 52) u108 108) u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4464 u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1023,Z5527,Z1023,Z1023⟩,⟨(R u7 Z1981 7),(R Z6874 u108 108),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z2938 57)⟩,⟨⟨(R u71 Z330 71),(R Z4834 u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1235,Z5732,Z1235,Z1235⟩,⟨Z2187,(R (R Z7156 u52 52) u116 116),Z2187,Z2187⟩,Z3359⟩,⟨⟨Z540,Z5216,Z540,Z540⟩,⟨(R u127 Z1594 127),Z6182,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u127 (R u107 Z2433 107) 127),(R Z7470 u108 108),(R u127 (R u107 Z2433 107) 127),(R u127 (R u107 Z2433 107) 127)⟩,Z3691⟩,⟨⟨(R u71 Z746 71),(R (R Z5356 u26 26) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1819,Z6634,Z1819,Z1819⟩,⟨(R (R Z2661 u116 116) u123 123),Z7776,(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩,Z3992⟩⟩,⟨⟨⟨Z161,Z4546,Z161,Z161⟩,⟨Z1079,(R Z5596 u96 96),Z1079,Z1079⟩,⟨(R u71 Z2019 71),Z6925,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R (R u121 Z2964 121) u123 123) u125 125)⟩,⟨⟨(R u71 Z363 71),Z4862,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1372,Z5823,Z1372,Z1372⟩,⟨Z2258,(R (R (R Z7255 u28 28) u52 52) u116 116),Z2258,Z2258⟩,Z3430⟩,⟨⟨Z575,Z5256,Z575,Z575⟩,⟨(R u65 Z1694 65),Z6298,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2478 u64 64),(R (R Z7550 u52 52) u116 116),(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3757⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R (R Z5378 u26 26) u90 90),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨(R Z1867 u116 116),Z6714,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R Z2766 u125 125),(R (R (R Z7828 u52 52) u108 108) u116 116),(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z4232⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4294 u26 26) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z909,Z5444,Z909,Z909⟩,⟨Z1924,Z6772,Z1924,Z1924⟩,(R u126 Z2816 126)⟩,⟨⟨Z247,(R Z4771 u96 96),Z247,Z247⟩,⟨Z1127,Z5665,Z1127,Z1127⟩,⟨(R u120 Z2073 120),Z7017,(R u120 Z2073 120),(R u120 Z2073 120)⟩,(R u62 Z3181 62)⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5080 u26 26) u84 84) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1469 u30 30),(R Z6062 u28 28),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2344 u125 125),(R Z7353 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3534⟩,⟨⟨(R Z649 u78 78),(R (R Z5319 u26 26) u90 90),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1746,Z6390,Z1746,Z1746⟩,⟨(R u121 Z2550 121),(R (R Z7671 u52 52) u116 116),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4392,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z958,Z5482,Z958,Z958⟩,⟨Z1955,(R (R Z6844 u28 28) u108 108),Z1955,Z1955⟩,Z2864⟩,⟨⟨(R u7 Z317 7),Z4801,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1167 71),Z5698,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2136,(R (R Z7080 u52 52) u116 116),Z2136,Z2136⟩,Z3319⟩,⟨⟨(R Z515 u43 43),(R (R Z5193 u26 26) u90 90),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u126 Z1535 126),Z6134,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2380 126),(R (R Z7442 u52 52) u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3616⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5340 u26 26) u90 90) u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1765,(R (R Z6554 u28 28) u108 108),Z1765,Z1765⟩,⟨Z2613,(R Z7741 u28 28),Z2613,Z2613⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4476,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1051,Z5546,Z1051,Z1051⟩,⟨(R u7 Z1990 7),(R (R Z6883 u52 52) u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z2942 57)⟩,⟨⟨Z334,Z4842,Z334,Z334⟩,⟨(R u121 Z1274 121),Z5741,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u107 Z2230 107),(R (R (R Z7168 u52 52) u108 108) u116 116),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3380⟩,⟨⟨Z550,Z5228,Z550,Z550⟩,⟨(R Z1600 u96 96),Z6206,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u127 (R u107 Z2439 107) 127),(R (R (R Z7484 u52 52) u108 108) u116 116),(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩,Z3710⟩,⟨⟨Z754,(R (R Z5361 u26 26) u90 90),Z754,Z754⟩,⟨Z1825,Z6662,Z1825,Z1825⟩,⟨Z2719,(R (R Z7789 u52 52) u116 116),Z2719,Z2719⟩,Z4024⟩⟩,⟨⟨⟨Z165,Z4562,Z165,Z165⟩,⟨(R Z1102 u30 30),(R Z5609 u96 96),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2030,Z6939,Z2030,Z2030⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u71 Z367 71),Z4876,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1381,Z5958,Z1381,Z1381⟩,⟨Z2262,(R (R Z7285 u52 52) u116 116),Z2262,Z2262⟩,Z3452⟩,⟨⟨Z583,Z5264,Z583,Z583⟩,⟨(R u65 Z1701 65),Z6314,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2495,(R (R Z7566 u52 52) u116 116),Z2495,Z2495⟩,Z3763⟩,⟨⟨(R u1 Z817 1),(R (R Z5392 u26 26) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1871,(R (R Z6729 u52 52) u116 116),Z1871,Z1871⟩,⟨(R Z2771 u125 125),(R (R (R Z7838 u52 52) u108 108) u116 116),(R Z2771 u125 125),(R Z2771 u125 125)⟩,(R (R Z4258 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4306 u26 26) u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z5449,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1930,Z6788,Z1930,Z1930⟩,(R (R Z2849 u56 56) u63 63)⟩,⟨⟨Z286,(R (R Z4784 u26 26) u90 90),Z286,Z286⟩,⟨(R u7 Z1137 7),Z5670,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2078,(R (R (R Z7032 u52 52) u108 108) u116 116),Z2078,Z2078⟩,(R u126 Z3205 126)⟩,⟨⟨(R Z464 u26 26),(R Z5096 u84 84),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1475,Z6082,Z1475,Z1475⟩,⟨Z2348,Z7370,Z2348,Z2348⟩,Z3574⟩,⟨⟨(R u14 Z654 14),(R (R Z5323 u26 26) u90 90),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1753,(R Z6434 u108 108),Z1753,Z1753⟩,⟨(R Z2581 u52 52),(R Z7691 u28 28),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4424 u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z967 u84 84),Z5492,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1968,Z6858,Z1968,Z1968⟩,(R u120 Z2914 120)⟩,⟨⟨(R u71 Z321 71),Z4806,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1174 71),Z5711,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2159,(R (R Z7126 u52 52) u116 116),Z2159,Z2159⟩,Z3333⟩,⟨⟨Z520,(R (R Z5198 u26 26) u90 90),Z520,Z520⟩,⟨Z1555,Z6150,Z1555,Z1555⟩,⟨(R u126 Z2391 126),(R Z7447 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3633⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5345 u26 26) u90 90) u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1791 u43 43),Z6582,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R Z2634 u52 52),(R Z7749 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3879⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4496,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1058,Z5573,Z1058,Z1058⟩,⟨(R u7 Z1996 7),Z6895,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u7 Z339 7),Z4847,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1280 121),Z5768,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R u107 Z2239 107) u108 108) u123 123),(R (R Z7186 u52 52) u116 116),(R (R (R u107 Z2239 107) u108 108) u123 123),(R (R (R u107 Z2239 107) u108 108) u123 123)⟩,Z3386⟩,⟨⟨Z557,(R Z5240 u96 96),Z557,Z557⟩,⟨(R (R Z1630 u30 30) u64 64),Z6234,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u127 (R u107 Z2446 107) 127),(R (R Z7499 u52 52) u116 116),(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩,Z3725⟩,⟨⟨(R u14 Z773 14),(R (R Z5367 u26 26) u90 90),(R u14 Z773 14),(R u14 Z773 14)⟩,⟨Z1833,Z6678,Z1833,Z1833⟩,⟨Z2735,Z7800,Z2735,Z2735⟩,(R (R (R Z4126 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4630,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1107,(R Z5625 u96 96),Z1107,Z1107⟩,⟨(R Z2055 u56 56),(R (R Z6957 u52 52) u116 116),(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R u57 Z3022 57)⟩,⟨⟨Z387,Z4884,Z387,Z387⟩,⟨(R Z1391 u123 123),(R Z5990 u28 28),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2310,(R Z7297 u28 28),Z2310,Z2310⟩,Z3469⟩,⟨⟨(R Z594 u108 108),Z5287,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1712,(R Z6334 u108 108),Z1712,Z1712⟩,⟨(R (R Z2505 u108 108) u128 128),(R (R (R Z7595 u28 28) u52 52) u116 116),(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,Z3778⟩,⟨⟨(R u65 Z845 65),(R (R Z5398 u26 26) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1898,(R Z6738 u28 28),Z1898,Z1898⟩,⟨(R u62 Z2781 62),(R (R Z7848 u52 52) u116 116),(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R (R Z4266 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4282 u26 26) u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z854 65),(R (R Z5406 u26 26) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1905,Z6756,Z1905,Z1905⟩,(R u126 Z2803 126)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4696,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1116,Z5655,Z1116,Z1116⟩,⟨(R u120 Z2062 120),(R (R Z6990 u52 52) u116 116),(R u120 Z2062 120),(R u120 Z2062 120)⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨(R u65 Z415 65),(R Z5071 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1443 u90 90) u96 96),(R Z6014 u108 108),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨Z2323,(R (R Z7305 u52 52) u116 116),Z2323,Z2323⟩,Z3505⟩,⟨⟨Z599,Z5301,Z599,Z599⟩,⟨Z1729,(R Z6362 u28 28),Z1729,Z1729⟩,⟨(R u121 Z2535 121),(R (R (R Z7628 u52 52) u108 108) u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4340,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z926,Z5462,Z926,Z926⟩,⟨Z1943,(R (R Z6816 u52 52) u116 116),Z1943,Z1943⟩,(R u127 (R u120 Z2856 120) 127)⟩,⟨⟨Z296,(R (R Z4789 u26 26) u90 90),Z296,Z296⟩,⟨(R u7 Z1146 7),Z5685,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2117 121),(R Z7058 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩,⟨⟨(R Z490 u90 90),(R Z5146 u84 84),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1485,Z6102,Z1485,Z1485⟩,⟨(R u62 Z2360 62),Z7383,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3593⟩,⟨⟨(R (R u14 Z677 14) u30 30),(R (R Z5330 u26 26) u90 90),(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨Z1758,(R (R Z6486 u52 52) u116 116),Z1758,Z1758⟩,⟨Z2593,(R (R Z7716 u52 52) u116 116),Z2593,Z2593⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4444 u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z976,Z5524,Z976,Z976⟩,⟨Z1975,(R Z6865 u108 108),Z1975,Z1975⟩,(R (R u120 (R Z2929 u116 116) 120) u128 128)⟩,⟨⟨(R u71 Z327 71),(R Z4826 u96 96),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u120 Z1212 120),Z5727,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2183 u108 108),Z7146,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3352⟩,⟨⟨(R u107 Z529 107),(R (R Z5206 u26 26) u90 90),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1590,Z6166,Z1590,Z1590⟩,⟨(R u107 Z2428 107),(R (R Z7459 u52 52) u116 116),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3651⟩,⟨⟨(R u71 Z740 71),(R (R Z5352 u26 26) u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u107 Z1805 107),(R (R Z6622 u52 52) u116 116),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2655,(R (R (R (R Z7764 u28 28) u52 52) u108 108) u116 116),Z2655,Z2655⟩,(R (R Z3986 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4532,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1075,(R Z5591 u96 96),Z1075,Z1075⟩,⟨(R u71 Z2013 71),Z6920,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u7 Z344 7),Z4857,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1364 u28 28),Z5777,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2255,(R (R Z7246 u52 52) u116 116),Z2255,Z2255⟩,Z3425⟩,⟨⟨(R Z572 u28 28),Z5252,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u1 Z1672 1),(R Z6278 u108 108),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2472,(R Z7528 u28 28),Z2472,Z2472⟩,Z3739⟩,⟨⟨Z802,(R (R Z5375 u26 26) u90 90),Z802,Z802⟩,⟨Z1857,(R (R (R Z6695 u52 52) u108 108) u116 116),Z1857,Z1857⟩,⟨Z2758,(R (R Z7821 u52 52) u116 116),Z2758,Z2758⟩,(R Z4204 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4289 u26 26) u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z877,(R Z5433 u96 96),Z877,Z877⟩,⟨Z1921,Z6764,Z1921,Z1921⟩,(R u126 (R u120 Z2812 120) 126)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4761 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1124,Z5659,Z1124,Z1124⟩,⟨(R u120 Z2070 120),(R Z6996 u28 28),(R u120 Z2070 120),(R u120 Z2070 120)⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5076 u26 26) u84 84) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1447,Z6038,Z1447,Z1447⟩,⟨Z2336,Z7325,Z2336,Z2336⟩,Z3521⟩,⟨⟨Z644,(R (R Z5315 u26 26) u90 90),Z644,Z644⟩,⟨Z1741,Z6378,Z1741,Z1741⟩,⟨(R u121 Z2544 121),(R (R (R Z7650 u28 28) u52 52) u116 116),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3806⟩⟩,⟨⟨⟨Z35,Z4364,Z35,Z35⟩,⟨Z940,Z5468,Z940,Z940⟩,⟨Z1952,(R Z6840 u28 28),Z1952,Z1952⟩,(R u127 (R u120 Z2860 120) 127)⟩,⟨⟨(R u7 Z306 7),(R (R Z4794 u26 26) u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1161 71),Z5693,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z7072 u28 28),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩,⟨⟨Z496,(R Z5170 u84 84),Z496,Z496⟩,⟨(R Z1497 u125 125),Z6118,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u62 (R u14 Z2367 14) 62),(R Z7401 u28 28),(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,Z3613⟩,⟨⟨(R u7 Z710 7),(R (R Z5335 u26 26) u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1762,(R Z6542 u28 28),Z1762,Z1762⟩,⟨(R Z2608 u116 116),(R (R Z7732 u52 52) u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4469,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1032,Z5528,Z1032,Z1032⟩,⟨(R u7 Z1984 7),(R (R Z6876 u52 52) u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u71 Z331 71),(R Z4836 u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1248 57),Z5734,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2188 u108 108),Z7158,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3372⟩,⟨⟨Z546,(R Z5222 u96 96),Z546,Z546⟩,⟨(R u127 Z1595 127),Z6186,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u107 Z2434 107),(R (R Z7472 u52 52) u116 116),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3696⟩,⟨⟨(R u71 Z748 71),(R (R Z5357 u26 26) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1820,(R (R Z6646 u52 52) u116 116),Z1820,Z1820⟩,⟨(R (R Z2663 u116 116) u123 123),Z7777,(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩,Z4004⟩⟩,⟨⟨⟨Z162,Z4548,Z162,Z162⟩,⟨Z1082,(R Z5598 u96 96),Z1082,Z1082⟩,⟨(R u71 Z2021 71),(R Z6928 u108 108),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u71 Z364 71),Z4863,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1373,Z5828,Z1373,Z1373⟩,⟨Z2259,(R (R Z7263 u52 52) u116 116),Z2259,Z2259⟩,Z3434⟩,⟨⟨Z577,Z5258,Z577,Z577⟩,⟨(R u65 Z1695 65),Z6302,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2480 u64 64),(R (R Z7559 u52 52) u116 116),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3759⟩,⟨⟨(R Z809 u96 96),(R (R Z5380 u26 26) u90 90),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R (R Z1868 u108 108) u116 116),Z6715,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R Z2767 u125 125),(R (R Z7830 u52 52) u116 116),(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z4240⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4296 u26 26) u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z5446,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1925,(R Z6775 u108 108),Z1925,Z1925⟩,(R u126 Z2818 126)⟩,⟨⟨(R u14 Z267 14),Z4773,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1128,Z5666,Z1128,Z1128⟩,⟨Z2074,(R (R Z7020 u52 52) u116 116),Z2074,Z2074⟩,(R u62 Z3191 62)⟩,⟨⟨Z436,(R (R (R Z5081 u26 26) u84 84) u90 90),Z436,Z436⟩,⟨(R Z1470 u30 30),Z6070,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2345 u125 125),(R (R Z7358 u28 28) u108 108),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3545⟩,⟨⟨(R Z650 u78 78),(R (R Z5320 u26 26) u90 90),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1749,(R (R Z6394 u52 52) u116 116),Z1749,Z1749⟩,⟨(R u121 Z2551 121),(R (R Z7676 u52 52) u116 116),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3833⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4396,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z961,Z5483,Z961,Z961⟩,⟨Z1957,(R (R (R Z6846 u28 28) u52 52) u116 116),Z1957,Z1957⟩,(R u127 Z2865 127)⟩,⟨⟨(R u71 Z318 71),Z4802,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1169 71),Z5703,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2140,(R (R Z7093 u52 52) u116 116),Z2140,Z2140⟩,Z3322⟩,⟨⟨(R Z517 u43 43),(R (R (R Z5195 u26 26) u90 90) u96 96),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),Z6138,(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨(R u126 Z2382 126),(R Z7444 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3618⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5341 u26 26) u90 90) u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1787 u43 43),(R (R (R Z6562 u28 28) u52 52) u116 116),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2629,(R Z7742 u28 28),Z2629,Z2629⟩,Z3876⟩⟩,⟨⟨⟨Z88,Z4484,Z88,Z88⟩,⟨Z1053,Z5559,Z1053,Z1053⟩,⟨(R u7 Z1992 7),(R Z6891 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z2943 57)⟩,⟨⟨(R u7 Z335 7),Z4843,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1276 121),Z5743,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 Z2233 107),(R (R Z7172 u52 52) u116 116),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3382⟩,⟨⟨Z551,Z5231,Z551,Z551⟩,⟨Z1614,Z6214,Z1614,Z1614⟩,⟨(R u127 Z2441 127),(R (R Z7486 u52 52) u116 116),(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3712⟩,⟨⟨Z758,(R (R Z5363 u26 26) u90 90),Z758,Z758⟩,⟨Z1827,(R (R Z6666 u52 52) u116 116),Z1827,Z1827⟩,⟨Z2722,(R (R (R Z7792 u52 52) u108 108) u116 116),Z2722,Z2722⟩,Z4036⟩⟩,⟨⟨⟨Z185,Z4582,Z185,Z185⟩,⟨Z1103,(R Z5610 u96 96),Z1103,Z1103⟩,⟨Z2041,(R Z6942 u108 108),Z2041,Z2041⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u71 Z368 71),Z4877,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1384,Z5970,Z1384,Z1384⟩,⟨(R Z2264 u43 43),(R (R (R Z7288 u52 52) u108 108) u116 116),(R Z2264 u43 43),(R Z2264 u43 43)⟩,Z3454⟩,⟨⟨Z584,Z5270,Z584,Z584⟩,⟨(R u65 Z1703 65),Z6318,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2501 u108 108) u128 128),Z7581,(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,Z3764⟩,⟨⟨(R u1 Z823 1),(R (R Z5393 u26 26) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1874,Z6731,Z1874,Z1874⟩,⟨Z2772,(R (R Z7840 u52 52) u116 116),Z2772,Z2772⟩,(R (R Z4260 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4308 u26 26) u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z915 u90 90),Z5452,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1931,(R Z6789 u108 108),Z1931,Z1931⟩,(R u120 Z2852 120)⟩,⟨⟨Z289,(R (R Z4785 u26 26) u90 90),Z289,Z289⟩,⟨(R u7 Z1139 7),Z5680,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2083,Z7038,Z2083,Z2083⟩,(R u126 Z3206 126)⟩,⟨⟨Z470,(R Z5100 u84 84),Z470,Z470⟩,⟨Z1476,(R Z6086 u108 108),Z1476,Z1476⟩,⟨(R u62 Z2351 62),Z7377,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3575⟩,⟨⟨(R u14 Z657 14),(R (R Z5325 u26 26) u90 90),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1754,(R (R Z6442 u52 52) u116 116),Z1754,Z1754⟩,⟨(R Z2582 u52 52),(R (R (R Z7695 u28 28) u52 52) u116 116),(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4428 u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z968 u84 84),Z5494,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1971,(R Z6859 u108 108),Z1971,Z1971⟩,(R u120 Z2920 120)⟩,⟨⟨(R u71 Z322 71),Z4807,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1175 71),Z5712,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2161,(R Z7129 u28 28),Z2161,Z2161⟩,Z3337⟩,⟨⟨Z522,(R (R Z5200 u26 26) u90 90),Z522,Z522⟩,⟨Z1556,(R Z6154 u108 108),Z1556,Z1556⟩,⟨(R Z2396 u78 78),(R (R Z7449 u28 28) u108 108),(R Z2396 u78 78),(R Z2396 u78 78)⟩,Z3644⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5346 u26 26) u90 90) u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u107 Z1793 107),(R Z6586 u108 108),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R Z2635 u52 52),(R (R (R Z7752 u28 28) u52 52) u116 116),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4508,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1060,Z5582,Z1060,Z1060⟩,⟨(R u7 Z1997 7),Z6896,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u7 Z340 7),Z4849,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1282 u90 90),Z5769,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R (R u107 Z2240 107) u108 108) u123 123),(R Z7192 u28 28),(R (R (R u107 Z2240 107) u108 108) u123 123),(R (R (R u107 Z2240 107) u108 108) u123 123)⟩,Z3388⟩,⟨⟨Z559,Z5247,Z559,Z559⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6238,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2454,(R (R Z7510 u52 52) u116 116),Z2454,Z2454⟩,Z3732⟩,⟨⟨(R u14 Z774 14),(R (R Z5368 u26 26) u90 90),(R u14 Z774 14),(R u14 Z774 14)⟩,⟨Z1836,(R (R Z6682 u52 52) u116 116),Z1836,Z1836⟩,⟨Z2740,(R (R Z7801 u52 52) u116 116),Z2740,Z2740⟩,(R Z4162 u84 84)⟩⟩,⟨⟨⟨(R Z191 u84 84),Z4632,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1108,(R Z5626 u96 96),Z1108,Z1108⟩,⟨(R Z2056 u56 56),Z6964,(R Z2056 u56 56),(R Z2056 u56 56)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u1 Z389 1),Z4885,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1393 u123 123),Z5994,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2316,Z7298,Z2316,Z2316⟩,Z3495⟩,⟨⟨(R Z595 u108 108),Z5293,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1720,Z6338,Z1720,Z1720⟩,⟨(R (R Z2506 u108 108) u128 128),(R Z7601 u108 108),(R (R Z2506 u108 108) u128 128),(R (R Z2506 u108 108) u128 128)⟩,Z3780⟩,⟨⟨(R u65 Z847 65),(R (R Z5399 u26 26) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1899,(R Z6744 u108 108),Z1899,Z1899⟩,⟨(R u62 Z2789 62),(R (R (R Z7849 u52 52) u108 108) u116 116),(R u62 Z2789 62),(R u62 Z2789 62)⟩,(R (R Z4268 u26 26) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25825 ok25825)
