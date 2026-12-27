import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s39833 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227975) (lf 7010528444612839030810) (lf 90117)) (node (lf 125355399856260) (lf 981879282806915112) (lf 125355399856260) (lf 125355399856260)) (node (lf 8412670172895966150788) (lf 9371900862525073948744) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1099004218327990436) (lf 138001460625470) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 900799099506311300) (lf 3449251) (lf 891806191687614506) (lf 900799099506311300)) (node (lf 103915728511141) (lf 1144039658134208552) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535388921869) (lf 1026943867457142880) (lf 44535388921869) (lf 44535388921869)) (node (lf 13503584176538181550126) (lf 747672307484590088) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1812127763) (lf 15033491552) (lf 1812127763) (lf 1812127763)) (node (lf 101717107957911) (lf 123157516910646) (lf 101717107957911) (lf 101717107957911)) (node (lf 1098999269653364884) (lf 1130488178797658132) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1693419988264583272) (lf 828747003226963980) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 6107160603) (lf 1144034161448697946) (lf 6107160603) (lf 6107160603)) (node (lf 17114325151) (lf 8043681236124437119030) (lf 17114325151) (lf 17114325151)) (node (lf 15101305051) (lf 138003608223776) (lf 15101305051) (lf 15101305051)) (node (lf 3244301) (lf 909808493555613716) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1204359) (lf 3424597) (lf 101166210138144) (lf 1204359)) (node (lf 1035923583015338118) (lf 17046683688) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1646665) (lf 9150620998433449492552) (lf 1646665) (lf 1646665)) (node (lf 135805726941351) (lf 138002265997386) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 81000834017446539126980612) (lf 3441023) (lf 111063023091786) (lf 81000834017446539126980612)) (node (lf 7449468971) (lf 6863008545114027376684) (lf 7449468971) (lf 7449468971)) (node (lf 5436465227) (lf 138002266234954) (lf 5436465227) (lf 5436465227)) (node (lf 974931) (lf 747672311913824264) (lf 974931) (lf 974931))) (node (node (lf 5704425477) (lf 1008906381418037302) (lf 5704425477) (lf 5704425477)) (node (lf 9076653869361651826838) (lf 123158724870216) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108007568218308758) (lf 137998775877654) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 893021) (lf 76971719786508) (lf 893021) (lf 893021))) (node (node (lf 1279072873855795220) (lf 1026904284635398168) (lf 1279072873855795220) (lf 1279072873855795220)) (node (lf 1597507) (lf 9371927874227233570870) (lf 1597507) (lf 1597507)) (node (lf 123710025195679) (lf 137999715794980) (lf 123710025195679) (lf 123710025195679)) (node (lf 3244315) (lf 765693307493105684) (lf 3244315) (lf 3244315)))) (node (node (node (lf 4630683653) (lf 3440993) (lf 747687705076613156) (lf 4630683653)) (node (lf 32438613270563) (lf 1116994970222805032) (lf 32438613270563) (lf 32438613270563)) (node (lf 57729259970569) (lf 1008918473831350348) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500738601) (lf 138003608305758) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1187979) (lf 102263909990440) (lf 108857557385286) (lf 1187979)) (node (lf 11215841098488869093392) (lf 900814490588217388) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1071978770998051014) (lf 1130511267736879112) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2056419) (lf 891787499989942280) (lf 2056419) (lf 2056419))) (node (node (lf 10268893331) (lf 1116994971498381370) (lf 10268893331) (lf 10268893331)) (node (lf 103916399648923) (lf 125358553464916) (lf 103916399648923) (lf 103916399648923)) (node (lf 52233044189211) (lf 1130534358420930582) (lf 52233044189211) (lf 52233044189211)) (node (lf 14093884496544902529118) (lf 855785093665898508) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12819095707) (lf 837753100688637976) (lf 12819095707) (lf 12819095707)) (node (lf 8338874188302428700867) (lf 8412634134196832010298) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332689952801) (lf 134701315325990) (lf 53332689952801) (lf 53332689952801)) (node (lf 3309863) (lf 101165136347158) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1122439) (lf 3441003) (lf 855785095410728998) (lf 1122439)) (node (lf 26941055131685) (lf 1026937269984591912) (lf 26941055131685) (lf 26941055131685)) (node (lf 58829979639883) (lf 1026937270387376212) (lf 58829979639883) (lf 58829979639883)) (node (lf 7315742765) (lf 6051198663690790535176) (lf 7315742765) (lf 7315742765))) (node (node (lf 1140957193) (lf 900814492802809900) (lf 1140957193) (lf 1140957193)) (node (lf 12282388627) (lf 8412724198492798189612) (lf 12282388627) (lf 12282388627)) (node (lf 1794259) (lf 1103466580496564236) (lf 1794259) (lf 1794259)) (node (lf 8121147447) (lf 7231790286609372577804) (lf 8121147447) (lf 8121147447))) (node (node (lf 18143619751945) (lf 1117004867103031372) (lf 18143619751945) (lf 18143619751945)) (node (lf 34638576148511) (lf 126459138850916) (lf 34638576148511) (lf 34638576148511)) (node (lf 9224371956933029675210) (lf 137999044902938) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3260675) (lf 675621314945531924) (lf 3260675) (lf 3260675))) (node (node (lf 11476983971) (lf 9371900836136794882072) (lf 11476983971) (lf 11476983971)) (node (lf 117111747289283) (lf 1144016568390074426) (lf 117111747289283) (lf 117111747289283)) (node (lf 15369789635) (lf 1130512369932877872) (lf 15369789635) (lf 15369789635)) (node (lf 3391803) (lf 101165404782618) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 155659) (lf 3424585) (lf 765696606027989018) (lf 155659)) (node (lf 30239321546787) (lf 94565113888808) (lf 30239321546787) (lf 30239321546787)) (node (lf 98531217785703672605851654) (lf 981894677043822664) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 65428391796839) (lf 1130534361105285182) (lf 65428391796839) (lf 65428391796839))) (node (node (lf 106507) (lf 3187075) (lf 101166881767472) (lf 106507)) (node (lf 8707709976289488486564) (lf 100067101294636) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100344827939109294114947084) (lf 9371981940512506298464) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 17114718415) (lf 891787497707929608) (lf 17114718415) (lf 17114718415))) (node (node (lf 10403094675) (lf 15301959780) (lf 10403094675) (lf 10403094675)) (node (lf 101717107859607) (lf 136351656640566) (lf 101717107859607) (lf 101717107859607)) (node (lf 14967005383) (lf 1130494775867523092) (lf 14967005383) (lf 14967005383)) (node (lf 136905708437688) (lf 7453178237092054122508) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 120409073901723) (lf 1144037459983581280) (lf 120409073901723) (lf 120409073901723)) (node (lf 140200551833775) (lf 900819988146356278) (lf 140200551833775) (lf 140200551833775)) (node (lf 15101305037) (lf 1103473179177041956) (lf 15101305037) (lf 15101305037)) (node (lf 3244303) (lf 6125057704176870785044) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1335435) (lf 3277145) (lf 96764002959392) (lf 1335435)) (node (lf 26940786663461) (lf 1008906378532012072) (lf 26940786663461) (lf 26940786663461)) (node (lf 40136939708425) (lf 9372062992111659581512) (lf 40136939708425) (lf 40136939708425)) (node (lf 1108016365720846502) (lf 16442392656) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 7527046280383705464964) (lf 10201686040) (lf 130854232637544) (lf 7527046280383705464964)) (node (lf 11879702699) (lf 8412535047308448284716) (lf 11879702699) (lf 11879702699)) (node (lf 5302214727) (lf 1103463281693196296) (lf 5302214727) (lf 5302214727)) (node (lf 811091) (lf 792708307113869320) (lf 811091) (lf 811091))) (node (node (lf 954846693886673028) (lf 900822189384204346) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 136901614297241) (lf 136352864600136) (lf 136901614297241) (lf 136901614297241)) (node (lf 66526426865737) (lf 1130496975025029142) (lf 66526426865737) (lf 66526426865737)) (node (lf 2056381) (lf 7231862344203410636812) (lf 2056381) (lf 2056381))) (node (node (lf 1302559) (lf 102264782405656) (lf 1302559) (lf 1302559)) (node (lf 6644359235) (lf 8486529194683838267446) (lf 6644359235) (lf 6644359235)) (node (lf 140202833862863) (lf 137999715991588) (lf 140202833862863) (lf 140202833862863)) (node (lf 3490077) (lf 101165002719252) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11074084997) (lf 3391845) (lf 828759099465662500) (lf 11074084997)) (node (lf 58827831861283) (lf 1008916274136809512) (lf 58827831861283) (lf 58827831861283)) (node (lf 57730333745161) (lf 9150611993433217990732) (lf 57730333745161) (lf 57730333745161)) (node (lf 61030211084331) (lf 5460866824533992112136) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 1695889) (lf 116557561364520) (lf 111057654382666) (lf 1695889)) (node (lf 11879702701) (lf 8043699245025388494892) (lf 11879702701) (lf 11879702701)) (node (lf 12396576851988690042896) (lf 137997836746760) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1859763) (lf 1071931485487497224) (lf 1859763) (lf 1859763))) (node (node (lf 100615985488019) (lf 954873077803057163) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015911211163) (lf 139652204838996) (lf 105015911211163) (lf 105015911211163)) (node (lf 50033349713947) (lf 1130494776270176282) (lf 50033349713947) (lf 50033349713947)) (node (lf 140204310388927) (lf 101164465717260) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 14966841503) (lf 8486403077401597247512) (lf 14966841503) (lf 14966841503)) (node (lf 55531042021443) (lf 8265096210403906191418) (lf 55531042021443) (lf 55531042021443)) (node (lf 12986944728738600452128) (lf 138001058709546) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3309867) (lf 828755799991205910) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1122313) (lf 3285391) (lf 101166210482214) (lf 1122313)) (node (lf 59926403964965) (lf 1144030862041055272) (lf 59926403964965) (lf 59926403964965)) (node (lf 99740291233317385855918090) (lf 9371981933915436531796) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1941733) (lf 7305577260705321746440) (lf 1941733) (lf 1941733))) (node (node (lf 2214731785) (lf 1035922481624170540) (lf 2214731785) (lf 2214731785)) (node (lf 1499191) (lf 1026915280154820652) (lf 1499191) (lf 1499191)) (node (lf 14698569875) (lf 1130496974353940492) (lf 14698569875) (lf 14698569875)) (node (lf 17114800375) (lf 666609716570521612) (lf 17114800375) (lf 17114800375))) (node (node (lf 10330573015638421438472) (lf 1008922874092453972) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 11732412989545260630046) (lf 15435907174) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 9224371956382669815962) (lf 137999849668640) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3449251) (lf 828747003763834900) (lf 3449251) (lf 3449251))) (node (node (lf 15235113123) (lf 8486511163792654336024) (lf 15235113123) (lf 15235113123)) (node (lf 125907840344261) (lf 8265060189303468556360) (lf 125907840344261) (lf 125907840344261)) (node (lf 1035953273856082082) (lf 138000521297968) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3522875) (lf 909811792090497050) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 548883) (lf 3490125) (lf 101165405241370) (lf 548883)) (node (lf 56628540203047) (lf 13690830888) (lf 56628540203047) (lf 56628540203047)) (node (lf 113812943986883) (lf 1008916274808094792) (lf 113812943986883) (lf 113812943986883)) (node (lf 61029808136231) (lf 134703328591940) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1155211) (lf 3416479) (lf 104465953390654) (lf 1155211)) (node (lf 8707709976289488437388) (lf 116559775957036) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 121509793800333) (lf 9150621013826612281444) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040960177) (lf 6493992579054663139336) (lf 16040960177) (lf 16040960177))) (node (node (lf 12013723795) (lf 1138794) (lf 12013723795) (lf 12013723795)) (node (lf 105015642841239) (lf 123157785346106) (lf 105015642841239) (lf 105015642841239)) (node (lf 14966907031) (lf 1130512368053829652) (lf 14966907031) (lf 14966907031)) (node (lf 1040507) (lf 747674506507845644) (lf 1040507) (lf 1040507))) (node (node (lf 981886983952621706) (lf 1144040758518464614) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 12819341489) (lf 918834386655871030) (lf 12819341489) (lf 12819341489)) (node (lf 69825498701915) (lf 1130500274499485732) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162391) (lf 7305649324896429572116) (lf 3162391) (lf 3162391)))) (node (node (node (lf 7158066364012550996100) (lf 3473755) (lf 104460584468512) (lf 7158066364012550996100)) (node (lf 57727649128487) (lf 1144014369366392872) (lf 57727649128487) (lf 57727649128487)) (node (lf 57730333745223) (lf 954875278302806092) (lf 57730333745223) (lf 57730333745223)) (node (lf 9076870067985174806694) (lf 16845176912) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 385041) (lf 1008889888475185176) (lf 104460584681534) (lf 385041)) (node (lf 11745452199) (lf 8264979109117012951084) (lf 11745452199) (lf 11745452199)) (node (lf 7449731143) (lf 1103472077786349576) (lf 7449731143) (lf 7449731143)) (node (lf 2056437) (lf 101164197281800) (lf 2056437) (lf 2056437))) (node (node (lf 116558434312324) (lf 981886982408585274) (lf 116558434312324) (lf 116558434312324)) (node (lf 34638576115739) (lf 123158993305676) (lf 34638576115739) (lf 34638576115739)) (node (lf 53332287234073) (lf 1130511268676403222) (lf 53332287234073) (lf 53332287234073)) (node (lf 1941725) (lf 6494001588452941152268) (lf 1941725) (lf 1941725))) (node (node (lf 6375612447) (lf 119856968712216) (lf 6375612447) (lf 6375612447)) (node (lf 13624713411) (lf 7527172404258653405242) (lf 13624713411) (lf 13624713411)) (node (lf 14967070879) (lf 134702523793446) (lf 14967070879) (lf 14967070879)) (node (lf 3277089) (lf 909808493958610964) (lf 3277089) (lf 3277089)))) (node (node (node (lf 13221601413) (lf 3539301) (lf 101166076461092) (lf 13221601413)) (node (lf 90068884532267569981440010) (lf 1117002666804314152) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 110514207752328) (lf 9372062994310682837068) (lf 110514207752328) (lf 110514207752328)) (node (lf 58830516477995) (lf 6272523563778688778248) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1302663) (lf 9329000488) (lf 122052770775128) (lf 1302663)) (node (lf 11879686289) (lf 918828889097732140) (lf 11879686289) (lf 11879686289)) (node (lf 1728595) (lf 134699302060040) (lf 1728595) (lf 1728595)) (node (lf 958565) (lf 5682263784414951669772) (lf 958565) (lf 958565))) (node (node (lf 6715326495144419672198) (lf 1008916277022687304) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9224227824150619963546) (lf 14630600794) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 104576584816600607743361050) (lf 138001058578458) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1148555360443547838) (lf 909804096448970764) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1335331) (lf 8412634115505134338072) (lf 1335331) (lf 1335331)) (node (lf 55531042086981) (lf 8412697184591615311930) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101313244) (lf 1130514568553513002) (lf 15101313244) (lf 15101313244)) (node (lf 3211569) (lf 101165136936982) (lf 3211569) (lf 3211569)))) (node (node (node (lf 79791760605864921497911300) (lf 3359091) (lf 1071957877524906022) (lf 79791760605864921497911300)) (node (lf 11068532859376786292748) (lf 119853881704488) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 120410282221763) (lf 1008926170412744794) (lf 120410282221763) (lf 120410282221763)) (node (lf 15906676909) (lf 675614713043927048) (lf 15906676909) (lf 15906676909))) (node (node (lf 5436088337) (lf 12214951990) (lf 5436088337) (lf 5436088337)) (node (lf 65425170161703) (lf 9371981911925203976236) (lf 65425170161703) (lf 65425170161703)) (node (lf 51133264076821) (lf 1130514566540247052) (lf 51133264076821) (lf 51133264076821)) (node (lf 17114783975) (lf 5682272791614206427148) (lf 17114783975) (lf 17114783975))) (node (node (lf 101715094446217) (lf 1117009264881107028) (lf 101715094446217) (lf 101715094446217)) (node (lf 12819325111) (lf 17046683754) (lf 12819325111) (lf 12819325111)) (node (lf 6241869901) (lf 138001460477984) (lf 6241869901) (lf 6241869901)) (node (lf 3178761) (lf 693635711844433940) (lf 3178761) (lf 3178761))) (node (node (lf 10773096719422698307588) (lf 8486529178191163850776) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 125908377247941) (lf 9150503904843137646664) (lf 125908377247941) (lf 125908377247941)) (node (lf 107598678076773038304280612) (lf 138002266783818) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3309887) (lf 6272631660065350516762) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 1138821) (lf 3260753) (lf 765702099425329184) (lf 1138821)) (node (lf 88859811120685952419553286) (lf 15301640232) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 15503794375) (lf 1026930673317609544) (lf 15503794375) (lf 15503794375)) (node (lf 131407143526599) (lf 1130525565549002822) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1155085) (lf 3539325) (lf 107764488405060) (lf 1155085)) (node (lf 4228259887) (lf 126455380754476) (lf 4228259887) (lf 4228259887)) (node (lf 1062970472097464460) (lf 1144050653250650218) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1949872) (lf 738665112659066888) (lf 1949872) (lf 1949872))) (node (node (lf 7748434236364146507923) (lf 900819990360948790) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7010591510958326464662) (lf 139650460008506) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122059885166742) (lf 134700107366420) (lf 122059885166742) (lf 122059885166742)) (node (lf 2089211) (lf 882782497342226444) (lf 2089211) (lf 2089211))) (node (node (lf 2214813709) (lf 10200875032) (lf 2214813709) (lf 2214813709)) (node (lf 12752224440) (lf 8486457137089800208438) (lf 12752224440) (lf 12752224440)) (node (lf 12913288357932668928030) (lf 1130511269615927332) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3293463) (lf 6494001592850987663380) (lf 3293463) (lf 3293463)))) (node (node (node (lf 2483101701) (lf 3277151) (lf 130849266532384) (lf 2483101701)) (node (lf 57727112224777) (lf 1008908577555300392) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729796874309) (lf 981896876067078220) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500755017) (lf 16442523736) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 385055) (lf 1138728) (lf 107758045757508) (lf 385055)) (node (lf 16040452263) (lf 7822320301741961707564) (lf 16040452263) (lf 16040452263)) (node (lf 16040714443) (lf 1130500272620437512) (lf 16040714443) (lf 16040714443)) (node (lf 2056439) (lf 882780299661443080) (lf 2056439) (lf 2056439))) (node (node (lf 10256632912558071889926) (lf 1026922978950807610) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 11585104751532957909018) (lf 136353133035596) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 12691900403601361141784) (lf 137998776336406) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 2089087) (lf 765688908372852748) (lf 2089087) (lf 2089087))) (node (node (lf 4228112407) (lf 10201415704) (lf 4228112407) (lf 4228112407)) (node (lf 14161600707) (lf 8412616119798322495546) (lf 14161600707) (lf 14161600707)) (node (lf 9371954918371161129118) (lf 1130514568285077542) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3162407) (lf 693636808134836246) (lf 3162407) (lf 3162407)))) (node (node (node (lf 73735) (lf 3539303) (lf 765703203097755686) (lf 73735)) (node (lf 837765199746654346) (lf 1026932871938015272) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1663051) (lf 1008922871877861460) (lf 1663051) (lf 1663051)) (node (lf 109412288167125515646877738) (lf 630578721601978376) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 1695903) (lf 819749699509993516) (lf 1695903) (lf 1695903)) (node (lf 3959840803) (lf 8412670155297269645356) (lf 3959840803) (lf 3959840803)) (node (lf 1745107) (lf 1103463281961631756) (lf 1745107) (lf 1745107)) (node (lf 2007253) (lf 6272559594774731063308) (lf 2007253) (lf 2007253))) (node (node (lf 48929945346069) (lf 954875280517398604) (lf 48929945346069) (lf 48929945346069)) (node (lf 12685107373) (lf 126458870415456) (lf 12685107373) (lf 12685107373)) (node (lf 121510733373595) (lf 1130514567479771162) (lf 121510733373595) (lf 121510733373595)) (node (lf 3187075) (lf 5682272796012252938260) (lf 3187075) (lf 3187075))) (node (node (lf 11208532131) (lf 8265096191712208519192) (lf 11208532131) (lf 11208532131)) (node (lf 97926681115943860034904068) (lf 8412724206189379584058) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 6913040483) (lf 134701583761450) (lf 6913040483) (lf 6913040483)) (node (lf 3408183) (lf 82470352125974) (lf 3408183) (lf 3408183)))) (node (node (node (lf 110511187370117) (lf 3252619) (lf 909828291207708714) (lf 110511187370117)) (node (lf 97318390292621) (lf 1144037459110920232) (lf 97318390292621) (lf 97318390292621)) (node (lf 981896882577490058) (lf 1035947768177016922) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 61030076833871) (lf 693629111553441800) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 11879456905) (lf 13691347020) (lf 11879456905) (lf 11879456905)) (node (lf 11437512784544503578646) (lf 109963377180726) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 102762974726248130400518164) (lf 137998105378828) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16577781943) (lf 6051225687487578062860) (lf 16577781943) (lf 16577781943))) (node (node (lf 828746454143238280) (lf 1035947770391609434) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12819292335) (lf 8043618185729653817398) (lf 12819292335) (lf 12819292335)) (node (lf 794717) (lf 16844980256) (lf 794717) (lf 794717)) (node (lf 3293449) (lf 765693303332274196) (lf 3293449) (lf 3293449))) (node (node (lf 125905692565637) (lf 819749693805658152) (lf 125905692565637) (lf 125905692565637)) (node (lf 8412670172896167502018) (lf 8412670170690432434248) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 125909316706469) (lf 16443179112) (lf 125909316706469) (lf 125909316706469)) (node (lf 3195205) (lf 828753601236353050) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 155653) (lf 3260743) (lf 7453250302382673575962) (lf 155653)) (node (lf 1026915284114751620) (lf 1008900880973791272) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8412670172896167501956) (lf 8265123239698251857992) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 9003074083391570215076) (lf 138001460691006) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 900803497552822404) (lf 3473785) (lf 909820590197129258) (lf 900803497552822404)) (node (lf 97318390243469) (lf 1117019159478976552) (lf 97318390243469) (lf 97318390243469)) (node (lf 42336231399437) (lf 9150612004428334268512) (lf 42336231399437) (lf 42336231399437)) (node (lf 17114718439) (lf 765686706262507528) (lf 17114718439) (lf 17114718439))) (node (node (lf 3422773267) (lf 15033524320) (lf 3422773267) (lf 3422773267)) (node (lf 105015777091751) (lf 125356540198966) (lf 105015777091751) (lf 105015777091751)) (node (lf 1098995421161226388) (lf 137998641659924) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1693419988264583256) (lf 7010456379322219577356) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 6107127827) (lf 1026943869671735392) (lf 6107127827) (lf 6107127827)) (node (lf 105015911309487) (lf 8265042165009354391606) (lf 105015911309487) (lf 105015911309487)) (node (lf 14832853205) (lf 16442523680) (lf 14832853205) (lf 14832853205)) (node (lf 3326221) (lf 81369229426708) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1335431) (lf 3490133) (lf 91264834125856) (lf 1335431)) (node (lf 1035927981061849222) (lf 837769590141796392) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535120453701) (lf 9371981927318366765128) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407143297191) (lf 1130525565817438282) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 112711552868493) (lf 3506559) (lf 111063023288394) (lf 112711552868493)) (node (lf 4228243495) (lf 7379517379178834346028) (lf 4228243495) (lf 4228243495)) (node (lf 5436465223) (lf 16845283408) (lf 5436465223) (lf 5436465223)) (node (lf 974899) (lf 7231889363602151653384) (lf 974899) (lf 974899))) (node (node (lf 117108257235091) (lf 1035927979182309430) (lf 117108257235091) (lf 117108257235091)) (node (lf 9076653868811560468630) (lf 125357748158536) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287332425) (lf 1103472078725873686) (lf 53332287332425) (lf 53332287332425)) (node (lf 1711434936395595868) (lf 76972793528332) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 1279072873855795212) (lf 1035911484024356888) (lf 1279072873855795212) (lf 1279072873855795212)) (node (lf 4765294659) (lf 8412724203990356328502) (lf 4765294659) (lf 4765294659)) (node (lf 15101321423) (lf 134701180977188) (lf 15101321423) (lf 15101321423)) (node (lf 3277083) (lf 792714904183635988) (lf 3277083) (lf 3277083)))) (node (node (node (lf 4630814725) (lf 3490145) (lf 828755800930730020) (lf 4630814725)) (node (lf 58826892337187) (lf 918844280247222312) (lf 58826892337187) (lf 58826892337187)) (node (lf 57730333810761) (lf 9150593979034708475980) (lf 57730333810761) (lf 57730333810761)) (node (lf 57731139051561) (lf 1130534363252768862) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1187975) (lf 109960491499560) (lf 108858631127110) (lf 1187975)) (node (lf 1369121227842879504) (lf 9150485875051465343020) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 44535523156041) (lf 1103490769484300296) (lf 44535523156041) (lf 44535523156041)) (node (lf 2056403) (lf 909801898499457032) (lf 2056403) (lf 2056403))) (node (node (lf 100615985504407) (lf 918844280247222279) (lf 100615985504407) (lf 100615985504407)) (node (lf 103916399583387) (lf 126458065109076) (lf 103916399583387) (lf 103916399583387)) (node (lf 51133398212635) (lf 134700509429786) (lf 51133398212635) (lf 51133398212635)) (node (lf 14093884496544902529086) (lf 882806691430170636) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14966579355) (lf 7822320290746845429784) (lf 14966579355) (lf 14966579355)) (node (lf 1613893) (lf 918836585679126586) (lf 1613893) (lf 1613893)) (node (lf 53332287299617) (lf 137999850209318) (lf 53332287299617) (lf 53332287299617)) (node (lf 3326247) (lf 82469277925398) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1237127) (lf 3457387) (lf 882806693175001126) (lf 1237127)) (node (lf 26941055131661) (lf 1035944469373550632) (lf 26941055131661) (lf 26941055131661)) (node (lf 58829979607107) (lf 9150611997831264501844) (lf 58829979607107) (lf 58829979607107)) (node (lf 7315693645) (lf 6124985639985762959368) (lf 7315693645) (lf 7315693645))) (node (node (lf 2214731789) (lf 918828891312324652) (lf 2214731789) (lf 2214731789)) (node (lf 12550824099) (lf 8486511174787770613804) (lf 12550824099) (lf 12550824099)) (node (lf 1728707) (lf 1130488178260787212) (lf 1728707) (lf 1728707)) (node (lf 8523800679) (lf 7305577262904345001996) (lf 8523800679) (lf 8523800679))) (node (node (lf 48930482233365) (lf 981901276059746388) (lf 48930482233365) (lf 48930482233365)) (node (lf 69823216705591) (lf 15301689444) (lf 69823216705591) (lf 69823216705591)) (node (lf 9224371956933029675162) (lf 1130534358689366042) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3318163) (lf 6051225691885624573972) (lf 3318163) (lf 3318163))) (node (node (lf 12013854883) (lf 981868288764755992) (lf 12013854883) (lf 12013854883)) (node (lf 125907840311491) (lf 9372062984415078187066) (lf 125907840311491) (lf 125907840311491)) (node (lf 15369789603) (lf 1130514568956166192) (lf 15369789603) (lf 15369789603)) (node (lf 3440955) (lf 855768595756744730) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 286731) (lf 3162443) (lf 855785094605422618) (lf 286731)) (node (lf 30239724216359) (lf 12214255656) (lf 30239724216359) (lf 30239724216359)) (node (lf 12027736542807803314182) (lf 9150566955237920948296) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 61029942616135) (lf 1130512371275055172) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 221195) (lf 3219847) (lf 891809490222497840) (lf 221195)) (node (lf 8707655931444491223180) (lf 102266124582956) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100344827939107644646129676) (lf 1117015860944126048) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 17114718383) (lf 74772696530952) (lf 17114718383) (lf 17114718383))) (node (node (lf 12013707411) (lf 15435874315) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669479) (lf 139650191573046) (lf 135802102669479) (lf 135802102669479)) (node (lf 14967005335) (lf 1130496974890811412) (lf 14967005335) (lf 14967005335)) (node (lf 136905708437688) (lf 693631313797922828) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 120409073868947) (lf 125353654567012) (lf 120409073868947) (lf 120409073868947)) (node (lf 140200551833759) (lf 9150485880549023481910) (lf 140200551833759) (lf 140200551833759)) (node (lf 14832804045) (lf 1130494776941264932) (lf 14832804045) (lf 14832804045)) (node (lf 3260687) (lf 6493992585651732906004) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1335443) (lf 3359067) (lf 104465953177632) (lf 1335443)) (node (lf 22542605918217) (lf 1035927976698888232) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933703852103) (lf 8043735291414593568844) (lf 48933703852103) (lf 48933703852103)) (node (lf 1071983720075411622) (lf 134705073340496) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 918828891648401546) (lf 819738704393715736) (lf 891817186803892286) (lf 918828891648401546)) (node (lf 11879702695) (lf 819749697295401004) (lf 11879702695) (lf 11879702695)) (node (lf 6375989323) (lf 1130485978969063432) (lf 6375989323) (lf 6375989323)) (node (lf 679987) (lf 792708308187611144) (lf 679987) (lf 679987))) (node (node (lf 116558434312338) (lf 918836587893719098) (lf 116558434312338) (lf 116558434312338)) (node (lf 16711622809) (lf 139651399532616) (lf 16711622809) (lf 16711622809)) (node (lf 48933972287513) (lf 1130500273559961622) (lf 48933972287513) (lf 48933972287513)) (node (lf 2007277) (lf 738667310608580620) (lf 2007277) (lf 2007277))) (node (node (lf 2214846491) (lf 109961363914776) (lf 2214846491) (lf 2214846491)) (node (lf 5570650179) (lf 1026920777712959542) (lf 5570650179) (lf 5570650179)) (node (lf 140202833862815) (lf 1130534359360454692) (lf 140202833862815) (lf 140202833862815)) (node (lf 3522845) (lf 855765300040679444) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13221568645) (lf 3424613) (lf 792723700276658212) (lf 13221568645)) (node (lf 90067113590792198824411146) (lf 1026930672914726952) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 99135754527527676485877828) (lf 9371972922318135263308) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 59930564976683) (lf 5682227753418909384712) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 1302667) (lf 119856096297000) (lf 111057654448202) (lf 1302667)) (node (lf 1450159) (lf 8265060173910305767468) (lf 1450159) (lf 1450159)) (node (lf 12396644407632502292496) (lf 134699301928968) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1728691) (lf 74773770731528) (lf 1728691) (lf 1728691))) (node (node (lf 10671546515) (lf 954873081494143048) (lf 10671546515) (lf 10671546515)) (node (lf 102816351084699) (lf 123159932829786) (lf 102816351084699) (lf 102816351084699)) (node (lf 104576584825608357357961290) (lf 765696606900404250) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 140203773386943) (lf 101164465848332) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 999903581552459926) (lf 9150485864056349065240) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 46734412161093) (lf 954865382698156090) (lf 46734412161093) (lf 46734412161093)) (node (lf 12986944727638820388896) (lf 1130507971483648042) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3457325) (lf 765694407004733462) (lf 3457325) (lf 3457325)))) (node (node (node (lf 40134926082057) (lf 3309935) (lf 101166210547750) (lf 40134926082057)) (node (lf 59926403964941) (lf 1008926169741606952) (lf 59926403964941) (lf 59926403964941)) (node (lf 99740291233317385788735498) (lf 1117009263874359380) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1941709) (lf 666607517010395144) (lf 1941709) (lf 1941709))) (node (node (lf 3288473609) (lf 94567328989228) (lf 3288473609) (lf 3288473609)) (node (lf 34638307680295) (lf 9150611975841031946284) (lf 34638307680295) (lf 34638307680295)) (node (lf 1744981) (lf 138001058463756) (lf 1744981) (lf 1744981)) (node (lf 16712130791) (lf 8191020978444014092300) (lf 16712130791) (lf 16712130791))) (node (node (lf 84122774184073) (lf 1026937272333533268) (lf 84122774184073) (lf 84122774184073)) (node (lf 11732696719070832476190) (lf 136354877866086) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 1810525) (lf 138000118136864) (lf 1810525) (lf 1810525)) (node (lf 3514795) (lf 7010456383720266088468) (lf 3514795) (lf 3514795))) (node (node (lf 8338730055520019054755) (lf 1008889886529028120) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125908377215173) (lf 8412634141893413404744) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876069) (lf 1130534360165761072) (lf 1876069) (lf 1876069)) (node (lf 3162431) (lf 84667764310042) (lf 3162431) (lf 3162431))))) (node (node (node (node (lf 548899) (lf 3178833) (lf 101165405372442) (lf 548899)) (node (lf 88858040197222780681601030) (lf 14227767336) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13490512067) (lf 9150593976835685220424) (lf 13490512067) (lf 13490512067)) (node (lf 108203214782563847118798918) (lf 1130534361507938372) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1269899) (lf 3441021) (lf 104465953521726) (lf 1269899)) (node (lf 1433647) (lf 119858310889516) (lf 1433647) (lf 1433647)) (node (lf 1062970472097464516) (lf 9371981942711529554020) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1949932) (lf 828752500516749320) (lf 1949932) (lf 1949932))) (node (node (lf 14161207443) (lf 16644137080) (lf 14161207443) (lf 14161207443)) (node (lf 100617327796375) (lf 125356808634426) (lf 100617327796375) (lf 100617327796375)) (node (lf 16577716375) (lf 1130514567077117972) (lf 16577716375) (lf 16577716375)) (node (lf 1007723) (lf 765688905285763084) (lf 1007723) (lf 1007723))) (node (node (lf 981886983751221386) (lf 136348770959466) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12819308721) (lf 9150503894947532996662) (lf 12819308721) (lf 12819308721)) (node (lf 69825498701855) (lf 134702523777060) (lf 69825498701855) (lf 69825498701855)) (node (lf 3211543) (lf 7453223277486374420500) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1089541) (lf 3490139) (lf 108858631045152) (lf 1089541)) (node (lf 57727112241161) (lf 900822184887795752) (lf 57727112241161) (lf 57727112241161)) (node (lf 48933166964745) (lf 9150539935839179931724) (lf 48933166964745) (lf 48933166964745)) (node (lf 66527500755045) (lf 138004682096720) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 647185) (lf 1008889888743620632) (lf 891820483728162884) (lf 647185)) (node (lf 12819226795) (lf 837764095804915756) (lf 12819226795) (lf 12819226795)) (node (lf 7449862223) (lf 1130493675550572552) (lf 7449862223) (lf 7449862223)) (node (lf 2007267) (lf 101164197412872) (lf 2007267) (lf 2007267))) (node (node (lf 1237015) (lf 981886982677020730) (lf 1237015) (lf 1237015)) (node (lf 34638576050203) (lf 125358016593996) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526963769369) (lf 1130512368188047382) (lf 66526963769369) (lf 66526963769369)) (node (lf 1941693) (lf 828753600296828940) (lf 1941693) (lf 1941693))) (node (node (lf 2080595991) (lf 123155503644696) (lf 2080595991) (lf 2080595991)) (node (lf 14161584323) (lf 7822320309438543102010) (lf 14161584323) (lf 14161584323)) (node (lf 140202699612367) (lf 138001058676774) (lf 140202699612367) (lf 140202699612367)) (node (lf 3326241) (lf 909808495569223700) (lf 3326241) (lf 3326241)))) (node (node (node (lf 11074183301) (lf 3359079) (lf 882795692824231972) (lf 11074183301)) (node (lf 102815948431523) (lf 1144024264971190312) (lf 102815948431523) (lf 102815948431523)) (node (lf 110514207752328) (lf 8265123246295321624660) (lf 110514207752328) (lf 110514207752328)) (node (lf 109412288176133265261609034) (lf 6493884492663606050824) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 1433735) (lf 136348770959400) (lf 130849266532440) (lf 1433735)) (node (lf 1450129) (lf 9150503889449974857772) (lf 1450129) (lf 1450129)) (node (lf 6107603027) (lf 137997836943368) (lf 6107603027) (lf 6107603027)) (node (lf 958549) (lf 666609712812425228) (lf 958549) (lf 958549))) (node (node (lf 1253401) (lf 109960491778120) (lf 1253401) (lf 1253401)) (node (lf 9224218816401005428890) (lf 136354072559706) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 122610379350219) (lf 1130507970409906202) (lf 122610379350219) (lf 122610379350219)) (node (lf 1148555359906676926) (lf 909804097522712588) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 2617548835) (lf 8486421091800106762264) (lf 2617548835) (lf 2617548835)) (node (lf 55530505150469) (lf 8486484160886587736122) (lf 55530505150469) (lf 55530505150469)) (node (lf 1843422) (lf 138000118448170) (lf 1843422) (lf 1843422)) (node (lf 3244337) (lf 855766399552307222) (lf 3244337) (lf 3244337)))) (node (node (node (lf 79791760605869320014209030) (lf 3391859) (lf 91266445148198) (lf 79791760605869320014209030)) (node (lf 11068532857727317475340) (lf 1144034160575987752) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 8043708269824413548682) (lf 9150593986731289870426) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15906480301) (lf 828744803935240200) (lf 15906480301) (lf 15906480301))) (node (node (lf 5436219409) (lf 12483387450) (lf 5436219409) (lf 5436219409)) (node (lf 65425170161687) (lf 1144008871808679980) (lf 65425170161687) (lf 65425170161687)) (node (lf 48933972254741) (lf 137998105182220) (lf 48933972254741) (lf 48933972254741)) (node (lf 2089207) (lf 828744804203675660) (lf 2089207) (lf 2089207))) (node (node (lf 828746454143238280) (lf 1117009265149542484) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12819325103) (lf 139654620758136) (lf 12819325103) (lf 12819325103)) (node (lf 761947) (lf 138001997414432) (lf 761947) (lf 761947)) (node (lf 3211529) (lf 693635712381304852) (lf 3211529) (lf 3211529))) (node (node (lf 88255274378863047984037892) (lf 9371981900930087698456) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 117111747289221) (lf 9371864833728054919240) (lf 117111747289221) (lf 117111747289221)) (node (lf 107598678076771388835266596) (lf 16845832272) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3350935) (lf 6493992588950267789338) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204357) (lf 3293521) (lf 90165859352608) (lf 1204357)) (node (lf 88859811120685952352403462) (lf 15435874344) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15503777987) (lf 9150611991234194735176) (lf 15503777987) (lf 15503777987)) (node (lf 131407143526567) (lf 138001997692998) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 3020038157) (lf 3359103) (lf 108863999836230) (lf 3020038157)) (node (lf 7449485359) (lf 11543593004) (lf 7449485359) (lf 7449485359)) (node (lf 8707854107422429315212) (lf 137998776573974) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1933488) (lf 6494001586253917896712) (lf 1933488) (lf 1933488))) (node (node (lf 1220629) (lf 918834388870463542) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925158) (lf 112163608428616) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135254830104726) (lf 137998642249748) (lf 135254830104726) (lf 135254830104726)) (node (lf 2056411) (lf 891789696731185164) (lf 2056411) (lf 2056411))) (node (node (lf 6241394715) (lf 900803493189976088) (lf 6241394715) (lf 6241394715)) (node (lf 12752224432) (lf 9150539923744552026166) (lf 12752224432) (lf 12752224432)) (node (lf 12913288357382577569822) (lf 1130512369127571492) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3326231) (lf 828753600833699860) (lf 3326231) (lf 3326231)))) (node (node (node (lf 4630585349) (lf 3318163) (lf 6494001601647080685604) (lf 4630585349)) (node (lf 57727649128457) (lf 1026922976333217832) (lf 57727649128457) (lf 57727649128457)) (node (lf 44535120437257) (lf 9371927886321861476428) (lf 44535120437257) (lf 44535120437257)) (node (lf 66527500754985) (lf 8255242328) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 647199) (lf 100059182333963) (lf 107759119499332) (lf 647199)) (node (lf 16040583343) (lf 8043681230626878980140) (lf 16040583343) (lf 16040583343)) (node (lf 14966972615) (lf 134702523547656) (lf 14966972615) (lf 14966972615)) (node (lf 2023651) (lf 882780300735184904) (lf 2023651) (lf 2023651))) (node (node (lf 10256632915856673923078) (lf 1035930178205564986) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 11585104751532957843482) (lf 139651667968076) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 12691900407449987383320) (lf 1130525562327777302) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 69826975227999) (lf 765688909446594572) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 6375596055) (lf 136349643374616) (lf 6375596055) (lf 6375596055)) (node (lf 15235342531) (lf 8486403096093294919738) (lf 15235342531) (lf 15235342531)) (node (lf 1843297) (lf 137999850012710) (lf 1843297) (lf 1843297)) (node (lf 3211559) (lf 6272586621870053474326) (lf 3211559) (lf 3211559)))) (node (node (node (lf 188423) (lf 3309929) (lf 828759099599880230) (lf 188423)) (node (lf 837764100167843978) (lf 1035940071326973992) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 50033081294923) (lf 9150593983432754987092) (lf 50033081294923) (lf 50033081294923)) (node (lf 1941613) (lf 5534689829625983565832) (lf 1941613) (lf 1941613))) (node (node (lf 1695919) (lf 837764092583575559) (lf 1695919) (lf 1695919)) (node (lf 3959840787) (lf 954857686116761644) (lf 3959840787) (lf 3959840787)) (node (lf 14698586323) (lf 666609718919331852) (lf 14698586323) (lf 14698586323)) (node (lf 2023543) (lf 6493920523659648335884) (lf 2023543) (lf 2023543))) (node (node (lf 18143619768329) (lf 981896878281670732) (lf 18143619768329) (lf 18143619768329)) (node (lf 1548461) (lf 15033253984) (lf 1548461) (lf 1548461)) (node (lf 122610245066955) (lf 137999044706330) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195139) (lf 675621310113693716) (lf 3195139) (lf 3195139))) (node (node (lf 11476967587) (lf 8412670144302153367576) (lf 11476967587) (lf 11476967587)) (node (lf 112713432342723) (lf 9371954898024021098554) (lf 112713432342723) (lf 112713432342723)) (node (lf 7181475939) (lf 138000118644778) (lf 7181475939) (lf 7181475939)) (node (lf 3424567) (lf 738675003700281370) (lf 3424567) (lf 3424567)))) (node (node (node (lf 110511187435657) (lf 3375481) (lf 101166478983210) (lf 110511187435657)) (node (lf 103915460059301) (lf 1035953265466703912) (lf 103915460059301) (lf 103915460059301)) (node (lf 981897982089117834) (lf 1117012562409242714) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 69826438324303) (lf 7305604282303086018568) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 96766755176584) (lf 14228185172) (lf 96766755176584) (lf 96766755176584)) (node (lf 11437512784544503480342) (lf 112162400469046) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 117112149942421) (lf 1130534357749841932) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023607) (lf 6125012663782550487052) (lf 2023607) (lf 2023607))) (node (node (lf 101165338640520) (lf 119856096428122) (lf 101165338640520) (lf 101165338640520)) (node (lf 12819292319) (lf 8412553067204515938358) (lf 12819292319) (lf 12819292319)) (node (lf 6241820749) (lf 16442392608) (lf 6241820749) (lf 6241820749)) (node (lf 3326217) (lf 101165002129428) (lf 3326217) (lf 3326217))) (node (node (lf 94569074278532) (lf 900814488306286632) (lf 94569074278532) (lf 94569074278532)) (node (lf 7822338331541218279556) (lf 8486457146985404858440) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 130307497435301) (lf 1130511271360757822) (lf 130307497435301) (lf 130307497435301)) (node (lf 3227973) (lf 747682207518474266) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 286725) (lf 3293511) (lf 765696604417376282) (lf 286725)) (node (lf 125355869642884) (lf 1026915279751708712) (lf 125355869642884) (lf 125355869642884)) (node (lf 1630279) (lf 8412697192288196706376) (lf 1630279) (lf 1630279)) (node (lf 1099008066820014244) (lf 1130525565012131902) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 900803498022609030) (lf 3506553) (lf 93465468338218) (lf 900803498022609030)) (node (lf 103915728511117) (lf 1144040757645852712) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535388872717) (lf 9371972933313251541088) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911055) (lf 792708304429383688) (lf 16040911055) (lf 16040911055))) (node (node (lf 5570256915) (lf 15301640199) (lf 5570256915) (lf 5570256915)) (node (lf 105015777091735) (lf 126456051843126) (lf 105015777091735) (lf 105015777091735)) (node (lf 9003002017000365523092) (lf 1103472078591655956) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1693419988130267224) (lf 7231817308207136849932) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 6107389979) (lf 123154631311456) (lf 6107389979) (lf 6107389979)) (node (lf 105015911309471) (lf 8412616117599299239990) (lf 105015911309471) (lf 105015911309471)) (node (lf 14832853197) (lf 16845176864) (lf 14832853197) (lf 14832853197)) (node (lf 3162383) (lf 81369766297620) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597575) (lf 3178841) (lf 91266444738592) (lf 1597575)) (node (lf 1035927981531652230) (lf 954863182198259752) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 48933166964805) (lf 1117002666804592712) (lf 48933166964805) (lf 48933166964805)) (node (lf 135805189808295) (lf 138002266128458) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 774698310208405636) (lf 3539327) (lf 12348883024) (lf 774698310208405636)) (node (lf 7449468967) (lf 7527091331768779194412) (lf 7449468967) (lf 7449468967)) (node (lf 6376005711) (lf 138003608412254) (lf 6376005711) (lf 6376005711)) (node (lf 1007715) (lf 765686708812726280) (lf 1007715) (lf 1007715))) (node (node (lf 117108257235077) (lf 100064887128118) (lf 117108257235077) (lf 117108257235077)) (node (lf 12416639129) (lf 126457259802696) (lf 12416639129) (lf 12416639129)) (node (lf 66526963769429) (lf 1130493676490096662) (lf 66526963769429) (lf 66526963769429)) (node (lf 2056429) (lf 6272631652368769122316) (lf 2056429) (lf 2056429))) (node (node (lf 1279072873453092876) (lf 94568200896536) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 5033730115) (lf 8486511180285328752694) (lf 5033730115) (lf 5033730115)) (node (lf 17114603743) (lf 1130525563267301412) (lf 17114603743) (lf 17114603743)) (node (lf 3293467) (lf 792714905257377812) (lf 3293467) (lf 3293467)))) (node (node (node (lf 9463472261) (lf 3514795) (lf 765702102512386084) (lf 9463472261)) (node (lf 58827831877675) (lf 954873077803057192) (lf 58827831877675) (lf 58827831877675)) (node (lf 48933703852041) (lf 8486529206778466173004) (lf 48933703852041) (lf 48933703852041)) (node (lf 66527500509225) (lf 134706147213416) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1302673) (lf 112159514787880) (lf 108858631192646) (lf 1302673)) (node (lf 1369121227842846736) (lf 9371846803936382615596) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 53331750395977) (lf 1130512367248523272) (lf 53331750395977) (lf 53331750395977)) (node (lf 2056371) (lf 74772696924168) (lf 2056371) (lf 2056371))) (node (node (lf 10671562903) (lf 918844280247222283) (lf 10671562903) (lf 10671562903)) (node (lf 105015911276715) (lf 14227947604) (lf 105015911276715) (lf 105015911276715)) (node (lf 52232909905947) (lf 137999044313114) (lf 52232909905947) (lf 52232909905947)) (node (lf 14093884496544902398014) (lf 909828289194442764) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12819095703) (lf 8265042148516679974936) (lf 12819095703) (lf 12819095703)) (node (lf 46734412128323) (lf 9150503897146556252218) (lf 46734412128323) (lf 46734412128323)) (node (lf 12986944728738600517712) (lf 1130534359494672422) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3195179) (lf 82470351667222) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1368199) (lf 3539307) (lf 891813892429758502) (lf 1368199)) (node (lf 59926672416811) (lf 116555346772008) (lf 59926672416811) (lf 59926672416811)) (node (lf 99739700883462732043010058) (lf 9371972926716181774420) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7315693613) (lf 6493920521460625080328) (lf 7315693613) (lf 7315693613))) (node (node (lf 3288473613) (lf 981879286095626284) (lf 3288473613) (lf 3288473613)) (node (lf 12550824083) (lf 1008900881645305900) (lf 12550824083) (lf 12550824083)) (node (lf 1728659) (lf 137998104789004) (lf 1728659) (lf 1728659)) (node (lf 8523800631) (lf 7453151215494289850380) (lf 8523800631) (lf 8523800631))) (node (node (lf 48929945329673) (lf 981901276328181844) (lf 48929945329673) (lf 48929945329673)) (node (lf 69823216705583) (lf 136354743648356) (lf 69823216705583) (lf 69823216705583)) (node (lf 9224371956933029609626) (lf 134701180551200) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3326211) (lf 6125012668180596998164) (lf 3326211) (lf 3326211))) (node (node (lf 15235080355) (lf 9371927857734559154200) (lf 15235080355) (lf 15235080355)) (node (lf 125908377182403) (lf 7822338331533634011208) (lf 125908377182403) (lf 125908377182403)) (node (lf 15504007363) (lf 138000521101360) (lf 15504007363) (lf 15504007363)) (node (lf 3473723) (lf 882790193923620890) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 548875) (lf 3195211) (lf 909828290133966874) (lf 548875)) (node (lf 56628003282983) (lf 12482723880) (lf 56628003282983) (lf 56628003282983)) (node (lf 12027736546106405347334) (lf 8412724213885960978504) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 61029942616103) (lf 138001863278660) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 352267) (lf 3375485) (lf 909823888732012592) (lf 352267)) (node (lf 8707709976289488486540) (lf 109962706092076) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100344827939109294114897932) (lf 1144037459111002208) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 140203773452495) (lf 74773770272776) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 14161191059) (lf 15436177510) (lf 14161191059) (lf 14161191059)) (node (lf 135802102669463) (lf 109963645616186) (lf 135802102669463) (lf 135802102669463)) (node (lf 14161600663) (lf 134702523645972) (lf 14161600663) (lf 14161600663)) (node (lf 16712106168) (lf 693631314334793740) (lf 16712106168) (lf 16712106168))) (node (node (lf 837756402512576650) (lf 126453166194790) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 9371806279240076607646) (lf 7822338321638029361206) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1008927827197329612) (lf 1103475378200330276) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3293455) (lf 828752501322055700) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1597587) (lf 3391835) (lf 12348751904) (lf 1597587)) (node (lf 57727112241189) (lf 100062672109608) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729796874311) (lf 8265096220299510841420) (lf 57729796874311) (lf 57729796874311)) (node (lf 1108012517094375590) (lf 138003608223824) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 918828891447050372) (lf 900803497686532120) (lf 909831585313407038) (lf 918828891447050372)) (node (lf 12819243183) (lf 9371765739143089799212) (lf 12819243183) (lf 12819243183)) (node (lf 7449731147) (lf 1130488177992351752) (lf 7449731147) (lf 7449731147)) (node (lf 111830139851395718072385586) (lf 891813890416492552) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 954846693886673028) (lf 954865384644313146) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 136351858475160) (lf 116561923440716) (lf 136351858475160) (lf 136351858475160)) (node (lf 66526426865689) (lf 138001058545686) (lf 66526426865689) (lf 66526426865689)) (node (lf 2007261) (lf 738667311682322444) (lf 2007261) (lf 2007261))) (node (node (lf 2214846487) (lf 112160387203096) (lf 2214846487) (lf 2214846487)) (node (lf 6644392003) (lf 9371972910223507357750) (lf 6644392003) (lf 6644392003)) (node (lf 14967070927) (lf 1130496976098770982) (lf 14967070927) (lf 14967070927)) (node (lf 3178785) (lf 891794095985967124) (lf 3178785) (lf 3178785)))) (node (node (node (lf 10000375941) (lf 3457381) (lf 792723701350400036) (lf 10000375941)) (node (lf 90068884478223274941366282) (lf 1035937872303685672) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 110514274869385) (lf 1035940071595622476) (lf 110514274869385) (lf 110514274869385)) (node (lf 61030076801067) (lf 630578716770140168) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 1433739) (lf 123151745089543) (lf 6980042832) (lf 1433739)) (node (lf 11879686289) (lf 8412634126500250615852) (lf 11879686289) (lf 11879686289)) (node (lf 12396644407632502259728) (lf 137997836812296) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 9224480056518695862450) (lf 999873891047030792) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12282159251) (lf 1008916274136809479) (lf 12282159251) (lf 12282159251)) (node (lf 9224227824150620029098) (lf 125358956118106) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 104576584825608357357961242) (lf 1130496975293464602) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1148555360443678942) (lf 7453376395475658784780) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 6509830169) (lf 9371846792941266337816) (lf 6509830169) (lf 6509830169)) (node (lf 55530505183301) (lf 9150539925943575281722) (lf 55530505183301) (lf 55530505183301)) (node (lf 15101313244) (lf 1130511270018580522) (lf 15101313244) (lf 15101313244)) (node (lf 3522861) (lf 792716004769005590) (lf 3522861) (lf 3522861)))) (node (node (node (lf 79790579942186610048679940) (lf 3342703) (lf 999900283486847014) (lf 79790579942186610048679940)) (node (lf 26941055082509) (lf 1026940568519524392) (lf 26941055082509) (lf 26941055082509)) (node (lf 113813212455107) (lf 1144030862041235540) (lf 113813212455107) (lf 113813212455107)) (node (lf 1941677) (lf 666607517547266056) (lf 1941677) (lf 1941677))) (node (node (lf 5435957257) (lf 1116987274916986924) (lf 5435957257) (lf 5435957257)) (node (lf 34638307680279) (lf 9371972904725949218860) (lf 34638307680279) (lf 34638307680279)) (node (lf 48933972369429) (lf 1130507969470382092) (lf 48933972369429) (lf 48933972369429)) (node (lf 2040055) (lf 666609717644263436) (lf 2040055) (lf 2040055))) (node (node (lf 101715094462613) (lf 1026937272601968724) (lf 101715094462613) (lf 101715094462613)) (node (lf 11732696719070564040734) (lf 139653412798566) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 6510321755) (lf 138000520839200) (lf 6510321755) (lf 6510321755)) (node (lf 3547567) (lf 7231817312605183361044) (lf 3547567) (lf 3547567))) (node (node (lf 1351717) (lf 9150593950447406153752) (lf 1351717) (lf 1351717)) (node (lf 117111478853765) (lf 8486421118188385828936) (lf 117111478853765) (lf 117111478853765)) (node (lf 57731139018789) (lf 138001461477438) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244351) (lf 84668301180954) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211601) (lf 891797395594592282) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 14630469672) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13893181639) (lf 9371954905720602493000) (lf 13893181639) (lf 13893181639)) (node (lf 108203214782563847118798886) (lf 1130514570432561222) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1400971) (lf 3473789) (lf 909834889216999492) (lf 1400971)) (node (lf 3288719403) (lf 123156845821996) (lf 3288719403) (lf 3288719403)) (node (lf 990904631520952460) (lf 1144039658134257764) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 15973843120) (lf 7231862342004387381256) (lf 15973843120) (lf 15973843120))) (node (node (lf 12013756563) (lf 17046790270) (lf 12013756563) (lf 12013756563)) (node (lf 105015642742935) (lf 12483117114) (lf 105015642742935) (lf 105015642742935)) (node (lf 16577519767) (lf 137998642053140) (lf 16577519767) (lf 16577519767)) (node (lf 1007707) (lf 101164465258508) (lf 1007707) (lf 1007707))) (node (node (lf 8043618172539877081226) (lf 139647305891946) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12685090993) (lf 8265096208204882935862) (lf 12685090993) (lf 12685090993)) (node (lf 12913153249393756454942) (lf 138001058660388) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3227927) (lf 738671708118220820) (lf 3227927) (lf 3227927)))) (node (node (node (lf 872488965) (lf 3162463) (lf 6979977248) (lf 872488965)) (node (lf 26940786647049) (lf 954865381221548072) (lf 26940786647049) (lf 26940786647049)) (node (lf 57729259986953) (lf 8265123241897275113548) (lf 57729259986953) (lf 57729259986953)) (node (lf 57731273498697) (lf 134705073340504) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 385035) (lf 83569997447179) (lf 891820484265033796) (lf 385035)) (node (lf 16040452267) (lf 9371783753541599313964) (lf 16040452267) (lf 16040452267)) (node (lf 13893198023) (lf 1130494775062216712) (lf 13893198023) (lf 13893198023)) (node (lf 2007251) (lf 7305793433487435923464) (lf 2007251) (lf 2007251))) (node (node (lf 84022336846697872777953286) (lf 1008908580441292858) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 32439015923739) (lf 126457528238156) (lf 32439015923739) (lf 32439015923739)) (node (lf 66526426767385) (lf 1130514567211335702) (lf 66526426767385) (lf 66526426767385)) (node (lf 1810621) (lf 747674510937079820) (lf 1810621) (lf 1810621))) (node (node (lf 4228112411) (lf 125354526933016) (lf 4228112411) (lf 4228112411)) (node (lf 15235326147) (lf 8043681238323460374586) (lf 15235326147) (lf 15235326147)) (node (lf 17114587343) (lf 1130507971215212582) (lf 17114587343) (lf 17114587343)) (node (lf 3178789) (lf 81370840432660) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221666949) (lf 3424615) (lf 90166933520420) (lf 13221666949)) (node (lf 6862972516324592599178) (lf 954875276826345512) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13490503816) (lf 8412724220483030745172) (lf 13490503816) (lf 13490503816)) (node (lf 109412288176133265261609002) (lf 7305541231908302716936) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 1695879) (lf 139646432772107) (lf 1695879) (lf 1695879)) (node (lf 1466419) (lf 9371864818334892130348) (lf 1466419) (lf 1466419)) (node (lf 6107586627) (lf 1130534357481406472) (lf 6107586627) (lf 6107586627)) (node (lf 2040053) (lf 6051198665889813790732) (lf 2040053) (lf 2040053))) (node (node (lf 18143619768341) (lf 1117002668079775816) (lf 18143619768341) (lf 18143619768341)) (node (lf 9224227823600260169882) (lf 139652607492186) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 122610379350171) (lf 1130511268944838682) (lf 122610379350171) (lf 122610379350171)) (node (lf 9408965512754617893054) (lf 76972793921548) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 2885984291) (lf 9150503878454858579992) (lf 2885984291) (lf 2885984291)) (node (lf 97926090784102505085681668) (lf 981886980462428218) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1843420) (lf 138000118513706) (lf 1843420) (lf 1843420)) (node (lf 3309873) (lf 891795196571336726) (lf 3309873) (lf 3309873)))) (node (node (node (lf 84122371432581) (lf 3424627) (lf 792726998811541546) (lf 84122371432581)) (node (lf 11068532859376786243596) (lf 1026943867054456872) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 927853687049044106) (lf 9371954915616207143002) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1957999) (lf 7305586267904576503816) (lf 1957999) (lf 1957999))) (node (node (lf 9731940489) (lf 13422878792) (lf 9731940489) (lf 9731940489)) (node (lf 11437260579116744491030) (lf 9372062976718496792620) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 102762974726248130400632900) (lf 1130525561656688652) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17114783927) (lf 675616916899020812) (lf 17114783927) (lf 17114783927))) (node (node (lf 84122707067016) (lf 1144030862913814612) (lf 84122707067016) (lf 84122707067016)) (node (lf 12819325087) (lf 7379535399074901999670) (lf 12819325087) (lf 12819325087)) (node (lf 6510321749) (lf 138002265882656) (lf 6510321749) (lf 6510321749)) (node (lf 3227913) (lf 738671705165398036) (lf 3227913) (lf 3227913))) (node (node (lf 10773348923200854310916) (lf 1143997876692402200) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125907840311429) (lf 8043735289215570313288) (lf 125907840311429) (lf 125907840311429)) (node (lf 107598678076773038304034852) (lf 16443179096) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3547567) (lf 828752501724708890) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335429) (lf 3342673) (lf 765703198936973344) (lf 1335429)) (node (lf 127005875298467) (lf 868392) (lf 127005875298467) (lf 127005875298467)) (node (lf 15503843527) (lf 9371972920119112007752) (lf 15503843527) (lf 15503843527)) (node (lf 127008828350631) (lf 1130534361642156102) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 5167489029) (lf 3383707) (lf 108864000032838) (lf 5167489029)) (node (lf 3154468903) (lf 136350985551916) (lf 3154468903) (lf 3154468903)) (node (lf 1062970472097415308) (lf 138001460928574) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1007735) (lf 828753600028393480) (lf 1007735) (lf 1007735))) (node (node (lf 5704425491) (lf 954863185889493046) (lf 5704425491) (lf 5704425491)) (node (lf 9076653869361651925142) (lf 116561655005256) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135254024700054) (lf 1130534358286712852) (lf 135254024700054) (lf 135254024700054)) (node (lf 2056379) (lf 909804095509102604) (lf 2056379) (lf 2056379))) (node (node (lf 1812111373) (lf 954846689523728408) (lf 1812111373) (lf 1812111373)) (node (lf 12752191664) (lf 8265123229802647207990) (lf 12752191664) (lf 12752191664)) (node (lf 15101321435) (lf 1130514568150859812) (lf 15101321435) (lf 15101321435)) (node (lf 3490073) (lf 747678908983590932) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2483134469) (lf 3342687) (lf 828753601907441700) (lf 2483134469)) (node (lf 1400875) (lf 1035930175722176552) (lf 1400875) (lf 1400875)) (node (lf 57730333745221) (lf 8412724216084984234060) (lf 57730333745221) (lf 57730333745221)) (node (lf 57731273269289) (lf 16845176920) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 647215) (lf 100064886702120) (lf 107759119564868) (lf 647215)) (node (lf 1450033) (lf 8412616112101741101100) (lf 1450033) (lf 1450033)) (node (lf 16040714439) (lf 138001058430984) (lf 16040714439) (lf 16040714439)) (node (lf 2023635) (lf 891787498379329544) (lf 2023635) (lf 2023635))) (node (node (lf 10256632915856606773254) (lf 102261695397895) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11585104749883086422042) (lf 119860995244116) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 103972048137830297449857048) (lf 134700241584150) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 69826975096895) (lf 792710506137124876) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 6375858207) (lf 139648178307096) (lf 6375858207) (lf 6375858207)) (node (lf 14161633475) (lf 900822187169611834) (lf 14161633475) (lf 14161633475)) (node (lf 53332690018385) (lf 137999850078246) (lf 53332690018385) (lf 53332690018385)) (node (lf 3227943) (lf 828747003898052630) (lf 3227943) (lf 3227943)))) (node (node (node (lf 319495) (lf 3359083) (lf 792724799788285990) (lf 319495)) (node (lf 837765199679471754) (lf 112157300195368) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 50032947060803) (lf 9371954912317672259668) (lf 50032947060803) (lf 50032947060803)) (node (lf 7315742821) (lf 5682263782215928414216) (lf 7315742821) (lf 7315742821))) (node (node (lf 7600842271574581133446) (lf 837764098019508268) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12550856883) (lf 8265123224305089069100) (lf 12550856883) (lf 12550856883)) (node (lf 14295916739) (lf 1130484879725854732) (lf 14295916739) (lf 14295916739)) (node (lf 8523817079) (lf 828743704692031500) (lf 8523817079) (lf 8523817079))) (node (node (lf 48930482233367) (lf 1008918476045942860) (lf 48930482233367) (lf 48930482233367)) (node (lf 1564735) (lf 136354475212896) (lf 1564735) (lf 1564735)) (node (lf 122610245066907) (lf 137999044771866) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227907) (lf 828744804740546580) (lf 3227907) (lf 3227907))) (node (node (lf 12013838499) (lf 8486457120597125791768) (lf 12013838499) (lf 12013838499)) (node (lf 117111478853827) (lf 1026922976736215098) (lf 117111478853827) (lf 117111478853827)) (node (lf 7181492323) (lf 1130534359763107882) (lf 7181492323) (lf 7181492323)) (node (lf 3522871) (lf 747682203089240090) (lf 3522871) (lf 3522871)))) (node (node (node (lf 684626317392527492) (lf 3408249) (lf 101166479114282) (lf 684626317392527492)) (node (lf 95119232770189) (lf 125351439925288) (lf 95119232770189) (lf 95119232770189)) (node (lf 1679437) (lf 1144034160576118874) (lf 1679437) (lf 1679437)) (node (lf 69826438291503) (lf 693629116385280008) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1204243) (lf 14228217940) (lf 1204243) (lf 1204243)) (node (lf 105015777091763) (lf 116560447045686) (lf 105015777091763) (lf 105015777091763)) (node (lf 121510330671253) (lf 1130485979774369812) (lf 121510330671253) (lf 121510330671253)) (node (lf 2039929) (lf 6272586616372495335436) (lf 2039929) (lf 2039929))) (node (node (lf 101165338624136) (lf 1117012563684425818) (lf 101165338624136) (lf 101165338624136)) (node (lf 17114325175) (lf 837769593363054646) (lf 17114325175) (lf 17114325175)) (node (lf 761941) (lf 16845045792) (lf 761941) (lf 761941)) (node (lf 3178765) (lf 855765297221861396) (lf 3178765) (lf 3178765))) (node (node (lf 125355869642914) (lf 918828887084204072) (lf 125355869642914) (lf 125355869642914)) (node (lf 8412634141899923931268) (lf 954873079279550536) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1099008066820260036) (lf 1130512370872401982) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3162439) (lf 6494019610548032061466) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 548869) (lf 3342663) (lf 765696604954247194) (lf 548869)) (node (lf 1368103) (lf 1035922479140667432) (lf 1368103) (lf 1368103)) (node (lf 12027628456416746422278) (lf 8486484168583169130568) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1892455) (lf 138001460822078) (lf 1892455) (lf 1892455))) (node (node (lf 1138699) (lf 3539321) (lf 93465468403754) (lf 1138699)) (node (lf 6936768500368374268044) (lf 139646433312808) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 59928551661581) (lf 1035951066711900256) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040911023) (lf 101164196823048) (lf 16040911023) (lf 16040911023))) (node (node (lf 10134659219) (lf 15301927012) (lf 10134659219) (lf 10134659219)) (node (lf 135802505339063) (lf 12214681654) (lf 135802505339063) (lf 135802505339063)) (node (lf 1098999269653250196) (lf 1103473178103300116) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16712122612) (lf 7305604284502109274124) (lf 16712122612) (lf 16712122612))) (node (node (lf 85232590957989897410068490) (lf 1117015862219309152) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 140200551866551) (lf 8486403093894271664182) (lf 140200551866551) (lf 140200551866551)) (node (lf 15101305045) (lf 138004682096672) (lf 15101305045) (lf 15101305045)) (node (lf 3211535) (lf 81370840039444) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1204363) (lf 3227993) (lf 101166478606368) (lf 1204363)) (node (lf 8486322024707295297670) (lf 981884780365135912) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729259987013) (lf 1144024264971468872) (lf 57729259987013) (lf 57729259987013)) (node (lf 1108016365720846534) (lf 1130534361910591562) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 918813498284261508) (lf 100064886702087) (lf 12348883032) (lf 918813498284261508)) (node (lf 7449600047) (lf 8264961094718503436332) (lf 7449600047) (lf 7449600047)) (node (lf 7449747535) (lf 1130480481410842632) (lf 7449747535) (lf 7449747535)) (node (lf 1007699) (lf 828759097586614280) (lf 1007699) (lf 1007699))) (node (node (lf 83572884127876) (lf 1116992772475125814) (lf 83572884127876) (lf 83572884127876)) (node (lf 16711622839) (lf 13422641224) (lf 16711622839) (lf 16711622839)) (node (lf 53332287332377) (lf 1130494776001740822) (lf 53332287332377) (lf 53332287332377)) (node (lf 2056413) (lf 828752500785184780) (lf 2056413) (lf 2056413))) (node (node (lf 1279072873855746060) (lf 100065759117336) (lf 1279072873855746060) (lf 1279072873855746060)) (node (lf 5033746499) (lf 9150593966940080570422) (lf 5033746499) (lf 5033746499)) (node (lf 15101321375) (lf 134701181108260) (lf 15101321375) (lf 15101321375)) (node (lf 3440925) (lf 101165002588180) (lf 3440925) (lf 3440925)))) (node (node (node (lf 10000343173) (lf 3375461) (lf 765702103586127908) (lf 10000343173)) (node (lf 58827831894059) (lf 981894675969933352) (lf 58827831894059) (lf 58827831894059)) (node (lf 57729796874249) (lf 1026932872340865100) (lf 57729796874249) (lf 57729796874249)) (node (lf 13282128667113555558440) (lf 138004682096744) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1433745) (lf 116557292929064) (lf 1071965570348154950) (lf 1433745)) (node (lf 1369121227708629008) (lf 7822338316140471222316) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 101553310987325458780586000) (lf 1130514566271811592) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1859795) (lf 74773770665992) (lf 1859795) (lf 1859795))) (node (node (lf 12282175639) (lf 954873077803057159) (lf 12282175639) (lf 12282175639)) (node (lf 105015911276699) (lf 136353669906516) (lf 105015911276699) (lf 105015911276699)) (node (lf 52232909840411) (lf 1130493676758532122) (lf 52232909840411) (lf 52232909840411)) (node (lf 140204310388959) (lf 101164465651724) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 14966579351) (lf 8412616101106624823320) (lf 14966579351) (lf 14966579351)) (node (lf 55530505150531) (lf 9371864826031473524794) (lf 55530505150531) (lf 55530505150531)) (node (lf 12986944728738600517664) (lf 1130500274902138922) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3244331) (lf 828753600967917590) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1630343) (lf 3260783) (lf 909828290939273254) (lf 1630343)) (node (lf 24741897609229) (lf 1117009263874179112) (lf 24741897609229) (lf 24741897609229)) (node (lf 99740291179273090748661770) (lf 9150621005030519259220) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315497005) (lf 828743704423596040) (lf 7315497005) (lf 7315497005))) (node (node (lf 5435957261) (lf 1008900883859898412) (lf 5435957261) (lf 5435957261)) (node (lf 837769598262853778) (lf 9371954890327439704108) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14698569923) (lf 1130494775330652172) (lf 14698569923) (lf 14698569923)) (node (lf 7986798647) (lf 666609716033650700) (lf 7986798647) (lf 7986798647))) (node (node (lf 48930482233353) (lf 1008922873824018516) (lf 48930482233353) (lf 48930482233353)) (node (lf 69823216672815) (lf 139653278580836) (lf 69823216672815) (lf 69823216672815)) (node (lf 9224362949183415074970) (lf 137999715434528) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3350935) (lf 6272586620770541846548) (lf 3350935) (lf 3350935))) (node (node (lf 12013887651) (lf 8412724187497681911832) (lf 12013887651) (lf 12013887651)) (node (lf 117111747322053) (lf 8043699260418551283784) (lf 117111747322053) (lf 117111747322053)) (node (lf 15504007331) (lf 1130525564072607792) (lf 15504007331) (lf 15504007331)) (node (lf 3506491) (lf 891797393312579610) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 286739) (lf 3457357) (lf 101165405175834) (lf 286739)) (node (lf 56628540153895) (lf 13422362664) (lf 56628540153895) (lf 56628540153895)) (node (lf 12027736546106338197510) (lf 8486511190180933402696) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 57731273252903) (lf 1130525565414785092) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 614411) (lf 3391869) (lf 96764003221552) (lf 614411)) (node (lf 8707709974640019669132) (lf 112161729380396) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 112713566560397) (lf 9372063005305799114848) (lf 112713566560397) (lf 112713566560397)) (node (lf 1144045712428351662) (lf 6125057697579801018376) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 10403111059) (lf 1106026) (lf 10403111059) (lf 10403111059)) (node (lf 105015642841255) (lf 119859250413626) (lf 105015642841255) (lf 105015642841255)) (node (lf 16577716423) (lf 1130507970007253012) (lf 16577716423) (lf 16577716423)) (node (lf 2056315) (lf 738667307118886924) (lf 2056315) (lf 2056315))) (node (node (lf 981871590588432522) (lf 1117019160754192486) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 12819341497) (lf 8412634131997808754742) (lf 12819341497) (lf 12819341497)) (node (lf 1826911) (lf 1130496975964553252) (lf 1826911) (lf 1826911)) (node (lf 3326223) (lf 7231862348601457147924) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1597603) (lf 3440987) (lf 12348882976) (lf 1597603)) (node (lf 26940786663433) (lf 1116992771199516712) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535120453641) (lf 8412670172889455689804) (lf 44535120453641) (lf 44535120453641)) (node (lf 1108016365720617126) (lf 16442523728) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 253969) (lf 1008889885857349639) (lf 104460584615998) (lf 253969)) (node (lf 16040468655) (lf 8043618180232095678508) (lf 16040468655) (lf 16040468655)) (node (lf 6375989319) (lf 137997836353544) (lf 6375989319) (lf 6375989319)) (node (lf 2023669) (lf 101164197216264) (lf 2023669) (lf 2023669))) (node (node (lf 116558232961156) (lf 954865384912748602) (lf 116558232961156) (lf 116558232961156)) (node (lf 1531963) (lf 119860458373196) (lf 1531963) (lf 1531963)) (node (lf 66526963769417) (lf 1130507970141470742) (lf 66526963769417) (lf 66526963769417)) (node (lf 2007229) (lf 6272640659568023879692) (lf 2007229) (lf 2007229))) (node (node (lf 4228128799) (lf 116558433779736) (lf 4228128799) (lf 4228128799)) (node (lf 13356277955) (lf 9371981917422762115126) (lf 13356277955) (lf 13356277955)) (node (lf 17114587355) (lf 1130500274633703462) (lf 17114587355) (lf 17114587355)) (node (lf 3244321) (lf 891794097059708948) (lf 3244321) (lf 3244321)))) (node (node (node (lf 11074117765) (lf 3506533) (lf 101166076330020) (lf 11074117765)) (node (lf 90068884532267570048622602) (lf 109958276907048) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 13490503876) (lf 1144026463994724428) (lf 13490503876) (lf 13490503876)) (node (lf 61030076604459) (lf 6124949611188743929864) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1695883) (lf 126452897726504) (lf 130849266532432) (lf 1695883)) (node (lf 1450157) (lf 8486421102795223040044) (lf 1450157) (lf 1450157)) (node (lf 12396644407632368042000) (lf 1130525561388253192) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 991349) (lf 5534689831825006821388) (lf 991349) (lf 991349))) (node (node (lf 12282224791) (lf 1008916274136809483) (lf 12282224791) (lf 12282224791)) (node (lf 9224227824150620029082) (lf 126458467762266) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 104576584825608357357895706) (lf 1130500273828397082) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1148555360443678910) (lf 891789699013197836) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 10625756950164884619280) (lf 8265060162915189489688) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 55531042054213) (lf 8265123232001670463546) (lf 55531042054213) (lf 55531042054213)) (node (lf 15101313244) (lf 1130512369530224682) (lf 15101313244) (lf 15101313244)) (node (lf 3178801) (lf 101165136805910) (lf 3178801) (lf 3178801)))) (node (node (node (lf 79791760533807327459983364) (lf 3482023) (lf 101166210678822) (lf 79791760533807327459983364)) (node (lf 11068532859376786292772) (lf 1035947767908483112) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 120410416455883) (lf 9372062998708729348180) (lf 120410416455883) (lf 120410416455883)) (node (lf 15906676941) (lf 666607518621007880) (lf 15906676941) (lf 15906676941))) (node (node (lf 3288604689) (lf 1144008872681259052) (lf 3288604689) (lf 3288604689)) (node (lf 34638307581975) (lf 1035922479409578028) (lf 34638307581975) (lf 34638307581975)) (node (lf 46734814781461) (lf 1130512367516958732) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130743) (lf 8781316788803793485836) (lf 16712130743) (lf 16712130743))) (node (node (lf 101715094462601) (lf 116557561544788) (lf 101715094462601) (lf 101715094462601)) (node (lf 96114251522628260181950494) (lf 16643981418) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 6241869909) (lf 16845832224) (lf 6241869909) (lf 6241869909)) (node (lf 3383707) (lf 7453178241490100633620) (lf 3383707) (lf 3383707))) (node (node (lf 55528357437477) (lf 9371954879332323426328) (lf 55528357437477) (lf 55528357437477)) (node (lf 125907571875973) (lf 918844282260521032) (lf 125907571875973) (lf 125907571875973)) (node (lf 107598678076773038304280644) (lf 138001998348358) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3277119) (lf 84669374922778) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 1106053) (lf 3244369) (lf 84669375381530) (lf 1106053)) (node (lf 88859811120682653817520134) (lf 15033172008) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 127007486189767) (lf 8486529204579442917448) (lf 127007486189767) (lf 127007486189767)) (node (lf 108203214755541699262988326) (lf 138001997496390) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1663115) (lf 3506557) (lf 107764488208452) (lf 1663115)) (node (lf 3288719399) (lf 125355869110316) (lf 3288719399) (lf 3288719399)) (node (lf 1062962225558880396) (lf 1144040757645885542) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 15973843120) (lf 738665111585325064) (lf 15973843120) (lf 15973843120))) (node (node (lf 14161240211) (lf 837769595577647158) (lf 14161240211) (lf 14161240211)) (node (lf 135801968320663) (lf 136351925076026) (lf 135801968320663) (lf 135801968320663)) (node (lf 135254830104774) (lf 1130525562193559572) (lf 135254830104774) (lf 135254830104774)) (node (lf 1007675) (lf 855760899175350284) (lf 1007675) (lf 1007675))) (node (node (lf 2214813717) (lf 1144050654123114616) (lf 2214813717) (lf 2214813717)) (node (lf 104466222612656) (lf 8412670160794827784246) (lf 104466222612656) (lf 104466222612656)) (node (lf 105785658228184424664121374) (lf 1130507971080994852) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3277079) (lf 738671708655091732) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1409359877) (lf 3244383) (lf 6980042784) (lf 1409359877)) (node (lf 57727649128485) (lf 981886979388424232) (lf 57727649128485) (lf 57727649128485)) (node (lf 48933703852101) (lf 8412697194487219961932) (lf 48933703852101) (lf 48933703852101)) (node (lf 57731273498665) (lf 138003608223832) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 647179) (lf 94567328481320) (lf 891820485338775620) (lf 647179)) (node (lf 12819226791) (lf 7527172396562072010796) (lf 12819226791) (lf 12819226791)) (node (lf 14966972619) (lf 1130496974085505032) (lf 14966972619) (lf 14966972619)) (node (lf 2007219) (lf 882780299124572168) (lf 2007219) (lf 2007219))) (node (node (lf 10256524826167014998022) (lf 1026922976333217799) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 11585104751532957909034) (lf 13691076684) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 12691792317210304249880) (lf 137998776270870) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 1126034063100707004) (lf 828755799320117260) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 6375596059) (lf 126454038577176) (lf 6375596059) (lf 6375596059)) (node (lf 13624729795) (lf 8265042167208377647162) (lf 13624729795) (lf 13624729795)) (node (lf 17114587295) (lf 1130512369261789222) (lf 17114587295) (lf 17114587295)) (node (lf 3227941) (lf 81370840498196) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221798021) (lf 3457383) (lf 828755801064947750) (lf 13221798021)) (node (lf 783720904639398026) (lf 1008918473160097832) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 13490487432) (lf 8486511196778003169364) (lf 13490487432) (lf 13490487432)) (node (lf 109412288176133265261412394) (lf 7453115184498247565320) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1433759) (lf 11543863340) (lf 1433759) (lf 1433759)) (node (lf 3959873587) (lf 8265096202707324796972) (lf 3959873587) (lf 3959873587)) (node (lf 6107586579) (lf 666609718516678668) (lf 6107586579) (lf 6107586579)) (node (lf 2007269) (lf 6124985642184786214924) (lf 2007269) (lf 2007269))) (node (node (lf 13745439023113) (lf 1144024265844047944) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548475) (lf 125359358771296) (lf 1548475) (lf 1548475)) (node (lf 121510733439131) (lf 1130512368456482842) (lf 121510733439131) (lf 121510733439131)) (node (lf 3162371) (lf 76972793987084) (lf 3162371) (lf 3162371))) (node (node (lf 2886000675) (lf 8043735262827291246616) (lf 2886000675) (lf 2886000675)) (node (lf 97926681079912863791333380) (lf 9371927876426256826426) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1859683) (lf 1130525563669954602) (lf 1859683) (lf 1859683)) (node (lf 3326257) (lf 82470352060438) (lf 3326257) (lf 3326257)))) (node (node (node (lf 110510650499205) (lf 3473779) (lf 792726999885283370) (lf 110510650499205)) (node (lf 97318390292645) (lf 1035951066443415592) (lf 97318390292645) (lf 97318390292645)) (node (lf 981897982156300426) (lf 1026940568922259546) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 69826438324327) (lf 675614716802023432) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 11879456909) (lf 13422911560) (lf 11879456909) (lf 11879456909)) (node (lf 11437512784544503578662) (lf 102266795671606) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 102762974726248130400632852) (lf 134699570495500) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023655) (lf 693631310576697356) (lf 2023655) (lf 2023655))) (node (node (lf 101165338640532) (lf 1008926172627337306) (lf 101165338640532) (lf 101165338640532)) (node (lf 17114325179) (lf 7527109351664846848054) (lf 17114325179) (lf 17114325179)) (node (lf 6510321741) (lf 16442327072) (lf 6510321741) (lf 6510321741)) (node (lf 3260681) (lf 747678904554356756) (lf 3260681) (lf 3260681))) (node (node (lf 125905692565667) (lf 11543085096) (lf 125905692565667) (lf 125905692565667)) (node (lf 125908377182341) (lf 8265096218100487585864) (lf 125908377182341) (lf 125908377182341)) (node (lf 130307497681061) (lf 138003608961118) (lf 130307497681061) (lf 130307497681061)) (node (lf 3178821) (lf 6272640667264605274138) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1597573) (lf 3391829) (lf 792724797103849504) (lf 1597573)) (node (lf 819750800901554310) (lf 16643981352) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8486430125394151096454) (lf 1035937872572366920) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 135805726941383) (lf 138002265931850) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 5167751181) (lf 3408255) (lf 1071965575314260038) (lf 5167751181)) (node (lf 4228243499) (lf 139649520484396) (lf 4228243499) (lf 4228243499)) (node (lf 1695823) (lf 138001997799494) (lf 1695823) (lf 1695823)) (node (lf 974947) (lf 747672310840082440) (lf 974947) (lf 974947))) (node (node (lf 5704458261) (lf 981884783653765174) (lf 5704458261) (lf 5704458261)) (node (lf 9076626847213796245654) (lf 119860189937736) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135254830006422) (lf 1130488178931875862) (lf 135254830006422) (lf 135254830006422)) (node (lf 1007725) (lf 76971182915596) (lf 1007725) (lf 1007725))) (node (node (lf 2214764557) (lf 1008889885857480728) (lf 2214764557) (lf 2214764557)) (node (lf 12617973936) (lf 981884781439172662) (lf 12617973936) (lf 12617973936)) (node (lf 140202833862875) (lf 134701180911652) (lf 140202833862875) (lf 140202833862875)) (node (lf 3195163) (lf 765693306419363860) (lf 3195163) (lf 3195163)))) (node (node (node (lf 4630618117) (lf 3408225) (lf 747687704002871332) (lf 4630618117)) (node (lf 58827026571307) (lf 102261695397928) (lf 58827026571307) (lf 58827026571307)) (node (lf 48933166948361) (lf 8486511192379956658252) (lf 48933166948361) (lf 48933166948361)) (node (lf 66527500738633) (lf 138004682096728) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 81605370723245044590002182) (lf 102258474024967) (lf 909835983359918150) (lf 81605370723245044590002182)) (node (lf 11215841098488869093392) (lf 8486403088396713525292) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16040845519) (lf 1130507969201946632) (lf 16040845519) (lf 16040845519)) (node (lf 2023603) (lf 891787498916200456) (lf 2023603) (lf 2023603))) (node (node (lf 100615582834835) (lf 102263910383674) (lf 100615582834835) (lf 100615582834835)) (node (lf 105016045559979) (lf 123159530176596) (lf 105016045559979) (lf 105016045559979)) (node (lf 1794139) (lf 137998776467478) (lf 1794139) (lf 1794139)) (node (lf 69826438225983) (lf 792710507210866700) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10671579287) (lf 7379517368183718068248) (lf 10671579287) (lf 10671579287)) (node (lf 15235375299) (lf 9150485882748046737466) (lf 15235375299) (lf 15235375299)) (node (lf 53332690018337) (lf 1130525563401519142) (lf 53332690018337) (lf 53332690018337)) (node (lf 3260711) (lf 693636812966674454) (lf 3260711) (lf 3260711)))) (node (node (node (lf 581639) (lf 3391851) (lf 792724800862027814) (lf 581639)) (node (lf 1417261) (lf 1008922871206674472) (lf 1417261) (lf 1417261)) (node (lf 58829979623499) (lf 8486529211176512684116) (lf 58829979623499) (lf 58829979623499)) (node (lf 7315742797) (lf 666607513789169672) (lf 7315742797) (lf 7315742797))) (node (node (lf 1187857) (lf 900814488306286599) (lf 1187857) (lf 1187857)) (node (lf 12282388643) (lf 981879283881033772) (lf 12282388643) (lf 12282388643)) (node (lf 14295916691) (lf 1130485979237498892) (lf 14295916691) (lf 14295916691)) (node (lf 8121147495) (lf 7010429357724455305228) (lf 8121147495) (lf 8121147495))) (node (node (lf 48929945346057) (lf 112159515033676) (lf 48929945346057) (lf 48929945346057)) (node (lf 34638576148527) (lf 139653010145376) (lf 34638576148527) (lf 34638576148527)) (node (lf 122610245001371) (lf 1130525562596212762) (lf 122610245001371) (lf 122610245001371)) (node (lf 3252619) (lf 675621313871790100) (lf 3252619) (lf 3252619))) (node (node (lf 15235063971) (lf 9150539907251877609496) (lf 15235063971) (lf 15235063971)) (node (lf 125907571876035) (lf 9371981919621785370682) (lf 125907571876035) (lf 125907571876035)) (node (lf 15504023779) (lf 1130507971886301232) (lf 15504023779) (lf 15504023779)) (node (lf 3359035) (lf 765696601867157530) (lf 3359035) (lf 3359035)))) (node (node (node (lf 7379382255801213173892) (lf 3424633) (lf 7453367404769078444074) (lf 7379382255801213173892)) (node (lf 103915460059277) (lf 1117018059967332392) (lf 103915460059277) (lf 103915460059277)) (node (lf 44535388921925) (lf 8486529217773582450784) (lf 44535388921925) (lf 44535388921925)) (node (lf 13503516619794991923246) (lf 738665108095631368) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1543675923) (lf 14630871130) (lf 1543675923) (lf 1543675923)) (node (lf 101717107957927) (lf 119858981978166) (lf 101717107957927) (lf 101717107957927)) (node (lf 1098999269653364932) (lf 1103466581033435156) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 13872496543863466164312) (lf 6493947545257412608012) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1269787) (lf 1144034161180262490) (lf 1269787) (lf 1269787)) (node (lf 17114325167) (lf 7822320307239519846454) (lf 17114325167) (lf 17114325167)) (node (lf 761933) (lf 134705073340448) (lf 761933) (lf 761933)) (node (lf 3195149) (lf 882786895388737556) (lf 3195149) (lf 3195149))) (node (node (lf 1026915284114751620) (lf 954857684640038952) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8412670170696942895236) (lf 9150539933640156676168) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1099008066820260004) (lf 1130514569895690302) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3211591) (lf 828755800259641370) (lf 3211591) (lf 3211591)))))))
set_option maxRecDepth 524288 in
private def p39833 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c6c38e926ca4df024c38d871d006e343c936c109032549ae16b83630671226e44e889b22b549a66a6864f1ab1499e87b8caca4cb12fc2dc523b895e12ac91d52638c461482930c7190e3a0714182838ca4bf03d48f551b7821246da92ec1d903f5463e06280cb231d492e925925d19ba065c671525d833e0664680525b857a4966392869aa4af018c0e2830502a14616030816f060a461403e5235a46a347c0d58d20a4ab02fc8e287c4a4a703d403e52518e3637448968dce8eb3017414d80bf0f0a1d64927c7cf0589478604a82b30e3a096412f91e0a49b21e43de524b99ca340c0ce8d44a49305bc03e5247832e342a922c7af248721e43ba52418e36331c8968cc4a47f016c09b523d8e3612b4258923b9b7244b46db51f980b647e23efc89d0fbd48e638d912d1c2d48de07780eb195d48d60d681b31a891f463e287d1058148ce6dc86111c291dfe445877ea4630ba48cc50f18e3635246ac8611225a355a3b7c6ad0e4643c443847458ede1d12917c6cf0ede456a916ce170a2238b28d5c6ad2356211a915c88b0f8947f68fe87bca453017490c52278f0a22243be522580a202a28f5c09123d5488e25684b11c291d9e40380bf0ece1e3a3b1c7b90f821d643b18771100a47d2910c789017d1d7e05f87850f121d643af8771100247d68fa8070a43f02fc2048789243b21e4400521b83a2097290cc1d70429485e3089215874e103a909c61108114846015825ca41f1c6c25684b11bc644b46f051978126465a906d12d1c31482e6ab912d1ab1482603680030269481e39286968fa3222c3e85205808e01f2901c1991ad547fe8ff80bea3f747ec05f520190f21e528ffc79523fb21e43c451fb8f16445c09a51f9817e1e243af879502791f563b187d4a3ef06cc0db8d3aa3eb001c20451f3811602346a651f18cee2a628f7c091231d47b64448790a3d7011405251e98c9e151c53851bd80b646f28f3c05b007203a40ad91e580da464605f91910ee1478e15b80650606087a3d1c8690f4536666cc8cb30852366a8ecc2e923b1478614b805d232946b68d687b8a3bf06cc09a51dd856e0c7a8edc7590f2204da8ecc2bf2246084a8ebc8890f714756030807ca3a7222c3cf51d18522473e0ed825ca39b22243fe51cb8946017c0db91c9817e1e243af8801080d471e05f879f238b222c3c3517d8e5245f28e1c0bf238346443d64d1d9a3a06640488cfaa37f1ca438e8719071a0ab41cf51898d8a1ae40318065063e46228dec101237702fc3c491b98ebe1e5409b51b7838245ca8dac04f014946ce3cb88690f7d46c609a806d235f1e448d6c8890ee146ae44e8870a3531c74102c0950409443e04b910ea34f1d8c3e051a5a25a14828d1c04500f9468644f885f9122217a8cfc7c1017e1d8c3c651978e3a1c6c8cb4205856609620fec1fd003a08128cec71d0e36466e0498190a333075c1095197821e06528cac2bf232702fc3e7919191121e1268ec1970332347467d918f809a02928c6c71b095e12ac8c5ce1d225a389a8c4c71d0e320344069838ca30f45fc6d551858e3a1c648c1c0c5018e0e328c0c065056e45fe0ec821e81070184041517d81f20e7a8bdd0e10dfd45e600f9177805e07ea8bac6e30e861dbe44d876f111b223439151738e3a1c6c8b8c093032945be3928692a1c71b74871516d8d861ae420f84bb0a3545ae341874ea2d31bec192814705be0c723eec6d907ce162c27f476d8eda1f728b3c1e303ca1b323b5c76b110945662bc9158a2cb051c18f5163830a06828adc6dd22b5458637d8706a2bf4444018515d8dca1d128adc7110e891c0e3678702a2b307342e3487590ea1ab23d3c7a710432204410479d8ed61e728abc05303fd45561c98698905720cc42287e68fb7227441547078daa1c1a3b4c7690fb60be28a9c54d0d5a20bc4408874a2a31c741a7835105c6095a8a7d14b0d99453616982cb01b9452e015802d0bd145260f482b504ad451e1598254a28b0ac412b51438b1619bc1f88492a283134c26b83d5002a1fdc4448756a27f171443f8881108144f636b85fd0e6213fa89dc01b005a0fea89cc1dd03b6448289bc34f224244d604a81db0566095a13dc1db04f60952899c377069d44c62888509023144be03080f900f9147e1db851ea25b025c25a83b708f544ae0838126a25329546198641185d449e8938ec5085a3afa893cec11d8e10c475e51258582448e3dc88890f9d0d4e38e835906a5448638e83528fd722243f5511f8e320d6c39b4ec1888610ac760511d80ce1bdc20f511b826e4466401911790d21e5a88ac0cf01aa00c2889c72310962204449511183ba077c366510f896e11ea886c6ed0e0d442e349869b055e442625f80dca20f162424c51058d761b1c28d51038942132a41ac889106944062c4849c8e1b1b5438650ff80c203e404050fd8ffa43ee44488128a3f025c25a84728a33147c35e8518a1f31c9c2ea50f7998e151c66750f58dc214cc38150f38e4620ac878c89d111943be15a8258a1db1b3c38085f121d721f4424c891109143a639187cb10de2252873c5890e6d435631190d4a1cb15b42a650e38e021d0c870c87b21bf227444d50dd822e063a86dc6c70d7a18b431382b9043d436636786450a5e1c1286bc6cf0dc21c0a26fc4dd09be00c286ac1e10562089a37fc6cf0dfd) (ReplayFast.packedGroup 6 0x34a414f8d2101d206a402c808d017e1e3441d886b0f1221e4400878511121dc40bf817301b2035c06880cb0e3627ac8fa8d410c9e34d423d802f246e4a3e3038220a3eb036406b80590e321a3c31186071a6634fc21a91f493d7465c0e18d3b25ae070469786791a4e4afc694829f1a4203a40d48059011a02fc3c6883b10d61e14444881301ae03444f58d2503b2088430392371a82188c69f8d331a6e10d4937c5c1099948de39f868093d7465c4f5521b88f600b40c949eb847234fa33cd19701961c6c38e867913d64b6496d8cde9463035c065871d2332084c90d8d2893d70704941467980d228c433c80e9246e35b233cca31251e05fc0b981c30352036406b805913d608bc1158d6d1b2219e443492ea93d74a3c8cb81a901961c6c38e926f0546340c949815b13d54b7606b80cb0e3a466410991b1a43635aa681c059241220ec3e08213001e00148d84a31a51e070c0d480d70196016438e92dd24de0a8c6818a311b02056c904883b0f82466410992e7a436375a904c0590ef21e649044d03a5ba49bc151928f0352035c02c80e901c2339493992cb1a0635ac0ab80ff233246cc09a4a31a5ba49bc151928f0352036406b80590e3228c4434878b0f7e084c10c800b0c0e02fc34792a989664632518d2dd24de4a3c8cb81c10d8a1ae410383230e324aa497592e7146147f68fe8218a5cf4a3c8cb81c10d8a1ae410383230386036406b87270d821c6439f85911b0e1a3c6c2862d1af21744223841917054aa696e928f232e070436286b9040e0c8c38d8a26a4df4a3c0e081a900b249bc6b880e902b64aa403652dd81ae08ac11992dd251e05fc0b981c30352036402c92e70cf221a49758d84a5db35d48968d72a5d71e5c0d492e980b2056c09d52e79b524b9695d8ddaa5c721a43f752e19ad64aec6b352dd81d2361295ac1a90196016438d871d02b64ad409a528f83824b74177928f25bf08cc70351c1817e47040e752dd83821ca41cd919725b2337c065871b0e3a4b6e0c991971a4204240cf8cfca5b3465c0e18d3b25ae070469782a31a4203a40d4805901ae4b6405f878511121dc49398cfd006e0584036822b230a349296cc08d011234a49658cdea5af1c6c25584af1a6a44b4699528f83820164177926f1ae203a40ad806d0ee222243c88d0ea4e34a3c12e4d0f838235c40ad81a900b249c468780ff026d49c60659270a5ab377c1778d2a8cf30a740eb808d0e321e2c3df80bf0436181c33c868f231a390a93cc7190e3a0ab493c51c5802a02fc8e2875a8f9320ec3e44d918e3a36446e391cf812a473a969c2af0d1d4aee0ed92baa5a311ec6f147fb90f21fea967c10724ad4b363f98806a597024438e827904b1489e91380bea593013c13e92c783b607ea962c787017d43ee05f84cd21f61e12961c2af0d254b060748d68a57f025445a52bd8332461467552bb8e3a025413b825aa527055c94951e3859e0a326bec1d923c534e66be8d38a57335a495bc19919cd4ace0cc8cdea55b040409a529d8666092a94bc06525354a3e0158192a4db023412552638d9e4a5a8dbc68522dd27d6154825c916b1c749564173a52222d41938069064a465c36286b902e646dc18e48b5864e465c049871b0e3a22d4947816102b649b467e49eba4da340a4f1d2630d1d22d619392b3038607040d480d9232e1c6c38c89f513c64a7445a89eb1a7522d638e832701261c6c45a92b581fa064a45ac0e90e36278c45a871d13821c644fa8059064e024c94882e9026a1e443cb888910d21eb43c581cf0b22064c702802d06ca11ec05f8e23094238b294ec71b13c61c644fa8d8113d7164494e89eaa567467419352b1913e1f8644887e0a5270584690528fa32e34840ab8d01a4e6340a193d259064e340494887270e361b1435c87190d864a4c030804701f2020403e817102d60c741bd928f1abe147420a9294a52732b493e92910d8a1ae49498d1f063a0c946a2815b13714abe16781faa5270c9c68092a1020e28749578d4904564a4a957d29106123542955c7f30f054aa63b888890f2204ea949cd47236b014c0934327a5220c9c1928d50a30b024407b828323690c9e9488a1d1aa20c9c4dc8b6f230a4a4c6b05185a55632b46a8811b230a4aa2956c1e105620972954c729255244bc1cd52ab937205846a252a982361c9c35886c300ae14144dc811f1689064638d871d01264aa40e18190a553465c94652a78556087a952c70125471c8c43e8891111d4a6635c86c30a2d35f66be8d2102ce32aa6bec15f02ba32ba69ccd391afa056c6665291960e4a64948871906c62dc2902c0c501a24812950c729253f05b41cc529d8e4e17423b5c76b10454a6e155917ea5331c7458a52918e3a2c549488b06a52f1b7438051b9a3721f1a94ac5d50b7120b6448882ca5234a4494b870f252a1f6294bc2d70dca1c3c17c8133251e457444f929591221f8493552938d621b0439286410bfe2d8a8c2cd011a8a05540b08d1f195a01248c252918e322dc2947c58f251b1ae4361851aa51719d434a487f910221fa944c78d017d4a1e6a991971a5d4a168cb8d50903f224440f52838e520e6a940c47b1bfd49fe12e8dcaa4fb0e4c6a8527b9bfe12b4704527781261c7493b527983820e3293bc25b04b200ac06b9172a4eb18cc8765197837e465a939c09324e3)) (q (ReplayFast.packedGroup 6 0xa8c0d480590f8220ec3c680bf0f7a21e43f687c701b2035c38d86c10d721c644f18d2903ae0ccc1b582510cf63504347862d1a6e44b42508d3493c719e40e38d1f1a42035c96592b28ebb022c15181a901b2035c065871b0e3a28c43e087bd107621e43c687ed017e0da41998d2904ba00bc23d8d35094234da3acc71b095a12c4976420984121d743ac89e30cf235123acc759041235c23c8d12305891d6610492831b021d743c88759052e0a746b68d6b059e46a23acc6791a8a022c0d480d901ae032c02c87190e3a35bc1c98d6d01d61d646c3868f0c0e0b143e988790f7a085490c91b0a52709746b547599ada12cc3ac5283839235c293fc41f084201c2439c89110e61ab291dc7c110761e6409e4d5d846639024f1c2ef0546278a687c1d70666342612f824a93c704040d48059027a1e5c43487bf25ba1e461198d848ebb35a4104cd09041249641c98db2841307240ad80e90cf206a406c80cb00b21c6c4f18d0f0f221ebc3d8887910d21d743ba87950f163574036822f041608246a78de70116040405f801509560e849684d5d82b606a402c8003026d1e4668781c902b603a40d481cf1aba1e4444487cf247649c46f385c11bc949c614b82c4a47708bc1198de89abb06a4074815b039e072433c80592476357c2df8d5ca47706a48d2c101026d343e0ad80e90cf206a402c83931aa204046878d95234a486a687c679257a35424f1c6790352343c4f18d8ba4fa353a4f1c1a91a1e056c074805901164ab43c887970332222443487710f161efc90d89e30726362a90dc059045600e40364d8b99d646146ca4d0982b603a433c81a900b2362c6848d0f2436354c6ef92ad0f2206644448d9119da1dc403791850072365a90dc1a91b1634240ad80e901ae032c02c87290e3a0a8c681822b0466486c12c923b255a1e540cc88790fda0e6c1b4833319d246146c7523b8cf2358290dc729241f0b3c1cd4d099b1619e40ad80e90352035c02c8d491b6a4ab490d879519ce065c43c8d090fda463c91d8dad053e46e619983689b1719e40ad80e90352035c02c920f1a9236d404581012436339c0cb8d09231e097c91d8dad053e0ccc94191851b1607548dc824aa477097c02c92cb04fa36bc6c58299046a00e415f806d24861f4a90dc67903323522907c67905de354c04580e9026606a406280cb00b2364470091db006600d401c803b19da365c6fd80a5014e461412f848f25aa37fc1178297094246528edc6791aa604040ad80e90352016403791a5a3b61dc26f5c0d701961c740e881d724fd364670084451c05343e0ad80e9045e0a5c6814d01833233a24f5cddd257636aa4f1c1a901b2035c38c8d9103ae0a7405f821b241e181c3478dea8cf3035c065871b0e3a070c33c89e3247636fa4f1c1c3232e036406b8719257e486c4f589e309661294257918d0d1e188c70b49eb8e361ae4361808d011e46946e849e3a57e070c0e09197035201646808dcb1ad603a44f189eb017d278e95f80d901ae1ae438c86c3054e278c6ee49eb93d64afc6b5815b24e134064f591971a1e4a4c0ad8d009a1f4bcc68789eb038206a406c80d701a2032c02c871b0e3a064c015802d01fa11ec09a879710d21e2c40180bf053e0a841108dff1c12181c31192151bf949c668789eb035201643c488790f2a04ea90dd2bf1a1e27ac0e181c1035201647028d811bae03a4046829f243602fc3c488790f2a4ad290dc1c301b2032c38d871d2582486c7114d0f93d619e40e181c10352036406b80d10196016438d82e91a1e36fc7028d81257e03a40ad8dd7011a0a7c96d8da5007249c48f3806d0ee222243fe92c11c4644b423d8e19005e0e841d882271c1e181c214840aa583036406b8719095212b470c8e4324e7188c34752719a1e070c17486791b7e4b6c6d282391c81343e33c80d701961c6c38e8d0f247748ec9388daca47719e491d8d9913d635a40ad81c11b6a4b040d48059011a0a7c05f878511121dc46e1806f088e36ea91dc03724e634228c3c059007611040374d998e3648ea687c0d901ae032c38d87190e3a343c25584b3095e4634347862324363852687c9eb1b32200c43487971a1e461c01c8d990ffa22243b892bf13d6016497a8d6b01d2056c975806ca5ef0a9c6ee52f59b32200443c878903520164046829f017e4bce07492f181da35e28c3cd99100221e43c482e9038206a402c92db25e6365c6b3808d053e03a405f517fa57e1c9434a86231b9e37846fe829f01d60b126ccc2e901ae03448c392f122fe0364065805900d21c6c6ce912d08f6366c1d083b11b32101a979d2bf25b6363a978d187257e0ba44f581c10352036406b80d101961c6c10f802f08f635d46ff8dd1011a0a7c8f382391c49461e95f82e913d605fc0b981c10352023c8c3864f1b9635ac15392db25df363c8f392eb8472376a96dc0d701a245fa8c3c2e901ae034402c92db25d64bbc3039215230e188c8bf8d9aa30f0ba406b80d1230d4bbe06c80d701a21c64113868f03b236aa975c08f257e27ac0e081a901b2035c38c92ef0d1e023c95f80590c0e48543118dfd1ae64bac6e752ef9c12361c6ee92eb853e479a96dc0d701a2016410f822503b2181c90a92d91b5608e472352d98c46366c11c8e1aa3eb10a420449eba32e070c69d92d7038234bc33c8d27257e) (q (ReplayFast.packedGroup 6 0x34b42c781c90eba056c0808e4722361022723c00723b534b692c8d2d1c0a37a61c98df69a5b10d406c871901ae1a3c30381a900b237a40e28d2d1b9b04046e64de981b2032c38d8e010b82133440b8879100210241d083a7250134b692c867903960e4c6964ddfa486205a6e6c05902b604dc88c840c9b5f1c649394dab853e0ccc0088013030e118c128475f80b21d7a6ccc76708190bce13082be85db0bcc176876e9adb44b47114d5d82b64ab264ed2231c3a12a4713475d9c0a071c697464d8f0a02fa324c77510f21f4c16241f383e635a407486791a92022c32481a900b21d746df8d99017e1e1444488131b8636ec104c5c1088e13320f9c64901b2035c38c81f30d1e181c3ae867900b208246af8d81011603a464e864d01b21c6406b868f0e361b0435c862d1c5a44b42508e22993b08243ae8d5c8c9b06a405f878910f21ef406b80cb0e3a278c90c92e68413192406c80d70e3207cc34786070cf206a406580590e361c7432682091a8a03a464e8d3104ba00bc0e8847b13c6023c6ac4d31a3e635340eb89e2993b1c6c25584af24150826326864901b2035c38c81f30d1e181c0d480590e36022c1048c9d25e2278c25584af25d9327606b80cb0e3a07440eb92928413022c32682090c92036406b871903e61a3c30381a90196016438d86c10d721c74074862d080a44b464e81d1001e00140eb825d24a212ac2a380bf0f0a1e1c3c4878b1112222c43c88690ee21e7c3de883900da061c10c8363039a165a64ec9e3094a28c62558e1e8c9b08240f9875d0cf208bc11582331b0a35846f480d90e32035c34787270e361b0435c871d0c5a36a42e88e31225a4aec2e08e251bb6151c1d6c333179d082632480d901ae1c640f9868f0c0e0eb40e2875d041206a402c92871ae237ac702808b01d2193496f89e28c9b1c6c25584af1bfe44b46fe464981ae0eb40e282090c920a8c14b829d250e35c46e58a311bbd192606b83ad038a19e46a48d691b6a0a7c14c8dad1b5e4b2c95b41f3875a07140f983ab87560a941538db4875737141518e0883e74bcc1d681c50eba19e40d480d70196016438e83ab1b8a358c6c38e091c86463404580bf0f0a22243b887b50c92377412e825903a2076c12f8dab045600e44f1807103e618d472346498cf2358c04581a900b2463405f878711161f14062833303ae092c12f8d1c87574bcc1d681c50eba19e438d83ab1b7e38146af86491bae0ccc32684ad09621cee9068e228c9b19246eb81d70cf2357c04581a901b2032c02c871b017e1e1c3c4888b10f21f1440082510c9e388c896847b1c320e841d8861123ea383a324c6791abe022c0d480d901ae034406580590e361c7412e802f03a2076c23d8da51c4608ac01c84ad13c602fc30386110f0a3864444864887570eb40e28729073612cc97986790352036406580590e360eac0b98d490c9a47cc6a69269017e193c896847b0f1243c46ab83a1076221e46aa880123e9193633c81a901b2035c06880cb00b21c7412e92cb257600bc0e88ce31a8e022401a822b017e278c3c286070c2222246ab86498ee249fa1d5c4b325e60eb40e281a900b2022c05f87890f1621e4434880110720eac324873b1ae219346ba473b89664bcc0d48059011602fc3c4887910020eac324878b10d220e41d681c501ae327439f873b0a8e3744965819919e1327606b8dcb14634b2c0cc8cec8e7706a42cd464d8e7e151c2cd464981b2035c06580590e361c7422c847b005e0e841d8825d1b9a36b4324925087574bcc1d546498c2247d21d5c0cb01b21c6c1d681c5096606a402c808b017e1e1c44587c5101a1e2c43487ef075611ec1d0912d0f1221e440086491ad235e46b9842f242519261d680cb0e3603640e284b30352016404580bf0f0e222c3e2880d0f1621a43f783ab08ee11f489687851112204c324873f06660daa324ce011bfa170421784c68757022c25981a90e361c3c38c871d146219246da8deb193a37fc2a3864f17aa093463e846908d60cd439d83aa8c931c6c38787190e3a1cfc1998bd706de2f842a385450a8219343248db9194234ae17882eb0edd28c638d871d146235c264dc64f17a928c66ba83330c9e151c5ea43ad841219e468f875d1a76032c06c871b0e3a035c1d68d2904ba00bc23d8d350a8e349c0ed8d2504561c9c6908d370ba2170453549e3a33e08521d6c2090eba34ec96b8d27146219e468f808b0352036406b80590e320a741d68d410d1e181c4f182150f8220ec3c68d2a875b0824693829d0eba34ec96b8a310cf2347c0458c9b0352016438d870f0e321c746988d350a8e193c63e8bd50e760cd469080e9017e1e1c44587c5101a0934234846b0757199c1d583ad03361dba698c6791a3e022c0d480d90196016438d912d08f634cc1d083b10c2234c42148409100221e43c48d2b817e03a4690475d8412071c693875d13c708cc69f475d8412071c6938a310cf2347c04581c91a5e0a8c69080e90352036406b80590e361c643ae82150c0e35b43478d2b1a821844699912d1a6a12b405f878711161f144f18d290666193c1284d6d8e520af41cd4a3181ae032c38e81d103ae0974694475d80b208240e381c91a5e19e468f8d271a4203a43ae82a30f7222243e78a31058a4b52518c1c70412348407486791a3e022c69381c91a5e) (ReplayFast.packedGroup 6 0x1e143c387891112222c43c88130f8a20043de824b0d1e181c8e58e151b5e36e417781d70435092e70f84a501da033c06a824a9a3b151c0db808b0e36347470480970972009423d4bc780c606140f987270e361c94704829f178e025c25c847708f648e606e83b1093a483607b869a978f151c0db808b00b21c6470f80ed094a02fc3c4887910021ef45e3868f0c0e472c70a8daf1b7238948edc2332431472e2528cf180b210bc2064bc78116151c70f80ed036e016425280bf0f1221e4400878711161f143c288891026018c067824b819212f470a842f19e22f1c125519f8022101a678c05903a2004c0eb8409251e36e25e3c7270e4a097c5e380a5015601442494bc79c3e129439387190e4a1c7424c8cf1013e2f1c2c884c69c13151c0db808b1a3a349464ecc9d24a1347638e8e1f1ba2129404a88b504ba1dd40e881db1a39371e9308df69b2337fc15d92611be1349638e8095056a0974017871b097211ea68ec0590e32385470f8db91b3a12f407684a5054608ac347860713c5345e316868e993b12bc2a3808b03e61c9c38d87250e3a1dd404b84b908ee11ec01783a10762127464e8d011ba60ad412e4d01811603b421791ca993b1c74149829901ba097407b8dc68eeb016438e8d751ba2387c0748095116a0ad412e842f1b72076c1518d9d0ebb02fc11580390cf31e249218070841336bc70b41f3a5e607cc33c80d901ae1c6c3ae82091aae44b46d7919e86d70ccc0c342098eea08240e4836b0eba1c6c38c871d1a02345c64e912d24f60ccc5eb8bd50cf6483264ece1d193a129c91c4d179a021dd406b80d903e61d7410481c90eb2071c1b592590cf24afc8f981a9018a016438d80bf0f0a1e1c444888b0ee21e7c3e2880d1a2e34248968d1d0202061c1998d711bfe36440ad846b000e01ba68ecd2f1a6a36ac2354d099bfa0ccc6844d018eea035c06c81f30eba08240e48759038e4afc6928d008eeb035c06c81f30eba08240e48759038e4afc6d78dcf1bfa0ccc3ba4209841245ba68bcd871c123474199825f030e003c12549e58e361c646e58d6b23b6375c6ee873f0b2e073495089e4841307cc3ae8d170cf24afc8f981a901b2035c02c8209248e20740e287f30eb21e3e3c780bea4d334ec2a38d3499bf35042568d348eb31d6414f82a11bfa36bc7044759a57e372c6e78daf22350dae1b581c7030a337c05e877524d21d646c3526983e64afc3ae8d25017a060c0c292590cf247cc0d481970332483425384ad247234d46898cf1230a463c6ce825f03aa092c3e388790f2a4692906d18b094238ca692d251095a37723bac75d24b219e40f992bf23e6036406b80590e321a3c6d78e1b1ae634cc6e78e17088e06640ad8d0919de1f1c8c2887925b21dd266fc36b038e07240f992bf24d2337c67ed11b2419337e1b581c9038e49a40c2875d24b219e40f992bf23e606a406280cb00b21c6c05f87870f12222c43c879f0f8a20343ca8d011a1244b466f8d87250635d46d5864f08ce093c23e809f04be02ac6724cdf830606140e392590cf207cc95f91f30352065c0cc91a519fa337c8c28d249a1335cc0cb81991a2233bc8c2918f1a12366a680c67903e64afc8f981a924b235ac6948d01230a4bba934c75d24b219e40f992bf23e606a406c80d70e321a3c6d78d731a66373c6fe8199053e33bc8c292d923ce366a1b5c36b22de491e92c81f30cf2072c1c9875d01b2035c6d78dee8eeb1dd4039436b83e61d741b58d1781b2035c38d8d17255238649608d6c9a2f36bc70c84a51c2d0dae0f992bf0eba484c0e29223053e0ccc33c91f30352016438d80bf0f0a1e1c3c58889111621a440987c50fde08241b58e191c86360489681970332388c68b8cf50c9e463c12f824e86d7488c14f83330a8e462c39f836aa3171c6c8c542098eba07cc06c80d71b5e38646b98e1b0412385a911c71b1bfa381489685471bfd484e92885471bad1d763ae916ea41b372c1508e08a4171cfc2cd51f58e7e0dba8edd2471ad546c60ab81369a4b34a466f8d25231e34260ea8d08a34b01640ad8136a33f07cc95f8679231b05cc891d2691ac511ae327846a9a0307cc95f8d6b0cf234046a6511b853e4bda723c2e9043d1d76202925903e64afc33c80d9019601a439386b10e361b04392871d0eba12bc25484a31c5a374c6ad8e311c3e072421a847708f638041d8833308a617f4706849d177217b48c28da08ebb036438c80d70d1e181c0f98679257e47cc0d480cb00b21c6c3ae8e471bb638c414f842f017e37343c484c910f211f4400847708120e9c71250f1853e35aa723ce4700b203640d481f3257e19e48f980d70e321a3c303875d086a35ac14f80bf0f1e4b348784e4780b203640d481f3257e19e48f980d70e321a3c303875d086a391c8788801100621e443487890f2e02fc14f8d4d1bae071c694815b234943c602c840c9c8f016406580d9035207cc95f867923e6035c38c868f0c0e1d7421a8dcd06ba4964068858f039649bc6e9829f0ebe08e46d08df306124a6a6e6c71b102e207443c87f310021e3c20480bf07420e9c14f847b1ba135be2e090fa8ebb496433c875d24fa354a3aec0d90e32035c347860703521d747038e31038a10bc6c28dcd1a7d1d763ae8d7124b234b61c98d6e8ebb10d406c871901ae1a3c30381a900b2)))) (q (q (ReplayFast.packedGroup 6 0x22d42e083ac8eeb1014203840d07420e9c95092331c4d060e0c18e051b6a06dc8b784a301a6022c02c84b91bfe0e9c3ba824f0c1e381a3bac7ff1002222c43c880d0f12119405f8481053a13066768ca51b95060e2518405011601640da81830756130405f878910f220043c3888b0f3e1e1444488130ee206d4067842f0946034c04580590e36101c20683a1000e004423c806f030e11f419984c7116a07343088d68830712e40da80db019e10bc251808b00b21c7493d80bf053e0a8c3ba8dad074e329412c840719ce097c40384812556060a968c481186949ee02c87870f12222c43c879f1002101c695c1b501a6022c00883a7030e0ccc3ba40d38e36034c38c81f324f634aa965c7ad039d15168b787251b5e37f42a2869aa5831c6c38c8d2aa57b37f42888d2f1c0604040d9815f23754ade0f9917ea56b0e841d392a11c3d4a3e15c928ea46b05fc38c871d035648d46b892ad862a0e32947c4a30e321a3c303928e97b712c4202805917b60e841d392a12466481c20652a18e364a4e04b847a97b712c402c8bdb081d4a3e941840ca50f345c8b752838ffa222440984cca50310bc02c83a7080d49fe38e8dd124fb0b3c12c527b81a649ce25f916ea4c312ec70b524780ca0aac06e524599e632946e94d178d821ae438c8d16a47310ec263522d812e1c6c23d83b1004a11dc39282ab01ba03dc8804daf857236ba8bfc6c10d721c64157868f1bc618b270dc0731bc349140e74d418e361c640f985b90b760ae46d7868f244a378470d823b22fd04de02c8d41020204dc0af8e3ea44b0aac1048daf099a111c70d521ba45a34da6a0ce1d0a22350268ec1b5011634723c8c0590e321a3c30387911c61485e25d84bf1c39481e2178e1ea40708bc1624d17855e345a8fbc0590e32476c20786070d1e38ca8edc4bf1c6543f69018ce89c1f373c2888d29020204dc0af8dd49b7b4afc1d380591ba610bc2034d2780b236dc2888d27020204dc0af8dbc9bc71c9c38d871909764a524f5c2a7011606d402c80bf0f1221e44008dd11b5a27ac6e785111bc527ae02c9216916b1e2443c87bd0f0a22243b88ddd012a22d46e2835d075607cc02c871d13d60aa411581d3243609741098153004600ac17482ef02a23502681c2ef1a05379e6f38e151c1b128470b4de78952128c70f4de39a3a34a26e3c71b0e3212fc695d0f90b7134760808d0185de47e2132cd01011606d419992070e3644b468e8e431c3212c41508059017e1e14444878910f2200469580650f1621a43f7878711161f1440982ab1c5a09942a08607044208940e882e904a219dc1b74265812e1c6c1d082649a57390c70c84b100b236fc308840c9a3b1c6c8968e19085e38b2680c0ed1c59329615492ca99430e4c6f94bdb8c2236ea2a2c3931bdd099623c847d0991060e01a80a08303387c39387190e3a17446ba85c117b5034e8b7871b01a6060404b912d097211dc23d8e1908fa0e841d88e0f007610a4716808b00b203b4251818305260abc15c82bb1bce36fc702822f036a19e20c1c4a301da1c643478607099243f42a0418181a6388c2a18549194a061404580590e1e38b407684a103020a4c15782b905760ad46f38dbf1c0a375c11781d7036a02fc3c38789111621e43e287bd232a09448cc82650ca234aa0c0c0d31c4638b425081830302375c2a28bc7835636023abc22f0ead151638c868f0c0e034c71184a101da022c0f980590e3a1d74702838d0a8a093c70c8daf1b7e390414e81d70f2308cc4f1424f894201641d3824e8ebb1c643478607094203b40458059053e02fc3c38789111621e43cf87c510021ef46d585411c3236bc6df91db1c81150602c824f885e10220c0c0d31c5a03b404581f300b21c7404a88b504b209746df825f0046076c06e8da505a208ac6f38297030246520c1c0d31c4638b406780c9097a38641d3842f0a8238140c18dd7049e371c8fb47578f224662127c42f01a6388c07681850116016412782951bd2379a127c4a1049d15161748e23094203b404580591002200c43c88690f121e5c05f829d1b7e0c546c08d5d24d1060e38e8e2d01da022c02c88b504ba36fc0e881db1b4a08ac01c80710ee222243ab81830029150606984bd1c3210bc06480cf094203b40c2808b00b206d41258dd7053e093e05f87850f0e222444588130f8a132423e845f08fe12041278e0f19ea097c912424b80b21c7445a825d1b7e076c151875d1b49034e12582bb0526036c06685470e36034c9118dff1c0211ec1d08d0081a7092c15c82af0526036c06685410a8a151c0db81850116016438d80d3178e44b423b847b08fa0e841d88ca11b76379470b8e0d045e03ac257803b085219e633c80be994306dc045805901da129468080bf1c161e1421d8c9d9112204c2644bc780b21c3c6508e1f1bc636e407684a503ae08bc05f89e30f0a1e1c3c48889111621e43e787c50f7a0b0412882130cc2177469540d384960ad40698547036e3272125c1f30e4e1c6c3928d1d0496025c5e3424b9a3a0614125854703e61c9c38e8dff1c3e49646c885d11aea38262e089349b2345341c991889a3b092c2a386b90d8612f425c8d910a41092e0f987270e361c94125809709722f1e23b847b004a48e2125cd1d053e2f1c2a381b7030a022c02c871924d2387c07684a5017e) (q (ReplayFast.packedGroup 6 0x34c393871b258217443848d691b7e17044bb8d908e131e440f9871907260d7406986b10e361ae438787ad1b221c244c088cb12fa08cc36790e28f5b34b40f98719055a1c741c682e90e4e17446f4808b00b20a9405f87851112204c3d680d30e361c642e08c7518e2073c33b87b500d649ba0c1d16f020a0e4c0c18df28f6b47f405f4183820a12fc3c884bd0726060c6f74791836e2f1a0c1c105072636cc25f81050726060c6fb43ad853a46620c1c1050972033c15683930116060c14e87911be20e9c1d6824e8f231c7430782cf04b2376a1d6c39301a6022c3ff888b101a11942408dc9194a33aa0c1c42f03e61c64156871d071a0ba402c80bf0f0a1e244448879102620043de81830a82004c10d41838c1e4aaa082c1831c02060c06981f30e361b1435c8719020a127c1d6917f0f22385c89685110646337c719923d05de2e8433d8b9e8f2312c471943ad893e1c6c1d592a91c8612c42568d6d12fd0eae24f871b1a2e44b45188e2c820b06d40c1808b03e6016408283ad22fe0eac05f878910f220043ca8e3317b6349c0828183075a06d4045805903e645fc1d580bf0f1221e44008e3317b6163c68e921a875b034c38d86c10d721c7406780db097612fc25b91db24c236ec70f86310c2231e4327927d13d504160da808b00b2060c08283ad075602fc3c58869107238cc71681b501a6482a1d6c1f31a2e0abc0338e131b76374c15181d70f2104160da818301a6022c02c871b0e321c7406780db075a0eac05f878511121ed47168dbb1c661cfc5eb83331ba6491495d825d04b200d46d081d104be08ac0f841038afe0414081876e875b06d40c1808b00b212e425e8e1f1b76385c1d382a3017e1e2443c8801081e092e3078e308307060c125849f0946129c25092b72315092e1258183011607cc02c871b0e3249cc2dc92b70b760eac95e842f25060eb23bec7ff0eeb222c406424b830607cc125849f0946129c250917f2315092e0c181f30e4e1c6c38c824b25291cee04a82a901b911a604b8476875b01642178774849706d40c1808b00b212ec25f84b7075602fc3c488791002092c6db92811b71092e04581b500b202fc3c3888b101a1f143c288890efa12dc25d80db019e034c38e824b085e485c70a8ce708d21194327800719dd092e04581b500b202fc3c3888b101a1f143cf878511121dc425f84bb096e034c1258e1519ce201c232424b811606d402c80bf0f1221e4400878711161e7c069824b0666467c0c3424b811606d402c80bf0f1221e440088b513d6184495d875f049e08ac6ce41838116060c1258597075a38146da8dfd036e019c8b781f30e320abc3478e130c0e381c6e58447053a4b522cbc71b094a128439d43ad836a092c0c180d3011607cc02c8cf9075602fc3c58869107225fc1d68dbf1b8a1cfc2cb85c11ad10eb638d912d011606d402c80bf0f0e222c40680d30e321c741d6844519ea30ec1998bd719f638fa61dc78b10d220e43c3888b101a06d4069808b187622d267ac08b036a016405f878b10d220e43c3888b0f3e034c0088187066638dc45a43ad8e3644b43c3888b101a034c04587190e3a370c67a833317ae0eb467dc46b19f533d638d912d00ce1e2c43488390f0e222c40681b501a6022c0f988b519ea1cfc2cb85bd1a1e37526e1c78711161e7c3c2888910261dc40da923292ff1c6c38c871d1c32387439f8bd712fe0ccc6e78d0f8552384a67cc0d303e61c6c38c871d1a2e0abc3478067225a181c7098d0f19f2370c6d68447066610645da4cf9836a034c04581f300b21c6c38e82a3017e1e1c445880d25aa111c7128ddb08ca12041998cf9126603dc06e52d580b202fc3c28889102636a41198e41255749bc6c24da980b202fc3c288890ee201c400289e29a1f06d404580591a1e36fc6e184471b5a36a414f80be9c271c7404a82591c170b4406e4da98f0a2224409926f1ad1343e00981b50116016415180bf13c61e1c119822b111638946d4879f0f8a36ac972424b8306092c6fe84bd22dd33ee39f8e2298771c9c38d87190e4a33d439f8597098a119461d9251194a126267ace231bae1194652848119e9092e0c1805901a6343c24f808b036a0eac05f8cfb1c161e2c43488391c26092c22281b5093e38de9058e3699f71e1c44587c50f3e06d4045918b116a36ac67d4e13836a127c6df920b1b89092e955824a99f71e1c445880d093e032406780d30116462c232847d08fe12047098cfb00a2029a125c71b225a1e2c43488390f0e222c40680d30e3a092c45a8333082a2ed2125c1b5093e036c06780d30116482c1258e2308d6375a955c78711161e7c3c2888910261dc40da849f2467034c0458059000e00440378071030e08ac19992e1039a1332705c0d30e361c6438e8e191b6e387439f8bd70666373c95d8d9b045629ca687c1b5093e036c067808b0e3a12e425e8e151b6e0a8c05f87850f0e2224445877d0f3e1f144068ce708ca001c6d58cef9b9e329412c8cef04be0282673c2a30192033c045847d08fe12047058cef194a01446e78d0f0151201e0da808b00b2001c6d580711b9e08ac95d8d9a8307022c02c8405094610bc0c18d170756339c70281b7100d339e20281831a2e0eac21784a3011601640da8807817e1e2443c88010ee90eb639385d101a61c6c38e8e431b0e) (ReplayFast.packedGroup 6 0x7cc02c917f06ca165c05f87851112204c0b98db91c4a111c96a4173a5e6034c0b9845f220613242238e410b8236121b5c719055e4bcc125868f0c0e1c3c14f808d01a6016438d8405094610bc68b847b06ca02fc1b587850f12222443c88131002472c2648d5f1c4611f4049847688c746746ad424b81a612fc1b284bd0972127c06a80cf0e1e0a7c04681f300b21c6c38e80bf0f1221e43ca824b0eb2118c6ad9197032a34dc07e8109236234523acc0d303e6016438d871d1aae465c0ca8d33005603f40848d1102ae04d417492a688c7034c0f980590e361c741b58d59232e065469a80fd021246c4689424b8e1e023414f80d3097e0d9424f8059017e1e1c445875b097a12e406784630eb236ec1258e1e88c70234069817303e6016438d871d1aae36dc70a819503ae118c07e8109002a00dc688475981a612fc1b284b9093e033c0f9871b0e3a0dac6ac8db90eaf465c0ca8d3501fa3402387c0d303e61c3c95f919d1a991cf68e687708e1f1cf415780d303e61c643878d170d1e019c20286071c2649446e98dad1bb6023c25082a3088e378c1b292d48e1f1cf415780d3019e12e425f84bd0e1e151432883650546092a39ec0e101da4912125c08f093e016405f878910f220041b5824b2429151606981f30e361c746ab85451b9d1c3e06981f30e361c746a485451b59194606981f30e361c746ac8dd10a8b48440ca436b81a605cc22f826486cb06e40de8d3b232e357a132c08f085e01640c1c0bf193a1e12081c059011e1d9c12740d3820603ac0768de501a6040c0748d2c81a707cc069810301d6038407682650e361b0435c87190e3a37947008e33248a0ccc1d58bd517ae38b432786771c3e2f4c89684b7030618c2132c10301da038407580df01a607cc38d871d1bca38046799245055e0ccc048893101ba082625f84bd253104de15d838d05d201643ab410586660bbc5bc4103a4b207cc08282ab0206127c09b8209026e127c25484af03071c6c38c8e2d1c3e48b42dc4137893e1c6c38c84a3094e12842cb918b0b7236bc9168e148207041415581f306ca060c08282ab257e07cc38c871d020604dc1c682e9062a0994104c20922dd099604580591ba60dac15080bf0f1221e43ca80591af2357469b41378206060c08282ab257e034c045805904ca08243ac80bf0f1221e43ca8e01026e374c1d58e3284cb49841328dd306d638044bf83ab8e361c6438e83330e7e2f5a1b5ce3304cb12f470b4103830632840c1810505564afc069808b03e6016438d87190206151467e80bf0f0e1e244458879101a200470083ab06d609942dc922d0f5a481c1d388b523ed0eae0458059020a4afc15581830206151467e83ab017d151602c87190d1e374c3038e01256a38c414f8435243d040e0c18105257e022c02c81030a8a33f405f8e010f0e222c40681830a8a041495f80d301161ed413284b723b622d470f4545897e38b2081c183020a4afc0698059020633f4700808b00b202fc0c183ab81a61c6c38c871d0f220ccc5eb873f1c65040e045871b0e1e1c6438e84b91c3e38046518dd3074e0a7c19980bf17aa2f5c3c3864b0ca21cf4445879f101a040c0c34183820a0aac0f9818306cb06d491a4183875604140c1835d06ca15123aec5c112ed0d960c1810507560d948b7839308f637da1b2c183080a04140f9871905561c741c683150d721b0c2c7852083070eac08282ab011601640c18759017e1e1444487cf10260d943ae916e826f4afc06981f30e361c6438e897f0b7204dc91689eb06662f543278de31c2927ae02c8e0e92ff1c6c38e8e191bae390c89683331936388a3aecdaf1a8238621b2c08b00b20eac08282ab03061d6405f87851112204c8b783ab020a36bc91285c11ae5060e1d5818306ca45ba1b5c78910f220043c3888b101a1e7c08292bf01a6022c0f980590e361c6413285b9245a101c3d6801106d50996069808b1c86375c13288b51c450d962178405020a0aac95f847b06ca381223dc42f03e6016438d87190b7216ec947436581a601a438d871d1bae1d74199847b1c45060e8b7842f020a4afc069808b00b2060c1b28d70900f12044ad43658b1e091c6b74183820a0aac1d587190d1e181c95f858f085e1014069808b00b201a4393871b0e3a174440383651ad602fc199818308f724cc5da847708f60f6c22948078e36170493789771b990eae1d58393100e45bc25e8dee900f201c8b748b5874e11aa403c6c3075604140f9871905561c741c683150d72101425f852087570eac8b747b5a57e375c25b87ad8f1221e440092bf1b7a37423c8c78b10d220e4069920b11690eae08292bf01a6022c02c871b0e1e1c6438e84bf097212f438483ab1bfa327c6e78e191c2a0ccc14f8bd517ae02fc32586510e7a1e1c445879f0f8a20340c38dab0207040c2324709836a06dc70243ab8116016438480bf07561e4414f8dec8f23041495f83ab1b91091e39385c10ba2091a384c3ab097210bc93d8dec875712f425f81050556019435c86c30d0a0894184852086cb43c46b842478e361c6438e8bcf18ea31c412383651b95060e3c4887910021e1c445879f049e15046958dfe820b07cc36286b90e321c7408282ad071a0e4c18f8183093e1c248b78d170a220eaa384c49f09464b042cb4183820a32840c1810503e6))) (q (ReplayFast.packedGroup 6 0x9948b744638a8e0eac23144618e7e170463a42658412022c08281a901b2035c06587190d1e181c2308db91c4a017415185971a6a49fc1778101054601740eb82648b2f387c20281a9038e35d41b58e230b2e02fc3c28889102649bc2218e2088c3041406b80cb0e3a49f436286b90e1e0c8c08282090116031406880cb01a61c9c39281030eae1d9c1998461196a011409bc137014d118606b80d90e321a3c06280d101a611841778cab008a1064040446183ae017406b80d90e321a3c30381a90e4e1c6c392871d0eb62df45bc821b092611843e0805110761e3405f8173089a43fa3b3cdd31ad636b469484a101e234723abc7270e4a126487e83330eb61d5c17792b88eaf4acc690470f820a035c06280d101961c743878ca504ba00743ab807d02d6492a3abc0d3194e0664657470f820a071c10484050eae1c3c3c883330ece0314068814523451e4639385d10e361c6438e8dd31ad6484c6eb85c1173a31d41b18bce8e1f071c39380d90e32035c3478405018a034439284990e1e0ccc3b38145083202123b3c7270ba2034c38d871d24ce333c6648caf0ebb17045e7475b8e361c745be8b7908be2dda3abc14f02091c3e39385d10e36374c6b58ce92426375c2e092d08413041406c9286820b45bc08282090e3a0254154825d0046384a1b2d22701410416082916f0eae354c0dc83650e1e347a3abc1b503661c24697870f8a221d6a132d23b04350416082916e826f124c2268080820b1b1435c81370646034c3938725055e04141938d531ab232b46a48d1f1ab6018407c82ef0e1e12f406e80910eae0992082c1370eba1c3c0338405097a378c15786c50d720c8c393871b0e4a041407c80dd012212643b38dff244638044038cec8ecf1c6c38e8333122e24cc49f892b24d2117c1778db8820b1b1435c832301a61c6c38e8cb5195632fc93381048ebb0abc36286b90646034c393871b0e4a32dc6e58dd11b5a34a403080f905de1c3c25e80dd0122249448f87578932117c48d470f8d721b0c3ad852088c7390c39385d108c638ca328d123064d04de09b916e83031cfc0c044638e361c7419983ab179e17046c34137855e018c06987270e4a04dc1938d59195a356c6a280f90412345c06e8511012209942e88d5f0932117c2e0895c826f0abc09b806301a6082468b851108c6333c07c80dd0032034c6678063249237da231c7270a22174420282af00c6034c38e846324ce488c2a380f90666387c6ba8e0901b9118e39385110ba20abc03180d30e36118c1998cbf1c0235c407c85c112ee0372231c2af00c6034c38d871d12662f3c06e80f9199a16f4664436b9c3e03c46ba41f39c0203c46b8417381a632bc0788cc8826f374409b8ddd095a36b402e8d4d020647cc6b5817303e5092e0b5807c82e737742568dad00ba1e2443c8801049614446e783a702e6103a125c78b10d220e46ee84ad1bae151c4f241f3817e03c46e941379ba60abc0698cb701f235346e880630e4e1c6c6b582091b8e03742e88dd70a8e1d72081c103053e0a746da41038e1e372a069c46302061d9c231836b08c619443ab80af0172040c06981f300b21c6438e8d491a9e08bc09b809523520acc12e825f071a07448ec413781a61d5c05780b9020607cc38c871d049604dc6a6475b897e345a3abc1f3233a07cc081875b08c61d5c1b5c65101a635246a7829706d645ba3abc1f3233a040c3ab876783e61d6e38c871d056e0e3418180d31aa11d5e97987568eb349e41c9831e8eaf07cc3ab919d0206034c6a482971b151d5e231865101a6353c6ac8d490eae12846ad4757845e034c6ac808f020607cc02c87190e3a02fc8f087890496353443c82bb0f7a48c41c646518206034c0f986c50d721c6438e82ad071a0e4c942831e88f7016423d80be8a8b127c2548daf1bf911ee02c878910f21e54723813486d71c6c89680d303e6016425c8d25254200b41d891731aaa353c6ab8d491a9a00ec21480eb045e01c43b888890f720dac90c41038206496223bc3a72391118e0f9919c8497034c8c64195811a47e2081c10322dd05ce6ee86111b59040e06981f30496034c0f98463020605cc0698265032a040c0f98d1700ce4532132c7270e361c940498091012e338c24c88071ab1065603281f32299040e06986b90d8612fc25e8195020609946ad419581a612fc1b284bd093e035406792f3055e07cc02c871b0e3a15146ab808d053e465c0ca80bf1a6603f408487891a2221e40ab8795026a1d641778db68207034c25f84bd09721ae436181031ab209968cb8520820711dc95f80d3097e0d9424f80d5019e4bcc15781f300b21c6c38e8265232e065401580fd02120884303824f0206200c14f88691a52342c3cb91b084cb11dc95f80d3097e0d9424f80c9019e4bcc6a6829f04ca11f423f84811aaa338c02882cf015111de06984bf06ca12e424f80cf25e60abc0f9871b0e3a11dc6dc86511ab20a8c046875688ef034c25f8365093e033c15781f30e361c7423b81950056097423d829f0e1f0a8c6d6447b874e023c21792f300b2472223bc0d3097e0d9424f92f31a920a8c081836b8c1e35820b9c0d303e605cc125d19d1aa505ce06981f308c64bcc12580d303e60dac0b98daf233a355a0b9c71b25e6092c68b912d06d61c64157868f0c0e1c3c14f808d01a6) (q (ReplayFast.packedGroup 6 0x1fa63fa87e88f9b1fd43e647ab8fea1eaa421c845108520ce4228832904721144114811908a20423d4c8450f51218e437886290af21bc42b480f90de203a426c86f10991d9644e876490bb227442e4853913a214a3f9c7f310d920f63f9883c903b1fcc40e483b907621aa42dc83b10b520e64348838905321a441447b190d21ec23fcc88b0ff11c8e44c87229127225c391488f911e1c8a43bc8950e4521c644987228d5b21dc356476590e21ab200ac76500291d863b08014916b0ccc0da829f06d10eb602e83ac901b040402d91de900f03d402291d49003019495347fd8e3245aa3f8c09522911fbe04a91448fdb02548a3427b812a09ea239c09708e502b604880ac8153024405445ff8dae17fa3e8c06521a9087e032821e88eb025c23a4479812e11e2113c065044d088e032822284430194110422580ca089212ec09504b9095604a825484af025412b4259812a096212dc09504b51d5638c87548ea71c643a9474f8e321d3a1a7c71d069d1d3638c874c8ea31c643a845018db214022b1c71b0ac5159638d85648acf1c6c2b345618e36158220fc067083d0546031815080ff018403f408580c20212053c091014d029604880a48157024405545fd8dae17f2302c6d70c09180636b86008c071b5c30145078db2141a281c6d90a0513fe36c84fe8a0b1b64282408180c20202385c6d50e150d5638e835486a31c741a8434d8e3a0d323e5c09321b9063e049818e831b024c0c641938126064a2b4c71b0ad101f622c807c82e702540b947c581a649023e0c16d259d1ef637587068f73012487f47b581a633323d6c0d3198d1e7e0698cc48f2f034c660479581a632e23c8c0d3196d1e360698cb48f17034c659478981a632b23c3c0d3197d1e160698cd28ebb170c2228e1a8eb721bc3e5475985320b123abc35b05111c3e3878199032e3b92387cf1d033a3e02384d2010fd909363e8824c8d634824328c83b0fe10f6e151805d036a46e41ed919888c71cd41cb4411854606d4199919906de0f6e3de88790fd901f605f86c50d7201f48cb875880fb01f405f82ad0e321c741c681c503924a3203ec0bf0d8a1ae42319189063e151407c83db012a05cc00e814700f90f6e2a280bf0d721b14231831f07b603e432843db81f202fc35c86c5063e46248f580bf038a0ab407c809101ba011436286c10d860a0c929808103d604fc01880a708220f6c1e04651a312092c9254597809244ba125c047049515160818463872602fa230c0ff02aa04d21b5c02d080105ce38e89f48207034c65e40bf832205cc6ac8103257e19443ab8d57074e12a415c8d531a9a0a7c8f98d5b1ac210b46a2805f0e3206bc07880bf0f0a1e2444488791026200420486070d1e12fc9378d5e82e71ca40b9839a848f076410041f383b207fa0b9c17322dd060620c851c82e7060408182ab0e3212fc3ab868f0c0e05cc6ff8d710a8a38040f98dfd1c0e017c1d3842d08121ff44448813099a170c701417382060aac38c8181097e1a3c3038757257e47cc0da81731ba2387c1b58e151c4a0a7c02f84a3085a36620b9c1030eae1c2495f91f30e320aac0c084bf0d1e181c0da81730e521ac4360872507320b3c2cb85ff048e0ccc23184610e1e1d6c6bc80e719c91d6e07880e319e51c3e07c91ea8e1312a470644638e3a017c45f893711b607bc6cd4461853e03e40da8065017e1e1c3c4878b111621e4434879f0f8a20043f78dab23720ba4953801d00520204923842108123422123c757257e35ac6e98de71bb6373c078842d00be0e9c20487fd1112204c26685c31ba905ce0698cb702e633246628cd3053e128402f83a7085a487a0c0c103257e47cc38481811bfe38142a3916f1c0a12ac6b892bf0eae38040f98dfd048e170402f83ab817e1e2c43488390b29060608192bf0756388c6e883330eb6060471343ab82061d741d58709257e47cc39483990b2e118c2308d8101e2128438744639c5a118c6e9470f8e4e174488d871d0e1e11847218dd70666193c0ea893d0ecf495412844618e4e174438d87190a8e118c6ee84611ad51d76081875ba5321d5e25e8dae8e1f1c6c38e8d8f1b4a359c19985470eb9165e0328049225e0c9494d4549812a43ba2a1c2b50d1d130603080490101099621084cc841315242a1876e826f025439487250e3a474412c41058f1602fa081d2590e3a041406580d70352040c6a98d591a92023c02e82a3026e19446b192bb194a09642568d4719c6097c01e820906ca039c6ad42098902356a09bcd49054601746ac808f0352036406b80cb0e321c743478d611ab6181c25081372576329412e8d4719c607441168208826f35646ad84a101ae036438c868f0c0e358468b808f1a92034c65681a904ca039c09b8ce284cb35340eb82a300ba034c6568d31017e08b43c48d511a8e21e4024912f0f7a05bc10d82ef1a3d082607389e2820745bc1328db51bfe034c65f8209020a031406b80d101961c9c35886c10e4a1c747008e07020608f495d8ca504ba13046cb85ff09320074240822d0102296422685ed1bf5040e1328dff1c02128408280d701b21c6434786071c0e36d46f5805d01a632fc104808b0352040c0f989e3045a365c024841921fd04de02280c501a2032c3938725026d0eae0698cd524ce333c65783ab196e32940cc8ca684cb) (ReplayFast.packedGroup 6 0x46bc09a51458556449252aca6114aa0f3452251418e22198433b9174a27b1984122888d0fbe0cda89bc1e703d21b32899c08d052a4a22892c1d90441448e308840ca23711d494985851b49443604784ab0c99442611d906ea1fb0a8c0de9220a1ef057c09d50f18b7a1662877c1c106920632872c6e30e85438e154827703b6095244dc89b10f543768758700a1ab176c2f94f81890211fc7704f1d8d9e4a8c86b4d479a8e101a784cee902be3b3a760c4bd0e991cf6251842f05f71cf420642f585ea1a8c17d424d8c9e0932723c0530259390e31182269c83210c4494e3f81da12847134e37812a0acc06e4e33856e087a716c0ff02023b42713c05b2375389602b80309c470754133926c9c43179437c86cc9c3f0b341ad867301460a3270ec4b10c16102270dc0db0192088400e80809bff12d46ff4e19835a47fc09d4e1786921fb270ac6551c270d7411e834c9c1f0dc416e834c9c1b161c2ea4e0b8bb217c2704c6410dfd38162c384fe826304240c6412b8262006c0954e038f4e069219dc7230fd20cea700c4db09fd37fe1db841e9bfb1eac0d24dfb908a21826fbc6690d35100e334873687f30fe400f84029be7208c4494df18b2215b42e34def8b06136c2804ded903e21242f786a909e937ae26d85049bd30fc42824de7911a217432b4de58df614826f1c6fb063937761f58ddb89b2140a6ebc87710c619626eac6c70bfe17f402b83b307f5374e2c38dd189b214026e7c3f10c0537361ab818c9b971bec0a3831c9b8f0d741a74dc58f52224a6e1c6fb028e146a6dfc3eb227936f62f180309b771ccc3494db9904622143814db7904213da6dac6dd0e0536be43f84f70d421c0a6d6c5e30bc200c26d5c4db0ac1369627085629b430b247054d9d86b21cda6b5c56f1ad5366e34580dc9b2f218c43b4d918de6363e1bb8d8b8b5e1d426c3d2a30dfd360616786969af30ad46bac1db04ad35ce95187029ae320bc43f87029adb176c32c4d6b89a615426b4c05d100a48748d39221001608526b3c08f095a19326b1c01b03f5358639987350925357e2c285669abb185442b86ac9ab70144053436f86660dba6acc46925260ec48804d5780a608026aac3a7086a354e204873d8e7a01c244bc05b112e446409e4d5185320da26a7c6d70401353601d80eb047611040384d49807610a42048d478e7a01ba6a2c045014d3506010818e9a7713842b04d37837e043c0c64d358aba1f2a699c6f30e9d34c60dc82ef026934be27085810b3a1582696c17d02a134ae073803f090a0282348c6910e6d187e30c861f0d9934a617788b49a4f16942e64d2587760ee43664767811a0a7c19987669a4316242494d1f876a0fea68ec4d909fd345e344874c9a2b12943264d1381ee47ba688c063038a0372687c3950e6d342e37985a50ea13426222806f1a031dec67ec81d099933ee0298a3099f3071c0a84cf5833e3c22679c0f91967011c6594cefa40204ea676c56d10e133a60b7859699cf14fc0c34ce586ea0372671c1c91989337e26c87dc99ab170c2634cd38746101a667c05707f53336303841e999308540098408998f0a5c306867e998b0aec8844cc1a36608623b0d1170ec132fe3ef888c997b1ccc34d4cb9852e18348928214996f44e40fd4cb585ca049a659c17123a932be3ea82c4995b1f1c0394cab8b161cda653d111040532968d683ac994712f4650c3af083d327e1d18408993b1bcc3a64c9b838a31e6083815098eb06cc080923e98770aec145c4bd01b90a1e1458733050d2f6e926881697af204c2634bd3a22e48fa5e7d1130be52f1e3ed854a974347b440642bf8ef21f5415f424d811a09840ea824c876b0ed41d986cc973f01b48d7880c973b1bcc2d2874c96fb01b43e3c77123da48fa0f8c1f10f6e1f1a5bcc04723a92dde3df9117027928c608389f582da049a4f5c15b1019279637d83228643480409e431986321afc19049e3820204f223dc06508f525fe25992368ebb01643ae424d852a09321b2c08906c924f602e89e28e8b1c443a244d589aa45023b1c05f0ec524de0d691e6882301742084931811a4a7246dc0ed247122fe252926e88d7023c235489d8966482a44cc2a31a39225e2559214912b1c44917489180ce45b2447c71121c5222e38e913688c306b42304889835a46922a0c4a30a81220638b926a90f3014c0fd48758e224572437c4451d8121b638e913281a7034c87b407180b201c2036c05900d901be02c806e80e7016403946578e26195a32cc7130cb1195638986548ca71c4c329454f8e2a153a2a5c7150a9517ce36885f28427017410940a1811202820c3c08b030d102e02f840a8813017c2044467811e119a203c05f080d103e02f840e881b017c206421780ba085a10dc05d0435085602e82148433017410c413d80b604f209cc05b027104ee02d813a826b016c09a4465811e119227cc6d309f113de36984f684a3023412847018d9e1c023a0c7110e810cde38b83368aa31c542a8454d8e2a1532435c71521c90cf638b833c86771c5c19d43398e2e0ce2382c6cf0e0913d636984f48e871c443a145f58da217d22f7c6d10bdd17c636885f090d31b54886424b80c6092a42ac88110e9212e44088549013220440448459102212a413c891111d202e43c88268f6f21e43db464d911219323fac8891015))))) (q (q (q (ReplayFast.packedGroup 6 0x1b3c1b1888e865707fc101886912260334014821f048a1f9c1c9856b0e2e1b3c492838f0656046c8cf858b12be199c04f8dfd0e450cae048809306563d223f3c24503fe1cd4398886912260334014821f04be032c1cd838d19c23bfc3f38879124a234446c820f131a1a0c34a4ce1848a0e3e2b587170d9e24943ec86e10b0616042c2918912be199c6b941ff8406097c7ac8019005207ec1c781ff1e2e33843348f7d19fd3c5e122891091c306144ad41ff871e2384122825f01220064014809319c219ac334895f11a207fc78b898a91c30e3c0668029043e097c04b8091012a024c77e8fbb1fee400c3b48ff104da3ff41c98ce1200219ac80282ef0902246a1c7c091012a024c1ca8ffb071e238477fc0910126099c1308efe871f0e3c0c28fdf1fe6350a7fdc38f072a097c00c802903f61f9c0c28cff1fbe3fce1998f489fbf467c7dcc7e311fd3df645c81ef12113de61228cbe9ecf025c04884989e4b09146a14f13812e024c2cf85649a8702547b38d43033206747bc4d439ece024404a8ed9032e3c4a67fc091012a3c940cc901899c3025c04987370d6a46742b388ff0122024c0c28ce119fe067c6a14f59819a032c04b8719071a02fa78bc09f03de3be26d7c5750d9e14944498871104636ba6a5c66112bd265e26984f68fc7025c04985830fc5263e697891e91fb22a408f88fc924f176c122845f0cb1238677e826d1ff91f9e048809501263be47f882631fe51f8e26d85668ed3006401481fa865723641778f591f72067c77842038196009c0a882030ed20cac4894769819a032c47982030fc623841c691a30de61c34493897d05ae15cc0c283390fce20cc3b486a10dce15344c7858f0d061d323b4c8f30fc6080c065870d124e0b5c06688e1071a468c3b4897c91c3009c065815111c20244049902b201523860b68f4891b302440498fdd1eca067c77d47e391e6032c0138151040623643f1818506ba0cec4938363132e1bcc470874e997f1c5c04a8093067a352c65f49799a9e0a3a470c675124e0b5c0668091012a00a43fe8227131e264c2ee88e111e223b41ad88f78cda0a32478c661048a0cf432a88e790c61f92470c09501260b3c46988e1041e3fda470c8ed048a264a46cc027019605448d1833b124e0d8c4cb47e392fa0cee195870c85f321dc42685ee84070cec47980cb004e080c17c835d0ad61cd40a88f1711e21f8c47388d906c623bc4708f6691cf06147be48d98d9e1c5c46c8ff50e461fa419e88e1848a3f8a3f1c35d012a024c37991a30ffa1f8c45e88d91246249448f863b048a061480447e380520334379835d0ffa089c8d1809511c20ccc0c288cb0fc625e2470c029019a1bcc1ae87fd044e23844c6809311a218ec1078ffa91c3032c01386f306ba1d442888d0b02a20e6447b816f08aa3d9c12288e70a5e23827b3c091012a024c77e8fdf033e3d9a82cc8630ca90cee19d82029fc724941b189949efb26047f18f7c930326041b1891e9fc7025c697858322fe0d8c4c4852512e935562548d549b2f177c366497b803200a410048e59b2e19523f1c63b041e416219dc7350e62024404a91e285f3080c2b587350d9e23cc38b80270196054409980cd1fc60e348d182f902da0e7c16788e5030a1f8c49288d91fea0cea472c717123e25ec47282d722790be606580cd11e6080c7f1838d22da0be23ecc18512f50be647891a30ad604cc3678717104e1c8c3ec87e90672061417c891e8677091419d51a3812e024c27085af0ad1462e38b8826a2db080c39a8731012202548b6828d22eb235c3308910a2db080c06680cb11e63f8c1c6917502660e4c16b809701220be48d2916d0fb2061438787e11ed60cdc32591890b0625ea8bac7350e62024404a8ff523c623627f1c027019605447a48f178e6a4a7a17cc6e105f13c0e38b913c92073c5c781476982661da2478c2d711e1080e065919711e604cc06682031ba2240c48f82d71fc60d741c68d27231645b637091a29fc7465c48f8dd11e920d8c4c08d0b231623dc7bec091012a0ccc79c819d1f3d3d260488f491e2f45b47be819d1e2d3d2604880931e05240e2ea89029e073c0c7f14db986ba45d2481c2031ba223cc481917f030a23da481c903030a1b846e88db911f923de048809311ee3dca6dcc5251b723d228d2c09101263f84780819f1ed1468e17c8703110f1db444347e38dc20b5c3b4c18506721da43f14f498ada024404984d30a4a13dc47bcfed033e3c32101c0cb004e465c4798151019a05b4101835d071a349c47f919f09b213fc7a488f10d9e1c5c16b89030ae60614297833911ee1fa41f383eb0e4623e43318908a33f009c00c812e8407465c10188fe9feb1984492420391e60614065802702a205b48cf801906b604bc26c84ff012602547ff80911e02006401488d7013e099c47c8ff507e2080a8cfc02701964a7c0a8519d804e006436c812ea33316442a65197812e024c8c6c4e10acd462e4b2852512ed46264b78525130945fe48e8525124145d604a8093202241ec19990908ed71dac27b4f0b833e065c785517386b60b3c1cf4db79b6e21c28b7cdf309e93dae2d285d29e93024404990111e9206648164f039ed6067c781516d832e066476f4f21833a3c82815cf41033240aa8b5d011033a3d228aec2b103c208828a4d187228f) (ReplayFast.packedGroup 6 0x3d7a6f4c4d90b1637a2813c6dd0e8140968138447088a4094815507985de0a8c70c502b80ce4312813d02500ce018481385c31d11409e812806100ce3afa812c42f085a10ac0308eca9cf30354012901e9cbb0e9c2324e4d836646f26a0c0d11a81392e7258e5f1c92066472e4e4b9c9639340ce8e789c97067c0cb8e4aa03f19ac23a501d80ce0184737842d1cd1354e00980051aa5406633485fca01f0f5c3fc87728ec319943b0500d8ee247342034d4987463522805c06700c61472754c22904563aa2803c6ed00ce018c26c851ca00b3ac40ae8e7296ef2ddc10d4eab84523aaa801c0ff1c4d3a4621a8fb49d0b08c47484e819d0208c47425001846608ec80f4fff86ae0e6a7fecfa51cca08cc7cc4ffb845e08ac8244ff78026103a7fac5df0c5925e639789789fe71ddc401842f1fe3101c003806e9aa306bc6a84fe3852e24f23b1c76304293f7e12e825705ba3f261ac834e9f7b0e8c21284069f77074c7bec2a504293dee02280f500fd3de625e841e9ed340a411790249ecf0adc9564f598192031c3a5868e9e930ec42394f418dea1d3a2aec55d22e13cde8b3821e9e5f151c0c34f17837a0a9c8fa49e38366278a789c4e3077e1b3277fc01d024d3bf602a845507f93bce0dc813c9d0703d40404e518d9a383e25c83bf08e936e643b88630ca535ae43188309a970d5c7074ce188b2194a65fc9b5023e2d024cac065044200a406e498f8ae61c5416b818522a5263638e83570e6d262e34186f10e99261636f86fe930313644bac6fb0d9924d6331893492df011c0414965879e257e2ed85ee92a71bec28d493b8dea0df43a8493989c215846ff8520926b0f3431f85ee92571b7437f44ef8d5213bc2f949278bbe17f2492c667013e248e43b880f0919248637d8516923f15b42c8854a923b0f7c1f7803086d7006c1b5491780a202b246ed05720ce193c83848d9841e41ba447c5df04d7106431641ff91ee026e04d826b12821b3c48b88dd111e080c46088d9013609ac4a0891711820334014821f03fe237410180cb01221724495809f1de63d2c799863b0c820bbc49d89391e8219a41c6891b8d061a4a48cc6cf0a5e15e46b948e1a0fa3d2c13190888ffb1bc43fe48ab86ba1d3a453c5750da61f6616b83631e05026e135809b12251d860f785f48b8f197c493445d8bb21b443b743618052087a135c1ff0e19090672085c6813707fc101809711ae026c135892106c2263c48e857d1fea229c36787170122021c04a8093030a1c8c44687ab0fb635ac2e4891b013e117477e8ef1034a068c1208121023a1d8423045c98b1226321b0c7e3123e061404a809311563ffa135c20303fe235c1b08fb90d9e033404880950052024c2b9818505ae1c5c7ff8f011f7a09ac39187e906720bbc10f8ff886c3235c04d81ff06c21b3c2e487d912d223842bf898d12b12386122866105ae3c0c65f8363030a25d478989648fb3091433082d7012202542be8cbf1e6e066481345c9813626144b788d703fe0d8404b8091012615f44c6895f0cce027c78087d91e2615944ca8fe30b910d860ff88d7013624642c0858912460b5c36782450cc215ac38b8f030e4632fc1ae87cd06c22382491c8d7013607fc48c85890b02257c3ec8934923315ac48c858512ee06144c282d70cc23de248cc1ff12ba027c048809501263cdc6708f00917b208c27a47e78cce352a04dc8d70d9e1c5c0ff8203012a024c2bc88bd01363fd448e87230fc61eac48f818509b21f9c80388ab848a24923f3c5790a6614bc45589190fba246c04f81a5023605da04dc8bd11ae07fc101809a8b93163c44a409b8d9e15e438b809b0cca1c8c3f482d70dc216ec2e487e312461f6419c8db90a5e1f9a491c7170cca223442e82d7048a176c7818cbf0caa0d740c286751a6626022e4c7170cca1c8c3e6888d012e024c4b782450bb63c0c65f876506ba061426889651abe159c4ac836188c6027c15e827081371b842bc85bb0d9e1c5c04b8091010e025404989231126209c421887d21ea1c0c29787e705ae15e41228f031ffe3f2479b907906c20d7c04d8199237a128425585c88fcf0244049918912a61f8c26c87d90fba1f9c7804923812e024432d86670cc2352c4c5896f0b160fc424d48bd8af2235c367871703fe149445e89230dc21c0c43e88270cc219944c54dfd8cea1d0a491c5250122024c7fa916b1b5d22f629285790d9e1c5c45e8dfd012a1b3c38b8ff5124a1c8c12287cd20fa191431d8919124619a42ef85ff0bfa07b41f48273013e246a6fed0d710fa45d441348bd8af2149436787171bfa209c43e90d7117937f633088d099ff3dec7b481991db924d604b809101263c048068481201d07fe0ff8934931b19ac7b3493f8cbe23aa49ac8f711ad24be2bf857312b524a60488019012a00a4100828e91ef0d6c0488095059e23da0ffc1ff11e5236649a857911b221f44138713127d236637090d721b21c0429289290c7624bc49d84d911971bdc0c0488f8cc224fa3f3c09f12bd0cae7ba81991da907fe0488095012607fc19587e71a86467c3f1858b119623140c2809f1df91f9e014825f003207ec3f38093012a33fc7f847e7819a00a410f8091012a1f9c44788d91e5e066480e48d9812202541158e5103323a0a447c0c11966350a3f3c09501263fdc1169008871f)) (q (ReplayFast.packedGroup 6 0x4bb60a38518a5d7190454340d581aa4a4a973c6f70c611bb63768516a5cb0efc1d885fca5c307a40ed85fea5bf4a4c96ec4b90d254a3e12e802f252535c636e85251ae2247a450d28f11414b6e2728030a5b314942948c10a5af1b1c35d8516a5ab0fa449352d1837e043c0c752cf8a4a35ca942c71125094b061ae8742a1e7326463d871121e6247a789c6eb0c4d14861de802d0daa1c7437685211e260b740a852bf8bba375a48fc4d3123d4af63798d16a57700c417292b989ca1b32480c6e91a2d21be480886ea56f18ac31383150d8e148295ac4e5029a3792959c4e502314ac633a8692a55b03cc0c152ab8ea24aa63578736a54f0b3c34d52a389721a5a94fc52509f14a7636a8736a5370fd494cc1f90c054a561f48452a51f21fc931528d90aa2182943c6cf0da62d1a942c82710fa498a941c63918fd386602d8e189baf1c4c6eb48f58e22209c43e892a802f005c47a52818a46149460d527f8dba43b293ec87d0dfd49ee5a08b4524f31b44930527383c20ac412e526f818e031412e802b031949ae3748750a4d30424097526785521a6a6bfc36311024ac43a14d7b9af616f42e18d7ea4c31c4c32e85db1bad495638886dd1ae5494e95187049c5335ec71452518dba1b845854e358e2e1c4c58a4d7b9af6170471a4de78e26379a925c5230a4a2ca2924c7110e262dc290ac5250a4e26ea492c57f124934b60e38d2c8ecf06d43b3475d81da1d728f9c6692429446e07691f2a00312e488d49798e5625e27f9c0ed1fe53da68008f68a48b13846e148d98c762362920c0f3058943f602e90fca1e31294878473d81da1cf244bc1bb112d0dbe14f836e997308c465c4f218cba3c82662c0911989469601e91a49e5f06dc79749658cba25924c0c6d91301448e2589122a47b19ac34d4931853e24c245fc0f1117d1d660778758913b06f444e51d98942476291dc1c31ca509e607b82789ecf07147b34e438572390a230c05b08c121b61ab886ca1eb1b3c87a455d8386157213dc2b304f524fe333893e9d0701147414d35838634d291cc01d003e48de12b923581b611d2919c5dd0cb148c62b186cb224148be39885cca45b031c0648257005e11d2914c4bf056a0372913c71110ed489635f834ca447076410f521f85ba0c6a90dc37d1e8148661558224a42f00ac00d8200a42b1cc43358dd107f1484e0ec8222a42300342034d53910a261210bcd53042d482e0ad8fe6a40f46bc03751ff809249728fec3a308151d8e6a98762a3ef12fc0e4874b0b71449e37984e10b5e145a86ac5af1b493fb6029812e9e430f4486a492d925a3c847f649d78ae6275a734c6f90bbe189a480c901224d21be4808ec710de3b2a480c9011cd139667468e59033e39ba8fac3d1079e290a2aec1170ab9331603080f5198947ce22285c3099947ae8d9813a9a8b03d46a251e7808e041c0b58128a3c7136c2b151e1838604c28b1c57322c5477e36683b523b7179c018517b8dba45ec3a051d9874a11fc23247ef83c21fba8e8c043087217b41eb51cb803e049a8dec6f70c4d46ee1558220a3730a6407990fa84f309e48bfc051014900fe21b8485007e039c25183a31f7a1ffc90e87f9102e0f5429384c6a2d74874203501d8cc617ba7d6c5d90c661c0443e884910e61c7c2f74f7d8c223df27aac58b0a093cc62b784d309e93c361c9869a9d131d0487087029cf7074c80e4e758236374a720ce410b95394e2af818e867f067c729427b867e09ea72ac1fb0c0535062c2818e9987067c79a4967833e3cc24b1c19f1ea9005e8b58016925b067c0cb8f0c916306b43cfc0ff247d005e8bf80168c5f161424c449181d2073a00bc62f00ce018475f80170a46018403380631cea056408d80d1004205d474488b11cf63eb428c401780c2019c08d80d10042259c00b818f1cf5005e03080670236259c6a08e5519861e7c0618017014e029424886731e36258c0c28d9d12591246033806109223af421b8eb49d13018403381971d11350603080671a82067473d496780ce018c6f785190b3a21a44b3852f12e146c63638504a35b162c28351a98dee14828d2c26d0141467e3c7881d09954626075822f052e45b63268e270ee2000c036516b80ce0184480912722d610ac7634901886624028b5c06700c2449c7654901885e10d4866462f884218bc480916d231210bc2148433233e45ac85c519f8baa24028cec1d7127946268b6917f80ce39a28bac29d245145b6480862f0842019c03091751d7e3af421b916d1d6945d6030842122ea3b14211916d1d7145d60308421085610948b68eb69137226c931516d8baa45ae012801709fa16241fd501d84523f8a702c4d91c093eb62ce818e8e0f1ba43834e9182ba06b40e747ad80fa1eb24cbc56f132d39ae2c58d1c92033eb44804e699cd2111422390c49cd3430422490c28c5f39ac03380610c5e39a2735ce6b085e3a42735c061203a39aa8a9c803243a445c9108009247d40962ed865d0be13eb67d69024a27b177c2ff4eab8d8e1aec28e4ea19d563a82812d02500ce01848938ec6a1b317642f74fe78546340a7d6d0251f5a3f9c224806721813f9e03390c29f5b10cc21a9025219918be7d784491f5918ae31786bb0c553c6e2c58dd09e0f3c1c7f3819d1e353c1e0cf81971e0d40ae8f6813488071b5c2014f5f82b6) (q (ReplayFast.packedGroup 6 0x31f464a8c99191a313c38a84d30a4a384a6b8c6d31ae243ca98fc56f0aea31c2709c3d122dd247e33b86e30e81228e269916e85ab134c2ed86dd0e261b4c48f8591105e20c4419885510c6228c16a8d6d1c26456a98ec1ef21d94c465a58b2f0a4a0f44988531b969a35c45ab53198ade15ec2ba8c34a463190450a4905823a4a9c98692a7120a0474918530b805e095a918c57d0da611645a8924916e22d8c54d92310cca3c844468b5b0fb6247a97fc11f137949d696192fe920b15f422c8905023a4c2c2be92a726321c4c3698459111a1f6c9869274a63336f4986c27125bd4c2e96e8468a5fb1afc3648626a4eb2d345b3891f16ae3c862c485cc823b047432d872b0e6219a43358f2125fa4c2c93a8b4513161c4c5968b4116862bf45a3857f24714c163ad886304ea37f432952fd823a19b43358f21260e19a432d845924922cb45a28b49168215fc49a8b470cd22d043688b4508b236e433b87bd168524d62ed86d115222cb404f857f10e221dc422880f126a122c58e83c3089d3c8608e866b260e449c7904e798cd639e43368733012e1d4c91284b90d1648b406e52758e3a1ba493589010e9a11d470783bd0ac60d1c3664f21823a1164790866b0cd219b4918c57d24924c6242dc85b10093c86389811d0cd64c1c334865b08b248c479092750cd615f497e886916714bf636992ab942207bc97e4f219666027c2bd86d310ee203c7905231823a19b4335866908b22a5c54783d124624aac3de8a9ca55704743368459065e196c334866b152e2a3c2bd809ca4eb15ec62352318cda19a454b85db0cd62a3c32d91f11532194c4308845203a18dc4fb411da462047291bc5d90dbe49d26dec65d0cc22a5a582c6df160907c62928b58823b04742c2824303e123ee30285ff07ea36f20f8c11d0b0a174408e8585246e116408e81f10b0a11bc04b88fb168a2d0459f9287131a15e435a8db90ac619d495552c3a5861a6a969d2d30d3507c608e8585048607c2981c4e11241365e37d8d96a2df1b4c8b741f1823a4a9c0f85261825634120f8c46f012e07c44878585131a1ad42b18189229a48f2483c6d30a5218fc47a41f1a4924984483857d0da611640f852ab8312453434b490788b215f4369858508de025c5b38907152e2c0c33086e506ae263435a86b70ac606244138877229a227c43186950cea195c7098742a4c315f42c2845925561b4c930823d1a95259631f8964a55749242be86d30e3a2d9c54b86611a960d5c1b8929d131a1fbc5b286af243e1b741928d730a5a26d28f8d1f1153d49ee374874c823b48c408e52398dce1b4431992a4a4630d5c95551c590d22dba790c48b07860f2c2278b229c471b7c986411d823a0f162be927a823b04745a292a7078a04747114e55809e02b2711c45916821b440f84dfd8cea379e15e8698988f0f4432f86d3112621c49308811108a122c1338f20823b4a9c08e845924920f1498c4b3590ee218c11f49058da607c2244c65d26050476953811d078b09c496e847484e300bc00f8e5484871b5c4c6423f8bba19dc32941a38cc2197c547411d988e4c1c9538459023a068c39a855906a244841ae86c905ba4c4c36981f10e262d9c5b28a9716064504372882716c2227c6fe8f1283e34ac46dc41a3823a4a9c38e93130e261b4c22c889310220d5c94e8b6516722a741e8809f091504766239307254e0cbc22c811d0e6a15641a8912106ba1afc3649313034607c404ec6d3013a49820d1c7130da62d9c54b86dd104e450444f8b6103461d0a08ecc47260e4a9c197845904e20d5c4c692310d6e05fc1a6835d023a1acc3579313013a07c63698b3b166a36e40d1c6750c4d047604693130e261b4c5b38b33152e241436e823f0486027c3a287231126209c3d58811113e068c0d2848b09121d0c0d880f1024204741e284a7238902761e885db0e261b4c44988711b72204442282a109163c8480e809f013a0754711864103e109c698987130da649846f3872316662a5c33a87cd013e09c415e8696988f311c91c927b8afe2cb291cc57d188d48de36a898c988f1164953823d246e48e4623927aa57f0af434d4c47a54e48dc91c87ef047a4c1c22c92be95d30d5c16e8371069d2b4657486650cc62b42574cae90cce311a981c6610cbe2b3295fd249257e4c62973c64113ed4afe3699303260a498433a85d725ce4afa933d26704ad4c663699318a46f00ac0169236a6332a6c5b18b370cce0f4404f88931022122a91cd239263200bc72ac3bf0762395298cc47525c24452616c57d0af215fc6165317809e029a98ac57f186126163198984a627197c32e8b32a6234074875892a966b2ccc59a86771b714b3e36e92cea61f13a40c58562a5571c741bb92ab0ea21564436c6bf10d94c363198700a6170e1c37a8750a57f2ccc5b18b610cbe4afa6f9cdf309f1388638e82dd1c414c263208a1ca6074c0c6f35307876e12d423a53059bae4c0e32f927916654c06227804b08a94bfe25c868ea44b48943a852fd8c824bee38985db0cba4be688985f09b731c4c2ed865d1b714bde2ef92f58dee1b326cec71d1b394bce38c92f2a51f031c064928e94f7191431c8a7a938f271c606853513cd271e2978533138d4bce37986cca5e32184422895e81ab1b3c3688b64804b009406a52ef89c600c26b6c65d1ad9) (ReplayFast.packedGroup 6 0x177c99453378cea1d3299ac6890d2509ae37b826aa6670ae410f533188321152997c1db23414cb62ef8600a6570c946e55329883246f2993c66922794c9633485fea5ab1bcc73c513f85520e6a618d13f0e052b1e56386670cbe2b6a563cc310cc22b1a0d1c1a325aa2a6a991c14713c931ee6a587ef06e231ea990c01d005e0fea8ccc6a122dd365e36b8d9698832f942bb8bf689171c4c2454ae589a64662565cae50cbe19845654ae59882199c572531ba63618e431d8a449aa7208c6a9452b8a56272a98fc5250a5214b44e2531b97f6191453153198dc21b7c5cc524ba25a145a609c6e50e8514ae293852b1825317662e852f18012e9e62e853313c12e565d38523171527b64f68b2916ba148c5a349ed93da492c2978b1c93db2c842948b3e93bf2e542948b82939727b44e5852313bd4a7e2ba929ea6270b8c1a64baf8dba1b8436f8baea62314cc29789aaa61f1c543898b50a4a71b3c92952d58cce2cda95ec34f06a2025417151df812602541a842e385c60b940184e3f811e38fa872c351069e025435f90e490db21b473c51a18552095a872c37722a20d4415a874ea00f0d343f886cc9cf30ddc3a84e1587e20ec423a4e018dae1c7417185e30d99313e627865f0cc22b52627caf30cce313a63ec5dd0cee38548724c7b8df6487a451c66f25a91f7688881fa89171c4438a8c7c87e71c544514241839a09020d2c3b108f10096012931108d212e46c09311004a11e40178469077a00b406c912d06ae063c98286bf0a2d009601286d90b06122c0d241a1839a06820d2c025034a136c1f981a5004a136c3ee87bd18f50696012858309b6158c0c4817f034a1b6422c9311131a196c33686691cf22cdc4808a9b01aa49248d046ed8cda36721a0c6690c0906960d28025068244b47898479077a1bb21a0c02509b606941a083f3a60e1bb21a0c025034a136c2c185630db21c74335873706821f74987880f07e6136c36c8097200e380437591de9c03136c63dcdff0dd9203e2c18e00847f0aac34a41a5804a4aac0d2931108d24af40d2931108f20efc1de802f08d212e406d823f225a009436c845916a62ce45ae8b730cbe164463d880f16d531ce37c85e70d9918c62bc857318e508fe0d2931108d24af40d29311004a4aac23480db08f200bc25c8d8104ae352c86e931306ae0efc01680d9225a025c22c92e7031e4544318835d26364c6411f8b59169e164444a5319953e2db43199318a6372d9c11f8b6082d301ac0b453119e2600926c3c7ef069931de36386bd1b0d18c698286bf0c6231dc3f782b706a14c16890834f0566095a973c5790ae62d2a955c5870ba148be39886929e271b64335858b131938863678d728b8b13142e24d87843a18c2640c6cf1b0d203e7108c808f57110c21e84312165069638980250db2116426d85830ac605fc4c6865b0cda19a433581a501aa2ce454e857f2341122e917898c834b4c4401284db0b06158c0c486d9131a39e433586690cda196c0bf871308b2069424587ab25ce009436c8583131a19b4334866b08b21c4c26d856302fe196c98881a50dba13fc1e18d708f571164012871309b6160c2b1817f0db2263432d866d0cd219ac98881a50d9e21dc391880f0f563c4c955448b8bb61b3c335866d0cb61c4c59d8a9f013e21dc98c880f091617b498253198d9e4bec0f78a20834b1b3c6e381a5166543ae87586fe834b21dc391880f0f560692988c0250b061b644c6866b245e240273cc3771cf14bc6334892683ef178c0fb85fea343224c04f87a910220692789c09f034b122c0d283c3023614126e3cb33013e2a5a49ac57916b924162bc857f187924062bc857f166114862bf8b3284e3160c26d805700a6141208ed15b02fe371a04ec66904e1009604e8b450a422404335811d004a44b404b8905126a1a4c96184b9252600bc1df9310926b19ac34984b90d1e4a4c016931a8a431484480c935013a0474896845908d211e425c8901077e0ec4789930d089e4bc211fc677047e468487252f196822d0c978863516394c363348692a5e32d245a08b2d26262d0c58e823f079a4bc249ac11d126a19a486e85212619437633490dc926b24d408e8521120a00948968097246212e4949802f005a0efc98c931b86ae035c1b982b5031e0d4298cc66b0d1e4c4612b8d4b0d360b4c40093110d7e18b2988c35701ba4c2e12b92cf86ea0d32918c66b0d2543ce3308826926b027408e912d08b211a425c8d810e262d1c5a09313126936063368d8098a715cc2bc8c52a1bb4b9423c4e1385ba0d526b8c65d21ba257a640c6f718ed31ee11f91a1123d0276482809c920f19944134905823a0ddc48287530a42241a638c3cf12be22f645e884e920f12e4234490586ae0ddc3a9922509721a2c98592928a4319ac95342d5a226257a04ec9050e62174408e8905013a19ac23c8469225a0364290409d823a2414335931908f20ec4334866d0cb644b422c809d1c2631c46b88c8b1902241c2278c10813b116408e89050cb61ccc33686690cd60b5404e4c77843e18c216ac713263231dc16a8b39188e2a7216ac5db0e264c6463d90f305aa311c59850f3a4624c4263dca9505aa2a4a63bd31b16c9027622c9319065e2dcc59d809d16cd148619d852098e31c4498f86d315be31dc63d8c710cca4b3a709cad1263e)))) (q (q (ReplayFast.packedGroup 6 0xe72a20c4e50a3950fe2b98826a87b1b3c2bf9284a81f176c4268863281e17c2907c35b241d492e887924aa877015c5e4482b9056153282cc6d120b150e6308860d213919e602c8678a86f459c1115435812a024414388b6a86711fc8e8543183761e7aa17c4af1f7950b62518fbca85712a41d38406a85306ec09e542789e60f528f1c58323c55096336911ea84703ac038520781d2118401b9206a8431ddc037541f85460da2a0ec577104d506e331928485ef0b5c17b541987d64062a0bc58b09fd50560978174a8271b2435d831ea823160c2b0476b8ed61bfaa07d35d03da08f4144540d80ce019403186f9172a1b24191540b8cd20fac4935409839226341c65407856a44dc7ef538b8c464d2a7f9c4a31fe5490614d924086df06d41b748b182aa22c29bcc65d27154d7632e935ca537162c9bc4c538afa314a8fdc6732535257e32e895e9b9f19bc6e74cc5839233128d2c0e5234907de33881f697c31c445f042098e2a08224bfc2a712fd3eb63688faca0f3017483c515380b647ea24bc05b22a5125624b87310929501621d803b00dd500e3df877700da001410a4d4782b63fcc2179117111200440018d46a803022c72649078da2241a6f9c6d31be54ffe2b88870a7fb161c69353fb8cd2246a9bed14d26fa4fe63998696a5b301541fd4d9b8d12366a969c46f0ac11e9e2b984d3023e13dc3d3916287030e041bf80dc9f4f4b4c3494c598b3a4b645fe852f18b13ac67d38eb102ae3f3a9fbc59110e94fd602580828937024404b849aa7e7053428e8c990a354fc60a6831ea7df4e8c95c53ed8d96378a9f5c41d0d0a46f29f4c2b90d294f9e35e86bf023102a607a80a8a7cb17841f285fc916718142ff85e107f50fce2b783f2915b22cc2978533115922ce459853512a14f8e36486bb06394f8631086cc988331042ba857b17d12e5637c862c93bf277c5ca53dba7b60a329d8c6f909be4ec29efc08302054f7623c80bea5c34b8412e53db8d0e09729ecc5e326494d1e37d9346a0e74154765822b20e50b261478291059209729ebc1fb03b245929eac24504dd4f468288f4b04ce41f292dca0f0a5e285a5f0c7170e262f825e1c6670cc22f0a83ac093012a4482720c667098a15dc7205045a7421a625e4c09717913cf60e4834e9e731c6c9e84f2b9e5641d479e826720953cae795826104da3ce2795cf2b04c641123cad25b0f294f4e322863915094f469d18974a79f0aa412c497589c225d29e6c09d08e94f2e1548254a793091419b53af80ae17f298dd31b0a4a14a4607863b14914d3e0ed825a9ebf1b240ee934e9cef06fc08781509ac700ac6b14bc9876200c25dbce77176e14a45e44e778a4a4eba47ac6cf11e939b673b8f851ebe39b29e3d23f278b00243264fc3859e0a4273bce8b1cee05847e14e8b82aa055c74553c3a7421a5a9dac2cf05120e6c159825ca74f4e9c54e52a1a54202fa4efc9df0a5e4ed29e0c66714ad4efe0a391651bc64ef615b8220a77737fc99d8516a7730aec3474c998976107a57acc9915e94ede99d8566a76b2dfc5c1852517154ece37c93b1a7461b327fdcc230c76294a753cea71d263fec81e53af8a5e2eca9d6c1c90a314eae5348f3114e54ea6180851ca74f2c5c1228b6e993332641228be2a74b10b42238eaca5731bec95c4d738d9e2ebc6b953a385be4e8a9d0c0c701921a3a753d3a11d4d4e8e1708030a6970ae411049c3a696270c2998bf6a69714b429289c4a1c31b748704e898dba3a228c4c05d23112a1e31d8a8698b713142e549cba0d6413c1158eb08a5714ac4e5934b18b54e8611a82291d394e7e7599089045e41ba9cec91d27371bec27282e10d99317631c8a0e985330a49cd8c5ca2cb1bec8b24c8f828e0c625cacb95173530a66148c6f0a46323a9cdc5290a4a3052753d05b1ff63a9a9ccc05502594e5e085810d0d994e569ca905b04663a9a9cac23104763a72450c8a1204d441e2d385d299cb0dcc672446da20e3564236910ea727134c2b79342a7231bdc314538f8a3a33e428b538d88aa4c048ea538b8bb6194a9c4c6f90c5131b6388871318d94e0e1e89382a70f16944c5538586ee342a9a1d34311194e0e1e78bf0a70316a43a9537f8bba19529bed14d073d35ae3298d6b0a9d4dee37b86cd23b717948ed53798cd60f9c249537782de14629bac52d133d4dce3208a78a6e30f84282536f8d5615329b6c81d0f65047643e887b105a437c08e854ca63b176c32e931ca66f163c99b536b8cb62632653c057194d4c76320931ca6d3106422753678cd612729b2c64114494d8e319864114ed2b6e332865d15b5487e42f84591ad92f1e5e38846988f1c4c6234d8785ba361c90f536185ca4c12623c45f188d4d7e962877523b14a76335929ca6bb176c32a42d58e260b529adc7cd10a14d660f78998a0b321dc2ed9058a6af083c30a4c719ad6194a145c06705152b462918c708913122456853558d36165c22952fb8da24bea9a9c51b0a3a12ec2dc535185723cda9a7c5fd269b015c0fd50078e3a401a870c70321c21d0a9a5c53117fd49ee33a858f24f549563679254a69312dc234534789c61b329a2c4590786124a9a1c7db0a994d0648e85fc86530ca4385517780ae45dc1fd533f86060d323a0c827113e1d02872c37721c94cf6388871319314cee25b8474a673) (q (ReplayFast.packedGroup 6 0xa447b81fa9d1f07ec36485fe9c270d6c14645ed9daa17b47704387812a024c1c38e129d0b3a1474754bd819a033c34754bb90d2244aa5cd21d081152de0ff935b812a024c9ad546b812a024c1ac8350a6b70d5c1a852bd89c215a247dc66f11f54a6639a873307d21274302918524794a0633785fca363162c1f891b11b9d46ae389865f0afe209a7d6c02d09ce357ca35856092cb18fc4b24e2b8e321cda708c359193a094c9894c9d8062062c95e49798ce20fdc94c4971851e03dc053489b8b5e327242cc579104d1db6332827526b617ca30bc617168d1a1e1bb837d03fd185e1e88b388a9b1adc3978029012a0064048907512f2026a276c4150a390d8607f81388663144422842f58946103208ed4b5023a046c1b08175028e0cc427682f50dae1b542a685250b9b2d9450f81ef1539153636b84f1942e2d5c0f78a9489db047408d836102ea1a1c36b814709da07f46d344eda96a0bd61b086d50db227b422a811d02360d840ba86870daa1b644f684f116022d7437086d716ae10144b8806302661cbc50b8145082a10646d08b590736083c2ec835d0c2e13b417a44f18a2235da276c76d10b10d8608e86870e5a1abc35a833109e637e4708816f0baa0d84226851c86c31b5436c89ec86631a1c6c194b50662170c3438e2e823b1a1c08e81631b050cc636c8b3e823b047436a89ba823b1a1c36b86b70e5e1b5436c89af242a26d44d984f309da13c42948e2b135626f42e686dd0b1e16744d88361136e498c44d8fad10fa047441689a9066215322e6c72d0b9938ae3968d269af746ac2f74d779af635dc2df85c31c551e7e0dc879ea01703b4a024d178e5a169c2e742d58cba0b52641c5b51a2d319e6319281190527a629489e8981b30349408bf894cf503c55c496d8e561a4c961896d0d5e1ad488580dd097a145a4f4c52f18a9277633a90269307315c29989dc92e7149429689e892e31adc397896a92db1abc35a900a92d741d410148c98e561a4c463c4bd08a91a1e4638687119214a436b8a0f14320d843198a1a91931a1c36a8a1e8d0f232431b86410c8625ac4b683618d5e1acc20c86270d6a145c25f851d038e18b4395868729720d824b6c6d516d525ae36a8b2891fb1a1c34a48c9918e1b5c36a88c90a522d92464c6d70daa2d9446386d70a4a14b44648b230c761b5c36a86d9083252d4a2a48c98dae2c8c35a86af0a2e232428e436180c61b6406e8361028e23f2464c1c700c61cb436b872b08aa17544f3898300f6442a463c6d70d661abc36a86d90e561ad446388c912da318c4b5863b0c8a317c5fc94b72975232635986af0daa1b6439586b50c6e19043218c6712e225cca5e8bfe918f1b5c35986af0daa1b6439586b5118e29844648a670c7e18cc5228a63297b1064a5dc51d0c4e145c0e384bf0d0e0374a5cc69b01f21152a5bc6d70db22fe420c8c5ea96b1cb42ea519381e6464aa59c6f9064535ae32f845f0ae235aa9abc6e726ad52c6a2792190d2952be1a58d35200d156e15b8f36877b0ef42ad9292a95b4e5c018527da3c21582455c675115537b66f6927c86a7094c1a954ab809a02b2a4ad4951ba152a620c8626a94f0df43fe53ef8ce217fa82fc58b07e213fa820d3ef0061221e37985b70ea10bde1b186e10c760bdc44392629e7b070c79e4ea18b0a158217bc20f05ed3a668208ea11d314106820822f04564132820d041046a417aa52c0eb04765182a51c05901d60a5408242bfa8e608d415f54a186fa0e72a4fc4d9293b1bec0a3851ca9371b6438d85830e6d52662c89026a54316040c740a9808a02a2875d2a1076202fa4fac4d91ba227d427f4dc389b2370a5e3c56f09a6176c1e8901d08be2f1a4b2c9650a5243aaa4bcdd30b0e525602a84fea9270d8c16b8336a91b051c0bc4fe18da626ba780d48d1fc23c02a48c66f0c09523e084810d0ac552360cf8f009df7067c0cb8efaa0930a8c10c5009811a022c8044e3383b20c54719500f80760e94241900f1fcb03840384f85835e03c43c74f7f856a09727bbcf7720a24224114906e9eef3ddc11b822d20b53dde824823120793dce1c087509e331b4c2be88269e0b3c140ce81971e313c16782819f1fc93c5678a8ed69edb3ba47b981991f093d967b681991efd3c567b281991eed3c0678a81971e013f860ce8fe0a917067c0ce8feea91307bc5b2548780921f721b0c36101b951ce01c9472a90b08ec0395005807201ba7e7d00502ce056c7e75483844a08841859166a90300ac093547fa72e049a4fac10700aa27d2a3ed13704a951ee25b855f1e9151e625b8f48a8ef14fc0c7547585324702a39c23500d951c61d384a9081151be01a806ea8cb006ca32546d85ae0ce2a35c1c3031951a63ea8758a8cf0c54184839ca3270a6c8c99240a8cb00b41fe546382aa3b72a30c2950589517e024820103f619c42fe545d83c20ac410f545b820e48140a85459a446012406391d4a257011c8955457808e04b2a2acc7f18be149464854539ad21024a28c00d002624f266ac42b19a91d5e3368756a89f0ae4112544d828e05ea566cacd13f9512e25084c8959b21a4569863b0c8219145678acd156e497620c86f70bbe4bc499383ef24ba18b2a24c5e5083618b21dfc6c70ac6159c1df933aa88f12dc23954458d961afc28d4bd997b20d8c5d1544386f6) (ReplayFast.packedGroup 6 0x3b9c06f80c72a023b5c749950304414ba68d792e89d27037c07c8e491da6540476b80c72a0a3b8c7498220aa0b3b4c07c8e491dce037c6a34e9381be03e47248ee71da600bc0ad80c9083e108477490050b863a4c3bb550399ba336425184a51dc63f04775550182b606b41158fe729ff3ff476e54fd82a6056c0a88ecea9f706c476954f9856e337466c802b022a53e436692b90dee089aa7cc02b056e186ca6982269adf12946b7528f80ce4a3aa7bc0f91db6267c7768231046e3b5ca7acedd1afa3b524cfced31dce03e403d8ee902ba170c4cf94f38d3653c639885d4a51f0d2425d81c91c6e53c4772855f251d53c625d81c91c6e3ba406f805b0942023c08287b102ba170c0e754ef8c1a3bb29e3c817102648049e354ed80c203e406e54eb835e0a6432654e9811a0a7c9104e25876a3892a73cedd06123b3aa72c40929c7183c77654e187263b72a6fc02903b23b54a6e81e1003a020477681e5089a18042f68287248e3b9c7748ed30b86441c53a42879db23b5476d828704c2537aa6ec1e103da03e476d828729b9537e11b8a04a9bb078476c82611dd23b9c76985c319ba33647e085d31dda08dc50154db81da01c2323c6470811536607984cc8ddb10ac7744559856a12e423a8469005e156412e86ed04ad535e1848edc90b712c4206464790b6191aa6ac4b70779534e1818edca9a30e9c1d28ee31dc2113445b519d811a4672a64c2311dd94e7e8dc8eeca63f4b0440b4e7b81de06c413d4e178c963bb2663c55f225932e676981ad263d02be057860d046245d43e187f31972193c9cf8ee49973331c3f6c4a71dcd09ee306823104f60234045800b1db23b4465c83490566097c12c427b852e017449e8e7b232a07440eb8ed504be3b6413d8e170fda0d14982539f84623b9c8dc8ee3225a53249cf8edea99306f40da8eeb0abe3b42a63c83b10354e7e77391b91dc60a5c9cf8ed1036606dca5dcecf28971444775539f8c1a02ec2af8eeb03763b3c08790ef1db245d43e1881d0fe613342c986809b53023c2508da8a63f14447674d039d9e3c2468152f58ab63b728dcc29b01e6128c02f842d25ea490411882371dba3b5c76a8d7d1da63b7c0d7931f1c3a0e8400683a72372060c77285c108fa4cec775531fa5ea490411b8ed51dba3b4c1188ed71afa3b7c0d780f305360b0c12f84a300be4874910808d0fde3b6297ac60b085a128c3e992c1a43a1032901cee908623bb281dce4908663ba2816c74b27713fc62518ee68ab73b4c0d581b1035e3b447758edf1cee054c0b785111c923ba477184330ab648749218ff08ab7142c2898cdd19b21f4c816855b1dad40b673b816f1c920e4c9018eda9ffb0e4c76f4ce99dda08b476a8ce91db9219e15384a7083e14443038eeb1dd21cfc0de868121e220e44334fb982de3b727b6c611074612c420749d99b361a5a214c4291d7210bc85c4429884610a476249c38e263db2295c52b13864c7c29a852f13b13c967928623057212f47dc838b0d1d3fa6332866315a93c06296853318a933fe7808cfe9f83142428791669f73188ca274e87a05a3a1c0af8fc09eb7057c0b281671eb53ec62528ca89bc74e8c6f14f9d829e254a7b7c9a5023e2a427b6c7150e2e2f527b4cf691f62120c7734f69890a11fc7724f258572188c25e8e9b910e1a3a74cc0f10b86110c26688191d271ec47484e8f8b62147a6fad201116125a64b48df49d1b011c0974e858dae091a740c4a30b8610ac2664e6f803e107a72cc08d2991393e0d6813a9a8711fc661864f1a1b20543ba84669a1301540974ccb809a04ba661c47f28952fce39f8bf2948b29142928a48995303b46844969823a34324b3cccb023a32a24acc4b3126d24be79e8024922b389c24b8011080d2316462905120de08ac75948c5918a08cc1168e92918b40f411c8e9c91874e549cf4555838615548cd433f9186245419f8e59198608bc462433f867e08cc11d8966867f0cfc118819f1c9d24567b48e811d1923ce7af81fc91873ff44618e6f045e3e72468c115031923160cf8f3e9187531c1188e628ddf3a64377903b1d091bbe74c8237047208b474d43298dde0ca245cc0f9116f012c040470f88724302325c8f71172192c00c802903f64c9c486464b917219a400c802911ee192c7478fda8c9722e4a5d863b11ee22dc468864b0c72230ca6588c508be197c2ee870f0d9e25a446048d789b24bd2387c53f125d192e01380190c963ee4097464b91fe52ec3f189591222350c387864b0c9e235c8d1891491af1c4c36786dd11ee235c122882711e6227c9608cf4917352ec45c890899eb025c04a809306a20d5439a86cb0acd25de45b8f2511a1126e337849a89ef134c08f84f692d309146eb48b98c8222e2496c92d1ed925662be857f0af225642e48968925f15e42b9892f0b9225da387c0970122024c3878f6f19ea3fa27b7c0970122024c3878f6e8937162c1f8849a92671c5438b893292bb14cc92a495ba9a225742b6895aa9a315c42bb8976a99f163c49d54cd87d63472638c45f0cbe31c42a554cb812e02441f48494a9930a7c8a954c7846608ec7cc4fdb86ae41d2685c37d1a1536e63688db8891b027c246432b86563d8a787cf0f1fb606747ba503b846608ec11c903aa98b4874a1554c385ba41d2788c19d1e2153069938019297f))) (q (ReplayFast.packedGroup 6 0x31406b80231d9e27ac0588cfd043e007470ccfb923a933f601194e693d7008c76780c501ae054c4f58e4923aa0074a6b821e93d7008c76780d71dba32bc18492228047008c4f58e4911aa02c2011c0c501ae087c00e81d90046054c8ea8caf1c91008ea2e8ed9011a035c10f801d044a016c06280b101023b4c2108e190c46008c7778ee91dce3b7c15084a701e2170c67e8f849c33035c10f801d018a02c404084211da6517476c808d044a181c0d48ee31dce03c4251840d122a200c14f91171dbe48fc0e08e2c93d727ac062821d05d204cc7698eed1d323b6c11b8ed5009213048ea820102a6177c774945f089a3b8ca818ee693d7031406b8221044a00748ea83251db902c67768e4901ae08e476a8edd24460c241818ecf01623b4a218c0d704423bb49c58ee3043e0ba430381a91dd210c44f581431d9e04ec3cd92cd1fe210324f5d38b1dc6035c1108eed1dd210c410f82e90c0e031470c89eb1dd6071c7678ed30162393c8ea879b00964b348fe8ee093d74e2c77180d7043e12bc4f5814f1d9d38660e293ac96fb39240d481d91daa00e46578e191dbe07140e08ed31d9e38b40748b7c9c333b4c0f08ed9053e0d7472481d9195e023476a803900b206a407491e51c323bac77681c701623b3a70cc4af1e4a3b8a657ced504723bb24f5c1a901ae088410f938b0c0e0ba47718eed027610c44acc79b259a103249bcee9018a035c0a988d51c923b4c8ea815d003a3b3c76e89371dae0c2410f493791aa39240a980c51dd23b4c0ae8ecf037e3b44151805d0116021421081a91dce03c46b748d59da61ac60b38ee8850f03b477340eb8cea0ba406280d7043e517411281d91db23b5404682a101d625641438e4881d70ba406b821f03ca089433a80d901d6537c8de447b83520a9c25884971c3202340e5c00d1db2103c303915c81d73bb4058ce4901d2035c0588eef01d61ac411c8ed52446451423d82e90c0e3b8c21a81cb1dd6070c76889eb0f36445c966877700de001c2a08ee68d6303ac0588eef1c9203a476f81a901b2035c02c8cdd19b21ac417492971daa00e4a27821f28ba01b430386210c463b6492191671dc653a46aa84af1dca0ef477546b19c9203a40d486b11daa00e4974806c8d6302c47778e4901d211ec7718435039601cc7758771038647b415fc9eb1da103ae72480e91dbe06a406b8edb053208ec07582e9195e4822075ce491dbe0a6407492231daa0afc12f82611db2078412b40b19c9203a476f81a901ae02c40758ed103863bac39f88d51db608ec358875905d21f4c911924328e63b5246ace4901d203ac76881c31dd612cc05881a901ae0344065805919ba336446a82391daa3b740ec922303964514174830b05fe3b8c30e86cd022e3894770918722924f143b848d59dd612cc46a82e9252e3b5449b897fa8ba023476c48d59dbe3bac39f84b30cea03a40d49209107625fc3038753228a235449b8ed48d6303a411d86b106d911ee06b86232249072e07484af1a8e3b9a075c0b10352392404581cb1dc6182c25884350ebe03ac11c81d91da9072e099817f0396337466c8fc1016239243f680eb8202022c0d480d708f502c606b8e4901620a84153829b1db23b7c76d81e1038a07047698ecf1da2056c0758ed5007208e45cf8c3b85d2087a075d297070a438a057c0670c96037471b82b7055a3b6476b8edb011a075c61d80eb1fc602bca85c4471dcd164e1528233093e12ec25a86811dd63b9c772844701da36a42c984cc8047337466c86230c4a3bbc1438eed22ce3924011850d1d9d008e0ec8ed5007208e40f08ed90542023415b80290046256406e849f09763bac77381bb088e5426076867892b3072476989591dd50a1e0f081d9056e179c014801d23aa0204a848ee3082e11347768d110c0217b40bb8393050d54262f3840523793a4e1508eef052a3b6c1608e92842f10d4119860f042d541ea2e8ed8aa0b06e4a744e999d9e0aac1108e9901f202048ea8153055608841748ee91da63b9ca8184191dc5540e0788e4f23673a0440e879a9d333b3c0258edd064a03e40428ee71da63bb4774844f0c463bbc2538e98a33f536c11c8ed51dba0c2494b4fbd8946205c90e8fbca1e30e9c2044d99a1e23b9a660ccc10275322e2108441083e0ebc7704c3b8c96183c3068ee318763bba433c333030d1ef677784a701e6181c14980db0832219c767805b037231ac76b82b11db244cc41d867f0d02193c39f8ee51dd61ef48964c6b8372016c1778b77244247e4926800f04352dde004800b16ed219e20d886698b3181c21084191dc6017c6cc47bd883619ec2888ecf2676181c2af8ed10f7a3b6c774808d052611f462c8ee68f7b0a4c15582ad1dae3b7c0eb82ef0f7931660d9805b01e64ab48cf853128011ef610d91b313c519ee77784b1096612b47718eeb1dca3ba420c9307225a3c6c2ce85af0f7a30a433d8c59184a322c2918c6aa89706b40d7873d9d9e0c5476f42c18c463b8c77680df0192031406380c10e7a3924a768ee71da63b6c14a8261046e0b043eb881d1d023ba239ec6231dc63bb406f8039086a08e403887711dce1cf425184a71dc6188c777473d9dce00e4303944b0e7a3b8aa25ced301be016404686231dde0a8449b864d1d9e06c4a2555019dce128c252944b1dc53a4e07c8e491da6) (q (ReplayFast.packedGroup 6 0x95a3d0ced7053a3b64149802b04ba0a9477784b91dca12f477183a7097e3bac773829d1db20a8c76f80bd01fa0cbc1a48ed11e5e1e8490e86ed29c93a6e1c98eda9d1f02e40de855b060a3b7a680ce49088a16f47478edb1dda0834680900500e63b5411991451dad3406252820d1a013a3e72484450b7a12941068eed290a377ca6c4e2d8b7a3ec2686c4a71dca3da446a864f074a343270bc1b11add164e30682a5046608543e1881d0fe6164a63bc2df18ee31ca698c29f1db133f60dc924300b60834a748ed90ee2473409980090022193415182991dae3b6c67e8e4922ba181c31185411dc533f60f08e9928b933be0dc815b19a64ba4673c20d19b702c40374cd38372016c1068001000e000c01c81351daa1e6c9009145259a181c2a08ee30c463bbc660c4a7054e48825bec22f2845288e204921d102e22fa4f5d2cd1dc224dca168ee2938b131c23e86470a3d24de21085c3041a133c23e930691ab08347728f690942131a45ac1670eb91e4e25e8023055e385ca7646478a7e165224bc0e902ce01ba205c60708190db624b8406845b3bb411683b71dca0ebc77083a11dce12547b484a11dce10e41068ed31dd2170c5f484c7102e1fec8e88ed50f7253ca116c4bb1da632642888ee91d9e08b476b86231dde3bb432583b91dce129c1b643b980460a4c14d840a86db06b402d820d0b86110c9e384cc845b3bb41dc8ee709763b4c011864b045a0db41498297081753b476d436d9932181c2888ecf035a0db476f820d233a500476c928f1da10ee67738ed30a223b3c0d685091932181c030802319ba336405e84a709423bbc772861f012e3bb4116836d1dbe338c3a582bb19820ba41c68edd05c621a403a832c86db0bbc8f59048845b08b41188ed50f723b6a176c2691da5008e1768e490046108477380c51dd222dc21b8ee085db008c068cee70163111c77640239dd2008c76b8ee70162129477581c91dbe071c7678ed3038638b40688ee309423b9410685c302ba34c43cd881d099e11f474740b19dce06a476980b11dbe07140e081c91d9e38b47758269247e1e6c05ac81d117d02c6773820d016202d476980231dae01740d482a305da3b3c0e38d6f1dd50bb60118ed71dce08341518c6a84d3057477440b59dce08340118ed7011602d476881bf03823b3c6358ede842308cc776420d81e23b4a058c60701a23b8c77380231dae036406b80b11c923b4c106844d1dda3b84774860d0b863bbc32380d11dc63b9c0118ed700ba06a41088269020a193441c8813098e11f428f853f0b621654775426981a23b8c1db80231dae0a8c76f81c103924002108cee700463b5c02e81a901ae3b947b483a5098e205c40987fb0c9a50cc14e82971daa3b6476d81db04ee095a106ced301a23b8c77380231dae0364062841f1bfe007c1d783b91dca125403f808f1f02054c0a28ecf20f23b7c0e081c91da215a4775854717cd02c613480231dae0a8c108820d1dbe0db420580b084d3008c76b8ee911aa3bb4119826900020bb2323c08b1da2070474d40d18c8e034223dc42319a5034677380d11d9e3b4c0e38eeb0b823ba42e9847b085605144e246479dce034476781bf1da2022c0d480231dae017476980f1038a3b7c15181c71dd610846b7447b81a23b3c0e38eeb038a24dc76f42c5902e1332068cee91da63b9c07891b302ba008c76b8e4f01a20b12205d1af00e50db60e28f0884d3008c76b823304d23bac22480730ee2490c8f690fd01a23b7a176c8d500463b5c02e81a923ca022c76881bf03820bb2134c0231dae06a40e381c91d9e09a476f42ed9a063b7a162c2ef1dbd0afe12e9293065e339a134d20b1da50526398869a81d703bc76940d1835207140e082691d9d02c60e281c11da60afc767402381d6008c72494d70161008e46a80d101d63b4c0748059038e3bac0e28edf004606a403692430292517476c94e9033712947734149a9ae03aa068c0eb01ae03440658cdd19b200e401d8ed51dc20764110821f0df20c4c0a48e2481d7008c76782c51dde066c724840b11aa03ac769419b858a3bbc01180c51dda0db4771860b05da066a1b6c0b1058a008c06c80d729be088474c86f90c3a3b6c76e8eef05363b4c17480230352337466c830305fe3b7c36687590f9e1fac1b6873f0a123baa0cdc0b105d23b4c1628eef1d9e066c74c8edb01de11ec218d4d31dbd066e062801d0335102e76780230352392446a8ed301d23ba487b91170eee01cc2248eec858b3b3c01180c501ae0b1411084312716181c77182ed1c920ea60ad8ed285db3bb40a991d5010a012402584211dc217b41d18ee70946191a162c0c5003a0b140cdc19b23a90b167698e491d9e056c5be42699c5a48fa0cdc1531d9e02c41748ed3004606a406c817706063b7c0cd94df08623bbc74c82a71db603bc1628cef0fa5066e0bb81531d9e02c41748ed31c9e1e64328851901620c0c17480d70386066c0f08fde8337070c7688edf116a3b62058ced3004606a406c80c501ae337466b8cdb19b2089410f945d2446181c00e81d103ca078ca6f8ed91daa47540408ee302a610840a28ecf016207240e18edf1da238b41aa8333247e288c3c9879b0336235c2d8922b259a28d451b89310816134c13483a905d902c601180d7043e031400e91d501b2537c0a285188047) (ReplayFast.packedGroup 6 0x4aca10ccd4d1dd908263d286511a51061e14e80fd005a043c768808b041208640c38eef055e0aec15a82b91db63b7c76c8ed701d60ccc02e82511dc6144477590011dca3cbc25591c684a308240c38eef05723b5c12882b51db2075c14e801b018e0abc76d82bf29c6085215fc22f1c323922128c209030e3bbc15c8ed700ba043c76882bb1dbe0ad476c8333055e3b6c075821901b6022c14e80fd005a1eec92691d30ece48820c3c209057e3b6c15482ab1db23b5c0c387bb04a2181c8ba8ce904223922128c1870f76082415f8edb05563b5c02e810f1da20aa476c81d70432022c14e8fb9258a09447718f7d19d20dbe1438e4884a3082415f8edb05563b5c0878ed1055a3b7c1548ed9066604441aa867522621d4c7758eed0e7e18345ef4187821e3b4410482bf1db60ab476f82a91db20ccc1558ed703ae086406d829d01fa00b491591d304a2061c327836e857f044c088802b19ba336415f8ed709923b8c312814d0445132615f8ed701d6132472485531dba043c768811102260a7401583090ebe088a2a9c23b1dd9132610480c70036386215fd4c9043208240878ed101160a7415f8eeb096653bc769805d01d64a243ea919d1db20acc3ac8ede88134e7c77342c19fee3df215fcfb900ba03ac10c8209021e3b44045829d25121f548d382bf1dbe1d6476942bf85663b640eb8f7d1fc508660878d311da1082676982191dde3ee40878ed1035613241048ee50f92009c01080230812037406f82c11dae0174045829d01fa00b401581050f46467415f8ed88993086477782c129de3b5a104c2191dde1f2401380210046102406e80df05823b5c0878ed1053a12b41048ee30c22335a104c2090e72086477784ad004e0084011840901ba037c1608ed700ba043c768808b02220a748988eeb036e219a104c2191dde12b401380210046102406e80df04123b7c1608ed700ba043c768808b02220a7407e84c91dc60534898838d1dd60cbc0db91c71e5d132610c8eef05823b5c3088d98843324c43e480270042008c20480dd01be082476f82c11dae044c088810f053a00b466e8cd92772181c30f8ee31dda366477290f7252611d480f855308fa502477382e9094610b42648bdb043136663e480270042008c20480dd01be0b0476b810f1da20a742548cd799ae34c60d58ed299af480ca294931804e0084011840901ba037c1048edf05823b5c02e810f1da2022c089829d005a1ce43a58eeb036e43dc77284ab10cf151c08288390b351f2601384090582156e76b847785d63bb2204c2091dbe0b0476b84092992538476d44099fbe156c76c810f1da2044c2048ee3097612d425e8eeb0ad23b948f48eee88133b9c1608ed71fbe156c76c849f00ba043c768808b053a102477784bf09723bac77281b70dda11da204c1d7093e043c768829d1efa18443e1919d259a06dc2048eeb074e12dc772455b893e082476f829d0f923b74182855a8f931f2425b802b004a0972204c49f0dda10223e4c10f1da2022c14e849f05823b5c02e81050f461f247779221243a03f40158ee504ba0cbc7978eeb09763b8c30883a7240610223e4c0fd005612fc25c8eeb1dca34c47974209821e3b4408880fd00560d746cc90490f46082425f84b921fa3baa104d0490f4636647ef810f1da20d741608ed702260444013802b19ba336410486070c3e3b8c77682eb1eda06d414e80fd005a0ccc8ce8767830e12a41b7c53f05e34a4c77242eb804608c41198edb29da3922104d0490f46043c76881b506ba044407e802d0056448c1048ee51f62443c76c853f10cd08260168d9922463f7c0878ed101160a740da82c11dae0174088811320764a243e4904925c61e8c1ae80fd0056337466b8cd91f621a3c76c87390e8e075c199836f12621b343b3818705e20bac2eb86610411448e0878ed1005a044408990490f460d7407e802b1dd643dc87ecee51e5e0ccc7b650f7a52611d42c28562a07740ec77584ab20023b9283ccff11dc541267ef810f1da206d41608ed700ba022c14e9501020940ee77384a31fc714447714d999b323f7e1068ee69edb3ec476c4d999dde043c76881b505823b5c02e808b053a3ee40829221107248740a08d991dc63db48918ee108424fd481d4d99821e3b440da85111dd63ba439f8d989f73044408784b309623bac8988ee29f6309747e482568583535c16046258c3a18943664d31865e09723afccd919ba3c9477784b10c0e022c776843525ea1d7a3ffc02b04410b06015821e853b0a74149802b043e0a741608eef054e10c2346cd3102790b0614e829301fa00ac16084bd097e12e47738ee31dd63b94346822705d21bb43ff8ecf285234c688c942a8fff00ac14e82930d1a089c66e8cd9021e044c18b83151dbe501c698468d858212f477184b91dca0e9c25f8eeb1dce0a7405e80fd005a006c010802719ba33643038eed085a10243ff91d30d1a0cbc1718f2f1e4a045c768468d85821a3430384b91dca12fc77584bd1dc60a7414980fd0056008c12e8ed9053e3b7c1c68f6705d2225e44b8ece85830a741498021004e00ac01180dd1f62097476c829f1dbe088416094f49f63009c1498021053a00b400d802b19ba336417184e504423c9630d93e08f433f243f78354853b0a4c01080270056008c76b8297053a3b6c76c87a11b42)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa741558edb01d6061c767805b056e3b7c0dc9221240203f400d8e271112054c7248c59010508260e582ab1db603ac0c38ecf056e3b7c0dc82b11db2023426441cb80423b4408b8115030e3b3c14e80fd0056337466c8fdf03963bbc79280d1044e0ba48fc81b929f23b7a0e5cee7000a3b8c0c38ecf01fa00ac0e58e49085e1ffc303840d1006445c10f82e91de610c20e5c0051dc6061c015821f1dda3a648dc8eda820b00ac0828ed703960adc61d81051dae072c0c38ecf03760084768829d01fa3f7c8fc808d1db20d2493941cb9dbe001477180fd030e3b3c10494290f364b3490081051dae06ec02d829d1fbe47e4a7481ca8413041476b82e9030e00142c780211da2045c01591a9044504167ef80051dc608247778611020a3b6c0c38ecf053a31aca7f4209820a3b6c15780d104123b4a068c0211da200b4015808d011e3b640688ee48413041476d8fdf030e3b3c0dd829d01fa389c8fc825128c504160c38ecf03760a7407e80eb1da608247778105045b09a471341058056023476c81051efd082607581871d9e06ec0028ee3053a1844a6480b2820b008476881871d9e03f419783491dbe0bbca1487091aa1034625c825d03164a4a059cd6928a2103a010c0051dc6061c767805b053a022c0d980b31dae0bb476d810501d6181c0108eeb095e39343c78153259a1034207842100260e8c49e8ee1045e4fd47244021800a3b8c7f8822d1dde0b0476f874b004e0bb476d82090042008c0c3817f005a006c06882e9071a0b8c95940d18116061c76781b305da3b6c07580d085830bb41608eda85db08b477781871d9e022c0028ee3053a009c01182af1fbe0bb4a768e491da63b9c0ad84a31c990bb61168eef030e3b3c0d9808b000a3b8c02d829d093e12e43c78ee51dce4b341784105845a3bbc0c38ecf0366022c0028ee300b60a7476d80eb05da1e3c966810509723b9477382f1874e1bb42034105830e3b3c011822d1dde3b6c104810501663b5c1778edf205a3bac013802101ba03ac0d9829d0116016c176878f107a00b49d087390b3614fc2a382f085db061c76780b31dae04141778edf1db608241168eef000a3b8c01080270046127c25780dd1eb23baa082c0051dc63fc476d80eb02090b0607580b31dae061c7678899000a41e2104c0eb045a3bbc0598ed7030e3b3c0d980051dc603f401680db05760ad476f8ed905de0ccc104876702090afe2048eda845b3f7c0028ee3096202cc76b8611030e3b3c0d9808b00b60a74944878f234e4b341168edb29920b02116c1871d9e02cc76b822d1dba09461778ffc845b00141168ee2816700ac059825101d646ec76d425182fe02cc128802b057e0412128c0051dc6061c01584b11dde0ae412882268553534c10f422d896204160c38ecf011606cc068c0fd053a47e2059c0051dc63fc40c3800502fe02cc15c8fdf1d9e06cc045805b053a041488b855313c502ce9f392fd0c4e1b1c08c4005830e3b3c32880b31dae061c767800505de3b7c76e8e9b030e3b3c0688e490552181c14e80fd01d608bc769815b17a6500a059c0d11c9202cc00282e9030e3b3c02d802b1002517410f8eed1db63b6415b80eb04763b7c0dc91330faa5182068c2a9083203440c3802d003608b404080c9223a139428d40b3830e3b3c1908edf05da02ca190c2a9000a061c76782ef1dae188c33d40b38166392424f82a9030e3b3c010802700460c8406e82bb0cf50c86a7b822d027b3b9c2528eea81a3061c09e40b3830e034478480b281a3127c00282e9004e00ac01180d1018e3bb411d82331db6491c76b40d1843e1e62059c3210166034403943218176061c76780fd0f8d0aa677381871d9e194401682a9030e1d7c7248f09041a107c2108ecf053a03f491f83211c7e445c7728777077a01cc3ccc2111dad1d7e01682a91dd2107c21081871d9e03f422682ed1da63b840d685c3247e1e6c40e893711a90c8601682a9083e10840c38ecf053a03f4190923f1c4e445c00094208643061c78442a9830e3b3c14e80fd093e12ec25a8eeb1dca3b9c0dd808f041a389c09ec2ed1d9d00160c38ecf053a03f4002849f097612d47758ee51dce06ec047820d23f10016773802d027a107c30381871d9e0a74106875f1dd63ba43e48e490f4a0c8478484451db61e6488b82a9234e1ddc76b806f000a086a3e4c22d02ba3b4a3d2cee9030e0c8488b8f09088a1ddc327475f841a00b409e841f0c0e13940c38ecf053a03f466e8cd9037612948fc808b16ee3b4476b81150c4904f60c38421027a445c3bb87a51c921d7c76b82a91db63c24327421984323b82327c0eb290a3bb21dec1870056129c2528eef1dd6390c1708cc7077a0462154c02b05520aac327475f8f4a392409e91170eee1e648d38421053a1e8c3af8edb01660aa23d2c13d0f362074210844d1da63b9c7708ee90b8627ac46a475f88420a74108875f00e11e8e1178b7d0ebf0014109413d830e3b3c09e8651835a3b4a190c1871d9e03f47848138827b061c76780fd02790aa60c38ecf00b60a7407e8651055a0aa476f8ed9037202341908fdf244119460c38ecf053a03f4010802700460374a7680df1dce3924769815b035a04d48a9911700021ddc66d464f8fda3bbc31182208aa700ac61d44c9853a03f401591f9057f0ba4111425185c2) (ReplayFast.packedGroup 6 0x392400280230466085c0c38072816f53f4769405d80460184776864b04363bbc05b823700ba3b6c157868501b901767738237016e181c02e8ee304363bbc776864b00c2008c251842d04620ae406e84b905823b9440b83a7297108de05b8eed01f23b6c773805d1dc610b4251860706064c7ca6c40b780ba3b8c776864b016e3b5c11b80c7019203e41758edb1dce0c0c178423780ba3b8c77680b71dae183c10d8eef0c963b4c030802304623b6c15783211dce037477284a3085a12fc1d38a231dd508c676b805d1dda192c0308023046203741548ee684633bb4118805d1dc6183c10d8eef1da60ad415d8ed91dbe0bcc8ba42158096475205bc21b1dde3bb43258ed300c2008c15c944f22ba4d2c892944b1db2007476a80b701ba4754040815308423b4c10d8eef1dce12fc77585c1041a127c26688190f62073a05bc08d00ba3b8c02f8eed01be03e476d8ee7052a098411b84a32329017610d8eef04f602dc02e8ed5042a3b5ca6e934a842b3bb410d8eef0f263b6c02e8ed5046e085440d87d501d649c202ec0b71dda086c77787931db609ec77380c701d63b4c02491251dae017414b8231042a206c3ea875906da3b7c76781ad29ee37fc0418ee502a612849e34215816e3bb410d8eef0f263b6c13d8ee701d612f47698369083e10844cf88bf297502de776821b1dde1e4c76d8ee701d6192c03080050c0e188c76b8297046202dc3e987d7249a207410a81d103a63b54024803106d30ebc1db8ee11dca10e466140b784363bbc3c98edb1dda188c76b82311dce3b4c1b68ecf1dd2170c05b427b84363bbc25e8eed0c960184011827b01b90bce92687d30eb109ee769821b1dde0aec76f81af056a3b6404687931db63bb415c8ed70462017414980eb1dce1d643e987cf249a19341d684a505de52ea10dceed0c960184002821b0c0e18343058ed71dc6457476c8ee7041a129c1798ed5009207648928031018e0e841d783b704f63b8477284211a850bce776821b0c163b8c3068ed70c0e0bcc06394dd04410bce776821b0c0e182c7718ee7094e08343068ed722ba3b64150864b1da6008c13d8421089a3b8477485c3099a343440d84b50faa491c76d823705e509ee0408e1b1cdd086e7738ee904363b8c776842d041a12c4769931f1d01086e776821b019212d47738ee51bfa3b6c13d84170f7222dc77084951f024cb42f6843917d509ee33a821b1dce37f476d827b1da612ec77585c1096a0da4958866d0cd219ac5718c7f187e321c0f785db1ed21db213dced309763bac77385c104f629dc1b4d22f0ba109ee25a8ee51dce032477684170f7222dc2f684951f024cb452c421b9dda192c030800504f6086c76d8231046e3b5c76a804903b200c41d783bb28bd086e13d8eed0c960ee47698061004603e439d94ed248e3b641568ed7011a075c6748edf00ba3b3c0d782ef1dce086c106924d198109ee776864b004609ec76b8dfd1db603e4923427b9dda192c1dc8ed304f63bac0d883691dbe0e8c76d80eb071a1d621d1c27b1dd60da476f873f09663bb432583b900c2008c07c873b1db245d43e187f30d010da62598eed0c963b4c0118e7b1db60ab4a76427b99723bb432583b91da60da476d80eb071a1d6476f87ed04f50e3602e8eed0c96018400287d30f9e49346b382151f763b940e88ed5076e012401843699dda192c1dc8061004603e439d94ed1db20ab48ba8edf0f7e4b8c41c836905de3b74767816f00410da68ba87bf25c61eec3ba80f9000a008c1ed83691da20cbc8b8853f0abe3b9425694d108d50db676980050eb23b7c76e816f24ad0bc614b84a3085a183ca6c8817243a493466440b7816e3b4c0d6829700ba3bb4075864b00c2110c6b78eeb0f92267c17884a709423bbc7728ce3126e3b7ca34881a85e30a5c02e90fa816f3b4c0d6829700ba03ac77680b71dd2110c0ae93c729b1003625181ad02ba10ac178800d12290bc60ae842b05e10c8625c82af29d90c0e76985c31dd10bc60d6836c85db128c2118c9e85833b4c25184bf1dd61bb42e094d885533b8c76b829700be083424f939f1dde12e425f8ee51dd6023c1d386ed05510afe77784b91dca12fc77586ed074e023c02f820d093e078476c8295055353ec8e4424d9db603ac25e84b51dde3b9411081d903c23b5476c823704990a760dd81bd0e7909a61168ee9088a337466c8edb0a223f047678f090c9e1dc48f6822304420ba415b813b03723b7a128c15b29cd08b690c8ed31dce082676e82e906120c0c7678cef1dbd072e01c84971da50656117829701d600140119243249a01cc3d1818782a63c241748150820b03ac26640d19d9e06e46814021800a008c0a8851105d23bac39f8f17113a1044197853f004102ce15582a8804345c47684005805a001477180211da202cc24f84af09523bac772855f252502ce769819501663bbc0688fdf030e3b3c14e80fd035a08b2059c1051dd606547ef80051dc6061c767829d01fa006c013802301663b6c7738ed3035a351c72494ed01f212dc8ea8ee502a6023c71340b3800a3b8c0e58ed70c223f7c0c38ecf053a532432880b2832b072c76b80051dc6061c767829d1fbe0654777861118d63b7c15682be832b072c76b81871d9e0a7407e82bb056a3b7c76c81b905de06520e5ced3039608241588ed9011a)) (q (ReplayFast.packedGroup 6 0xbbc082800f1de5008e004805d1c92008c01c8ed503b20084038c0c7043d008e00480d11d9e3b7c0dc805d1c92016401080df0016001401180b723c9002e0048edf01a23b3c01080c7011a00040058ed900e23b540ed80c301621dc48eb810524463b5a082c2ef0425030e01080c700ba3924117821f1dad02c601080df00ba39240028023016e01b2038c00901a23b3c76f805d1c9208d40388ed705de22ea038c97f00133b7c0828ed7032a06dc7708ee7000a023476c81e1011e3b9401080c328763b54004800105d20344767813d1db601c43b891ed1de501c602e8e49046a008406f80b100e106de0ca800900020ba40688ecf0372008406f805d1c923b9c769843b02b6451c037419581a23b3c0dc802101be017472480590c9a1dc4773813d032a086476d419581a23b3c0dc805d1c92008406f80c30182001466e8cd9027a3b6c76e82ff0616061c76a8039046a02c433c418783b2389209ec05d030e3922082c02101a23b3c1038edf01be001401186fb11320c8c76882dd0319034602e8e491da61ac40828ed700ba392410880d081d717042cc40d1820a3b5c06891d701d60ba41d68ed9004202bc7698ee700ba3924166813d279607441098ee901721d7209ec1051dae03ac17480d10fd63b4c19783711dbe06bca0f4105a9ae03ae057805d1c92041476b822d0dee03aa082c0211da6041477185111dd606c477384a51dd2170c02e8e49088a174c06880df00b204f40db841914922e0c4a78194836f29dc5d2890b032b082c326413d9dce04147718ee90a223bac02e86071a01041606891cd1dce0174724842f0946538c20640eb81a2473401080af1dce031c02e8e4919ba336411686071e6e1434771950119e10346774802100ba392405780d11dae08b437b87711da63b9c06f80c30182001466e8cd9088a059c0e594051daa3b8494b81d906263892068c77100ba392410880211da63b9c06f805d1c923ba4222816700e502be010805d01f5008601080eb041a3b8c0688217015e12ec0db8eea815f04f476f821701a20834771806700ba392401081d71dae08bc01181051d9e06cc0dd8ed11dd6024c67180af1ddd041677380d1041a3b8c0eb8ed70042017472485111dd23bac22285bd032a205c082413d842e083409e8ee2842f3b9c068820d1dc6019c01081d71dae0a5c02e8e49045e03ac011821b1db2025410b8ee1007610ec0cd86790ef2023c3ea8ee5096a037415a92411ddd085e10d8ed9012a3b9c068820d1dc6019c01081d71dae0a5c02e8e4901d6016401183af042e48840478ee5096a38dc06e8edf056a3bbc3de81d71dae53bc485421784363b6404a8ee7041a3b8c03380210046085c113841f1c6e037476f82b50f79089e02e8e4900b2008407581d71dae0a5c1068ee3096a3b9411784bb1dd64434927421b9dce03441068ee30042075c76b829700ba392411780eb00b202348ce92210c0e490c0cd8ee1075e085c7bc91931ddd085e02e8e490042075c76b84210329066e01d843b29b504f60dc81bd297502be0578eec81a33b9c0cd8eeb0042075c76b829701d60174724822f027a034476f820d1dc6019c25384a11dde3b9404b8ce2827b0834771851102790836773802103ae3b5c14b805d1c9208bc075842f0946538c3b141d783ae0ae46f3802083af075c77341b7836e3b720ebc06500420af402e8e4900463bb4325823b088e03740eb824d1dc646e477782bf097e12e41138eeb1dca0ba414e94e70d1a50ac00192cd0ef6018a0ebceed00420af40eb8ee30c461a620ebc60700ba3924010823b01d646e477784b91dca093c40287d5294a0b1c76c825f0fdd008676d80211dd906de74781bb1d9d061e1048ed280c710bca6d402180ba39240108607046e008432580230c1a183c7778ee3055e0a2a010c05d1c9200840328ed70466233c76e80210726017472480651dae08cc03182871d9e00140118edf281a06e405b8fe68043192c02e8e49000a008c66e8cd9030e0084119823904363b5c76a8edd248e4a5c0ec830b1afa127c17f82871c4a3b8422081b71dc635241288ed2836f3b8476f8eef097612d420b8eeb0eaa12547b48bf28043061c777864b00ba392401181d7041a3b5c31581b70e76037476c836f055a45d476f87bf23ae4b8c41c877100420174a858e48841b075c0c3864b0046491c20e8ee325fa3b9c02e8e49086a192c0028cdd19b2083410b8ed5252e076437c8e251dc20bb401d92cd0ef6536a0ebc05d1c92075c11bc22d1dad08c68b38220842f017472484350072127c17d41d7830e3bbc325805d1c92008c15281b70e76037476c836f055a45d476f87bf23ae4b8c41c877103ae3b8c258821683af01747248c8b00ba3924010c07302a6008478441b7854a0174724849f1fbe085c77184bb096a3b9c7758ee5088e36a42c981b7037a075c7688edf1db20d2487181d31da9085e21a8762830f192c02e8e4900460abc77380dd041a111c24f84bd09723b8c772824f100a4b348d3877b042e086c6aa80391daa45140c38ed684370174724823304723b5c8a28ed4842f192c773805d1c9212e477284bd1dc6093c966877b100a469c25f8eeb093e111c10681871dae188410b919f1e1201ba10bc05d1c92001466e8cd9000600ec01c8ee11daa4a5c0ec8e2505d20c4c44b418780ba) (q (ReplayFast.packedGroup 6 0x194448789110dda1bcc6418709066e16dc8a6867b1536241c43e898516d21a0c34c467b8dda1bcc641890f12220cdc2db914d06b60e6c3a58d80866f1bb438486f3190621a45b78651121e244449d898b1cf21d447b98b0716d22c541ae86e10c66261433d82d7190221f454d86630fc22cdc19b823d1c3d1c26379930f1b1e38d2376c86916de19449248b710dba2874704887d120e085c54d46b18bd22d6c0e69173064a26e233dc6330cca3202327c5e916b614bc298864f16dd06062c78b710dba060233cc17f0acd06062f48b5b16e219ec4dc833b16de1b3c32886790a5e14945938b4519be2cdc0c086f7015e2da45b186332835060633d89b906762dbc32886790bd22d6c2978b270a4a2d1426c868d16e21ac43768b07064e136436c833b16de28740c08b69286e23620c0c4d906762dbc487891103021064a05814116c6476c8de86410cea2282376c4d90d1a337c59b833b0bd2243c48886ed16d2060420c81c7028205b48ed91bd1bde4992376cb6f0d9e17a45ad8b712492287431d9263114221f433a846b1b022a6a358c67b13720cec5b786510cf217a45ad852f164e14945a284d90d1a0c9c36c890f1222527c20993a3064a051c0c084088d1b04941f685028cf319ec4dc8b7124920cec33c8b6e8cf719445b892490bd22d6c4348b6f0a6619e674486751c42196c34946518bd215e45ad464f867626e20f5c21d03d519262b981852685188620c86f709b2145a308c11f0ed5183636792848c1719cc6ce45ef8c8a28722f4c5e90ba50c9e38e871b03220c9c58a818516a117b659383cb16de1b3c92489248bd353c434985d5097e19d42b585890b024c3c4348b6f0d9e53c42c7890f122216942d38b71204e227c34d8da10346209a2e2c1a31c41166e1f892f08b33028c2364593897e3e9a2adc827113e277434c45538b5616a48a6874b0739034606890c08a871b5c21882ed07d21b1c36086bb0bc6521c22981fb009e127424a85852259132637b851c8967177433b8614895b027c2bf90e904e9127e36886d317f111de08882e688d7199c42c443187d2406220bc59d0ba5104628e8107271d103e25392ac88130c7418f82b704610ef68108fc702b63a721ddc18528d90ee61b882dd1b950eb637083a98d9e4a921d1c5af248905e60a3917902f24e8c9eb438d991e45a49a5436f8a6636d21b6c67726fd0da62bb85c486070c948b242fb8946351a179c6c905c20b7c48e901885e3072c2f4914b1dfd0bbe1c088871b350bb61f4949085d7456c44f87e1105a4dbc19c4209896e0822166c18d0326070c2b042c7858e296452a82c70796292a163d1f514a90b0624e85852526125215fc16d0f82221c0a842bb90e21a942f742a9821a4bba152c65511ce0cda14ec54327720d32145c35b0cda526a143d27d231909ee6e2916284d30134053425194a6190460e424f8a4a3202126c049010508ee0e487fc846f4a84715422d8b164a72113c66b21cd086e32e905884332ba46a58371021e457419142178cda4a9a108c6a521d908362f2841b0c4d05e6029804902f1082e17f821d1afa43ac95c8e2484130ec494941e18fde52ca0ebc66d0d35072e01691ca836f047c59e419592e6260a007c00f1e7e3cb41308f3a827b1ccc1cb41059d6204147ae81651ce504160af81591ccd0346214843b1d7d0196032818681873f3c74340b789b2417a059c3e7235902c63388602815f1aec35e8dbe80db0914a49405da6e63212019c7150da64e4a011c6c90d760c6a010c109031d003e007907704ce4132007c26d04c6411a005c0f11a2900260ec914503fa4d349784005800a0ba40118ed701a23b3c0048021015e4a5c76a8e932a0d00160688ecf00ba3924769815b0012008406f8005001e3b6c14a829900163b6476f8ee31dda10d4a4290ef0ee22e84768400f80463b5c00480d11d9e00840368edf001e3b647498ed503b202ca007c06d1dbe008c76b800f01a23b3c02e8e491da6056c01080df000a07848778ed1173e00cc01c8ed504ee07ea036c0211dce008c76b800f01a23b3c02e8e491da6056c00480bd0172037c1538cd31dde01b43b88cfd2055008e76e800905463b7c14b8e9a801f008406480c70182156c7698009017a017472480b11dbe0a6476d8ee70412003a005c00905323b7c14a8ed905363bbc14b8ed729a61f42004c05d001203ec0104009801202ec0688ecf0042037c06480c7018201747248ee71da6002c0ad8ed71dba0e4c76f84771fcd002e7f88ee300ba392425284a71dd63bbc3118268801300240058ed7004602c6a69805d1c924604657402381a23b3c02e8e49075200240118005011a022c058400b80ba39240688ecf0752002a058ced121de3b62005c00b0042037c0588edb0c92002c01080df00ba392403680c3000202da061c0d10ca23b3a05bc0b11db60344767805d23123922058d4e10011008e0688ecf00423b4c0d680df00ba392402c916c8017008406480c7018211da004c0d11d9e008406f805d1c923b7c0dc8ed302b6002476b82111fcd00260058edb00123b7c007c05d1c924a5c76a8039004203447678ed302b63b9c0dc80df00b2517476c94e92486339a005c00900ba39240058235045e030c76a81d91dad002e01080df00ba392402c80d11d9e3b7c0dc800b2442493490080231dae) (ReplayFast.packedGroup 6 0x33cc7e842ff9b2e0802158cb0705620bfc7e98d7d1fa10bfe0248e8500c20c54125810706260c5c70380c1030d0ac658380491d0a01841ae82b10496041c189831701820324875818685632bac14c81af01de2c1c22680491d0a07640308d3f1fae3f54251805f1fa20ac46ab8cb3224a0c2c17f85df01824e5c0c342b18092031c15891d504963f2c0a98a23011a4702583c44d03b2018490987a521b6232a575caeb02e240ba575c44d206640d42518d8500923a140ec80610b2e51648ea880720520ba406080c701be3c8c892808915ca03f41708107021204347e28fef1e4a06cc81c829b23f12b9648e820095a32b445694ae39f563edc7da8faf1f4a0a640064ad38092091a568ce69089a249a54dc16f06125162467d13d0bbe233a53dc7110e2e2f8a52ac15f1959290625c934b1e9213a47924a3b897211d2468c09524510d1e0e0834711a128be36c8caa94530d5c1a64a239fb2170c7eb48d791ae4412038c071010128760308047295927aea448a4093bb28844dcc1ef153d267e02584009307138428d41c5838a0e624bfd11918e925d60468295244125ce5148a2f0a4a28923bec7c30efa50aa4a7c58903f31a6c24c80f7092507de33881f903ee24722aec55d23c215542804493893245fc249493d927a31243338aea927b19943318ad285031ccc99382810d3524e639a85d48f4f417c3638dce8a4f073429387a690d70ebc9d445bf8da20b5219cc0b713d909ee3f0882d06721aac435403389a6061438b80331b6e16fc13d41698a6205a249bc4d9126d16d637983af0b6a107a49bc4ff293e24dc6e148d9828e05dc46c802b09ca042c46593be926f0ebc64c493189b23744a4f87ff075e13fa46ac525132d079626c8dd11a3a1a341ee88d50ffe4e8c0f291649223244459286451435248e36f863b0e01225e0738896922b17749ab42eb8b220baa488c63b18b9243e2d38f9c9217057472d41f983f217f2473c02d003e04ba46cc14702ee3a34a2648d5a736260409388d52745235e64c8eaa91ab0ebca4f48cfa72e17a20fccdad03f2181245dc1f7268120ae2be818509a620aca3642eb830a15cc1754899819a4e8c44c489da276342244cc6fb23ba378a0dbc1b71361225e24084a106c9038e4dd811f168d028607180a08b973c6441f86d3079613142918df30b96067c491486791a2453c0c648418d920b849a0483d9476197451f48098b3a3c82384c4e10b5e4354379870885475194282429f85460a7c82b48058b3a17422dac5b51d810b3616685668fff048c09280308fe7477c8a844f78ade13da259c6e3096508661708218857f041c15f400d81e200323f6c15d1c9d1fae0788e808faf1b6446b47d188e23eb23e7c66127a91f2604694a28f8f08bc88447c38952397211cc447047111ee251847a841b1bdc1064321812e0c823e0c58b26e11efe0b5912a8f7b19ac69047bb81c251ba3abc2cf0ead1e960b5945a8f4700d47f247998dee51223c9c15928611e3e19294428eab19b43aa47798de6320a3b6c4d9292d1dae36086b929511d9e33693b48ec715bc623475f8aea2b423aec1591d151d6638d89748eab0d6c7e1473f8b12175239ec35721c91bb62b78ae48d630b7c63946518c7e29ea2f7c6cf16a517b626c9411031d17a6029915e8b6f049c0958055101d150e111822105d20a4c8a94239807208e4a6d44ad87221cda214c55f221d03460688429086610ac2128eb681a30344256843f086e3af2256d0b3088a3ad2068c0d12169112e2bb83d10a4a37b219bc5752332093a193c5af0b06449c9838daa8303471419b8b630b6e49243678327042e112c36385df0d761bb433481810a2e12f47d3444b953619a42ff843103da2cdc0d192bf09590c9e1938a9b08960d74907444b8bd22d6c593852f0dda19d42db90e116e10c9e593873d16a216dc0c086fd064e2c9c2f48b5b0b0a160c59b8b45098a17b2193c5b716e20c9c58386e50dda19d419b8b630cd21b5c4c68da5162a05fc6bf43278bd22d6c2db924922c22dbc36781810a862cdc1938b270a5e13142258a9b1c8217b40e68b451b8626e2225d16116de0c9c593873d16a216dc2f48b5b0ca2150c59b84c509c214bc0c086b10516316c5a2892110820f2c20288090bde112a193c2171222243c19b8b6305e6150c59b85b716e245845b781810d9e1bb433a85e916b6492436b8327153611ac44f949916a21bec27089750fe2383c6a592bd0e1334dc28d4543866e2d8c8b08b6f0cd21c245a8873d164e085c2a1473d8bd22d6c2db8b710b221cf2384c5b7066e2d8c8b08b6f03021bb433486d7064e243c4888585080626341ad92990e111cf629786ed0cea16dc5b885ef22f51c2627086fb0dae36942b08d37013a379449c861925e24c9c02b93b28ddb0cdc9868b628cf708848a285e30bfd16de19b8b630b6e4c32327c2d31bed16de3448911121e0cdc5b1866905de0eee169869a866f19442f48b5b0da20cdc3278b2710d22dbc2928b4519be2cdc33185b70e12209c43e83bb0d06388c5b443bb8ca21b442f48b5b066e193c593886916de14945a28cdf166e198c2db8709111a1f7c699921b11360d741bb8b0716a20eec58a45b7866e193c593886916de17a45ad8525168a337c59b86630da21944924882710fa2dc4931886926122dba19bc86916de)))) (q (q (ReplayFast.packedGroup 6 0x3c0c55e42f585ae2c02177c6d70e3a380495d42b98db24e5c27d85e885071bcc2da851c8503178c0ec85fe848f0e2c443420b85de0e04699420192be37ec9bc413d827a1a520f9c37b0731036e06d832a833b07cc0ce81991f0507ce00281971e3d0566395869281b73c3c0cf81971df1021e0388dd11e361cc489e83fc80e30ffc1fd866f22790026030804903b23a14004808100e2030406380c9224a1be406d861d010e0ebc9d1820b02b106e6213870e830f42f486284232199036e030804903b23a14004807101020304063912501b6186c3dc92590402021c0dc86f90bf607ec74181f31a3e0b740c341f380c201240ec8e85001201c404080c1018e449406d861b0f724964100808707c641020dcc3e52761061e14093da81b701240048081018e44940ec80db00e105668be80bc827f03fca6384a705361a0209cc359069904d637d851d1d561b0c36580bda68e4102004c00903b2021c0ec80bc82271ffc28141018e361b342748100821b232c27192da8203139c0184087809208042ef945e8013021c02491d5018e44940ec810d0092021c8ea80c7224a002403081d90c96516408085970df24964742939b030d04362ef820082030b84572408783b2021c05ed1bb26961a62043c04903b20184004864b017a021c22680db15a6247430d8e8527361b0c26440db83b239a41004087889a02f40ec8061010d02f6004864b089a07640248061017a087c90982b9021a091a05ec201027e2472043d0db0991002605e80091fae2a6c85240098092076410080db010e02f40048093012204047b08fbf033a3bd2080c0490182475415c8147244500261ef80db0572488c0ec934b0c36002408080bd00923a14030891d026a38cc08980bf276504d648e934b0c3634fc9cd40db80923a140ec8061026a07cc11093bd019a036c87582010bf24e7209ac1d9242611340248201021b17e48de410183b201240808135043e036c10083b1021904d61d881d9009207cc11080db040204361f4847482030ec4024806103b22f2404b8e850572488c92c93a314820fa456940098092043494b808703b20804004914503e6186c1418e8500c236147c38f230202522a086d297010e01240ec859704020fa41ef8009228a07cc3038283089a02f408684a30d0a11d409a87eb028e3f6209ac421102e48748788fb3033e3d4a086cfd51536427207fc4a7099902f6043844d0842076405e80ff28ba4a5c10f94592302484c15c81532066181c02d8139094604d4206921d02b23e847d2810d1f5505663cf903082733ed485790cf0f3e12c44ac40ff810e113421080491d0a076403082e901fe3ed486690c31c6205641b082010f360f7c2fd83e9259a50ac8648097179221045208e69246a088207fc2e9089a10840ec804900c203fc8dd915d04424ef49a580cd018e036c8ea815304020f7c1f4891d08ea03f409c90c72116420485584a701e606e472c41398272128c02d879b24024b34a159083211a42b4086c0f32a0903fe2108607021a03fc09ac79b259a0bd207fc2e9017a021c7c3903701fe056409c410d817a1134819410187be024c48e8117276502f6043844d0842040409a82e9017a4574303810d08c21e6c966830b033e3d3c13e925e8617181c17a410d9f6e3ebc25189590fd902f6210844d020204d41748133010e0764024810d224a181c0f980bd0b2e054c100817707be0fa46be868508ea0c2c7db95031f5d0c2e07881ad01fe0c2a05ec0bd23fd0c2e2309119062d02f6210844d020204d4086912503e6181c17480f1035a04cc043804900c22b4c1ef85fb07d20c2c8ea815302ee35f457180ff08c21e6c9668317017a12e438d8472862f0bd484090ab217e128472c430b81ea384a17fcf4b0563067c7d441f38df2021c22680491cd22b4431381f30e6219cc36385e50a021002086c421089a040409a82e901e206b409980870092018406380db05260ae415b82ab23aa43ac5718153017a043407f90cb218a421c85884a91cb104d607881ad00b60764a2e821f2302484c14982b90c0e043486290872162434c251808d25823302086c0f1035a016c2e1800d2102431c04684a723863a42080c1ad010e11340ec8fb52186055407f810128ba4a5c10f9085211e0a4c15c808d01de389c25890ce8203108422690c3010e3ed4458879b259a50ac8648e310266012403080bd100e258a05ec1d917920b84742820102ee17e41f4830b0d9a13a40d2408795d62c1c1588087004e00b40868101017a04d40b890a4826b38c408682e103b201248ea80c705fe4492080c0491d0a0764030815302ba47548538e3d018e355c43c9125061619c446740bd810e042457582b1160e113421081d9009202f480a81991e9e03d413483e9040102f607e81ad05d204d43cd92cd01e204240ec84a3081645748048542810f01840ec943b05622c1c1748aeb089a1084024831723aa054c5728093019a4494303808721864324254880c810f02f40438093009247540a98cb305622c1c1748aeb089a03c4080909c817b033489286070122024c02491d502a60ac458382e915d6113421080bd144620362068803222e1fb4406901694473d3c0cc9014820306b4251800d22a6040480b4317809207640308a22856301240ec806105620c5c12581071447030457243179f9a) (q (ReplayFast.packedGroup 6 0x48e459248678cb6005438c8a2f0676005432d8719145e2fac32f8c1890ab15e41d4411f8b52047a429c63b182d212e3798d8a908f09149ae48418ae615fc5f348318afe15e45f4482f905e20c4240847f1e8520c684a84851e8920be7a390a10906425a406c37d01360e02403d3fd00291cee0e185af0e751ffe2d587650735005600a87ed86ee4d6c1ab8779110e1e7e1d1839a8ecb0b4c3b2476f85a6082e3bc820a8ecb0e8c27493808e7734d40c782e5200d08de2cf8236857303dc0554017802e0ae2387c01711a104d600b81348203005c08040bd802e02f2089c0170225043600b810c85df005c1774709802e24c20f2c01703c917a600b85e88de3005c3ff41f7802e07da374c01711311b9e00b88ba82f3005c0bc4553802e154a179c01705e50aa600b82a88db7005c8ed46bd802e4dea105c01704151a8600b8e248d03005ca1d4615802e378a304c01713b1171e00b8e108b33005c9d94551802e32722a5c0171b59149e00b93128703005c1c044f7802e4df2274c0171b35137e00b8bc889af005c79c44af802e339224fc01727450b8e00b82e288bb005c47d43f3802e24721e9c0170e750f4600b8e368793005c6d043c7802e338a1d1c01722990b6e00b910a81bb005c06e4031802e00c2033c01709bd005600a80670dd21b5438c83a30b0a13842d7926b13160b6c2b49307224d0e8e384801485b707040c684e910cd019e00a806705ab16143844067802e2c3400a849f0ab2019c4a58bf917ca2ffc331857f10ee2ff437985af0ef2226c7b9898b0cea0b4c5fd8709043618cc3988735048a299a033c0150afa0e8c59185af1316156424f833b10e221fc033849f0bca30941b082d480cf156403382db26360eb2033c98517da303c526864100cd0e8e00a85810e110cee331865d17dd0cd6339911e861745bc3508e2085b714ac1d189de85b316bc49d40998b02349a033c57b07a2019c34f86a1117a407200acb1d161a005404c9161093e2c8c335891b163e074c16d8a0f09a6156416c8b2485b72e0c293833b137d0b662ec82d70dce083c31b898f24f6357208fc0170b9219ac2d58da10d2e16646cd4099963a005c00a866b01321de416c852512aa047a16cc01703a61de43358951023f0eec1054099842e127c2ac809918a6047c6028c0b15761994438887f130a301c341921b21ae2e0208fcb29093e085c586809918a6134c591820105b1026658f8b29002a2c3459184d3093e026457c86e11e42163c415898f06ba17643fe8b248133005c0c2866b0b9224ec90d846d0aa60264192811f13550b662ac82d9299e192216cc55910e2192443f858f130a262c5c38c1f0bb60f4a159c25d1efe0acc3a74259814a007c88742018cca1974560411f8ade13dc08f8e0283a7162469340158e0e127c0e98be517ce134c5f58bb10ab200544c5858f17de1974324401597e2134c2b78beb128a250c2ac8bed0bb218cc36f8bef0cba4bec16a8893111a1174340833500860f24419885305b60b6433a80150aa2184c966942a83a70fe424f83f30616074c341898b0ffa486c1ae9349040230245fa8b810af60b5c6c08f03157508063fe835d0d06486c2b8825917fa2dfc16b820084b315c44c5858f0d06134c12c8c2508be152c4188d8110c61e7a12cc4d307a215c43fe837f1316163c341921b0ab20f1c3208d8104b2293c22f85db0a9641fc417824515460f4e16b86e110a90f1e341921b0de21c3c5c486e100ce1af20e9c30b03a62fd46058c070c661b7c0338f6b1805074e185849f0ae2171c5fe8bff17f618cc36f81d324362dfc16b8d3306ba08067818d811571074e5fe85db08be251c4a486630cea08049bc83c707a62184422884b1c16184c30a81d30c12135c00a92cd080e12bc0c28d6a8c1315c42ac876f18e1171e2ac84d30fda309461085db0db61d9433a8609243636045c58ac305ae4a342e347658bb6117c2b8855918e24de42c7886112762e2c16b86e710a91b6e2ed84d307a215644af870f108e1b6c37a876505ae2e2a3f6c65309a61fb4379870e8fdb0f443318559183e176436f8d7b00ce0b5c6088d0b1711194e320863314990c2e24f8c0517f215c460c8653182e1a0c3fe921b06ba2e1416b8d810615194e22f865f09a6306c2ac85dd0dbe194c33a921b170a0b5c35688630cb209146c08abc8ca7117c32f85710ab231c4329858f10c224ec42a82d717091e7e2e38ac28d7b4e1c608420188be08021f9cbb9177e2ed45d983d10af6198c5de845f07e61af46dc476f90aa163c16b893b16fd0cd62ed85590d021dbc33a833504351c3e22f83d1178e4cdc10046bd8cea2e745db46818ab2093c5ce8be88cdf1b7c1d446358b0626322acc7110ab21c4c61345e597fe4e0c60d45598e2a15643898c088ab316bc96a85e4846f39e435786bd06ee1d4c1ab922510da062c0c485810ac208dc33585588bcb1c5c3898bbc8b2f16bc28d45438cd64402273c349233512c610e938880c319ac517401780c2005a239cf991cca08ac7c544618b0637aa225c4a3080d108e32f83a8881b1c549ff40678cc6112a030c06700c21152205c57323150ff611a8e9e87171b341a5947c86c30d841c58c910c8630821c5c63d0c6e306a1b0ca5114fe18d4541432b8dbe1b8451543178d921afc36286cb0c5a4d4497e430b9832) (ReplayFast.packedGroup 6 0x236409a44f7988a18ec52c44c98992018490d86930cd604d45f087310e4a196c0ac84f705e31bec6e8850705e251fa27bc06100b913266dd8325073112c648283e18c6619042bf8a5a861f18cc3208a8484a318ec63f41e3a6c62d5a02ecc2d0292495402e4149832a18ec3198f01134104d632886530ca2214c525406180c20c9409a837b09c61a1434987310baa0184192813506f6138c20e813502920184192837b09c61a14349866b185a196c1ae94a707c2094444a858f0df24ada0a1c939073104d637c8061064a052409a82d30596192c18780dd02860e649f1831d06321ca439781e30962239c50e817a8963050c0bb43e191be0182187c061064a0f820a4c061064a052406280d906f6050c1cc84f706324fb49f187290c4605dc092898f010205ea0a4c6d900c20c9437c864b0992138c34291b70d26052409281230db618a42588627061e349437844e38c960e8c65e839e89930184192864b026a0e8c1f0c6851b760e620a4c7311ba104d665e839680c30184095813480c33834030813515d2042410b85b707b901860308135025619ac34986850d360b4c0fc837b042e192c2c58149058f463c24e41498b161b6437c805509f60f84875849f1a1e3c9418d4061826a529c5f0811b0d9e085c244814904a21b7403089470e0621f443f881f0ab6191431f82c714ea4a7c530406182920184a5382510dba085c06c8be1026a247424481cb0ed611d41b5c4db0b060a1a0a4c13500c2481420c825908a60dac2644061826a018409541318d0a1074313406189b204d427194a70262072c0a4933b0f7e01842dc47bf839613644b7864b0192107416d8efd0e6213fa0a4c13502621364a5386f90c96478c9a98517029a107409383a3029252522adcc4110e1138e09a8259025513269cc945708a5096620c84d926621efc26441f98c960e8c47e80dc826b04d4335864b042e4b0c34d869305a61a1406e81f90b1217442d0846d0cd609644a741f9826a19ac961869b05a6192c349868501ba0dec33a81f9294e1be42718251128e3a242c7814f288a1464311832289c704d4335869b05a6078620c938c826b085c271813505ba0dc42ad859d03c1156e0128d2f07b904d62718217091207e4a5386fd0d9e192c5f085d30b1e210409a85a30b4e09441d1855a89ef192c6dd81f309ed138e2718217091207e4a538c2d26d209444a3925492ab34dc95e405d92b2017497f8dae89c707e41fc813509c521062be857f2251138e0fc83f9294e21042718419271a221e06280c90b71138e0fc83f90df21064998851709c6267a420c1f907f2192c420841909c24cc42d685b10992267c1d194670f3121060fc83f908324c0a0fcc1f91bb50f7616e837103c107e610b8def108208241ee866b0b1607e21eec84107ba085c244858f294e094438886cf1ba247cc2b588870d2521061ee86f90c96136428b8f9d23e610744ef476b9c4221041f6c6450c7e28621eecddb0c960f741f6849f0c4237bc5118e0d23ee1dac4aa4a2387ce37bca3c864b07ba0fb424f80bf12ab10643eb89551d5507865748d4b25a207824efc3a30d35276636c86cd0e4e14024dfc7ad0f2913c627880da931f1b64325844f26020f742cc498587da261422b40678db2019c2cc450787da115c0238506930b011c28149638ac21cb4366495994d2190463249558832192c0a693010db52546244925487070c6c18f83831a210a3e1ad828e86271cac34d41358c96106422a844f296a4c0439f899f06d64754017879909c603e409a925906261af24a5c6c70a12189a128c2510c8a18fc54049499b7a060230dc6230c3613240a783130eb249924a3c6fd128e30343208a44928f191431f852914c12476988891c928b1b742b685911861250e363850d172924c62f48504923b2c8431f8b5691f70f7401848df88321bec0a388cb064a4bb475584e127da47dc31348d1927612fc90d48cfa30a24b245dc14d026922c62ce9302910f209c33a889f204d087610e8b9490eb1c443898c9490cf1c4c5ee483186ba0a92403c107063d1f7e1bd80dc8fb71064a4f4129821204a23d0c57d0afe2f92308c52d0c2109ee1b193f70b22061413d889e8ea715e4590470787863812355c57d0af22fda354c01516551a5639886948d231974a074679847a1d5a324c36321be1f7c43a858f28da05fc8f145f1911a1f7c440454f8afa15cc5fa44d5a26e096a19dc2dd038e070c3d0832285474b4419142498da20be200ac7070029010e1bb83570dea24ec021921a802b0054594420185a61a5a030c5830acd010ea578d4a802b010c00a8f1306ae219c1bb87fd042e018459188310ab21b3c438887f1c462c92030cf130db2161c11b873d00c21f2c0c78021054501861bb83570e3216ac3a986910735010e591804304022c8c0218719002a0d6c030833a8087010c124893b0b5e2c7a124c043100e2c8c36780150ab209245868b210af222343ef8af905ae2a3458f84db0b0606042ed82451bae0cf422c8678849300541458b1e80872c8c3678559161a221c1be893b24361ff42c78675113206142b9888d10ee19243ed87df109a1aa4355854f067a023c02188f10301010e35488df15822afc1248d6b0c66436426a80430be122661be920e910f2c3459186cf0ab206142b98af9111a1f7ca36835d0ffa))) (q (ReplayFast.packedGroup 6 0x18149ec83f28ad3010c2b486a08c73065431d879f0c7214cc4ce479f8a4a4dd2350c6691f4d1a261f587be8ca707249a9463998ae18ec52f45b7808615a403283250cd2192c17985b68b5b31a431d8a688ad3010c03282170a2f19a449383ef264e1be40fd8281111d14063d68df689c711340048ff488bb2b2c2928ac6877f197c0c0431b814a4614822430d88621aec36086c705da228c33486d7042e1a4c7d39487097a4a52180c6fb27e50bae3349019199e17fa0efd33b0049030e98b828c80cb019402186690d120c0406181df060a483c18686c705d633ec2fc850285d7010c0a6876a83bf010c18d8623008619a422e8d390c964f9480c83f7027b127c4c040c3808601940ef868906360c0406182170cd2117427186cf061a1b1c36486bb0bc604f41ae831506e20bac6b18107118a37bc28085170ad618e2175c0430bc61aec36486c10d8e19a436b864b0ed61a84175430d8cd240642ff83f71ebe358c09386fb09b22762061c66908ba030a180c0430cd21a2422e80650636138c0ef86fd0dae192c6ea852b0f6a194c3f8812b1cda483c18683010d9a17842f192671a9634dc2b4814f27760efa2b4c6690dae16346878df6877f0efc2b487350b5a1e7a329c1df042e194c990934d03be194c990804300ca1a2418d88410cd23754616845d09c61b3c2ff86c90d76178409e835d062a0dc44628d372776214c28b86388ca7010c03281df0d120c6c42086691baa117436b85fd06821b2435d85e10bc604f432983711a6e0d7435d86fd0a561ed461684e30d9e4eec429858d0a2e12b4461863890a715a42d68fa6908319a422e812b02091fc61ae839325164382175c0430cd24f94325876b042e3d7c36b86cf0bfa1b042f1854b0bd204f4138850506ba0dc42b585170c7218ec6078c0705d62eea344c065008619a410b86888f7f4f9432585fd0d8e178c08946398e22290c5268a4f0992291a28bc6450c72145c51e82eb14dd1dae32586050bfe0fdc2a54689864a16dc30dc6c90d11117612693f50c090c6e18d863b0c8a272218dc99b0c72268a09ec31b04424d2c165813c863b0f8c80c41df83be1bf402180b70a56019433486d70c9604ac18e876b0c36053422e87f107c60fd42fc84d70f7d1fc6334845d0c9617f42a5804f092a189e93a86928c371bec33486d70c96188c80c83e307ea127c313861a8ed70e4c6fb431d808602dc334812b0dfa14ac36b8217063a053422e91791ebe1dac2fc87590f7f4b444678df68ed719a422e864b0bfa152c02786db85824b7424a445d8c9618141f1845c863b1bec311831d0d133d7c2ff43fb8f7237da18ec31f07f60c72329d3bd2696451409e46518bc61bc20efc04300ca077a313c2810645188e2f088d68c37127c01880bd09ca064408c45b7a77e0a048b2455b8556520a28bc6450c7229da271d3d31ff5077e0ef83f507c60c940a386690c96127c30a916507f70a049de41df864a19a4a4885fd03be083636493be80cb1bf402192f1264e015c2ef86f90cd21b5c325813100ca08349f284d90b3243ac1bd89de841b1be436b83fb1baa1e64106841b0c36145a032c6f90bbe04c4978932700ae0fc41f184e30a56019412687b480cb192c978932700ae0f8c24f86d70bbe1be43348d97273601944a1831f1e1a52ca271c64b093e0c946e5837b09c5154e2d58750871b48c4335838d129d13de48b80a908ad132632f845f1669121e918866b24ea253a1f0c63f25050e3633a8ce086df452c9cd42b593ce14944ed42518b021cda0f2c3c90d3506fe0df86330c824d8c29989a2837f13242998250828714941f0945480bb18cc32093630a4a298a021c05d03ca010c030c4bf0ba5010e030805d0286079416e835700863cf42e9405d837e01740a18d4b15d2018410b87f105ba1c7402184bf097212f495a86fb031e13844b14043842e352c15a8ae90c960e8c18980430d1d017603081431a9645741c68d810d321a4c16582d30e6219ac12b801d005602ac0938dd100b906fe030814306e2352c8ae82dd15d206fc4f2405d80c2486c18787111b02050c6a5915d071a04ac31384c904a213dc65f805d06de0014333887d090e2b6440f929e871b0b741b8932285e315fc61741498baa138c2e984bf245d050e0a1814900c238341be838d028605241bd832509c6174c25f82f082870524706814900c2050c32582f1071a24ec2a987ff072a32f21c6c2170e7e0c3c31384c909ee0e342968c5f07c318ec530438d8afe1b7438886231c410c3e187855a82870c940a142f182920796a78869282930bc4030821706fa0d741c681e50cea0f840a486270b6d18a638b886685e318a40308135071a0794178821707c10bc636c864b0e321a2412383a30d361cc417843e180c204d466f838d07c2156c27b84c904a214cc2bb895084a3094453a44c9934218ec4f843e18c6619049b1830f09920f844ae89a28c53079432586290d12091c1d18cbd073518a60308217071a0524313855b03c615e44a492548c4f18cc3208a1a8c47199c54b438d864a07941c6837b09c612f425f92ec8b6f43842ad438d83ca01841c644c98c6619043328a06871b0c941c641e589920dec325869302b21a6416983930746018409a81e50a0f10549c641e58e621c9403081350c960794283455b950218ec649450780c2) (q (ReplayFast.packedGroup 6 0xc36335862725350b1e3898c6d0a4a32320f8cc690a4a32220c5c0b3097215a425c82c706ae1c74059813100ba19a4201856b061a16340c58f5f08ba1c443678827111a227c42e81f118fa06020c5d32527b21e7c364818b260907c60f88b4289af2e942928b98897302cc2d684b9185a135a350c18b26c1135e6278043175e35cc26b8a870d4112e6098866b247a3e9c349830f09721af22d6c04301662ebc2d68c2d0c734954410863b09ae29743338a088b5b0b1c1ab80b30cd648f49618fa70d260b4c25f84b9097a19d4249858521c20d743f992d10a310c6e027831a856b3c0415a42c781660b1c02e86690c7204c44028fa70d26105425f937708a915a62b485250b59201609882c70166017418684f70cd23e9c3498415097e115428c91e7028734dc67f405d80ba1bf40a181e2858f02cc1638804904318fc26b8c4c900b30b45f08043175e1712163c0b300862ebc098866b247a1a4c7d382d30cea12e4249856b0b0a0b1c35ec2ed07d2461424a42c7861e0b1c35e92548fcb051446547cb920a19043b1c57f0af2295a09fc0f3027d1d0e3a18aa90cba2aaa3a1c6610cca2eaa355c05300611a363308c94858f1d0c02186fd0fca0b1c35586610d1a388432089728d7b1b84021870321c221ec1b190df107a19045ec949917a11a365d68ba30a4a495232bcadb15b2198463040b38262497405944f18afa15fc5c643e78dee223a059c0b30ad604c41f3864109e2175448244f199be1cfc2bc857d18a90f9e09883e70afe28421f3c73f19be15f42bc8a5e8167252405983e70c822a5a1f3c0b313ed0b1e0218aa90c8227e2059c1e101661b3c278868d058e19041f3882710fa26d487a852d16ae38345a042c78cae0b1c367882710fa266487a8e0d142d1a3609880b309e213dc02186bd0c82371c346876287cf1c5c38983e70e851d8e0218b410a4a2d5c37b8419296a43e4980831726d20ed420046bd8262195c0218a11013e1a3626c868d11961c9c4fa8cea8d1b1b6432584d908321a34465831702821af232bc181142628642928a11142e1d8c20b8a1489e307842788f1d058f1c5c3898743058e28fa278c6e10c82388438b871310ea0f9e5ee82c786ee1ff2137c6e11c4207e6389818083c3010c50580430c822c0a059c26f026248f416981e10d9e19ac48d8743104e227c09892310d0a48f416981f90cea1cfc78e84f10b160f9c16380b289e307f420c9331028a232c28c930124be13942c781c3025e409c278852512b109be3f2866b12361d0c09892310cea010c367888d10ba09bc789929b08b2195a3a1c7110e264bac43a426f8e7e010c37e86ab04de25cc292864117451aae0219365172d09be3f287130d9e21c4410826f0d9e1f94389888d10ba19ac09892310d0a48f416981f90cea010c3e586ab0e851f960218bab0c8228b23e5c49524be4cc23a1c4590cae0d5c49746579b72195c1228b7a8d5704c402186b708320c5a31fc6670cbe2bba315c59d255504c6098891089af1b3c38184d710f90c2e0a0862284df0f0c1854131842e04c4137450186d637ba27ac4f5156e197c56044f58cc2199c5f7426f84de225221ad3a51d5e10d484d43ed8de23742137c21707da04c613792f107ee4c9c32586690bbe1b6402186f709b237dc09892970f7238547af8d630a021af21fdc573186d0dd65028a7d14b21c4c492430b86161a9c27a42eb89c21af2137c26f042e2c74137863f264e177c8bc82eb06ea149439f8b2086eb18fc99392f100ae07ec0ec826f0ab20f0c2ef862b100a1aac0c08a8d0cc20c2a137c2170c7e0dd43e586450c7e4c9c9fd8043269e07b43678a6907f6289453289ff146a1b741b1806d0cc2091416b87e50fd21e44781875b114a15ac137874308060af433a93f88f9719143e54375a64e4bc402b85df0cd21b5c4c683571ac64b1c7af9179111628a417583751a811f2e10b863f264e4bc433488a700ae0d5c38e86d70c96358c9638f5f0d7a448451484e103821f2a453c63f0bbe1bdc09893270086282c45388058cd245e4175894f0b12201494948a78c7e4fec0c089f7144228344538a168187030c1444895941e1904591462b8d0a1074315463f912a18fc3208a0e912b2c8c3228a18829345740a440658afa15e459f404380ca010c3258867848e1de41c4864f01b9214e272830087130e243458f4080cf0f94033484187e24a023dfc5af1a751b9e697930711611a863888713192d145e33886e6890f17e405e414984420aac14440678bbe0fdc033406580860194243864b029207dc28b80430cd2121c49386f9264e138c99845178cd213940a689530a0f168c7d341498086019424385170d4203642838325029116862c085a0890f019402184870cd21a4c34d858705a61efc35084bf0ba116862d085d08ed7006c1fb88410ed51efe33486850f7e07e2420d3e50dae192c2fe86c70d821aec49847f18602049a3dfc4d9121d135e3898827235619845664487842e010c032866909ae121c3f8802f0f7d1fc6021866900ca135c2438dd50d263de47d385a312411efe00f81fb1165135e9939179264e19a434d918525e2015c37d85df02621b5c32582eb09ae35644a746539a3a160c329851a8b6f07242dc4569991218ec53c40658b6e01942b485078192141a11fc221269608fa3cfc6690c96) (ReplayFast.packedGroup 6 0x1b7c48086cf12460ea443e887f0ab214bc31a41f98d9e1c1443e81f9104d18d64808b31231610345888635169513d629784f494072a342978a9494034f0450149fb949227ec2358a4293ff07e41d449fd8a964c9239dc3770de64b5439d8d3293f32cc42978b1a93eb2c942978b5893e32d2c2978b1e929f1bf43b1894f0c1a14bc53c49a18a4a268249fc6fb0d9a147418280be84bb24fc13480c704b927a61518fc893cf289c5388a73140201b451b49e1a2ba4cfa4ecc0ab27422782258c4b113b22b1c7988ac90cbe2b7a4e6cc4f24a520164028c010a5a2732497c4f50a522b1a1fdc6630cca27f20f1d26310f61b7438881e309120ea20f1c3fb125e0bc432481e2932b28143338a5892ef0bdc5524195832a494a007c0cb012a030406680cf132a475400748c192ee2302007c64b0122003a0cac66f0329003e00786ef2869135e26b925285671c6489b82b289af135c1d449e583de27024f0c2b90d2d0dd62a5837493bf19a499a82c08d2b13a41d1869493b703640c649d9958e199c3308f311871238e27092f28bcb238c2f249d78da22f3a27bcf051eca0012154c0310552041c28d44b18d9e320437f84b10afa13dc43e40638072018a426cfe9109925c634f89c089af1b7c37084d6909b312c3338aec8f571eac0f4930509de00823d5d121259e0082277c0d726150f0636583c088d321dc6f9916f109a13ba080c01f005e025c08084688e8330344f48c6683731c443a04187830e1eac4b890bb085642da0c3c187037242e421690b492e310dc21290c2927f25c414448e393ae276463147e78fce24fc47149d987960f3c62449d7879a0f3c619494191da09144a042518e3609424e4c5730af230d24e0c6d125f1268e73b8c9b069d0b1e38882c6934314b44f7499f975e1c024cec04721fd263e286831e87ff0ffc21c495d994621ba24ec7270e361c9405f90eb0939256e4ad851a886b12043be43ff886a0ffa2a7c5290a9e257235ec6bd1c9525ce1d7911c92c7151c761443992c610e4224843d08863ada114ce610452398a4b1c43912c610fc21b8ec692c73aec22290ba92bb1834402495b81b231e24acc02d07fd111e41e8a74888313fc3988602887705dc7bd4439888e110421c843b1d95110676284412199254633485e30c05253e5218a51287a294a35ec0db04561af24a5c57f120d057e835815f1f8d251e7bf8d80888f42f485c84471d71250e165839304ae28a21fec3fd1d523a5c117904a87fb41741fe903e926301541ff449d893a11a221ac3af10dd09de13b932e80671b4c019442f886a3acc852842f21390f0636483c08ba3427c838860f2151153e4eb85350a9d04f62a5813c823f047c2e844f7a35613da410c57f104124be2bf8bc0925315f42b98b3c924f212442f895f268a4de22b3c4db11660ec42b34123893646c46e78123024a152a15dc70110fa21fc42482ba8b2f13843798596924b1c5c1d6491d804a138475049119d063a72487c5dd0cee4d5a47ec66d125123962bb83a891bf1f8c4ad48d78afe0eb2311c7130c45233e32f824e9167136c9db91e291631c4c1d448a7935e14944d947078e0e35c2452c5df0fad227e43e88490e0e257a44ad10f00490ade112944f056e34ca41ec57924a5203622c87be86ab3ec41aa46238cc221622cfc32529410e162ef8622840319ac100433b870a0cea1b0c6f7129504d61bb880c823f167c08f40ff826a0d82079c0f301fd084634e821081d7129407547d181e220f217dc0e905f5139e0e084e68f8316143e8431d8bc20c7226ec4dd0f81223e1a494ae91171c4c47243378a4a0cda15dc6d1057515d62508d42849f15d4127476780b64f1a207c29b081d1c7e1ad87668cf70aac33d421b8e26086a108c71f042103be07794ea801706c400540eb836203aa2a8ccf50aa120f62518cd48ebf19743af45c7a8d6171a293d1df0a4d20862b98b2e8803015420044fb8d9a0ed427d92d8900b14a429a89e085d71c6c8cb82ea8fff2f8492947cb8af22a9a308c0b30e2e1a743538713179618444e0479f9be2065c376476b87ce4ccc99c43fb8afe0fea2b2ca170a4a284a27bc573185512e6580852515f912c62be9314895f160ca664317895e0e620f1c57f171d02ce10b80b283c30fac1a041bf8dc21b7c5d44189831206fc2b286cb1e7906fe0c4856683170d6c33680c282631adc18b40b383c6062c9fe81310166062c0f184b919be192c0f081bf09ee082c07dc2d300f603ea0f0c1310166078c66f81f90962122478e81e08d7b3c5477d8f111fb9078e0c581e30c9618e6327820a8c4f1c5c3898a3e858319a417683e9086248f48c285e105810bc62be82f08b5b1b8458241e383c6062c32585d512721cc42e9869304df1d2c3ff41e3816616b424481e30af2017413781e08b5b062c91e864b0edd15a63308c4c86eb0fcc80c418b8166062c2ea8731061b174c2c986928317062c09884b9061a02cc187430d831602cc098830d19be0dd425cd41907d637742f1887906810dd638886cf03c61f2c2448827113e15a41e184b90c7618cc53e83750b7a247a2b4c6cf0e22203c25c863b0c6629f452c84c914d912e650d864116c10c3625c813103160fac1a094190bc6010c0598baf061a15a42b586388ad319a43b581fa897304c4059818b061a1f2c0218baf0c71))))) (q (q (q (ReplayFast.packedGroup 6 0x1840ca81f505b2163438c86d70cd2193c1a0820b00460fbc687800e832b07ac10282a3058e30b405981f90eaa11740ca420583d630b403086d7060208142ef913d27de196c18386110aa50816180806101660c340fc93d907121d5412b8204861b07ac616806101664c940fc93d900461b243aa8395128621b2180c1eb185a02cc151913d1c76196c92942a380c207d619280238cd24c949ec823f004507ae0f5806083ab04ac9e881d483d7342c3349327061907567b78fa881cb0c9446c403d80c20394993866903ea0184033921b0e3200f405986d70dfa07540f588ad041a376c0e5896f1ef2034459085330c6a266a0ead3270a560c940ea41f580c2342c033c067059e07d212dc52f0545083626c83e50602096a0fac1f5007a08349938669063202cc36b8635129d0a8e29a89ee84b70fdc1f2813c841b07d4030820d0b0e4c9c1cb420da64e25120fac03d00c202cc37e892f03d6096c29541eb80c2051c053c3852649019e0308067264e029a033c20d007a01840fa8391115a07ac26c8067072e1cd4151839e80cf177c033844085471bec26c93270fa60e5c280873507360dec182935283d71bec38e82dd06ae07ac45282a2872307d4030820d10da374c3b68e050f6e049c013806683eb0184106878f1c1a07d4a4f87f1260e140218cc4f5159507d619281f4841b0834338835b0512018418c93d9128d0c661ad886a841b1bf401e89ed00c200f449780b3041a096e37388050c1a153c3d0420d92721d9201ed327007902160a384f1133a05ea01ec03d059e02120f5c71d05ba0d5c1b88d870d762602042c20d03d600f403080b30dae19a4169808504b61c641be86f5127623441a093250cf60fdc36485e300460c8c4a18d0f1462071c34a90731181096e106803d05a6021433481eb00c202cc36b831904b60e542b58103095a0e421cac1a30ffd0e46059820d007a01840f5831913b20e6218cc6690dae0e4c1ca949b21ba122c05f87370ad60c6436e89cc8633068c64042df864a0ee2106c061007a07ac1928669041a0c9416988b7126e13f40be425b86ae0dc46a58ae929361fbc968831883d700f416781ea840b04ac84390551eae3edc1338f6e83d7018401e820504b60b7c09581eb057219a49ec82cb0c060884a098d3712590b7e12d820500c219a4106d3d9041a180a12dc1eb040a018430086bb007a0e4c36086d70d8e156c36483231a6e0c9409582b912590816102803d26420b7c1ed913b113a07ac33482cb27ea08843da93cf0572018436b839104b612b21c8c06105d20c6469b839087b70b7c44e803d00c20b4c45b948c872341ac4e5901120f60f6c84842df840a44ec44e81eb007a018419293f50f6a0e5403082b90806096e2c6892d031a15542ab8f9c840b096c89d9321113a07ac01e806105a60b2c45b8221040a0e440119324840b19a41e182b900c202cc36b839904a20df40c989c30846081212dd13b264222741e181eb007a0184192839527ea0ae403080b30dae19a412882cb0326270c11084231a1608160598b6d1aa612c20f5c03d00c2352c8d0932112a100f6993803c80cf4fd42ef86d70f2a019c10282df03d5081637c82050fde096c2a484d503ce31dc28694b2860f0b743ac83dc814f248c338835b05221c7c00e93c3014d00f6030803d060e118c1cf89d98e6a0e5a231c307007a018423180610f1e00f44a289370b061fc24a2c587126d118e1be8463126d1fc626c86fb028e4d4a151c32505ba0dc457489e10546160c1cb430780c20c9401e83070fe20df41cd430780c20c9401e83070fe31cd4030839789b23744a4a8396860f0e6c03087f1007a0dec18283070cd2526c26c93528fe3018419287b700791f4e33492a327991ede6e9876d09b20e5e0e587f081cb248c07241f586ae0dc41cb403d80c221b401e80e5a7b21c7a01ec06110da00f40ea94a127b2096c33480e483ab4f649df86c9264900f63348061064a4f6412d803d122e1812072c9d9007b04ac2f58f2b1ede00147cb8f9f1f4600f40ea829501ca0b0c3e987b703e9248e1b8920e90db0d5c435c37107351d96192839e8d7b4d2c34b44f1828e05da258c6bd2755108e36e892b10fa207c25843b3876621aa195d41d14210ace32f84d684471c4c211406184460acc0308b2d078a4c9c98c80b31522199c4ff42238eaa07e63278d5b0681018611181f90a4a018458041f984462bec0c0865f056613c40fc4223a64e4f64111832b0346060416787550cbe35143778a108aa702cc92941f9816607e2195c0b305664c9c9ec822300c20cac1e281f886574c9c05985251662285c5ac864f0682083c6ad87551e6a027c54a4061a64e19a434d93250c9e4b0c34982170d7601843478135296e154c3b242b383c20acc1958e0d12462c0457c852f10d9248e706832b01661b84380887d10be248c4fc93270eae0a2c4fa823d13e2060432f845f2465248e159832b10db1d543ab82cf1d0651741fe42b39c1a1d8c19586d724b6285c5078a0b14221b842628c310b1e1d5c145920f142a139c4a28a2110da136437982b286570cac706892301661b5c33493270c6b27e450189f50cce18d2195ce0d124602cc334932706561d8c367870110fa2804297855913f5280650088270e2e1c545358a3906ae526a491c0b31c1a24040d181f88c6b) (q (ReplayFast.packedGroup 6 0x16402f8eac89bb072c093849f100d13263d3800e897346c400744b19282264a245c3ef07be122c1f9419d833a3fac0ce8f0b1ee1065637d849f032a00c2245c14d07f61ba411043fb8df60fea20acd630a950b0633483e905da4d5420a82c0891307846ee8d63236905f692f817c88d719a4a0c8ddd27ca1942234c6770cc206e2231c5dd1115048e091800e87eb136c38d86d904e21f7205ec5fd0bfe015c05e43e387c60fd424f417da95605f222ec5d50ba624e4a79922f07320b4c1e340859c1a0212211c4d90d621c221e2c6d1079e0f1220dd3591349102e0c28b5287f70b849f843dd839613721edc71113810f1623486a50d4e22f42f943c18afe27221dcc14724360df48b48c8f27da4e2ca4e43ad88360f021bbc0d701b21a3a18bc9a1174d0c1e2d992d2858f1ae49544287914e14b42998b3e846f07f40db42118cca27920e9c1850dd9047e059825d050e19cc08f858b0db2447c0e981810cba1c4c1088236850f074c08f86d9030219743898211046e0a1c1ab873b0e790a1e0e9811f03021974389821104ba17ac14386e119be2c04354852f10790a1e0c0865d03a6047c12e82c70b16197438983a90e0235c4973887d0786136c42f8f551ada116414342c78e2621541838a94846f2d7c928885483a7047c9fe811f058e060208fc1810e2619740e9811f065e060432e871304220ee418b8b49046e24a41d4422786ae0ddc8ef871d044e1abc73c826f0e9d0c5e0c0811f065e0ee42be865d1161047e08f81810cba1c4c0e9c065075a12e441e8b00823f0c5c12e81d3023e1b8418b81810bb61c4c108825d0da22d2458c83c505ae1ab4269880916a9074e108825d03a62c2a18bc18107b619743898065075a0c5a1edc73f04b90c5e54484b915ee2c043328717107908469318181062e0d6c12e86730422220a1e2c35b0ce608421dfc7f517ad0c5e12e831707f60f742f583c507b60efc204c9490c190fee18b825d07f60f7678983dd24c621f438886d100ca209a1fdd26310fa21ec38886d1078a0f6c1ee8f19104e1f2c324857915ad0f762f5894887b7498c43e87e10e221b443328859030201b458043c5a4c621f438886d1078a2acc558865d10b10f16931887d0e221b44332885916210c5e12e866b0b1217241ed867504021a5c1e28493062e498c43e87e10da217ac1ee83fb08160614440874287f70604549806d15fd0c5e012898d062e443c35b802f12850f76931887d0fc21b7439c871107ba15cc483860d0cba2aca1eecaaf17aa4c744f34317804a0d5c25b831687b709742c4866b24c621f44938180878b16842e485890cd6080434b849308de0e8a1dfc5730af22b721cfc79f11a909761cf83bf073e2bec37081b703da097438043bf8c82284212ec87d109209721cfc0b3073d0ee63709251270a2bda1cfc57f0cc606dc0f681f8859324041d4411382260b2217cc53f0a3d0aee36782bb0d3e1a7417c4395877e2cca072c7171381021607280850baa1cd41cf411f8b12047a1c8c5830acd0e3e2c188b2871700b442943438e3644b405f871909760cee87c85b686571c4c264431989b2194a186c57b0b950c2e1a1888e860349dc1c542f181e2385a10cc3a50ae9062e167818a83d7177c18541e38ab60c8a0dbc0b3042e078c0078301036e07aca53848904320bc43b186270cde286a178c489294e240471a830d05e10c1e1228b1085e319bc54c4219a94e24ec90d86f506ae530c6a58ae906760864274888f245a063c39687be83d7078c68581b783c6003c17887ed120207ac0db8a0d124a282a0f5c2f103c6240418087ed03d60c1c186c1ef03f10c1e54486e1075207e438b81ef15150c060f1800f05e20c04a538905091227fc36f8b6086030bc40f187ed001e241454b8b3316062c4c333892485e33dac0f1c21703c50b1e928870685474a2ca4c4211859e4a2c34842058cea0e3a0fcc21112e20ea20f1c00f03c607e41028043144226e41088b3b109a1b3c2bf911304bb40940c0420583c607e412e82050086498c43e88490e220a8c5088761120e0f0c40788208547498c43e87111295081654786630086081212ec1e303f20f14021926310fa1c444838a8f1522198c78c41f9801e2d9c0f1800f00861b7438884890a420ea20f1c0b303c6003c36781f9036e2884388926304ba21f20fcc00f03c607e436782c71372084454f8b5f054621f42358b3a858f003c0f182c703f2498c43e87111202241a163ca8f001e078c0fc81eb0dba1c444728a9483f32d9c59986dd0e2207e433388e516ad07e6570857715521c4424483ac83c7078c00781f91441078e0f182c71372003c1788b3b0422252c43e82a285e326e4108884d155a235c56a42c783c6003c5b342a3a4a21c020f1c1e3001e0a8c54b81eb078a1832151d26310fa1c4415183c5120d0a8e178860d0cce2cca12ec32b142d07e60db926310fa1c440fc89f712962842102c60d0afe2a3a0f1c1e303d61834315882083c7161c36c800f03c64dac0fcc5210c1907d69b688be83d719943318a8e83ab369c6e0822b19a106de1fd8994832b05342044113809a0972030c4d9022500f63608602804713e479881b6801f00f40f08023001e37dc1c9806106e20de4059866903f20b3c97081d480470184007803d1bee0e4c46c400f807a078499381eb007a) (ReplayFast.packedGroup 6 0x170c65480bb20c640840378e9d001641a40608db11b66000c01b80391f3640f40dd906505f63f1c289850b076906ee05c8f33204203dc0378e9d20d6002c32980df0a223f1c46181ad14a903be02c80ef0bd102ee835806f1d3a40840b390690b86194c27c87770ef61ec440e81bb0176124205cc0b920410a662509066817301bc74e803520d6002c32990690b86125c3bd881d03323fe414c9063053a11f424080b8853b194c83480df018a067c2638f9b0942192214cc06f1d3a41ac01a8653092e1dec40e90690b86002c0628501033e1942037d06b0016194c83480df018a03d479990210b8601bc8318485033e06647cd8ff90c6a008413fd0670a7e12841df91d8830714447e3406f80de419407c800b1b6236cc1d7844d1932142430f869880df03d4799902120d6002c834818320c601bc23e848120ce0ec424e862680df41a4810906b00161f4440a877501ea3ccc810819f1f36031403781990a7e08e60108ff88307408407a8f3320d212147de87d0820303e434c805f20d2128c242818320c2194c06f823923ee16ec08084c68307408407c905b0112194c83480df053206bc0c14239a0d21214329853f03363fe42af877d20cd066e0cc90208203205c90e847a817351ec833406f818a067c3e18650801741a4836800b0b824082031c481260e419a005d06d00de41940058f332042022402f90690ca60bc40319069094a194c05c8e9d01f2416c14c829520c2415c0dd8817102a48743bf81012856419a080d0690202469481e81db1efe0d24313410188fa121451d83b120c502e60d89069094a194c06f80c900ee205c41b84c708fa1204242906720c6191c7a44077806a194c92184e680c741c4810805f0ca641a403188bf102e204c03b88350cfa03aa03bc653243a216a031d021011241a432982f0801701bc832906d001641b483383a7204206c407b905b00be41a4252865301be018c82b916b12e9018e83380f701ea41a4063807700c609f46ba40639d3a3a9c031903c80ef0e9c83484a50ca64032005c0f720b641a4252865301be002c3b8877b239a207403b84c701e60e8423e8a3b20e1002e83484a50ca6037c00584cc80ef194c83484a5080d002e810805f20d2129432988171026487403b9211001501de07b905b01ea3a7483480c91b620a6414d829520c241c482b807708ea48b4707802f0742040413f8f7f0a821d24303829c80ef03dc82d829520ae0a6c83880f51d3a066c834406fa0d241b4252806f00ee419c1db80b91e6603d407b8e9d20b60a6c14a81bb20e2415c40b8a3b2486066e051848f1af2418c753819a817341b483484a501721e0c40e81ba817341b4037807720ce0edc06080b91d3a03e482d902105360a548389057147611f489691a5033e161481e8f9b291e076c35540b980ee419c05c9069094a194c06f82390ee21dec41a881d138908e681080350ca6139a03bd069094a194c03b8817102a490c3ba877f0472416c07b80f91e66408474e803509cf125c83542398ca641a46d88db305320a6c14a906120e2415c11c8f330902469481e81db09ce418c02b86411d3a193432dc6112041139e8ec853f0a8e139c7fc464d819203041d7844d0062107c88e8619272d19063e387a28473415c83480f51d3a41bc11c903d04fa44d203bc65320d2037c26384811e6603dca6c905a80df41a483684a500ee3ccc07a81bb1d3a4084834865301be01bc1d5c16720d501be02c88171026490c005800100dd06ee329906901be133203bd06920da129432980df011201dc7e3805b03760eaa03bd02120da06c40449069094a194c06f8077075719341d588130a7e131c23e84810c8101de32980c11b6236cc02c8e9d01f2196c03d844d00ee41ac2e988af119a058c7bb9369082614542868f9b222206543d2465b8ba62532329d06920d6110c83746519f36192631a90668c83147c833442d885a41ba224c44920dd18d60cc8ff90212394a315cff901fa48ea313c1991ff118460cf8f9a8c03408474e83bd02c231e47cd45f385024cca2f4c8132235172e68d8d190e6d0e261c480dc8b671c6c94e41378d8247ec338831d27de17f41f481370b0f46146fb41378e52161c04088b9018e04dc14645878e364b7c2bdc0bf137e35f408144d389a61d7a2bac6d70c061c943664571997e047c071443992ba10e226fc037195112762af944682331b1c3648118884f0074a40433383323d2a103c1fd0b9a369a0b9c68d15d901f600f802f093a01f42bd89bf003e00b4017845909be1f143cb84270f0901f600f849d0206007c24e871d005e15ec3c6807d040e15c203ec01f093a00bc2ba857b0f1a1c6c36086b924b20e4c0b987ad00fa1e1c3c8912d0f8a0ccc316860f059e4a441228abe8af71c9440093e9043d081e10387988aeb007c24e87848ae32dd4519820f1775127638c871d1d060204064918309390a961b182a48ad702cc3064567816649fa0f1c6bb0d92078c9f1455b8cd24b9451d930c88ef077423b45578d9a444408a86808aa703a40394453a60e114a1dac107076a17a22a7c0b30dba0ea22a4cf790d250cae2b8832a8a5b142c28991108a43143c28491108a03128423f88da89f300ec037900b01d2408a27ace6d1eb613d43ae81631ce113d67ad890b1cbd13c600d895889df13bc0c7930489d3))) (q (ReplayFast.packedGroup 6 0x11f424090670a3e32a4252859d20d9022e01c906b088a1eec3bd881d01c2000c2dd84c7094a128483690672476022a039d06b007241a40778e9d01da1114075881724864014039903d230a230a077c0550002113404040bb800616ec01c800101fa041c0848fc71ff206cc05d8f3304d241a4044923f0f36207407588b71d3903ae834800104d241ac00185bb01da111403b4089807210842268e9d20de03b403b8817248601cc044939481770424045c19b1ff101de23e848f0532131a026c1071995012e23e84831a8a3cca001d06920d6012c05d906320d641a403b8421007200048108003089a092c8328fc7094606b400888130fd500468e691ed080e004491f4003a0d24084078804d20da02ec831805520d601dc21080391d3a022c79980f50f7605ec3bd81c7103a18d483384a10005022e0788039000202448f7826908fa123c833808f0942131c40b881524861dd424b9005000e40f4233918504fa237482d83c701de4182026d02120d2163c05d906300aa01dc210804d007203c40758fc7020204a428c8ff9089a022c63a41018b1e05ec226851881eb0134094862681d741a483585bd00ee1084000824b1d3a22fc0d8803910321ec424840bba0d641a403b84210072000405d906d0b7a129481080eb1f8e092c74e900b0ef6207404688da81d706c407884a50b7a00e408080eb0b2a14fc0858ff918ea1e6c40e80f4821700e4084808d031e131c0e088170ece41849008367027504060788839103203d604684c6817740841e18077000202ec7e3824b066102ee834906b0b8603c403b8421011a02ec7fc8109038648ec13f818e817741a4046807720d6170c0788421017300e463a879b103a133a05ac97f08f50236000847d090a09a4799408b9d3a00e488b87770f7601cc79988c3011346144624077809a1c344f6906a80df1eec6658f32809b41a4835804d00c62c84834804b20d5018e0008437088a418c74e805501010136210906b20d213ac01c800120de192c0268cdf0e1a09a4799806f08261bc403b88290eee1eec74e844d101e347481087310b861a240314077807236c46d985370a7216f40db852120d901be834800119be09a479980e7084241ac275803920ca128c81085c30a6e202c16240639a8a147c4178c43187a010c12e404d99be01341f5906f20d20004386938d0002356c79980390832018c4e889d50c66274a026d06b20d200e4831880f089e147c833847f139e012e2e19020807f31d47fc4039a042054c00083ab1d3a00e47e3815516f23e6a01cc3ab1d3a0004835816304963e6a005c127009a066479940038902131a000c0c1018a002c35f902100063ccc07a8e9d0002054c0b086011f36013426e400180063ccc07a8e9d01ee416c000906d204241a4329803f20ae00e413e8ea70aa602d43bd403f80b2023414a82f08073000c79980f51d3a016407b905b000241b481081b120d21704252800b0d921afc36580df018e36c40f3825506020d147fc9061011651d2001c0391f36408400180c5033208e201cc19f2041000e0018ff90072066c79940398002002c00191e31ff240840cb8f9b0216332a001d069000241b4252800b018a04541a3818d20c20d2c16e81bd20ae000c79980f501ee3a7482d90210f9217043d8849102a61802001c00b068e418408a80c5031a0d2c82b800120da06f483484a501be000c82d80f920423a7402c807729d1000e0058115018a06341a59057011a0d1c830829f000241b40de906901be0af413180391d3a40842e08003033e073c7cd8153008e32d201cd069000241b4252800b0d921afc365865301be36c46d9806900b200d4a84889706ca3a9c83384850aae418a001c00120da41a432981f48003002c834800320c6000401c8e9d20161dc43bd91cd23da207423d90650a2241ac7e38c751ff2045481085c30a0248ec83340398002000c831865320d203e407a803920b63ccc810906501121214288906b1f8e170c02d81ad033e103c7cd9071008e00fc3c09201101631d429b8ff909d649a201fc00b0d7e41a46d88d2b0332097c1318ff920ae0c2c8f040018002408401c90650a2241ac0ae8fc68073000c83180f502023cca000c1530006418c00590691d3a00e483284a3077a044467c906b062200fc83080011e6500e6288815e800741a401c84a30942419483385111f8e000c05c8e9d02be408474e804b0ee247b44448c750c55012e74e86530f76154c79980f71185000e8348039094641942888fc720d6037c0258e9d0006408490085c30f5e3a4201cd06b00de012c74e803902ce4082025c00b0d7e1b2c3299069018203e4025905b2042170c05d851d075e1134171849f1932460c30387390e9604fc83840bba04203d4799800b0d7e1b2c18881110a224e3c0b58610807301bc005865320d23a7481085c300723f1c18881110a2234b483280551fe620a429b84eb025d00e6834902100061e6c40e911a800740840d6865320d2037c4448003007101be810906100de3a7405cc0f9073901be0d780011e66194c83480df006a00e483540018ca641a406f80f501ee3a7482d9021035e41ac01c800101dd00e62e181671bc2125a005d069001602e479980bb20c600e46d88db3094e128c250907120ca419c284850f091e394201cd06b00de3a74810816720d2) (q (ReplayFast.packedGroup 6 0x4c9c176800f000621a43bc8475047e1bbc01d824707460254048864b132625848d1897d070e0a3c22f84b1210500ee99286c90c9e00ec105400b8d26231c7d3400990d20bb40078a1e800700241a09325089a0fbc75580030a9605048ea80f91bed000e0048341264a1134755866905da003c4348095004e0244325828f000623b40b793d080130124a5f930d0cd2002c00483e7009221a436b84210a96145c80c8431283211343278df70416475401f804108ba082c054837705b60c8428c824b008a0d748df84ad0b1a14fc02580b3214a428c84e84351e95012e032928716d606045b99141153901161cc8dcd015233fa020c66902de164c28c403f864a05e201dcfdb03fd00e6013802b117500dea1c85d08017085c6b140038c0a17fc1f782150182152a000d021000201a4799800b20c6000c23e8d5a800701a4799803b000601644884003806e41a4078807320ce12ac0d8808f00063e6c01f9221258a48ac0cb8ff90096002c831906901e201cc8338037095606c404780031f3600e41d7804120063f1a020c00100d23ccc005906300a2029412f8091021e4b4469b80310b8e0cbc1a481d124da415a01fc0691e66002c83180510076024401b858f000600046d88db3052600fc7e3804100960114838829b0542416c13c9056809741a4832842d00e6419c1d3921d089641a2022c3af194612f437b861901ba14343668f9d0296021c17181dd05cd010601b90690b8203c40399067102e440a01fc0031f3600dc83485c101e201cc83384ab099637d440b400b807601a4799803720d2170403990670072002c488403b806e41a42e080f100e6419c25580031f36108401d906300820e9423f84c7102e1feca13906a807700ec83280691e6600dc83485c1000202246ad403b884201a4799803720d21704078807320ce00041d3803f20c6112c90e803a807f01cc83383a7006e41a42e080f1095611fc2638817243a112a01dc81700ed00de0399067006e12848344037a0d600dc2248e9d01ce01fa01bc03b20e202d483081af20d641b40399067011e000c7cd8001007e3a7401b80e900960a7c026870e807f00ec83880b520c241b40018f9b000202ec02d8045053e1c3c0e1803e80b741b402f906500b6060a022d06d007641c425f80b520c206bc0399067011e000c7cd800125121f540348f33012201140cb80a51ff2097c0e180dd055e0b0c82d404b80b2012a01dc07f20d641b401d84491d3a01bc834403b816a418415381af20d601cc833808f00063e6c01d8e9d00b200dc074804ba322125a01dc03b20c602d483082a720d641b4001804b20ca017c834807320ce023c00080f10b863e1440e807780ee356a025c44d0a2210ea01dc0b520c20a9c0d7906b00e6419c04780031f3613cc01d8e9d0096016c7e3819f1e66039c05c807320ce0e940018f9b00820f543fb87f508ca14fc0cb92d11ff1012e0399067011e41ac05a9061035e0a9c01d8e9d00063e6c025808d01cf1084741404ba0d602d4830804b017703c4834404b80e6419c04781af054e00ec74e83a500063e6c279804124421fec02583d48077016421f80e9232200ea05cc47d1a8902d683580031f3600e483485c3016a137c74e40b5a0d641a4000906d00d23ccc04883c720e201bc07885c3016a41940399067074e41bc70e921d102e1faa05ac00101220f1c83881c900e6419c25d80b501ba0f4414982ad20ae416c079881b043220ec831867f075e1134666406fa0d6000c210842b1ef601bc83240b580e6000466281c907a22372046c19f1e6501fe0348f3280e701cc7fc80031f36065c810407380fe0234799906900e6011483585bd094a025c0018f9b007200046a2847d091e418c02084f3086e02d42638817243a48043fd880b285e1e4c1ea83d90a7a41947e383a1023e12d469b8515093e0e0a05ad06901e24082046c0030cb5022e1db84b5223a022c91d8983031d022e1db84b5223a045c663851a80ff41b42af923b005a443a039d06b00063e6c74e8037007238b4834406f8a2205da034c0030c21018e6fb87b9264901360018f9b0386408401fc1971ff1002e8058ddf0a01000e01f8003009a38140058fc7020e00fc831906b23ce3a7421f806e809b002c7e3803f20c641ac00185bb00721ddc4148e0523ce3a7421f853b007e002c7e38003009a41947028511020e3fb479081b68017002c001803f204241a40789063011a018c0848ff90b7602e2031c03f20c641ac21e906e801704cc01f800300c63fe40058e9d008e3814097400ba04201a40bd800a80df00e4037406380c6174c00140638126016c0269065007e418c00084bb038648ec01080dd20ce14fc149808f204206b483484a101e24d7a01dc03b092d0136001804d007e3812026c0631e6601cc0268fc680e704cc202803f20c6000c01c85190b3a169c0108ff9016a41a2031d06920d600fc8318425000616ec251808d01ce3ef4263403fa0d200fc832906b00720004251842b00e6205c409924300c6419c03f8f330f763a741258fc7204206b4008407f891e09a2039c03f20ca41ac3f5902080c741ac21594c4807f015483580030b7600e400080bb00e63a74226807f1a1205ac2758fc720d2174c0318537104a441c2ce91ed004200fa039d06900e63ccc01a80bb20d6000c2dd80390116) (ReplayFast.packedGroup 6 0x27b447a4051830219842b58b5e809f2a540c0866116be1c44480854e809b2c4444c8a95243619d436f8043030209142ee865510c2219443f87cd0dfe01340f687cf057a167c01182870a6a1224590404d8dfa003c17687a713d9012e42388ab2791005e1b880168083176c4eb403f80be2252011c023008201dc434803f00464fec4db89bb0dbe000c4d989ad0aee088c0c0403f90d226ec01193fb136e18ec4cc402390d2008c4de80511356012c0c04023937a01444de804f0dfa06044dd89ab01ce00fc4da800313661b3c059892b10fa22143118843134a013401189ac809b0da42c8804c809726ec01f89b5000626bc4d98711004626b432f830c804726cc0c0804b136a02dc03289af1fc201044de80e913761b74059870310fa220c43d881f0c46215c86f89a506b6016c1e180230e361614201405b8dba4bc44db89990bba19dc259891f041e184ca4c858f134e101498189b0809b0a2c4d8404b808226f402889ab01d200fc02689bb00961364a0b822d27ea1ed2025c03f137626ac02689b3135e2664321805b009616cc4d840e980a226ac02780e7807e14bc4da80031365014643489bb0d9e00fc4da800301ce0a1c05b940b095e26b44db80511361039e43489bb007e26d433480e7135e136466f93e5015e12bc4d680b31362492c0c0845f2195039e43489bb007e26d400189b30dba1c4416089ad01ce233c0c040e7816626ea03bc9b5009e00fe37e811f00ee26dc0c085db0cba529c4de803f0ace0b3c0f6923d036d03062c4860a80ef26ec36f81810bb6197408f80b321da388c0f6887d10be01dc4de921b0cea195411e8d4b1352211c3ab89a480ef26ec711887d10be06042ed865d01661b7c87681ed007e19dc33c8654807f26ec36e803f1349019e04f8b388007105c001403ba75e17fa001c0030ba50066330856a802f0b744f440038b4a000c33480772692006428386f725e2177c99385a700ee19a416d869b01f200ec99891771ba64f9400b40198b46169c33481e4800701dc43485a50006030404a818b0031000e334869300064cc4a5e4019803200a40fd8067122503862ef92f100ae07ec0ec9390819b16a42d583a280ff060433b8b7280ef16246938f210b1219a436b80cd264e01dc1288737058e1b0c36086c5026e15d4104807e80ef3c8406693270b120d6c03f866901c201dc25b80a5003e105c94940e19e4219a420b846c819b3c842e485890cd2161c24c846d096e16841d1923c81771cd41a6835105ca4a8205cc5e10c0502d62bf866710e1025e8098333205d023e3718468811b00ac350405f8b0a01a402f866b048607f2044c6d725ed01ce0ed9266806f00dc000406f93ba2d9a034c66b0b0a01bc034802508e210a4039898c810f17346c94085883626d203fc66b0932124c03bc0f7278501ce39786b7224101be034806f0abe0092037c66b00be01a493381e903ce0094a6a806f0cd61c6c349874b0e8e0d3c39786cc80df017c034866b08e2009493381e90fde11bc34d8fa704d607a40f3801d0b0a1c6c2d883d301ee1f5c038936680d319ac317805f0b0a19ac906849280bf19ac2c28359123a017c0c482cf00d20a4414480a30e1e1a5a034c05f0cd616141ac871b0e6e100c48e806904fa18ba034c2cf0d6e0d6447e866b051a04e405183c70d2d017e48e83590cd6161438d855f08de01a439b83590d6e0b3c79e8fc922420f44051805e80d32474238846f0abe025c1ac866b0056006c17285511e7a44841e883c901460a442c2871b0806485a02fc3590cd60a34148936704a61a0202dc64309a50166192808480a30cac0c0404d808226f432e804d0cea19dc4db8051137602cc36e860d1ae225941e189af0af215cc4d989b1247a150c6f782851a25014639a872f0e5219ac375870b1a1e4fe2026c04d0166013e43489ba809b0134027804d00a2269c39a865d0da226cc02089bd0dca06e46dc858f0b22116469d89b080a30144026c579009a26ca028d1611376197430680411379013e32e85db0e2636e4124845907861ef2026c573082e26c2025c58b0b0a16244d789b109a626ca020c041247901263358696808322a43b7403f83024c744cc403ba5e24c9c2ef86b90af6138c03140358d8e17e428240138cc2091416b82a4801721a40098043143e004c005800110d20f9c0218b6b0c1e00ec001810300121b5c1198ead006a122c22b40358df607744c79110802700d4005800105d2000c2108eb30082004c7a5803f20f900d600181030016002401d83fb0df61b5c027854b0a2e45e40fd849f22220c7c2868454802701040018eb300160f9c004803b00020ba42f5842103b64b242458f4b213200d43d18277201e1dc43b990892146475c3fc82970426004c1eb847d08a5010602081470016000c461800900760fec0fb84891c8e4614022c2ff205d0106005803b0df60bcc18f403f994a1e8a01dc0970c96428c0488f4b2996429424088f880170024001842103b2002c30384190ed60ba4274803b0126025404880970c963d2c759907d2146427480980e128e212a4401921d222e278c7e88315212606d4a74403b8dae002c2ef800903b21dac001810327360fcc978400b8012484c89280cd03b2122c80c800903b245142fb86bc80134c9c00480030cd2002a004c009264a178c1a083df0cd2)))) (q (q (ReplayFast.packedGroup 6 0xe54059824f064e2d02086c0df046e19ac49d8d910219037e36b82d91b22226c2cb85af12aa037c0078e0f08ee238a081c58309b645e46b1812f13b60e3a028c103072601420b1c039133d055e584820f143d05260c08a990cc2052400181810e2602cc1d4854f0b5a055c5b64149800615e4025413d8e2a33b209ac54b0bfd043604d83bb041503f61bf868b1a6503be66f8236819f14bc59f4039842e04f4021870500720524026403980861c14931810d01de085c01c80cf026a096c0118533182900e6077810d00861c1407e86df24c6108401c8c890a6627cc611899108d503be086821700861c1407e86df24c603bc297816300722bc40898c9282c72c8c0898ac481df32140898ae6819f262429789568073136436c86210832232c0778039029e058c06787e30b71058e26c898511f64da2086c0430e0a03f436f92630dfa30a418b81f1028e106446580ef25da13841b0926501964c04086413d8e7e000c11b4135864a05e4264410b8db2444465391570a0503ae138813c81bf364416a40c5871a06da00dcdd30eda006a050d09d1d6610cc08540978e2217c2045c35711e60d3203ac23b131500465aa801110d22d4a023c2170043000c010863901d6026a010c669266a193c09a935b0415004647f86391ed62d3408f889902262a4a003ce831e96011c06280df01f24294844801102d201d40b1816b02ca40bc85385c31e96025c010808b0a7e428c2508481000e205488140078eea1dfc2328007014105a68178e831e9625bc15840119d064274008896f0089004602390a5094640bc06f8e8302a6429c2e1842b008a05ac7e881ad00224b2a0b2c25f04da23849639050808f020402381639d060112097d1791ac604ba0afcc7f14ea083c5d1415d800607f207bcb39013e2a72052c0a51ac203dc1cd414d8cc20db204ec00302ad00fe04e803e8297352c13b80bf1ae905262998023026f0c941dc4113823e010c332813703de044c15d83c3008607b408981b71cd6159492987150e2e285402f8a0c826f047c021866503f2044e2bc804c817f0dcc7ff40bd86f21f7a02ac51912e6146a018c40b162d00b601882e306a5009e02a801a802f009c0168981002e02f405f814d22e6495c90740bf804e00b44c08017070902f60a38384802f45cc013802d1302136404486fb06b61b646ee83eb0296005c67d807d03c60e6a00bc4af1bba337c013802d1302178c26c80890ce21bec1ad8149002e044a016c727299a1b044bc81370e361c6401384d90db213fc1f281a5017e00b4038893f060a10744a985d50b6d01c6081917d010100b639384d90db224dc9ef80bf0d8224fc18288908037006c0934027a2e60bf4907401b817a053437d84e51196146c038812b0db20fac0a686fb2882006c92c836e803713940a6802d0036009c0158343273606541c981e2817b01c40a6802d0036009c01586fb017a24c4a32944105520d0c0a686fb05c21b64a2084e50b160e5c31283230c3e006c041915509ca0b841fd81030c4902f636b807100360534170802d004e00ac37d812b07e251041548385068613ea038c02d004e00ac37880bd227613c4038801b004e00ac0ae81371ac502f6272814d05c2006c013802b0df6146c276815f02c60fec99192171a9e17ec2fc80bd0eb24bcc19d4163829a009c015801b021a0b849de932a82bf0c940af4071805a006c038838a82bf0b840a6802d003600ac01386f10df651049df841900e1057636b83e3090d055e07588668213192c08440eb91ee45841be80eb0936192c334814b0ed217fc364932b021314ac08440eb82ae19a4349868322c203aa0abc8f70fcd03ae8d18387122603ac499864b07521b7c486414b90ce23dc3b48008827f176431b82108277047c15a41118222072c095841f193213644ad4111822204aa09cc1cd02d104be23a82cc82530b744a18c7a822f11cc1148235045e3e22088c4d90821043e80d8e7f02ca3dd2085cfd9214e05b47db410981223d5c0499017033240da05ec5fd0dae4e6c37d80bd076600c2080c779048e0e2207ec0430e0103d632e854e807f00fc0ef40f382ae481a01cc01b007101de2bf807681df179c10e40ed8b0a0c1a075c8df00c903a61f5820c81cf1b243d5407d9c0a0c62019c56f006501de333848c80d33474295405b8af20682028c71b00fa4f72027c0031645013610b804b809621a45ae404b952a013c5ac804d16ae19940c0804b0e2618cc36f9237075207b4480806925cd013602d80b3030201440278b590dbe1bf454a89df00ee013443e83390dfd01de3f68050809b217c3f085dd0cc21c4c36f86cf1622013417a8245067a21cc32c817f030a134422c8d5f1695016e54a81810cc21c4c059804f16b21b7c164405196be1c4454a818100a2198402d854e809f013c5ab811f294e013c50b8a9516ae2d7c36e931d0301013e9fd804f25e1012e02880b30d9e2a540c08b110cc21c4c5ab811f0dea01dc391887707521fa443186a3009501de03292e700a22d5c0c085db152a2c4412286610b0601dc430880d0cb101de0598181108a257c1e1880e80a302cc54a8181162209145af80510dba0194973807716ae37bc380836b243e21f203bca9500a2019497384db20be240202dc90100be4b9a027ca9516be1bf40c080b30cc2013c1f483f100ca) (q (ReplayFast.packedGroup 6 0x4c9c978805d1ac6015c47983c3010600843824083805e1614175404b80aa085c05980070022013c00180a10d9e2ebc37f887d1106215c02681810096188c8f880828097188c4fb402190fa207c43f80a10d9e02147988b3f027a007c548400780aa085c334861b000e177c05980630f0a2292003c0550cd24f9410b8021009e13242a48091000e13042fc80d0800f015433482170042132403993e50a9202cc5d78003009e210434d80070116040c5f083c10b8a14bc02540078726001c853409185a64f0a003c055009e001c2174055809e00bc08f8b0300aa00445b38a190c8a498c43e87e1012208dc54b866b0b122634589806d80da0602048c02f0022047c5b3926310fe2c0c1ad82cf0cda094404280c1012201241028b1281831b3c599839508190156017801116ce2864322926310f6437c388804d00aa0d6c167866d0546021438d828b0e6e2d042c28b3307960e5419b405580222d9c02687110dc2252448c4007809e02cc00180a10992130412680c900221364003816f02e237bc6ed888700a902f61f283f7093d02d6298804e814b0f1402740a3879e013a043c217007e450a042c181010e2d4c0088b55042e2a4c042804d0dba000c5a6931d1429024601780c0810b021c5a9801116aa1b7438880850086060442a8661042e2a4a043d161010b21a45a9811f169a085c54985ef15fe021459e8003009a00445aa87110dc2021c0408091003e093a048c04f0c8a2852043c003009a2cf429292e7042e2a4c0088b55010e2cba042c00325ce013410b8a9300222d5438888ff010a2cbc05a887f010e43d4297802308d6013a043c66724a902160088b551e26166c5878b4f05ee2852040c66905da228c1f4831d06361b6a02ed2f1264e085c8bb402f8626017404086af010a053c0a3802f0e5a1acc36a86d904d618b420e85110b9e04241d140858102017401786af0d6e0c7c1c994b2810301740408325061202146c18d3d00461cb4397872b02b605546688cf30b95021602e808106120c9436b86d50086008c16781fd0b9a3594691815b02aa32c46798d04810301746fc8043059e1b5c36a81fd010d017636b82cf03fa1b5402e8df91b2602cc2e6405d85a6153416586b3005e4fac06e86d50db21ad41968d170fca013c02e80b3014238e202ec6d7059e07f436a85cd00ba367c02784431b45017636b86d5040d00be36b82cf005e0254048864b12f602146d38dd919ee004413394bd11d623bc47486771c8900be02e802f01f225b202ec02f01f2082c06c872b1f4d00be16786d70d6e1b5416981fd005e004410585cd012a3f6c2588d8c805f1b5402e86d7059e07f436c802f004617346588d6502c24982017c2cf005e017404086d703fa010c6d382cf005e017404086d700de028c0218cd1008600bc6e082cf0dae08dc11580a51142163c790811313ed029633a815881470b3c36b804303fa00bc0ea86d71431020636a86d703fa0cb465d8d930002173411580a280bb00bc16786d70daa02040fe805d01fe07546d385cd0147047c50c405d8e5a175436b82cf03fa02042a682d3041600bc35786b511920e8c0d481450a36163c0ac8675014601746688e2f03aa38e445a8d8280bb1b5c36c830f00ba3a22051c6d703fa1b542e68a1f196236241198da6810b1b5448940818d6e0c0c017c02f05561abc35a91bb01f200740148081225e08940a3916909da02f2017d14505560b3c36b86af0db21ad4112822105d20074015802f01460c2428d851d19321084052812d09ea259c0428d651a4603cc68240a58db2028c184941481471b644b4944d0259013e4348b29014602942ac8181009e17ac07a86a8814b2ca405180b30ab21c840528b23023e00e443e8181019a3c6458e40cd913e00e2052c00301471d4c59482170d9e1564052803910fa028c41340a5965202cc2ac8af90dc20ea4051c01f1519028629480ce8137432c8688547202d004610b8010810702cc0c08149122a2a2200fc6610301005638a943e802300847b580df0e72004438a86cf002a00e444c887d009a15b404d40158106037c7b580ed01661ce4008811f037e005408f86fd027615c437f887d103e007a041c083002b085c077801481073dac06f873900221c543678065010600e444c887d013725244134083810606dc06f8f6b01fa03b400a82250fda047c0ff80b30e72004438a820b05a603ec03d80a301360ff44a4844681370194059804d0a4a195c26b408381be3dac07e80ed044a1fb40ff811f239e07f490b8fed0416387c6c0858d241e50943a58083023a35dc0af8d06810738a4026401f932e2d0200ac217002a007c1138236803f005400f809b010616a42d580cd021a32f41374083802a3c8411b401581be03b400f811f002a01340df86cf0e0621fc5a689490279005600a86fd0e32271c3a0852f0de613641f0810b036e505c78d85b50506046c09982bf02d6028200fc37d11a2010c076823702ca007c04183b71942029424a4083803e0054097832507ba020c1ff4165802a03b44688043083e04bc192816527ea061a0b2c01511a203b420f886e825f001c217410d87461a62076c91b0cd61a0c6c0823681bf16bc086893b023e364406f8909025e161419a86b50d5e03b42b18751070249bc70f412f9276047c06f8d9116061b843148099009a) (ReplayFast.packedGroup 6 0x1e42ea94f10b46025c0e18cb701ea04cc06d409781ba0d5c1b9913f017501de0278869042e39d407180670baa071c0a9811b0b7614440a092a1125a392c0ce8f07016620a47f940678e7e046c033400d9cea21a4071873f042e046c0068067a4be245c0ba85d30a220342006c04f0da6085c4348e7501c6005c39f8077064a017c04b806f00ce046c079800d02e9025e434806f01ca01240bf812102ae026404b80188243070c2e9400d823624b427984f70baa113409e8f070ba606740c2858f1de23bdc415835f001903ce73a886901c6085c39f801500ee000408d88691cea038c69b816f064a017c037801906c6240c1c98f67067d01de08d817702fa050a027ce7502f221a400a81530b76000c10b80070266005c0fe866502c21cfc1fc811f20a617d4427885110221f3402e80f70102048403b82751e5209cc0278ca91d0608f407941799cea21a407141739d9a258c73e416d81ee001209dc0070bb6197406a89d71e0604ea008c6fb002102160bf808482d3108426740b3884202ca027c4c3009d0596219804e80d701ac02741638c7a013a0b0c643009d057e291804e82b714fc2dc41598a7e11e20abc53f2335055629f8192810b158c042414f88e202120a5c59d010905262c18084827b1604042412d89c20212084c71b010900fe10b803e820346342dc40ed80023e9a072c1810cc2085c00b409d81da24da02acc1300bd012609684170ae60212023c3cd009d00063f6800122c203940428f6b009a15b408087ed025e011c0c080070cba035402a81390bba027444592790cea117c02480808203075c04ec7ed000202743f6800122c204243f6800105a20d6c47e81008213001c07280551ed60604099810925f6001c09c8637002903f609989d681cb16bc3f6893b000101d621c804e80630244173400190d2015415b821700ea015409c81810bba039c09e805f00de005c09782d70cc2000437980e501fa19d43a588f1109600c207ec74d0ea219d441840e58cd61d343a7820103920e4c30440758102011c03a808d842e04ca03ac0070cc6015409c85d91ed6013400a806f0aee18dc07240558d061a643fe868700ea1de41d1404388fa116422f808506d603f201cc4c5009d00d63428692803f00d42c58055007209ec00f40358086023413d8034800f001c5b24057800e015a09ec00702ad04ee00389ea81ef001c07b4031800e00c2033c00700cd01fe003807e8273001c5b54133800e1732097c007274d04b600389348247001c30b411f800e179208ec00714f50466003893c81c7001c0714113800e2bd2086c00726790426003863081d7001c4b040e7800e244a062c007130d02ce003853a811b001c5c94081800e2ce2037c007162d017e0038b0880bb001c5a34055800e2e6a022c00711a5010e0038c508073001c6374035800e2f1200fc007179900660038b72802f001c54e4015800e287a008c71d05ba0172007c35d0c29001e0038011003e005c0088015000e00e4442879d0086007c0628019001e0bb425c8123009e046c01181390099006600887e30e36001c00f8d6322f203aa00ac217010a001c01c887d0d9e0054008801f016e068a003c217003e00440038cdf001e0fac00c81ff1bb60fac80c80530829006600f8011000e12bc1ab801f0022001c66f800f07d619a480c861b01ce00d2008c01f0022177c00c8669000e4ca42f983e6802301140088019003e085c0374045802201145f080190086019405980c5042e015402f80810cc2135a040c06517c22ebc05980811786135a040c0b30752313c33382f71721017e5f080b300be2bcc55582f71565017e0b1888310ae019402f82b312ee2b5202fcab5121e2a8202ac0b300aa2b3c578863f287901565f080650166135c31f8568808b085c02183570032007c00880b30cd201bc060800f1caa1634039808d01163fb46fb83930089006600f8217007221ec86f887d105a010c03280110d9e49240c0805f00aa00644138a91065e060402681a30102074c042871b0f821384334861b1b2e2a642a4891f0b1e248202fc181249243cc54f40558302013410b803910fa1b3c3118a8b1522052c08481b700be021201acd630d76178c01a83f50e6a13ba021c003003f085c11b8113021a007c10b801119be010c02a4113842e02cc204810d8af215cc04284170099010e01c887f008621d4367817310e1007e05980110086007c089857d0219044e0218b40821b18345b3401f842e010c00f8a96821314946da8885108621f4416881f073d03160848579018a288410b89f700320602062c047018904260628003009903160218a1880df02040034043842e060408f803910fa212402180110bd6409403786dd023e010c01c887d109240940f685db0cba1c4c42f8855018a0132081c561010903fe8f1808481fb0e4423040f581ea17fa07dc71b2692151207cc711048103d608c854a81e73a541308ea281df05c44b740d181a21144027409981320212017c02f0a5903b6017842281bf00bc11840d9805e1352067c02f0b310336017939a819300bc9cb40c3805e343a060c02f131902860179136812300bc8884083805e1cda02ec02f0d99015e0c08b65274e24d493c404ba52e0a04a2e821f03f6031c1ad80c280431614042400780aa085c0598007009e000c05086690096))) (q (ReplayFast.packedGroup 6 0x1e02482170022002410b815d042e04bc004934f0302009c005806f0002006438880e700ba005c0f6928701ca27b491387d91126007c3ad805f1046001c139866925e2177c07b8dc900760f0c7988012804f04e410b8001250e03940c0812f00fe118a005c06f042e005c0049287030207f4000801900161f6402f4009a50e0394000802700ca006438882170012224c4198015002e001c09f813900563654026805d005201bc0e9812d0dee04bc06c9042801300ac013804d00ba00240af904e8057085c09993270272000400c8711004e005c032928701ca21dc4318029030204bc0a64029842e0042013c003011a00347c6821702561cfc0be80f71e4d00962c78084803f017407289ed0149006e008811c802704b42ef8013019e0f8c0a783ac802704b40444011801e012400886750026006c07093268037000407280070266006c91881228027000403f813880230394024800f250e000400c8711111a217486f8357002e06040098011002a04e409f8c7d000e19a430d401386ba0dc402a401180920004072800f00ba0044334932700e6022a008c181000e04cc00d821b014608f420c8d4b026228a2007c869001e001c008801302c2005200dc181021a0102009c217001e07f4434800f042e04cc00890510026162c3358f1b01de1e2c061869a802721a400780070022004c02380808027012400385bf0301003e0098ddb07ee004c0088869001e3744012801f0dee00440098dd30cd24f946e88149004e1c9c26c80910035007e0098dd10022374c33493e507ee05240078869004a009c2fc806302ea00440098dd30cd24f941fb8dd10292003c4348de9004a009c39380010282051401480ed029251dc33493e50a9204e42fc80630e6a0fdc00084eb222a44e400a8163009a156c0c0801f013605cc0218165217d00a6017911502b5009e3348001264e4c942a485e303d60e1496b9115028a056a012c669004a4c9c9fa832d2962231400a40258bf2018c0118217065a1cd40828d63038a054200dd2af0d35004e6fb8869002202dc0098d1d004a17ec06085f900c6014c007804b07ca014400d80c30272152403a8036804b009400880a6804b003c012802b0026009c2f18030804f004c0078025005634741f28145024a041c26c802701260bbc289803f0bd9009e43481810026003c012802b1a3a0f94092816b004e041c00884d9006200a4700802d0a26145448b80ff02b200d4040845f013e3d4472b81651e9900d64348016806334741f2886901ce0fb2015c1071cee326c63c80d7084e049c1fb83550d92180c05887330fe5009e0438025804a1ccc0078203020e04d4012873307ee1812012c025001e080c08383f713f900963348013007a020a009c011001e1364398873509fa004c012844101721b2435d85e30bbe009c10186f10221009e00789a320ea0182012c013020e13f439a8731001e014c2fe86c912d6152a009c011070a004a00dc00f09b21bdc45280c90061004e27e87310bf90046434800f042e000400983eb1bba5334a0c81e10cd2502c39a80af0bae1b242f085e300a601cc09c801b00fa149c008401b820e25ac1ba40138002136400988cb0c42071c00d8dd31ba21cc40a4803502b5006e12c801390d204e410b80490266001c2ec8cdf0232000400a80190c6e0f6a008c18100be005c00c806f00fe004a007c8690036370ca4f84bb064a016409b800f1a3a1cd40a481f302b5003e00d8137001e01646e1949f09760b7c2ae8325028e02dc1f583f707ca05dc99d84fd0022032c080401b801e085c011802707d60fc41f293f500360094015810903221e240ac80d301f61e52012c00101260254a6080c501d60114a5e8ae9027200e403580248057003c26c80bd1b2e03a200dc01b004f003c33484d9042e1bec00780270056180c2ef8ddb004e003c09381e1071500f6392803c8057358c0fd812701221c9c2824027801e009c00783f7042e007443c8dda804f0fdc1a0402583023b2475286770225003e43480270056007426c800f0e4e085c2c580ad0df6024405081491a9605540124027801e085c39386fb09b2042c00782170292136401387270df6015c033855502aa34dc0ab8de5022a033419180d70c3a037a033cd4b025202fc12b405786e20dec0ab4027801e162c10b8027122e52ac6ed4027842e0096099800f0b16085c0a4802515d201ba012c18501ee3be2007cdd1001e34741948026802301c404e400f8092003c6e880271c0a009403480230022085c26c8057002d003e0088dd1042e34746e18147293e049419283c30b1e0ebc000811d01aa039c00c800f00cd00960088001023a001c6e88d1d004e1f6c09c85d90786085c66f8119009203f2008c0071ba2085c26c80110bae01240128e050786009c6e1814b0e2a1cfc08c80fc804b03546e88001004a347401387db1b8604e42c782170092005c00c808f0301009638e80d509b20394073804d013a008c05a80490002013400c80f90b1e1644012810280af012400386650002035408e804d0032241c0e680f9107e37c42c7810308b2015a033c0e5002e1d14351813b0301013e026921500b900364348e7500ba013c4348e7501c6003407385d300ce071c03b85d50b4601ec04b4067809e085c4348e7501c600342e980e700ce0d5c08d817500f6) (q (ReplayFast.packedGroup 3 0x210c3f48021025a01b402f83250046013c02d802522b1001610b800300ca001c943800100220014071801700320c94037805f00131f640c040058002085c00d800300ca001c94380e511261ea407b804d034e00140e680a9057202b40558e55004600740638325043e045c00a40038052000c00380090e7e002c473812b080205c422b400b842e000c09981fd00121cfc00685bb1f2a3e5c00581530ba617547ba813d0aaa03c47b181ab039e1ecc40e816904ca1fac22d8f9105f23e4a005c00d0006085c09981fd0e7e008c0b68f97015239840b3810e80131cfc001821703fa04cc006811f07f23e3ca5580f71e51) (ReplayFast.packedGroup 2 0x10d2003c003800502560c9410b800300ca4a1c0008019002e017c008800900dd001610b800300ca001c943800101ca0014071801700320c94388805f0e461fa4036801100dd0016002821700060194003928700020394008801b00de006400b805d009a224c39180330f52)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39833 : (runProg 6 (evenMask 217) (s39833,get4 s39833 0) p39833).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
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
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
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
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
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
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h14 h26 h28 h30 h64 h78 h80 h84 h90 h96 h104 h107 h108 h116 h117 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u32 := (R u96 Z1606 96)
  have u43 := (R u107 Z2189 107)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u128 := (R u126 (R u120 (R u96 Z3305 96) 120) 126)
  have good : Claims4 f s39833 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3645,Z7334,(R u1 Z4 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5065 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1763,Z5671,Z1763,Z1763⟩,⟨(R Z2610 u116 116),(R Z6584 u104 104),(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R Z190 u84 84),Z3861,(R Z7671 u116 116),(R Z190 u84 84)⟩,⟨Z1113,(R Z5182 u84 84),Z1113,Z1113⟩,⟨Z1928,(R Z5839 u117 117),Z1928,Z1928⟩,⟨(R Z2850 u56 56),(R Z6780 u80 80),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4286 u26 26) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1370,(R (R Z5320 u26 26) u90 90),Z1370,Z1370⟩,⟨(R Z2185 u108 108),Z6108,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6922 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u14 Z603 14),Z4648,(R u14 Z603 14),(R u14 Z603 14)⟩,⟨(R u96 Z1589 96),Z5446,(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R u126 Z2377 126),(R Z6340 u80 80),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3375,(R Z7076 u80 80),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3710,(R (R Z7413 u28 28) u80 80),(R u65 Z25 65)⟩,⟨(R Z966 u84 84),(R (R (R Z5087 u26 26) u84 84) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1818,Z5700,Z1818,Z1818⟩,⟨Z2657,(R Z6660 u108 108),Z2657,Z2657⟩⟩,⟨⟨Z270,Z3883,(R (R Z7754 u28 28) u104 104),Z270⟩,⟨(R u7 Z1145 7),Z5208,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1981 7),Z5930,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2940 57),(R Z6816 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u14 Z458 14),Z4344,(R u14 Z458 14),(R u14 Z458 14)⟩,⟨Z1392,(R (R Z5356 u26 26) u90 90),Z1392,Z1392⟩,⟨(R u107 Z2241 107),(R Z6176 u80 80),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u62 Z3191 62),(R (R Z6942 u80 80) u108 108),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R (R u14 Z675 14) u30 30),(R Z4762 u84 84),(R (R u14 Z675 14) u30 30),(R (R u14 Z675 14) u30 30)⟩,⟨Z1659,Z5487,Z1659,Z1659⟩,⟨Z2431,(R Z6384 u104 104),Z2431,Z2431⟩,⟨Z3445,(R Z7116 u116 116),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3760,(R Z7499 u116 116),(R u1 Z44 1)⟩,⟨Z1028,(R Z5113 u84 84),Z1028,Z1028⟩,⟨Z1834,(R Z5734 u117 117),Z1834,Z1834⟩,⟨Z2681,(R Z6704 u116 116),Z2681,Z2681⟩⟩,⟨⟨(R u71 Z318 71),(R Z4136 u84 84),(R (R Z7823 u104 104) u108 108),(R u71 Z318 71)⟩,⟨(R Z1205 u56 56),(R Z5254 u117 117),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2024 u104 104),Z6000,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u121 Z2958 121),(R Z6867 u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u107 Z523 107),Z4416,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1479,(R (R Z5376 u26 26) u90 90),Z1479,Z1479⟩,⟨Z2299,Z6232,Z2299,Z2299⟩,⟨(R Z3232 u64 64),(R Z6992 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4822 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1706,Z5536,Z1706,Z1706⟩,⟨Z2463,(R Z6442 u116 116),Z2463,Z2463⟩,⟨Z3505,(R (R Z7192 u28 28) u80 80),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3805,(R Z7588 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1077,(R Z5151 u84 84),Z1077,Z1077⟩,⟨Z1885,(R Z5775 u117 117),Z1885,Z1885⟩,⟨(R u62 Z2781 62),Z6734,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z335 7),Z4208,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1277 121),Z5292,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6038,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u57 Z3022 57),Z6893,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z557,Z4548,Z557,Z557⟩,⟨Z1565,(R (R Z5403 u26 26) u90 90),Z1565,Z1565⟩,⟨Z2342,(R Z6288 u116 116),Z2342,Z2342⟩,⟨Z3323,(R Z7051 u116 116),Z3323,Z3323⟩⟩,⟨⟨(R u65 Z849 65),Z4867,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1743,(R Z5583 u117 117),Z1743,Z1743⟩,⟨(R u121 Z2541 121),Z6508,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3591,(R (R Z7297 u28 28) u80 80),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3654,(R Z7341 u116 116),(R u1 Z12 1)⟩,⟨Z919,(R (R Z5069 u84 84) u117 117),Z919,Z919⟩,⟨Z1788,(R Z5683 u117 117),Z1788,Z1788⟩,⟨Z2618,Z6600,Z2618,Z2618⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3866,(R (R Z7695 u28 28) u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1124,(R (R Z5193 u26 26) u90 90),Z1124,Z1124⟩,⟨Z1948,Z5846,Z1948,Z1948⟩,⟨(R u120 Z2859 120),(R Z6786 u80 80),(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4292 u26 26) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1375,(R (R Z5325 u26 26) u90 90),Z1375,Z1375⟩,⟨(R u107 Z2226 107),Z6120,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R Z3119 u116 116) u128 128),Z6926,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z641,Z4672,Z641,Z641⟩,⟨Z1597,(R Z5450 u117 117),Z1597,Z1597⟩,⟨(R u126 Z2388 126),Z6350,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3385,Z7082,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3729,(R (R Z7442 u80 80) u116 116),(R u65 Z29 65)⟩,⟨Z971,(R Z5095 u84 84),Z971,Z971⟩,⟨Z1822,Z5707,Z1822,Z1822⟩,⟨(R Z2661 u116 116),(R (R Z6674 u104 104) u108 108),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z296,(R (R Z3988 u26 26) u90 90),(R (R Z7768 u28 28) u116 116),Z296⟩,⟨(R u71 Z1158 71),Z5216,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1990 7),Z5958,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2945 57),(R Z6835 u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z488 u78 78),Z4376,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1430,(R (R Z5361 u26 26) u90 90),Z1430,Z1430⟩,⟨Z2256,Z6188,Z2256,Z2256⟩,⟨(R u126 Z3199 126),Z6951,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z705,(R (R Z4785 u26 26) u90 90),Z705,Z705⟩,⟨(R u1 Z1675 1),Z5494,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2435,(R Z6396 u116 116),Z2435,Z2435⟩,⟨Z3456,(R (R Z7135 u28 28) u116 116),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3776,(R Z7512 u28 28),(R u65 Z64 65)⟩,⟨Z1041,(R Z5131 u84 84),Z1041,Z1041⟩,⟨Z1838,Z5741,Z1838,Z1838⟩,⟨Z2723,Z6713,Z2723,Z2723⟩⟩,⟨⟨(R u71 Z322 71),(R Z4152 u84 84),(R (R Z7835 u104 104) u116 116),(R u71 Z322 71)⟩,⟨(R u120 Z1212 120),Z5260,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2053 u56 56),(R Z6012 u104 104),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2962 121),(R Z6877 u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z531,Z4475,Z531,Z531⟩,⟨Z1487,(R (R Z5381 u26 26) u90 90),Z1487,Z1487⟩,⟨Z2313,Z6244,Z2313,Z2313⟩,⟨Z3255,(R (R Z6997 u28 28) u108 108),Z3255,Z3255⟩⟩,⟨⟨(R u71 Z751 71),Z4844,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1720,Z5544,Z1720,Z1720⟩,⟨(R Z2478 u64 64),(R Z6456 u28 28),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3524,(R Z7228 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z141,Z3823,(R (R Z7592 u28 28) u104 104),Z141⟩,⟨Z1083,(R Z5156 u84 84),Z1083,Z1083⟩,⟨Z1895,Z5782,Z1895,Z1895⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6741,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R u7 Z339 7),Z4236,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1341,(R Z5299 u117 117),Z1341,Z1341⟩,⟨(R u121 Z2128 121),Z6056,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3045 121),(R Z6897 u108 108),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R Z572 u28 28),Z4564,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R Z1574 u32 32),(R (R (R Z5408 u26 26) u90 90) u117 117),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2347,(R Z6300 u80 80),Z2347,Z2347⟩,⟨Z3333,(R Z7058 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u65 Z856 65),Z4884,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1750,Z5656,Z1750,Z1750⟩,⟨(R Z2556 u117 117),(R Z6528 u116 116),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3596,(R Z7301 u80 80),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3677,(R (R Z7358 u28 28) u108 108),(R u1 Z16 1)⟩,⟨Z935,(R (R (R Z5077 u26 26) u84 84) u90 90),Z935,Z935⟩,⟨Z1792,(R Z5689 u117 117),Z1792,Z1792⟩,⟨Z2632,(R Z6622 u116 116),Z2632,Z2632⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3875,(R (R Z7737 u28 28) u108 108),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1128,(R (R Z5198 u26 26) u90 90),Z1128,Z1128⟩,⟨Z1968,Z5855,Z1968,Z1968⟩,⟨(R u120 Z2908 120),Z6795,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4300 u26 26) u90 90) u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1379,(R (R Z5333 u26 26) u90 90),Z1379,Z1379⟩,⟨(R u107 Z2233 107),Z6144,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6933 u80 80),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R Z649 u78 78),Z4708,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R u96 Z1634 96),(R Z5460 u117 117),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2404,Z6360,Z2404,Z2404⟩,⟨Z3422,Z7088,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3738,(R (R Z7459 u80 80) u116 116),(R u65 Z34 65)⟩,⟨Z977,(R Z5101 u84 84),Z977,Z977⟩,⟨Z1826,(R Z5713 u117 117),Z1826,Z1826⟩,⟨Z2665,(R (R Z6684 u104 104) u116 116),Z2665,Z2665⟩⟩,⟨⟨(R u7 Z305 7),Z4022,(R (R Z7792 u108 108) u116 116),(R u7 Z305 7)⟩,⟨(R u71 Z1167 71),Z5228,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1996 7),Z5974,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2950 121),(R (R Z6844 u28 28) u108 108),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z4390,(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1459,(R (R Z5366 u26 26) u90 90),Z1459,Z1459⟩,⟨Z2260,Z6204,Z2260,Z2260⟩,⟨(R u126 Z3207 126),Z6960,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4791 u26 26) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1692 65),Z5521,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u107 Z2440 107),(R Z6410 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3472,(R Z7158 u104 104),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3783,(R (R Z7529 u28 28) u116 116),(R u65 Z68 65)⟩,⟨Z1049,(R Z5136 u84 84),Z1049,Z1049⟩,⟨(R (R Z1866 u104 104) u108 108),Z5752,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2738,Z6719,Z2738,Z2738⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4176 u84 84) u117 117),(R (R Z7849 u108 108) u116 116),(R u71 Z327 71)⟩,⟨(R u120 Z1224 120),(R Z5264 u117 117),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2083,(R Z6022 u116 116),Z2083,Z2083⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6885,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z540,Z4488,Z540,Z540⟩,⟨Z1497,(R (R (R Z5393 u26 26) u90 90) u117 117),Z1497,Z1497⟩,⟨Z2320,(R Z6256 u28 28),Z2320,Z2320⟩,⟨(R Z3260 u128 128),(R Z7023 u108 108),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z811,Z4853,Z811,Z811⟩,⟨Z1729,Z5560,Z1729,Z1729⟩,⟨(R (R (R Z2504 u80 80) u104 104) u128 128),Z6472,(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩,⟨Z3546,(R (R Z7255 u28 28) u116 116),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z164,Z3833,(R Z7596 u28 28),Z164⟩,⟨(R Z1100 u30 30),(R (R Z5168 u84 84) u117 117),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1902,(R Z5819 u117 117),Z1902,Z1902⟩,⟨(R u126 Z2816 126),(R Z6749 u80 80),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4256 u26 26) u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1359,Z5306,Z1359,Z1359⟩,⟨Z2149,Z6080,Z2149,Z2149⟩,⟨(R u121 Z3055 121),Z6901,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z586,Z4582,Z586,Z586⟩,⟨(R u96 Z1580 96),(R (R (R Z5414 u26 26) u90 90) u117 117),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u62 Z2356 62),(R Z6316 u80 80),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3351,(R Z7063 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R Z885 u26 26),Z4889,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1755,Z5661,Z1755,Z1755⟩,⟨Z2582,(R Z6548 u28 28),Z2582,Z2582⟩,⟨Z3611,Z7308,Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3692,(R Z7399 u80 80),(R u65 Z20 65)⟩,⟨Z942,(R (R (R Z5082 u26 26) u84 84) u90 90),Z942,Z942⟩,⟨(R u107 Z1799 107),(R Z5694 u117 117),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2651,Z6644,Z2651,Z2651⟩⟩,⟨⟨Z247,Z3879,(R (R Z7746 u28 28) u116 116),Z247⟩,⟨(R u7 Z1137 7),(R (R Z5203 u26 26) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z1974 u104 104),(R Z5871 u117 117),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R Z6804 u116 116),(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128)⟩⟩,⟨⟨Z436,Z4324,Z436,Z436⟩,⟨Z1388,(R (R Z5339 u26 26) u90 90),Z1388,Z1388⟩,⟨(R (R u107 Z2237 107) u108 108),(R Z6162 u116 116),(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z6938 u80 80),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u14 Z654 14),(R (R (R Z4752 u26 26) u84 84) u90 90),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R (R u96 (R Z1655 u80 80) 96) u128 128),Z5468,(R (R u96 (R Z1655 u80 80) 96) u128 128),(R (R u96 (R Z1655 u80 80) 96) u128 128)⟩,⟨(R Z2426 u43 43),Z6372,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3428,Z7096,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3754,(R (R Z7488 u80 80) u116 116),(R u1 Z38 1)⟩,⟨Z986,(R Z5108 u84 84),Z986,Z986⟩,⟨Z1830,(R Z5728 u117 117),Z1830,Z1830⟩,⟨Z2674,(R (R Z6694 u108 108) u116 116),Z2674,Z2674⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4128 u26 26) u84 84) u90 90),(R (R Z7808 u104 104) u108 108),(R u7 Z314 7)⟩,⟨(R u71 Z1174 71),Z5248,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2019 71),Z5988,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2954 121),(R Z6859 u108 108),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R Z517 u43 43),Z4400,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R Z1470 u30 30),(R (R Z5371 u26 26) u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2266 u43 43),(R Z6220 u108 108),(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3211,(R Z6978 u108 108),Z3211,Z3211⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4795 u26 26) u90 90) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1700 65),Z5526,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2451,Z6428,Z2451,Z2451⟩,⟨Z3498,(R Z7173 u80 80),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3792,(R Z7576 u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1073 u117 117),(R Z5142 u84 84),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1871,(R Z5770 u117 117),Z1871,Z1871⟩,⟨Z2744,(R Z6729 u116 116),Z2744,Z2744⟩⟩,⟨⟨(R u71 Z331 71),Z4196,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1253 57),Z5271,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6030,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6889,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z550,Z4516,Z550,Z550⟩,⟨(R u126 Z1535 126),(R (R Z5398 u26 26) u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2330,Z6272,Z2330,Z2330⟩,⟨Z3318,Z7037,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z840 65),Z4861,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1738,Z5566,Z1738,Z1738⟩,⟨(R u57 Z2509 57),(R Z6486 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3574,(R (R Z7288 u108 108) u116 116),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z182,Z3854,(R Z7646 u28 28),Z182⟩,⟨Z1105,(R Z5177 u84 84),Z1105,Z1105⟩,⟨(R Z1922 u117 117),(R Z5828 u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2837,(R Z6764 u80 80),Z2837,Z2837⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4272 u26 26) u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1364 u28 28),(R (R Z5315 u26 26) u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2162,(R Z6096 u116 116),Z2162,Z2162⟩,⟨(R u121 Z3059 121),Z6918,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z596 u108 108),Z4632,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u96 Z1584 96),Z5423,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u62 (R u14 Z2364 14) 62),(R (R Z6332 u80 80) u104 104),(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3357,(R Z7070 u80 80),Z3357,Z3357⟩⟩,⟨⟨Z909,(R Z5058 u84 84),Z909,Z909⟩,⟨Z1759,Z5666,Z1759,Z1759⟩,⟨Z2596,(R (R Z6562 u28 28) u116 116),Z2596,Z2596⟩,⟨Z3633,(R Z7322 u28 28),Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3647,Z7337,(R u1 Z5 1)⟩,⟨(R Z915 u90 90),(R Z5066 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1764,Z5680,Z1764,Z1764⟩,⟨Z2611,(R Z6588 u108 108),Z2611,Z2611⟩⟩,⟨⟨(R Z191 u84 84),Z3862,(R Z7676 u116 116),(R Z191 u84 84)⟩,⟨Z1114,(R Z5185 u84 84),Z1114,Z1114⟩,⟨Z1931,Z5841,Z1931,Z1931⟩,⟨(R u120 Z2856 120),(R Z6781 u80 80),(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4288 u26 26) u90 90),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1372,(R (R Z5321 u26 26) u90 90),Z1372,Z1372⟩,⟨(R Z2186 u108 108),(R Z6112 u80 80),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6923,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u14 Z606 14),Z4652,(R u14 Z606 14),(R u14 Z606 14)⟩,⟨Z1590,Z5447,Z1590,Z1590⟩,⟨(R u126 Z2380 126),(R (R Z6342 u80 80) u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3380,(R (R Z7077 u80 80) u104 104),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3713,(R (R Z7418 u80 80) u104 104),(R u65 Z26 65)⟩,⟨(R Z967 u84 84),(R Z5088 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1819,Z5701,Z1819,Z1819⟩,⟨Z2658,Z6664,Z2658,Z2658⟩⟩,⟨⟨Z289,Z3885,(R (R Z7757 u28 28) u116 116),Z289⟩,⟨(R u7 Z1146 7),Z5210,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1984 7),(R Z5934 u104 104),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2941 57),Z6821,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z470,Z4352,Z470,Z470⟩,⟨Z1393,(R (R Z5357 u26 26) u90 90),Z1393,Z1393⟩,⟨Z2253,Z6178,Z2253,Z2253⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R Z6944 u80 80) u116 116),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R (R u14 Z676 14) u30 30),(R Z4763 u84 84),(R (R u14 Z676 14) u30 30),(R (R u14 Z676 14) u30 30)⟩,⟨(R u1 Z1663 1),Z5488,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u107 Z2432 107),(R Z6386 u108 108),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3446,(R Z7124 u108 108),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3762,(R Z7502 u28 28),(R u1 Z45 1)⟩,⟨Z1030,(R Z5127 u84 84),Z1030,Z1030⟩,⟨Z1835,Z5736,Z1835,Z1835⟩,⟨Z2682,Z6708,Z2682,Z2682⟩⟩,⟨⟨(R u71 Z319 71),(R Z4144 u84 84),(R (R Z7825 u104 104) u116 116),(R u71 Z319 71)⟩,⟨(R (R Z1206 u32 32) u56 56),Z5256,(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨Z2031,Z6002,Z2031,Z2031⟩,⟨(R u121 Z2959 121),(R Z6872 u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z525,Z4469,Z525,Z525⟩,⟨Z1481,(R (R Z5377 u26 26) u90 90),Z1481,Z1481⟩,⟨Z2304,(R Z6234 u80 80),Z2304,Z2304⟩,⟨(R Z3233 u64 64),(R Z6993 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u71 Z746 71),Z4839,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1712,(R Z5538 u117 117),Z1712,Z1712⟩,⟨Z2472,(R Z6444 u116 116),Z2472,Z2472⟩,⟨Z3506,(R (R Z7198 u80 80) u108 108),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3806,(R Z7589 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1079,(R Z5152 u84 84),Z1079,Z1079⟩,⟨Z1888,Z5777,Z1888,Z1888⟩,⟨(R u62 Z2789 62),Z6735,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z336 7),Z4212,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1279 121),Z5293,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6040,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u57 Z3029 57),Z6894,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z559,Z4558,Z559,Z559⟩,⟨Z1566,(R (R (R Z5404 u26 26) u90 90) u117 117),Z1566,Z1566⟩,⟨Z2344,Z6292,Z2344,Z2344⟩,⟨Z3326,Z7054,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z851 65),(R Z4879 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1744,Z5586,Z1744,Z1744⟩,⟨(R u121 Z2542 121),Z6512,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3593,(R Z7298 u80 80),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3661,(R Z7353 u28 28),(R u1 Z13 1)⟩,⟨Z922,(R (R (R Z5073 u26 26) u84 84) u90 90),Z922,Z922⟩,⟨(R Z1789 u43 43),Z5685,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2619,Z6604,Z2619,Z2619⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3868,(R Z7716 u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1125,(R (R Z5194 u26 26) u90 90),Z1125,Z1125⟩,⟨Z1949,(R Z5848 u117 117),Z1949,Z1949⟩,⟨(R u120 Z2860 120),(R (R Z6789 u80 80) u108 108),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4295 u26 26) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1376,(R (R Z5326 u26 26) u90 90),Z1376,Z1376⟩,⟨(R u107 Z2228 107),Z6124,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R Z3120 u108 108) u128 128),(R Z6927 u104 104),(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨Z644,(R Z4680 u117 117),Z644,Z644⟩,⟨Z1598,Z5452,Z1598,Z1598⟩,⟨(R u126 Z2391 126),Z6352,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3386,Z7084,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3733,(R (R Z7444 u28 28) u80 80),(R u65 Z31 65)⟩,⟨Z973,(R Z5097 u84 84),Z973,Z973⟩,⟨Z1823,Z5709,Z1823,Z1823⟩,⟨(R Z2662 u116 116),(R Z6678 u104 104),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R Z297 u78 78),Z3992,(R Z7780 u116 116),(R Z297 u78 78)⟩,⟨(R u71 Z1161 71),(R Z5218 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1992 7),Z5964,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2947 57),(R Z6837 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),Z4380,(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R u96 Z1439 96),(R (R Z5362 u26 26) u90 90),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2257,Z6192,Z2257,Z2257⟩,⟨(R u126 Z3204 126),(R Z6955 u108 108),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4787 u26 26) u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1677 1),(R Z5495 u117 117),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2437,Z6400,Z2437,Z2437⟩,⟨Z3458,(R Z7143 u116 116),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3778,(R Z7518 u108 108),(R u65 Z65 65)⟩,⟨Z1044,(R Z5132 u84 84),Z1044,Z1044⟩,⟨Z1839,Z5742,Z1839,Z1839⟩,⟨Z2729,Z6715,Z2729,Z2729⟩⟩,⟨⟨(R u71 Z324 71),(R Z4160 u84 84),(R (R Z7838 u108 108) u116 116),(R u71 Z324 71)⟩,⟨(R u120 (R u96 Z1217 96) 120),Z5261,(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,⟨(R Z2054 u56 56),(R Z6014 u108 108),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 Z2963 121),(R (R Z6879 u108 108) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u107 Z532 107),Z4476,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1490,(R (R Z5390 u26 26) u90 90),Z1490,Z1490⟩,⟨Z2316,Z6245,Z2316,Z2316⟩,⟨Z3257,(R (R Z6999 u28 28) u116 116),Z3257,Z3257⟩⟩,⟨⟨(R Z754 u80 80),Z4847,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1723,(R Z5547 u117 117),Z1723,Z1723⟩,⟨(R Z2480 u64 64),Z6460,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3531,(R Z7236 u116 116),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z161,Z3824,(R (R Z7593 u28 28) u108 108),Z161⟩,⟨Z1086,(R Z5165 u84 84),Z1086,Z1086⟩,⟨Z1897,(R Z5784 u117 117),Z1897,Z1897⟩,⟨(R u126 (R u120 Z2812 120) 126),(R Z6743 u104 104),(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4240 u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1352,Z5301,Z1352,Z1352⟩,⟨Z2136,(R Z6064 u28 28),Z2136,Z2136⟩,⟨(R u121 Z3046 121),Z6898,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z574,Z4566,Z574,Z574⟩,⟨(R Z1577 u32 32),(R (R Z5410 u26 26) u90 90),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2348,(R Z6304 u80 80),Z2348,Z2348⟩,⟨Z3337,Z7059,Z3337,Z3337⟩⟩,⟨⟨Z859,(R Z4885 u117 117),Z859,Z859⟩,⟨Z1752,Z5657,Z1752,Z1752⟩,⟨Z2560,Z6532,Z2560,Z2560⟩,⟨Z3606,(R (R Z7302 u80 80) u104 104),Z3606,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3689,(R (R Z7360 u28 28) u116 116),(R u1 Z17 1)⟩,⟨Z938,(R (R (R Z5078 u26 26) u84 84) u90 90),Z938,Z938⟩,⟨(R u107 Z1793 107),Z5691,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2634,Z6628,Z2634,Z2634⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3876,(R (R Z7739 u28 28) u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1129,(R (R Z5200 u26 26) u90 90),Z1129,Z1129⟩,⟨(R Z1971 u104 104),Z5856,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),(R Z6796 u28 28),(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4308 u26 26) u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1381,(R (R Z5334 u26 26) u90 90),Z1381,Z1381⟩,⟨(R u107 Z2234 107),Z6148,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6934 u80 80),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R Z650 u78 78),(R Z4716 u117 117),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u96 Z1637 96),Z5462,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2411,(R Z6362 u28 28),Z2411,Z2411⟩,⟨Z3424,Z7089,Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z35,Z3739,(R (R Z7472 u80 80) u116 116),Z35⟩,⟨Z980,(R Z5103 u84 84),Z980,Z980⟩,⟨Z1827,Z5715,Z1827,Z1827⟩,⟨Z2668,(R Z6688 u104 104),Z2668,Z2668⟩⟩,⟨⟨(R u7 Z306 7),Z4024,(R Z7798 u104 104),(R u7 Z306 7)⟩,⟨(R u71 Z1169 71),(R Z5231 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1997 7),Z5976,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2951 121),(R (R Z6846 u28 28) u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z493,Z4392,Z493,Z493⟩,⟨Z1461,(R (R Z5367 u26 26) u90 90),Z1461,Z1461⟩,⟨Z2261,Z6208,Z2261,Z2261⟩,⟨(R u126 Z3208 126),(R Z6961 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4792 u26 26) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1694 65),Z5522,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2441,(R Z6412 u28 28),Z2441,Z2441⟩,⟨Z3475,(R Z7161 u116 116),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3784,(R Z7542 u108 108),(R u65 Z69 65)⟩,⟨Z1054,(R Z5137 u84 84),Z1054,Z1054⟩,⟨(R (R Z1867 u104 104) u116 116),Z5761,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2740,Z6720,Z2740,Z2740⟩⟩,⟨⟨(R u71 Z328 71),(R Z4184 u84 84),(R (R Z7851 u108 108) u116 116),(R u71 Z328 71)⟩,⟨(R u120 (R u96 Z1228 96) 120),Z5266,(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨(R u57 Z2089 57),(R Z6024 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6886 u80 80),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z546,(R Z4500 u117 117),Z546,Z546⟩,⟨Z1498,(R (R Z5395 u26 26) u90 90),Z1498,Z1498⟩,⟨Z2323,Z6260,Z2323,Z2323⟩,⟨(R Z3261 u128 128),(R Z7025 u116 116),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u1 Z814 1),Z4854,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1731,Z5561,Z1731,Z1731⟩,⟨(R (R (R (R Z2505 u80 80) u104 104) u108 108) u128 128),(R Z6476 u104 104),(R (R (R (R Z2505 u80 80) u104 104) u108 108) u128 128),(R (R (R (R Z2505 u80 80) u104 104) u108 108) u128 128)⟩,⟨Z3547,(R Z7263 u116 116),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z166,Z3835,(R (R Z7628 u108 108) u116 116),Z166⟩,⟨(R Z1101 u30 30),(R Z5171 u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1919,Z5821,Z1919,Z1919⟩,⟨(R u126 Z2818 126),(R Z6754 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4260 u26 26) u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1360,(R Z5309 u117 117),Z1360,Z1360⟩,⟨Z2151,(R Z6084 u104 104),Z2151,Z2151⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z6907 u28 28),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R Z593 u80 80),Z4584,(R Z593 u80 80),(R Z593 u80 80)⟩,⟨(R u96 Z1581 96),(R (R Z5417 u26 26) u90 90),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u62 (R u14 Z2358 14) 62),(R Z6324 u80 80),(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3352,(R Z7064 u108 108),Z3352,Z3352⟩⟩,⟨⟨Z887,Z4897,Z887,Z887⟩,⟨Z1756,Z5662,Z1756,Z1756⟩,⟨Z2585,(R (R Z6552 u28 28) u104 104),Z2585,Z2585⟩,⟨Z3613,Z7309,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3694,(R (R Z7407 u80 80) u108 108),(R u65 Z21 65)⟩,⟨Z943,(R (R (R Z5083 u26 26) u84 84) u90 90),Z943,Z943⟩,⟨(R u107 Z1805 107),Z5696,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2652,(R Z6648 u116 116),Z2652,Z2652⟩⟩,⟨⟨(R u14 Z261 14),Z3880,(R (R Z7749 u28 28) u104 104),(R u14 Z261 14)⟩,⟨(R u7 Z1139 7),(R (R (R Z5204 u26 26) u90 90) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1975,Z5886,Z1975,Z1975⟩,⟨(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),Z6807,(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128)⟩⟩,⟨⟨Z440,Z4328,Z440,Z440⟩,⟨Z1389,(R (R Z5352 u26 26) u90 90),Z1389,Z1389⟩,⟨(R (R u107 Z2238 107) u108 108),(R Z6164 u116 116),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6939 u80 80),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u14 Z656 14),(R Z4756 u84 84),(R u14 Z656 14),(R u14 Z656 14)⟩,⟨(R (R u96 (R Z1656 u80 80) 96) u128 128),Z5471,(R (R u96 (R Z1656 u80 80) 96) u128 128),(R (R u96 (R Z1656 u80 80) 96) u128 128)⟩,⟨(R Z2427 u43 43),Z6376,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3430,(R Z7097 u28 28),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3756,Z7490,(R u1 Z39 1)⟩,⟨Z989,(R Z5109 u84 84),Z989,Z989⟩,⟨Z1831,Z5731,Z1831,Z1831⟩,⟨Z2675,(R (R Z6695 u108 108) u116 116),Z2675,Z2675⟩⟩,⟨⟨(R u7 Z315 7),(R Z4131 u84 84),(R (R Z7810 u104 104) u116 116),(R u7 Z315 7)⟩,⟨(R u71 Z1175 71),Z5250,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2021 71),(R Z5990 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2955 121),(R Z6861 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z518 u43 43),Z4404,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R Z1471 u30 30),(R (R Z5372 u26 26) u90 90),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2267 u43 43),Z6224,(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3228,(R Z6980 u116 116),Z3228,Z3228⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4797 u26 26) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1701 65),Z5527,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2454,(R Z6432 u104 104),Z2454,Z2454⟩,⟨Z3500,Z7176,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3799,(R Z7578 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1074 u117 117),(R Z5143 u84 84),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1873,Z5772,Z1873,Z1873⟩,⟨Z2772,Z6731,Z2772,Z2772⟩⟩,⟨⟨(R u71 Z332 71),Z4197,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1254 57),(R Z5273 u117 117),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 Z2115 121),Z6031,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3018,Z6890,Z3018,Z3018⟩⟩,⟨⟨Z551,Z4524,Z551,Z551⟩,⟨(R u126 (R u96 Z1541 96) 126),(R (R (R Z5399 u26 26) u90 90) u117 117),(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨Z2332,(R Z6276 u104 104),Z2332,Z2332⟩,⟨Z3319,(R Z7038 u80 80),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z843 65),Z4862,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1739,Z5571,Z1739,Z1739⟩,⟨(R u57 Z2512 57),(R Z6488 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3575,(R Z7293 u80 80),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z185,Z3858,(R (R Z7648 u28 28) u108 108),Z185⟩,⟨Z1107,(R Z5178 u84 84),Z1107,Z1107⟩,⟨(R Z1923 u117 117),(R Z5833 u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2839,Z6772,Z2839,Z2839⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R (R Z4274 u26 26) u90 90),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R Z1366 u28 28),(R (R Z5316 u26 26) u90 90),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2171,Z6100,Z2171,Z2171⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6919,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R (R Z597 u80 80) u108 108),(R Z4636 u117 117),(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨(R u96 Z1585 96),Z5425,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u62 Z2365 62),(R (R Z6334 u80 80) u108 108),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3359,(R (R Z7072 u28 28) u80 80),Z3359,Z3359⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5061 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1760,Z5667,Z1760,Z1760⟩,⟨Z2605,Z6572,Z2605,Z2605⟩,⟨Z3635,(R Z7330 u116 116),Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3649,(R Z7338 u104 104),(R u1 Z6 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5067 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1765,Z5681,Z1765,Z1765⟩,⟨(R Z2612 u116 116),Z6592,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R Z192 u84 84),Z3863,(R (R Z7680 u104 104) u116 116),(R Z192 u84 84)⟩,⟨Z1116,(R Z5186 u84 84),Z1116,Z1116⟩,⟨Z1937,Z5842,Z1937,Z1937⟩,⟨(R u120 Z2857 120),(R Z6782 u80 80),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4289 u26 26) u90 90),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1373,(R (R Z5322 u26 26) u90 90),Z1373,Z1373⟩,⟨Z2187,Z6114,Z2187,Z2187⟩,⟨(R (R Z3097 u28 28) u64 64),Z6924,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u14 Z609 14),(R Z4660 u117 117),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1591,Z5448,Z1591,Z1591⟩,⟨(R u126 Z2382 126),(R (R Z6344 u80 80) u116 116),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3382,(R (R Z7078 u80 80) u108 108),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3725,(R (R Z7421 u80 80) u116 116),(R u65 Z27 65)⟩,⟨(R Z968 u84 84),(R Z5092 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1820,(R Z5703 u117 117),Z1820,Z1820⟩,⟨Z2659,(R Z6668 u116 116),Z2659,Z2659⟩⟩,⟨⟨(R Z294 u78 78),Z3886,(R (R (R Z7761 u28 28) u104 104) u116 116),(R Z294 u78 78)⟩,⟨(R u7 Z1148 7),Z5211,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1986 7),Z5942,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2942 57),(R Z6824 u104 104),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z481,(R Z4356 u117 117),Z481,Z481⟩,⟨(R u96 Z1426 96),(R (R Z5358 u26 26) u90 90),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2254,Z6180,Z2254,Z2254⟩,⟨(R u126 Z3197 126),Z6947,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),(R (R Z4768 u26 26) u90 90),(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨(R u1 Z1666 1),Z5489,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u107 Z2433 107),Z6392,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3447,(R Z7126 u116 116),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3763,(R Z7508 u108 108),(R u65 Z62 65)⟩,⟨Z1032,(R Z5128 u84 84),Z1032,Z1032⟩,⟨Z1836,Z5738,Z1836,Z1836⟩,⟨Z2686,(R Z6710 u116 116),Z2686,Z2686⟩⟩,⟨⟨(R u71 Z320 71),(R Z4148 u84 84),(R (R Z7828 u108 108) u116 116),(R u71 Z320 71)⟩,⟨(R (R Z1207 u32 32) u56 56),Z5257,(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2041,Z6004,Z2041,Z2041⟩,⟨(R u121 Z2960 121),(R (R Z6874 u104 104) u108 108),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u107 Z526 107),Z4471,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1484,(R (R (R Z5378 u26 26) u90 90) u117 117),Z1484,Z1484⟩,⟨Z2308,(R Z6236 u80 80),Z2308,Z2308⟩,⟨(R Z3234 u64 64),(R Z6995 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u71 Z748 71),Z4842,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1717,Z5540,Z1717,Z1717⟩,⟨(R Z2475 u64 64),Z6448,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3519,(R (R Z7200 u80 80) u116 116),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3809,(R Z7590 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1080,(R (R Z5153 u84 84) u117 117),Z1080,Z1080⟩,⟨Z1893,Z5778,Z1893,Z1893⟩,⟨(R u62 Z2790 62),Z6737,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z337 7),Z4224,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1280 121),(R Z5294 u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6044 u80 80),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u57 Z3031 57),Z6895,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z561,Z4560,Z561,Z561⟩,⟨Z1568,(R (R Z5406 u26 26) u90 90),Z1568,Z1568⟩,⟨Z2345,(R Z6294 u80 80),Z2345,Z2345⟩,⟨Z3327,Z7055,Z3327,Z3327⟩⟩,⟨⟨(R u65 Z853 65),Z4882,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1746,Z5653,Z1746,Z1746⟩,⟨(R u121 Z2547 121),(R Z6516 u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3594,(R Z7299 u80 80),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3663,(R Z7356 u28 28),(R u1 Z14 1)⟩,⟨Z924,(R (R (R Z5074 u26 26) u84 84) u90 90),Z924,Z924⟩,⟨(R Z1790 u43 43),Z5687,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2620,(R Z6612 u104 104),Z2620,Z2620⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3873,(R Z7721 u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1126,(R (R Z5196 u26 26) u90 90),Z1126,Z1126⟩,⟨Z1950,(R Z5849 u117 117),Z1950,Z1950⟩,⟨Z2868,(R (R Z6791 u80 80) u116 116),Z2868,Z2868⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4296 u26 26) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1377,(R (R Z5328 u26 26) u90 90),Z1377,Z1377⟩,⟨(R u107 Z2230 107),(R Z6130 u28 28),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R (R Z3123 u108 108) u116 116) u128 128),(R Z6928 u108 108),(R (R (R Z3123 u108 108) u116 116) u128 128),(R (R (R Z3123 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R Z646 u78 78),(R Z4696 u117 117),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1605,Z5454,Z1605,Z1605⟩,⟨(R Z2396 u78 78),Z6354,(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3388,(R Z7085 u28 28),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3735,(R (R (R Z7449 u28 28) u80 80) u108 108),(R u65 Z32 65)⟩,⟨Z974,(R (R Z5098 u84 84) u117 117),Z974,Z974⟩,⟨Z1824,Z5710,Z1824,Z1824⟩,⟨(R Z2663 u116 116),(R Z6680 u104 104),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R Z298 u78 78),Z4004,(R Z7785 u116 116),(R Z298 u78 78)⟩,⟨(R u71 Z1163 71),Z5221,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1993 7),Z5968,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2948 57),(R Z6841 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z490 u90 90),Z4382,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R Z5363 u26 26) u90 90),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2258,(R Z6196 u28 28),Z2258,Z2258⟩,⟨(R u126 Z3205 126),(R Z6957 u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4788 u26 26) u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1678 1),Z5498,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u107 Z2438 107),Z6404,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3469,(R Z7154 u108 108),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3780,(R Z7520 u116 116),(R u65 Z66 65)⟩,⟨Z1046,(R Z5133 u84 84),Z1046,Z1046⟩,⟨Z1848,(R Z5743 u117 117),Z1848,Z1848⟩,⟨Z2732,(R Z6716 u80 80),Z2732,Z2732⟩⟩,⟨⟨(R u71 Z325 71),(R Z4161 u84 84),(R (R (R Z7844 u104 104) u108 108) u116 116),(R u71 Z325 71)⟩,⟨(R u96 Z1222 96),Z5262,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R Z2055 u56 56),(R Z6016 u108 108),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2964 121),(R Z6881 u116 116),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u107 Z535 107),Z4485,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1495,(R (R Z5391 u26 26) u90 90),Z1495,Z1495⟩,⟨Z2318,Z6248,Z2318,Z2318⟩,⟨(R Z3258 u128 128),Z7016,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u14 Z771 14),Z4848,(R u14 Z771 14),(R u14 Z771 14)⟩,⟨Z1724,Z5549,Z1724,Z1724⟩,⟨(R (R (R Z2501 u104 104) u108 108) u128 128),Z6464,(R (R (R Z2501 u104 104) u108 108) u128 128),(R (R (R Z2501 u104 104) u108 108) u128 128)⟩,⟨Z3534,(R Z7246 u116 116),Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z162,Z3825,(R Z7594 u28 28),Z162⟩,⟨Z1088,(R Z5166 u84 84),Z1088,Z1088⟩,⟨Z1898,(R Z5785 u117 117),Z1898,Z1898⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z6744 u108 108),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u7 Z341 7),Z4248,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1353,Z5302,Z1353,Z1353⟩,⟨Z2140,Z6068,Z2140,Z2140⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z6899 u116 116),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z575,Z4568,Z575,Z575⟩,⟨(R Z1578 u32 32),(R (R Z5411 u26 26) u90 90),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u62 Z2351 62),(R Z6308 u80 80),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3339,Z7060,Z3339,Z3339⟩⟩,⟨⟨Z864,Z4887,Z864,Z864⟩,⟨Z1753,Z5658,Z1753,Z1753⟩,⟨Z2576,(R Z6536 u28 28),Z2576,Z2576⟩,⟨Z3609,(R (R Z7303 u80 80) u108 108),Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3690,(R Z7381 u116 116),(R u1 Z18 1)⟩,⟨Z940,(R (R (R Z5080 u26 26) u84 84) u90 90),Z940,Z940⟩,⟨(R u107 Z1796 107),Z5692,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2635,Z6632,Z2635,Z2635⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3877,(R Z7742 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1132 7),(R (R Z5201 u26 26) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1972 u104 104),(R Z5859 u117 117),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),Z6798,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4312 u26 26) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1384,(R (R (R Z5336 u26 26) u90 90) u117 117),Z1384,Z1384⟩,⟨(R u107 Z2235 107),(R Z6152 u104 104),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R Z6936 u28 28) u80 80),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z651,(R Z4720 u117 117),Z651,Z651⟩,⟨(R u96 Z1643 96),Z5466,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R Z2423 u43 43),(R Z6364 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3425,(R Z7090 u104 104),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3750,(R (R (R Z7481 u80 80) u104 104) u116 116),(R u1 Z36 1)⟩,⟨Z982,(R Z5105 u84 84),Z982,Z982⟩,⟨Z1828,Z5725,Z1828,Z1828⟩,⟨Z2669,(R Z6690 u108 108),Z2669,Z2669⟩⟩,⟨⟨(R u7 Z309 7),(R Z4035 u117 117),(R Z7799 u108 108),(R u7 Z309 7)⟩,⟨(R u71 Z1171 71),Z5234,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2016 71),Z5980,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2952 121),Z6856,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z514,Z4396,Z514,Z514⟩,⟨Z1464,(R (R Z5368 u26 26) u90 90),Z1464,Z1464⟩,⟨Z2262,Z6212,Z2262,Z2262⟩,⟨(R u126 Z3209 126),(R Z6969 u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4793 u26 26) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1695 65),Z5524,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u107 Z2444 107),Z6416,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3488,(R (R Z7165 u104 104) u116 116),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3787,(R (R Z7562 u108 108) u116 116),(R u65 Z70 65)⟩,⟨Z1070,(R Z5138 u84 84),Z1070,Z1070⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),Z5768,(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,⟨Z2741,Z6724,Z2741,Z2741⟩⟩,⟨⟨(R u71 Z329 71),(R Z4187 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1235,Z5267,Z1235,Z1235⟩,⟨(R u57 Z2100 57),Z6028,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6887,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z547,Z4508,Z547,Z547⟩,⟨Z1499,(R (R Z5396 u26 26) u90 90),Z1499,Z1499⟩,⟨Z2325,Z6264,Z2325,Z2325⟩,⟨Z3263,(R (R Z7029 u104 104) u116 116),Z3263,Z3263⟩⟩,⟨⟨(R u1 Z817 1),Z4857,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1734,(R Z5562 u117 117),Z1734,Z1734⟩,⟨(R (R (R (R Z2506 u80 80) u104 104) u108 108) u128 128),(R Z6480 u108 108),(R (R (R (R Z2506 u80 80) u104 104) u108 108) u128 128),(R (R (R (R Z2506 u80 80) u104 104) u108 108) u128 128)⟩,⟨Z3550,(R Z7276 u116 116),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z178,Z3837,(R Z7639 u108 108),Z178⟩,⟨(R Z1102 u30 30),(R Z5172 u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z1920 u117 117),Z5822,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2825,Z6757,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4266 u26 26) u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1362 u28 28),Z5312,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2157,Z6092,Z2157,Z2157⟩,⟨(R u121 Z3057 121),(R Z6915 u116 116),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R (R Z594 u80 80) u108 108),Z4588,(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨(R u96 Z1582 96),Z5419,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u62 Z2360 62),(R Z6328 u80 80),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3353,(R Z7068 u80 80),Z3353,Z3353⟩⟩,⟨⟨(R Z889 u26 26),(R Z4900 u117 117),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1757,Z5664,Z1757,Z1757⟩,⟨Z2586,(R (R Z6554 u28 28) u108 108),Z2586,Z2586⟩,⟨Z3620,(R Z7310 u28 28),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3696,(R Z7411 u80 80),(R u65 Z22 65)⟩,⟨Z958,(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117),Z958,Z958⟩,⟨(R u107 Z1808 107),Z5697,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2655,Z6652,Z2655,Z2655⟩⟩,⟨⟨(R u14 Z265 14),Z3881,(R (R Z7752 u28 28) u116 116),(R u14 Z265 14)⟩,⟨(R u7 Z1141 7),(R (R Z5206 u26 26) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z1976 u104 104),Z5918,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u57 Z2938 57),(R Z6808 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u14 Z447 14),Z4332,(R u14 Z447 14),(R u14 Z447 14)⟩,⟨Z1390,(R (R Z5353 u26 26) u90 90),Z1390,Z1390⟩,⟨(R (R u107 Z2239 107) u108 108),Z6168,(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6940 u80 80),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u14 Z657 14),(R Z4758 u84 84),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R (R u96 (R Z1657 u80 80) 96) u128 128),Z5481,(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R u96 (R Z1657 u80 80) 96) u128 128)⟩,⟨(R u107 Z2428 107),Z6380,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3437,(R Z7105 u116 116),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3757,(R Z7491 u28 28),(R u1 Z41 1)⟩,⟨Z1023,(R Z5110 u84 84),Z1023,Z1023⟩,⟨Z1832,Z5732,Z1832,Z1832⟩,⟨Z2676,(R (R Z6696 u108 108) u116 116),Z2676,Z2676⟩⟩,⟨⟨(R u7 Z316 7),(R Z4132 u84 84),(R (R Z7813 u108 108) u116 116),(R u7 Z316 7)⟩,⟨Z1182,Z5252,Z1182,Z1182⟩,⟨(R u71 Z2022 71),(R Z5992 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2956 121),(R Z6864 u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4405 u117 117),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R Z1472 u30 30),(R (R Z5374 u26 26) u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2268,(R Z6226 u116 116),Z2268,Z2268⟩,⟨Z3230,(R Z6988 u108 108),Z3230,Z3230⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4798 u26 26) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1703 65),(R Z5528 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2459,(R Z6436 u108 108),Z2459,Z2459⟩,⟨Z3501,(R Z7178 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3801,(R Z7584 u108 108),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1075 u117 117),(R (R Z5144 u84 84) u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1876,Z5773,Z1876,Z1876⟩,⟨(R u62 Z2777 62),Z6732,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z333 71),Z4200,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 Z1274 121),Z5285,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2117 121),Z6032,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3019 57),(R Z6891 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z553,Z4528,Z553,Z553⟩,⟨Z1553,(R (R Z5401 u26 26) u90 90),Z1553,Z1553⟩,⟨Z2334,(R Z6280 u108 108),Z2334,Z2334⟩,⟨Z3321,(R Z7043 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u65 Z845 65),Z4863,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1740,(R Z5573 u117 117),Z1740,Z1740⟩,⟨(R u57 Z2518 57),Z6492,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3579,(R Z7294 u80 80),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3859,(R (R Z7650 u28 28) u116 116),(R Z188 u84 84)⟩,⟨Z1108,(R (R Z5179 u84 84) u117 117),Z1108,Z1108⟩,⟨Z1924,(R Z5834 u117 117),Z1924,Z1924⟩,⟨Z2843,(R Z6777 u116 116),Z2843,Z2843⟩⟩,⟨⟨Z387,(R (R Z4276 u26 26) u90 90),Z387,Z387⟩,⟨Z1368,(R (R Z5317 u26 26) u90 90),Z1368,Z1368⟩,⟨Z2180,Z6104,Z2180,Z2180⟩,⟨Z3071,Z6920,Z3071,Z3071⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),Z4644,(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨(R u96 Z1586 96),(R Z5427 u117 117),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R u62 (R u14 Z2367 14) 62),(R (R Z6336 u80 80) u108 108),(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3372,(R Z7073 u80 80),Z3372,Z3372⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5062 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1761,(R Z5668 u117 117),Z1761,Z1761⟩,⟨(R Z2607 u116 116),Z6576,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3642,Z7332,Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3651,(R Z7339 u108 108),(R u1 Z7 1)⟩,⟨Z917,(R Z5068 u84 84),Z917,Z917⟩,⟨(R Z1787 u43 43),Z5682,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2613,(R Z6596 u116 116),Z2613,Z2613⟩⟩,⟨⟨Z194,Z3864,(R (R Z7683 u108 108) u116 116),Z194⟩,⟨Z1123,(R (R Z5189 u84 84) u117 117),Z1123,Z1123⟩,⟨Z1943,(R Z5843 u117 117),Z1943,Z1943⟩,⟨(R u120 Z2858 120),(R (R Z6783 u28 28) u80 80),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4290 u26 26) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1374,(R (R (R Z5323 u26 26) u90 90) u117 117),Z1374,Z1374⟩,⟨(R Z2188 u108 108),Z6118,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R (R (R Z3118 u108 108) u116 116) u128 128),Z6925,(R (R (R Z3118 u108 108) u116 116) u128 128),(R (R (R Z3118 u108 108) u116 116) u128 128)⟩⟩,⟨⟨Z625,Z4668,Z625,Z625⟩,⟨Z1592,Z5449,Z1592,Z1592⟩,⟨(R u126 Z2386 126),(R Z6348 u80 80),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3384,(R (R Z7080 u80 80) u116 116),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3727,(R (R Z7424 u28 28) u80 80),(R u65 Z28 65)⟩,⟨Z969,(R Z5094 u84 84),Z969,Z969⟩,⟨Z1821,(R Z5704 u117 117),Z1821,Z1821⟩,⟨(R Z2660 u116 116),Z6672,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R Z295 u78 78),Z3914,(R (R (R Z7764 u28 28) u108 108) u116 116),(R Z295 u78 78)⟩,⟨(R u7 Z1149 7),Z5215,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1987 7),Z5956,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2943 57),(R Z6829 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4364,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R u96 Z1427 96),(R (R (R Z5359 u26 26) u90 90) u117 117),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2255,Z6184,Z2255,Z2255⟩,⟨(R u126 Z3198 126),(R Z6949 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R (R u14 Z678 14) u30 30),(R (R Z4784 u26 26) u90 90),(R (R u14 Z678 14) u30 30),(R (R u14 Z678 14) u30 30)⟩,⟨(R u1 Z1672 1),Z5492,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u107 Z2434 107),(R Z6394 u116 116),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3454,(R (R Z7133 u28 28) u108 108),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3775,(R Z7510 u116 116),(R u65 Z63 65)⟩,⟨Z1038,(R Z5130 u84 84),Z1038,Z1038⟩,⟨Z1837,(R Z5739 u117 117),Z1837,Z1837⟩,⟨(R Z2689 u56 56),(R Z6712 u116 116),(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4150 u84 84),(R Z7832 u116 116),(R u71 Z321 71)⟩,⟨(R (R Z1208 u32 32) u56 56),Z5258,(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨Z2052,Z6008,Z2052,Z2052⟩,⟨(R u121 Z2961 121),(R (R Z6876 u104 104) u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u107 Z529 107),Z4473,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1485,(R (R Z5380 u26 26) u90 90),Z1485,Z1485⟩,⟨Z2310,Z6240,Z2310,Z2310⟩,⟨Z3254,(R (R Z6996 u28 28) u104 104),Z3254,Z3254⟩⟩,⟨⟨(R u71 Z749 71),Z4843,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1718,Z5541,Z1718,Z1718⟩,⟨(R Z2477 u64 64),Z6452,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3521,(R Z7217 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3822,(R Z7591 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1082,(R Z5155 u84 84),Z1082,Z1082⟩,⟨Z1894,Z5781,Z1894,Z1894⟩,⟨(R u62 Z2792 62),(R Z6738 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z338 7),Z4228,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1282 u90 90),Z5297,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u121 Z2126 121),Z6052,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3033 57),(R Z6896 u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z564,Z4562,Z564,Z564⟩,⟨Z1571,(R (R Z5407 u26 26) u90 90),Z1571,Z1571⟩,⟨Z2346,(R Z6296 u80 80),Z2346,Z2346⟩,⟨Z3328,Z7056,Z3328,Z3328⟩⟩,⟨⟨(R u65 Z854 65),Z4883,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1749,Z5655,Z1749,Z1749⟩,⟨(R u121 Z2548 121),Z6524,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3595,(R Z7300 u80 80),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3675,(R (R Z7357 u28 28) u104 104),(R u1 Z15 1)⟩,⟨Z926,(R (R (R Z5076 u26 26) u84 84) u90 90),Z926,Z926⟩,⟨(R Z1791 u43 43),Z5688,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2623,Z6620,Z2623,Z2623⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3874,(R (R Z7725 u104 104) u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1127,(R (R Z5197 u26 26) u90 90),Z1127,Z1127⟩,⟨Z1957,Z5852,Z1957,Z1957⟩,⟨(R Z2877 u117 117),Z6793,(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4298 u26 26) u90 90) u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1378,(R (R Z5332 u26 26) u90 90),Z1378,Z1378⟩,⟨(R u107 Z2232 107),Z6136,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3124,(R Z6932 u80 80),Z3124,Z3124⟩⟩,⟨⟨(R Z647 u78 78),Z4704,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u96 Z1633 96),Z5458,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2401,Z6356,Z2401,Z2401⟩,⟨Z3390,Z7087,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3737,(R (R (R Z7451 u28 28) u80 80) u116 116),(R u65 Z33 65)⟩,⟨Z976,(R Z5100 u84 84),Z976,Z976⟩,⟨Z1825,Z5711,Z1825,Z1825⟩,⟨(R Z2664 u116 116),(R (R Z6682 u104 104) u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u7 Z304 7),Z4021,(R (R Z7789 u104 104) u116 116),(R u7 Z304 7)⟩,⟨(R u71 Z1165 71),Z5227,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1995 7),(R Z5972 u80 80),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2949 121),(R (R Z6843 u28 28) u104 104),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4384,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1447,(R (R Z5365 u26 26) u90 90),Z1447,Z1447⟩,⟨Z2259,Z6200,Z2259,Z2259⟩,⟨(R u126 Z3206 126),Z6959,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4789 u26 26) u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1689 65),Z5502,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u107 Z2439 107),Z6408,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3471,(R Z7156 u116 116),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3782,(R (R Z7527 u28 28) u108 108),(R u65 Z67 65)⟩,⟨Z1047,(R (R Z5134 u84 84) u117 117),Z1047,Z1047⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),(R Z5749 u117 117),(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,⟨Z2735,Z6718,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z326 71),(R Z4170 u84 84),(R (R Z7848 u104 104) u116 116),(R u71 Z326 71)⟩,⟨(R u120 (R u96 Z1223 96) 120),Z5263,(R u120 (R u96 Z1223 96) 120),(R u120 (R u96 Z1223 96) 120)⟩,⟨(R Z2056 u56 56),Z6020,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6884,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u107 Z538 107),Z4487,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1496,(R (R Z5392 u26 26) u90 90),Z1496,Z1496⟩,⟨Z2319,Z6252,Z2319,Z2319⟩,⟨(R Z3259 u128 128),(R Z7020 u116 116),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R Z783 u32 32),Z4852,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1726,Z5559,Z1726,Z1726⟩,⟨(R (R (R Z2503 u80 80) u108 108) u128 128),Z6468,(R (R (R Z2503 u80 80) u108 108) u128 128),(R (R (R Z2503 u80 80) u108 108) u128 128)⟩,⟨Z3545,(R (R Z7253 u28 28) u108 108),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z163,Z3830,(R (R Z7595 u28 28) u116 116),Z163⟩,⟨(R Z1098 u30 30),(R Z5167 u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1899,Z5788,Z1899,Z1899⟩,⟨(R u126 Z2815 126),(R Z6746 u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z342 7),Z4252,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1358,(R Z5303 u117 117),Z1358,Z1358⟩,⟨Z2145,Z6076,Z2145,Z2145⟩,⟨(R u121 Z3048 121),Z6900,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z580,(R Z4576 u117 117),Z580,Z580⟩,⟨Z1579,(R (R (R Z5413 u26 26) u90 90) u117 117),Z1579,Z1579⟩,⟨(R u62 Z2354 62),(R (R Z6312 u28 28) u80 80),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3341,Z7062,Z3341,Z3341⟩⟩,⟨⟨Z877,Z4888,Z877,Z877⟩,⟨Z1754,(R Z5659 u117 117),Z1754,Z1754⟩,⟨Z2581,(R Z6544 u28 28),Z2581,Z2581⟩,⟨Z3610,(R (R Z7305 u80 80) u116 116),Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3691,(R (R Z7393 u108 108) u116 116),(R u65 Z19 65)⟩,⟨Z941,(R (R (R Z5081 u26 26) u84 84) u90 90),Z941,Z941⟩,⟨Z1797,Z5693,Z1797,Z1797⟩,⟨Z2637,(R Z6636 u104 104),Z2637,Z2637⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3878,(R (R Z7743 u28 28) u104 104),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1135 7),(R (R Z5202 u26 26) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1973 u104 104),(R Z5865 u117 117),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R u120 (R Z2928 u104 104) 120) u128 128),(R Z6802 u108 108),(R (R u120 (R Z2928 u104 104) 120) u128 128),(R (R u120 (R Z2928 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u65 Z431 65),Z4316,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1387,(R (R Z5338 u26 26) u90 90),Z1387,Z1387⟩,⟨(R (R u107 Z2236 107) u108 108),Z6160,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6937 u80 80),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u14 Z653 14),Z4732,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R (R u96 Z1654 96) u128 128),Z5467,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2425,Z6368,Z2425,Z2425⟩,⟨Z3427,(R Z7091 u108 108),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3753,(R (R (R Z7484 u80 80) u108 108) u116 116),(R u1 Z37 1)⟩,⟨Z983,(R Z5107 u84 84),Z983,Z983⟩,⟨Z1829,Z5726,Z1829,Z1829⟩,⟨Z2670,(R Z6692 u108 108),Z2670,Z2670⟩⟩,⟨⟨(R u7 Z310 7),(R Z4124 u84 84),(R Z7801 u116 116),(R u7 Z310 7)⟩,⟨(R u71 Z1172 71),Z5247,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2018 71),Z5984,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2953 121),(R Z6858 u104 104),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z515 u43 43),Z4397,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R Z1469 u30 30),(R (R (R Z5369 u26 26) u90 90) u117 117),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2264 u43 43),(R Z6216 u104 104),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨(R (R u126 Z3210 126) u128 128),(R Z6972 u28 28),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4794 u26 26) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1698 65),Z5525,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u107 Z2446 107),Z6424,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3491,(R (R Z7168 u108 108) u116 116),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3789,(R Z7568 u28 28),(R u65 Z71 65)⟩,⟨(R Z1072 u117 117),(R Z5141 u84 84),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R (R (R Z1870 u104 104) u108 108) u116 116),Z5769,(R (R (R Z1870 u104 104) u108 108) u116 116),(R (R (R Z1870 u104 104) u108 108) u116 116)⟩,⟨Z2743,Z6725,Z2743,Z2743⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4192 u26 26) u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1248 57),Z5270,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2102 57),Z6029,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6888,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z548,Z4512,Z548,Z548⟩,⟨(R u126 (R u96 Z1530 96) 126),(R (R Z5397 u26 26) u90 90),(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨Z2328,Z6268,Z2328,Z2328⟩,⟨Z3317,(R (R Z7032 u108 108) u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u1 Z823 1),Z4860,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1735,Z5565,Z1735,Z1735⟩,⟨Z2507,Z6484,Z2507,Z2507⟩,⟨Z3551,(R (R Z7285 u104 104) u116 116),Z3551,Z3551⟩⟩⟩,⟨⟨⟨Z180,Z3839,(R Z7641 u116 116),Z180⟩,⟨Z1103,(R Z5173 u84 84),Z1103,Z1103⟩,⟨(R Z1921 u117 117),(R Z5824 u117 117),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2836,(R Z6760 u108 108),Z2836,Z2836⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4268 u26 26) u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1363 u28 28),(R (R Z5313 u26 26) u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2159,(R Z6094 u116 116),Z2159,Z2159⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6917 u80 80),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R (R Z595 u80 80) u108 108),Z4624,(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨(R u96 Z1583 96),Z5420,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u62 Z2362 62),(R (R Z6330 u80 80) u104 104),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3355,(R Z7069 u80 80),Z3355,Z3355⟩⟩,⟨⟨Z897,(R (R (R Z5057 u26 26) u84 84) u90 90),Z897,Z897⟩,⟨Z1758,Z5665,Z1758,Z1758⟩,⟨Z2593,(R Z6560 u28 28),Z2593,Z2593⟩,⟨Z3632,Z7320,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3708,(R Z7412 u80 80),(R u65 Z23 65)⟩,⟨(R Z964 u84 84),(R (R (R Z5086 u26 26) u84 84) u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1814,(R Z5698 u117 117),Z1814,Z1814⟩,⟨Z2656,(R Z6656 u104 104),Z2656,Z2656⟩⟩,⟨⟨(R u14 Z267 14),Z3882,(R Z7753 u28 28),(R u14 Z267 14)⟩,⟨(R u7 Z1143 7),(R (R Z5207 u26 26) u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1977,Z5926,Z1977,Z1977⟩,⟨(R u57 Z2939 57),(R Z6814 u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u14 Z453 14),Z4340,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1391,(R (R Z5355 u26 26) u90 90),Z1391,Z1391⟩,⟨(R (R u107 Z2240 107) u108 108),Z6172,(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨(R u62 Z3181 62),(R (R Z6941 u80 80) u104 104),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u14 Z663 14),(R Z4761 u84 84),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),(R Z5484 u117 117),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨Z2430,(R Z6382 u104 104),Z2430,Z2430⟩,⟨Z3443,(R Z7114 u108 108),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3759,(R Z7497 u108 108),(R u1 Z42 1)⟩,⟨Z1027,(R (R Z5111 u84 84) u117 117),Z1027,Z1027⟩,⟨Z1833,Z5733,Z1833,Z1833⟩,⟨Z2680,(R Z6700 u108 108),Z2680,Z2680⟩⟩,⟨⟨(R u7 Z317 7),(R Z4133 u84 84),(R Z7821 u116 116),(R u7 Z317 7)⟩,⟨(R Z1203 u32 32),Z5253,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u71 Z2023 71),Z5996,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2957 121),(R Z6865 u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z522,(R Z4408 u117 117),Z522,Z522⟩,⟨Z1475,(R (R Z5375 u26 26) u90 90),Z1475,Z1475⟩,⟨Z2295,(R Z6228 u116 116),Z2295,Z2295⟩,⟨Z3231,(R Z6990 u116 116),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z742 71),Z4801,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1704 65),Z5530,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2461,Z6440,Z2461,Z2461⟩,⟨Z3503,(R Z7186 u116 116),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3803,(R Z7586 u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1076,(R Z5150 u84 84),Z1076,Z1076⟩,⟨Z1879,Z5774,Z1879,Z1879⟩,⟨(R u62 Z2780 62),(R Z6733 u80 80),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z334,Z4205,Z334,Z334⟩,⟨(R u121 Z1276 121),(R Z5288 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2119 121),Z6036,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3020 57),Z6892,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z555,(R Z4540 u117 117),Z555,Z555⟩,⟨Z1564,(R (R Z5402 u26 26) u90 90),Z1564,Z1564⟩,⟨Z2336,Z6284,Z2336,Z2336⟩,⟨Z3322,(R Z7049 u108 108),Z3322,Z3322⟩⟩,⟨⟨(R u65 Z847 65),Z4866,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1741,Z5580,Z1741,Z1741⟩,⟨(R u121 Z2535 121),Z6500,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3589,(R Z7295 u80 80),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z189,Z3860,Z7661,Z189⟩,⟨Z1110,(R Z5181 u84 84),Z1110,Z1110⟩,⟨Z1925,Z5838,Z1925,Z1925⟩,⟨(R Z2848 u56 56),(R Z6779 u80 80),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4284 u26 26) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1369,(R (R Z5319 u26 26) u90 90),Z1369,Z1369⟩,⟨(R Z2183 u108 108),Z6106,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z3092 u64 64),Z6921,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z599,Z4646,Z599,Z599⟩,⟨(R u96 Z1588 96),Z5444,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u62 (R u14 Z2368 14) 62),(R Z6338 u80 80),(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3373,(R Z7074 u80 80),Z3373,Z3373⟩⟩,⟨⟨(R Z913 u84 84),(R Z5063 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1762,Z5670,Z1762,Z1762⟩,⟨(R Z2608 u116 116),Z6580,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3644,(R Z7333 u28 28),Z3644,Z3644⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39833 ok39833)
