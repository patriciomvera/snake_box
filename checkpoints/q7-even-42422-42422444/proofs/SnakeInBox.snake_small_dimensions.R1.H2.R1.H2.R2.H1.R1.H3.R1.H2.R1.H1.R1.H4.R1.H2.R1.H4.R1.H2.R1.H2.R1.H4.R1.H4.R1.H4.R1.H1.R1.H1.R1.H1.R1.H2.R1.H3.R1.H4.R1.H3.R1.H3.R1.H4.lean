import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1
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
private def s40240 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1116987274916986924) (lf 7674638250666331865110) (lf 155653)) (node (lf 103915460010125) (lf 1035947767908483112) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027448525) (lf 9150593976835685220424) (lf 14027448525) (lf 14027448525)) (node (lf 2023543) (lf 1130525564072607792) (lf 2023543) (lf 2023543))) (node (node (lf 1207006484530044932) (lf 112159515033676) (lf 1071957877390688292) (lf 1207006484530044932)) (node (lf 9076653869361651826838) (lf 8265123224305089069100) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1794139) (lf 9371972930014716657754) (lf 1794139) (lf 1794139)) (node (lf 2105569) (lf 7305577260705321746440) (lf 2105569) (lf 2105569))) (node (node (lf 100615582834835) (lf 8486322012608304431128) (lf 8191246189211708604484) (lf 100615582834835)) (node (lf 14161584323) (lf 9150593966940080570422) (lf 14161584323) (lf 14161584323)) (node (lf 1859683) (lf 1130500272888872972) (lf 1859683) (lf 1859683)) (node (lf 3522881) (lf 8191237149027105013768) (lf 3522881) (lf 3522881))) (node (node (lf 8338730055520019054755) (lf 1143997876692402200) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14027399305) (lf 7822320312737077985344) (lf 14027399305) (lf 14027399305)) (node (lf 7315742821) (lf 1103475378200330276) (lf 7315742821) (lf 7315742821)) (node (lf 3473785) (lf 7305586274501646270484) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1597579) (lf 105562444922938) (lf 6272640667264605274138) (lf 1597579)) (node (lf 909351) (lf 7379517379178834346028) (lf 909351) (lf 909351)) (node (lf 14698586323) (lf 954875278302806092) (lf 14698586323) (lf 14698586323)) (node (lf 2039929) (lf 1130511271360757822) (lf 2039929) (lf 2039929))) (node (node (lf 1302663) (lf 1144034161448697946) (lf 855785095410728998) (lf 1302663)) (node (lf 11585104751532957909018) (lf 1116987273641803820) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6510321755) (lf 1117018059967381604) (lf 6510321755) (lf 6510321755)) (node (lf 3293449) (lf 6272586614173472079880) (lf 3293449) (lf 3293449))) (node (node (lf 10268893321) (lf 7822284261949826400280) (lf 10268893321) (lf 10268893321)) (node (lf 97926681079912863791333380) (lf 1008911876090232890) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13134568224772871192612) (lf 1103472078591655956) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3211601) (lf 7453151215494289850380) (lf 3211601) (lf 3211601))) (node (node (lf 1026915284114751620) (lf 918834384642424872) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 981897982089117834) (lf 8412670166292385923136) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 17114718439) (lf 1103512761596231716) (lf 17114718439) (lf 17114718439)) (node (lf 3506559) (lf 828752501322055700) (lf 3506559) (lf 3506559)))) (node (node (node (lf 10000343173) (lf 954868683447631936) (lf 882806692369694746) (lf 10000343173)) (node (lf 3959873587) (lf 94565114003500) (lf 3959873587) (lf 3959873587)) (node (lf 14832804037) (lf 9150621000632472748108) (lf 14832804037) (lf 14832804037)) (node (lf 893021) (lf 1103496271203270726) (lf 893021) (lf 893021))) (node (node (lf 10134659219) (lf 1144050654123114616) (lf 8781559997477323096102) (lf 10134659219)) (node (lf 140200686117047) (lf 864791191127326774) (lf 140200686117047) (lf 140200686117047)) (node (lf 1008927827197329612) (lf 1103473177297993736) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3244321) (lf 6494001586253917896712) (lf 3244321) (lf 3244321))) (node (node (lf 221197) (lf 9371846792941266337816) (lf 221197) (lf 221197)) (node (lf 8412670170696942895236) (lf 981896874993221690) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15504007335) (lf 1103473178237517846) (lf 15504007335) (lf 15504007335)) (node (lf 3244383) (lf 7231817308207136849932) (lf 3244383) (lf 3244383))) (node (node (lf 26940786663433) (lf 900825483422728232) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912724082829) (lf 1026926275271098432) (lf 114912724082829) (lf 114912724082829)) (node (lf 17248690353) (lf 1130517866820010022) (lf 17248690353) (lf 17248690353)) (node (lf 1116976279800709144) (lf 7674638249566820237332) (lf 1116976279800709144) (lf 1116976279800709144)))) (node (node (node (lf 40134926082057) (lf 1008916276754251848) (lf 828755800930730020) (lf 40134926082057)) (node (lf 105015777091763) (lf 9371846803936382615596) (lf 105015777091763) (lf 105015777091763)) (node (lf 1745097) (lf 1026937270387376212) (lf 1745097) (lf 1745097)) (node (lf 9445858999802391134396) (lf 6124949611188743929864) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 5704425477) (lf 7379472332187444281368) (lf 909831590682116158) (lf 5704425477)) (node (lf 106115557171377) (lf 9371864823832450269238) (lf 106115557171377) (lf 106115557171377)) (node (lf 140202699612367) (lf 1130517864806744072) (lf 140202699612367) (lf 140202699612367)) (node (lf 3506485) (lf 7305703361494888349704) (lf 3506485) (lf 3506485))) (node (node (lf 794689) (lf 8412697165899917639704) (lf 794689) (lf 794689)) (node (lf 44535120437257) (lf 119853881704506) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892553) (lf 1130534358420930582) (lf 1892553) (lf 1892553)) (node (lf 3359083) (lf 8781397853597086302220) (lf 3359083) (lf 3359083))) (node (node (lf 59926403964965) (lf 954875276826345512) (lf 59926403964965) (lf 59926403964965)) (node (lf 14027448523) (lf 8043735289215570313288) (lf 14027448523) (lf 14027448523)) (node (lf 2007251) (lf 1130517867088445482) (lf 2007251) (lf 2007251)) (node (lf 9060565032) (lf 6051225692985136201750) (lf 9060565032) (lf 9060565032))))) (node (node (node (node (lf 548883) (lf 900819990092513334) (lf 936849887629803542) (lf 548883)) (node (lf 8707655931444491223180) (lf 1026943867054456872) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15101206733) (lf 9150611991234194735176) (lf 15101206733) (lf 15101206733)) (node (lf 8523800679) (lf 138001461477438) (lf 8523800679) (lf 8523800679))) (node (node (lf 112711552835717) (lf 1008922874092453972) (lf 7674737337554715590692) (lf 112711552835717)) (node (lf 136901614297241) (lf 9150566939844758159404) (lf 136901614297241) (lf 136901614297241)) (node (lf 104576584825608357357961242) (lf 1117012562409242714) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3187075) (lf 8781316786604770230280) (lf 3187075) (lf 3187075))) (node (node (lf 12282224791) (lf 900803493190123544) (lf 12282224791) (lf 12282224791)) (node (lf 15235342531) (lf 9150611981338590085174) (lf 15235342531) (lf 15235342531)) (node (lf 15504023779) (lf 1103489670241091596) (lf 15504023779) (lf 15504023779)) (node (lf 3162439) (lf 8781587002582412951560) (lf 3162439) (lf 3162439))) (node (node (lf 3020234789) (lf 864785690750451752) (lf 3020234789) (lf 3020234789)) (node (lf 50032947060803) (lf 8486403099391829803072) (lf 50032947060803) (lf 50032947060803)) (node (lf 7315693613) (lf 134702523777060) (lf 7315693613) (lf 7315693613)) (node (lf 3219847) (lf 6051225691885624573972) (lf 3219847) (lf 3219847)))) (node (node (node (lf 7158066364012550996100) (lf 116557561364538) (lf 7453232287984164061210) (lf 7158066364012550996100)) (node (lf 4362477609) (lf 8264961094718503436332) (lf 4362477609) (lf 4362477609)) (node (lf 1728707) (lf 8412697194487219961932) (lf 1728707) (lf 1728707)) (node (lf 3080313) (lf 1103496270666399806) (lf 3080313) (lf 3080313))) (node (node (lf 9731940489) (lf 1117015861950873696) (lf 936849888703545382) (lf 9731940489)) (node (lf 12886450348) (lf 900819985864540214) (lf 12886450348) (lf 12886450348)) (node (lf 6510321749) (lf 1144040757645885542) (lf 6510321749) (lf 6510321749)) (node (lf 3244301) (lf 8781343808202534502408) (lf 3244301) (lf 3244301))) (node (node (lf 12416393365) (lf 8486367048604578218008) (lf 12416393365) (lf 12416393365)) (node (lf 125908377182403) (lf 1116998268757737530) (lf 125908377182403) (lf 125908377182403)) (node (lf 125909316706469) (lf 134702523645972) (lf 125909316706469) (lf 125909316706469)) (node (lf 3375445) (lf 5682272791614206427148) (lf 3375445) (lf 3375445))) (node (node (lf 6912548903) (lf 1035927976698888232) (lf 6912548903) (lf 6912548903)) (node (lf 59928551710789) (lf 9371900858127027437632) (lf 59928551710789) (lf 59928551710789)) (node (lf 139654017630414) (lf 1103478676869480486) (lf 139654017630414) (lf 139654017630414)) (node (lf 819738704393715736) (lf 828753600833699860) (lf 819738704393715736) (lf 819738704393715736)))) (node (node (node (lf 11074117765) (lf 1035933476472012864) (lf 1071957876719599642) (lf 11074117765)) (node (lf 3422855189) (lf 7822284272944942678060) (lf 3422855189) (lf 3422855189)) (node (lf 1827027) (lf 9372062994310682837068) (lf 1827027) (lf 1827027)) (node (lf 2056413) (lf 1130534361642156102) (lf 2056413) (lf 2056413))) (node (node (lf 10403111059) (lf 864774695634141208) (lf 7453340383171314171946) (lf 10403111059)) (node (lf 139650863194294) (lf 7822320307239519846454) (lf 139650863194294) (lf 139650863194294)) (node (lf 192422991364191) (lf 1103478674856214536) (lf 192422991364191) (lf 192422991364191)) (node (lf 3309863) (lf 7305658325498614562824) (lf 3309863) (lf 3309863))) (node (node (lf 172045) (lf 8486421091800106762264) (lf 172045) (lf 172045)) (node (lf 56629748359235) (lf 112157300195386) (lf 56629748359235) (lf 56629748359235)) (node (lf 16577781959) (lf 1130500273559961622) (lf 16577781959) (lf 16577781959)) (node (lf 3440993) (lf 6272631652368769122316) (lf 3440993) (lf 3440993))) (node (node (lf 1333091880732491784) (lf 1026926274868150312) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 121510062301381) (lf 9371981922920320254016) (lf 121510062301381) (lf 121510062301381)) (node (lf 974931) (lf 1130534359494672422) (lf 974931) (lf 974931)) (node (lf 9060171816) (lf 891813891221798932) (lf 9060171816) (lf 9060171816)))) (node (node (node (lf 1188989886728962057) (lf 109960223342664) (lf 828759099465662500) (lf 1188989886728962057)) (node (lf 105015777091735) (lf 8412634126500250615852) (lf 105015777091735) (lf 105015777091735)) (node (lf 2040033) (lf 9150621005030519259220) (lf 2040033) (lf 2040033)) (node (lf 14093884496544902529086) (lf 7231754255613330292744) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 83572884127876) (lf 8264916047727113371672) (lf 909834889216999492) (lf 83572884127876)) (node (lf 1153027620231151800) (lf 8486457137089800208438) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 9371954918371161129118) (lf 1103463281961631756) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3424567) (lf 855785093397463048) (lf 3424567) (lf 3424567))) (node (node (lf 2617548835) (lf 8412724187497681911832) (lf 2617548835) (lf 2617548835)) (node (lf 13490512069) (lf 1035951066443415610) (lf 13490512069) (lf 13490512069)) (node (lf 2040009) (lf 1103475377529241626) (lf 2040009) (lf 2040009)) (node (lf 3506539) (lf 7305703363693911605260) (lf 3506539) (lf 3506539))) (node (node (lf 11068532859376786292772) (lf 112157300195368) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 13893198023) (lf 954873079279550536) (lf 13893198023) (lf 13893198023)) (node (lf 2023635) (lf 134702523875376) (lf 2023635) (lf 2023635)) (node (lf 819749699509993516) (lf 7305604289999667413014) (lf 819749699509993516) (lf 819749699509993516))))) (node (node (node (node (lf 1204357) (lf 981884783653765174) (lf 7453367393773962166294) (lf 1204357)) (node (lf 401451) (lf 125351439925288) (lf 401451) (lf 401451)) (node (lf 14027399313) (lf 9371981927318366765128) (lf 14027399313) (lf 14027399313)) (node (lf 2040055) (lf 138002266783818) (lf 2040055) (lf 2040055))) (node (node (lf 918828891648401546) (lf 116557561544788) (lf 8781587017975575740452) (lf 918828891648401546)) (node (lf 1116998273120780440) (lf 9150593961442522431532) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 122610245066955) (lf 9150612004428334268512) (lf 122610245066955) (lf 122610245066955)) (node (lf 3449251) (lf 6493929528659879837704) (lf 3449251) (lf 3449251))) (node (node (lf 13745439023113) (lf 1008889885857628184) (lf 13745439023113) (lf 13745439023113)) (node (lf 1613893) (lf 9371981917422762115126) (lf 1613893) (lf 1613893)) (node (lf 15504007331) (lf 1103496267310956556) (lf 15504007331) (lf 15504007331)) (node (lf 3342663) (lf 6051198665889813790732) (lf 3342663) (lf 3342663))) (node (node (lf 6778363941) (lf 981879282806915112) (lf 6778363941) (lf 6778363941)) (node (lf 1486246157188956235) (lf 7822338327135587500096) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 1941677) (lf 1103489671851704356) (lf 1941677) (lf 1941677)) (node (lf 3441021) (lf 7010456383720266088468) (lf 3441021) (lf 3441021)))) (node (node (node (lf 2483101701) (lf 125353654517818) (lf 7305676349792728727578) (lf 2483101701)) (node (lf 12953460909) (lf 9371765739143089799212) (lf 12953460909) (lf 12953460909)) (node (lf 1744981) (lf 8412724216084984234060) (lf 1744981) (lf 1744981)) (node (lf 2056315) (lf 1103490773510832196) (lf 2056315) (lf 2056315))) (node (node (lf 14026940553) (lf 126452897759334) (lf 7305793449980110340134) (lf 14026940553)) (node (lf 69823350956091) (lf 1026920777309962294) (lf 69823350956091) (lf 69823350956091)) (node (lf 761941) (lf 1130480481410842632) (lf 761941) (lf 761941)) (node (lf 3227927) (lf 828752500516749320) (lf 3227927) (lf 3227927))) (node (node (lf 6107127827) (lf 7527172385566955733016) (lf 6107127827) (lf 6107127827)) (node (lf 125908377215173) (lf 981894675969933370) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892455) (lf 1130507970007253012) (lf 1892455) (lf 1892455)) (node (lf 3490133) (lf 7231799293808627335180) (lf 3490133) (lf 3490133))) (node (node (lf 10847144912192706764834) (lf 112155286781992) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 59928820162629) (lf 981890278997311552) (lf 59928820162629) (lf 59928820162629)) (node (lf 1958065) (lf 138001058676774) (lf 1958065) (lf 1958065)) (node (lf 900803497418096664) (lf 7674593213570546450452) (lf 900803497418096664) (lf 900803497418096664)))) (node (node (node (lf 13221798021) (lf 1116998270033264704) (lf 7674737332057157451802) (lf 13221798021)) (node (lf 20669825044) (lf 7527172396562072010796) (lf 20669825044) (lf 20669825044)) (node (lf 2023647) (lf 981901274113589332) (lf 2023647) (lf 2023647)) (node (lf 2105565) (lf 1130534361910591562) (lf 2105565) (lf 2105565))) (node (node (lf 14161240211) (lf 981868287690604568) (lf 1071957878195994672) (lf 14161240211)) (node (lf 1581121) (lf 900819988146356278) (lf 1581121) (lf 1581121)) (node (lf 15101321423) (lf 1103486371437723656) (lf 15101321423) (lf 15101321423)) (node (lf 3440941) (lf 8781397851398063046664) (lf 3440941) (lf 3440941))) (node (node (lf 12819095707) (lf 8043735262827291246616) (lf 12819095707) (lf 12819095707)) (node (lf 179227241013314) (lf 1008922871206674490) (lf 179227241013314) (lf 179227241013314)) (node (lf 127008828350631) (lf 1130507970141470742) (lf 127008828350631) (lf 127008828350631)) (node (lf 3391845) (lf 7674584201973245181964) (lf 3391845) (lf 3391845))) (node (node (lf 7181131819) (lf 954873077803057192) (lf 7181131819) (lf 7181131819)) (node (lf 121509793800333) (lf 7822338331533634011208) (lf 121509793800333) (lf 121509793800333)) (node (lf 1007667) (lf 101166479269930) (lf 1007667) (lf 1007667)) (node (lf 112159514787880) (lf 7305793440084505690132) (lf 112159514787880) (lf 112159514787880)))) (node (node (node (lf 900803497552822404) (lf 1144024265575612488) (lf 7453277329477995986980) (lf 900803497552822404)) (node (lf 105015642841239) (lf 9371864818334892130348) (lf 105015642841239) (lf 105015642841239)) (node (lf 2039961) (lf 9372062998708729348180) (lf 2039961) (lf 2039961)) (node (lf 9445881521099734106302) (lf 5682263782215928414216) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 116558232961156) (lf 819738698957897752) (lf 999907981276201030) (lf 116558232961156)) (node (lf 1597507) (lf 8265123229802647207990) (lf 1597507) (lf 1597507)) (node (lf 1585320401457348688) (lf 1103466580496564236) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3440955) (lf 999900281473581064) (lf 3440955) (lf 3440955))) (node (node (lf 11476967587) (lf 9371954879332323426328) (lf 11476967587) (lf 11476967587)) (node (lf 1646791) (lf 125351439925306) (lf 1646791) (lf 1646791)) (node (lf 59930565173291) (lf 138001058578458) (lf 59930565173291) (lf 59930565173291)) (node (lf 3391859) (lf 909828289194442764) (lf 3391859) (lf 3391859))) (node (node (lf 97318390292645) (lf 1008922871206674472) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040714439) (lf 8412697192288196706376) (lf 16040714439) (lf 16040714439)) (node (lf 2056371) (lf 1130507971886301232) (lf 2056371) (lf 2056371)) (node (lf 900814492802809900) (lf 828753600967917590) (lf 900814492802809900) (lf 900814492802809900))))) (node (node (node (node (lf 1335431) (lf 100064887128118) (lf 6272631660065350516762) (lf 1335431)) (node (lf 352295) (lf 1144040757645852712) (lf 352295) (lf 352295)) (node (lf 6107603027) (lf 8043735291414593568844) (lf 6107603027) (lf 6107603027)) (node (lf 17114783927) (lf 138003608961118) (lf 17114783927) (lf 17114783927))) (node (node (lf 1302673) (lf 1035947770123173978) (lf 7231916401692590342182) (lf 1302673)) (node (lf 34638576115755) (lf 9371972904725949218860) (lf 34638576115755) (lf 34638576115755)) (node (lf 9224371956933029609626) (lf 1117015860944126048) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3178761) (lf 7674521149379438624776) (lf 3178761) (lf 3178761))) (node (node (lf 84122774184073) (lf 1116976278525132824) (lf 84122774184073) (lf 84122774184073)) (node (lf 55531042054213) (lf 900825483422728250) (lf 55531042054213) (lf 55531042054213)) (node (lf 59930162274341) (lf 1103464382010146836) (lf 59930162274341) (lf 59930162274341)) (node (lf 3391821) (lf 828743704692031500) (lf 3391821) (lf 3391821))) (node (node (lf 94569074278532) (lf 94565113888808) (lf 94569074278532) (lf 94569074278532)) (node (lf 8043708269824413548682) (lf 9150503900445091135552) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1957999) (lf 1103496268921569316) (lf 1957999) (lf 1957999)) (node (lf 3359103) (lf 8781343814799604269076) (lf 3359103) (lf 3359103)))) (node (node (node (lf 2483200005) (lf 136348770959418) (lf 7231916395095520575514) (lf 2483200005)) (node (lf 1466419) (lf 954857684640153644) (lf 1466419) (lf 1466419)) (node (lf 1531274456545771540) (lf 1026932872340865100) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 1007675) (lf 1103503967650562116) (lf 1007675) (lf 1007675))) (node (node (lf 1543675923) (lf 136348502524010) (lf 8781532975879558823974) (lf 1543675923)) (node (lf 69823216705591) (lf 7822284278442500816950) (lf 69823216705591) (lf 69823216705591)) (node (lf 14832853197) (lf 1130485978969063432) (lf 14832853197) (lf 14832853197)) (node (lf 3490073) (lf 7453223270889304653832) (lf 3490073) (lf 3490073))) (node (node (lf 119857371897994) (lf 8412616101106624823320) (lf 119857371897994) (lf 119857371897994)) (node (lf 125908377182341) (lf 109958276907066) (lf 125908377182341) (lf 125908377182341)) (node (lf 13208400238163494748198) (lf 1103496267847827476) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3440987) (lf 6272586616372495335436) (lf 3440987) (lf 3440987))) (node (node (lf 1035927981061849222) (lf 125351036928040) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 100344827939107644646129676) (lf 8486511185782886891584) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15906513073) (lf 1103490771497566246) (lf 15906513073) (lf 15906513073)) (node (lf 1026904286984699928) (lf 7453250299084138692628) (lf 1026904286984699928) (lf 1026904286984699928)))) (node (node (node (lf 1368199) (lf 954873081225707592) (lf 7231871364596804927524) (lf 1368199)) (node (lf 65425170161687) (lf 8412616112101741101100) (lf 65425170161687) (lf 65425170161687)) (node (lf 2023575) (lf 8486511196778003169364) (lf 2023575) (lf 2023575)) (node (lf 2007229) (lf 1130534363252768862) (lf 2007229) (lf 2007229))) (node (node (lf 5704425491) (lf 83569997578264) (lf 7674737344151785357360) (lf 5704425491)) (node (lf 106115691421873) (lf 8265060179407863906358) (lf 106115691421873) (lf 106115691421873)) (node (lf 140202833862815) (lf 1103490769484300296) (lf 140202833862815) (lf 140202833862815)) (node (lf 3375413) (lf 7674611221371986198536) (lf 3375413) (lf 3375413))) (node (node (lf 14966841503) (lf 954846691000483864) (lf 14966841503) (lf 14966841503)) (node (lf 1646665) (lf 1144030862041055290) (lf 1646665) (lf 1646665)) (node (lf 1892581) (lf 1103496267982045206) (lf 1892581) (lf 1892581)) (node (lf 3539301) (lf 7231871351402665394188) (lf 3539301) (lf 3539301))) (node (node (lf 1417261) (lf 1035937872303685672) (lf 1417261) (lf 1417261)) (node (lf 8707800064226900869260) (lf 8486421118188385828936) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13651140118577370775602) (lf 1103490771766001706) (lf 13651140118577370775602) (lf 13651140118577370775602)) (node (lf 119856096297000) (lf 7674737328758622568468) (lf 119856096297000) (lf 119856096297000)))) (node (node (node (lf 1400971) (lf 1008918476045942860) (lf 891813892295540772) (lf 1400971)) (node (lf 7010591510958326464662) (lf 8486457131592242069548) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16711852185) (lf 9150593986731289870426) (lf 16711852185) (lf 16711852185)) (node (lf 17249067233) (lf 6493920521460625080328) (lf 17249067233) (lf 17249067233))) (node (node (lf 152833727062034) (lf 7822239225953552613400) (lf 1071971072872398928) (lf 152833727062034)) (node (lf 5033746499) (lf 9371927874227233570870) (lf 5033746499) (lf 5033746499)) (node (lf 141302345490641) (lf 1130494775330652172) (lf 141302345490641) (lf 141302345490641)) (node (lf 3350935) (lf 7674701293364533772296) (lf 3350935) (lf 3350935))) (node (node (lf 12013854883) (lf 9371972893730832941080) (lf 12013854883) (lf 12013854883)) (node (lf 1646789) (lf 1144040757645852730) (lf 1646789) (lf 1646789)) (node (lf 109412288176133265261609002) (lf 1130525562596212762) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3375481) (lf 5682272796012252938260) (lf 3375481) (lf 3375481))) (node (node (lf 103915460059277) (lf 1117009263874179112) (lf 103915460059277) (lf 103915460059277)) (node (lf 1513262256791060552) (lf 9371927884122838220872) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 9224480056518695862450) (lf 1130512369932877872) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 1008900883859898412) (lf 7674593214670058078230) (lf 1008900883859898412) (lf 1008900883859898412)))))) (node (node (node (node (node (lf 286725) (lf 1144008872681259052) (lf 855785094336987158) (lf 286725)) (node (lf 130303739076749) (lf 119853881704488) (lf 130303739076749) (lf 130303739076749)) (node (lf 15101206735) (lf 9371954905720602493000) (lf 15101206735) (lf 15101206735)) (node (lf 8523817079) (lf 1103512762401538096) (lf 8523817079) (lf 8523817079))) (node (node (lf 95117487743109) (lf 1117004867103031372) (lf 7305766427282834440228) (lf 95117487743109)) (node (lf 9076653868811560468630) (lf 8412697176895033917484) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51133398278219) (lf 1035947768177016922) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105537) (lf 7453151213295266594824) (lf 2105537) (lf 2105537))) (node (node (lf 10268893331) (lf 819738702179123224) (lf 7674755369545411149892) (lf 10268893331)) (node (lf 15235326147) (lf 9371954895824997842998) (lf 15235326147) (lf 15235326147)) (node (lf 6913040483) (lf 134702523580428) (lf 6913040483) (lf 6913040483)) (node (lf 3547567) (lf 8781532959386884407304) (lf 3547567) (lf 3547567))) (node (node (lf 1351717) (lf 9372062965723380514840) (lf 1351717) (lf 1351717)) (node (lf 14027399305) (lf 8043681241621995257920) (lf 14027399305) (lf 14027399305)) (node (lf 7315742797) (lf 1130496975964553252) (lf 7315742797) (lf 7315742797)) (node (lf 3506553) (lf 7453160227091591118868) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1335443) (lf 109960223064122) (lf 6494001596149522546714) (lf 1335443)) (node (lf 909375) (lf 7527091331768779194412) (lf 909375) (lf 909375)) (node (lf 14295916739) (lf 9150539935839179931724) (lf 14295916739) (lf 14295916739)) (node (lf 25233924214) (lf 1103490773108179006) (lf 25233924214) (lf 25233924214))) (node (node (lf 1695879) (lf 1026943869403299936) (lf 882806693175001126) (lf 1695879)) (node (lf 11585104751532957843482) (lf 1144008871808679980) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6241869909) (lf 1144039658134257764) (lf 6241869909) (lf 6241869909)) (node (lf 3326217) (lf 828747002958528520) (lf 3326217) (lf 3326217))) (node (node (lf 12416393367) (lf 8043645190834743672856) (lf 12416393367) (lf 12416393367)) (node (lf 112713432342723) (lf 1026926274868150330) (lf 112713432342723) (lf 112713432342723)) (node (lf 1603340847750348836) (lf 1103473178103300116) (lf 1603340847750348836) (lf 1603340847750348836)) (node (lf 3244369) (lf 7674512144379207122956) (lf 3244369) (lf 3244369))) (node (node (lf 125355869642884) (lf 954863182198259752) (lf 125355869642884) (lf 125355869642884)) (node (lf 1679437) (lf 8486457142587358347328) (lf 1679437) (lf 1679437)) (node (lf 16040911055) (lf 1130534359360454692) (lf 16040911055) (lf 16040911055)) (node (lf 3539327) (lf 7305649324896429572116) (lf 3539327) (lf 3539327)))) (node (node (node (lf 11074084997) (lf 981890281211904064) (lf 891813891624452122) (lf 11074084997)) (node (lf 12282388643) (lf 1116987273641410604) (lf 12282388643) (lf 12282388643)) (node (lf 14832803989) (lf 9371981929517390020684) (lf 14832803989) (lf 14832803989)) (node (lf 208915397443676) (lf 1130517868967493702) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 10403094675) (lf 774702701744554008) (lf 828759099868315690) (lf 10403094675)) (node (lf 140200686117023) (lf 9150449851752004452406) (lf 140200686117023) (lf 140200686117023)) (node (lf 1826911) (lf 1130494775062216712) (lf 1826911) (lf 1826911)) (node (lf 3178789) (lf 828753600028393480) (lf 3178789) (lf 3178789))) (node (node (lf 761883) (lf 7822338305145354944536) (lf 761883) (lf 761883)) (node (lf 8412670172895966150788) (lf 1008918473160097850) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577847527) (lf 1130494776001740822) (lf 16577847527) (lf 16577847527)) (node (lf 3318163) (lf 7305604284502109274124) (lf 3318163) (lf 3318163))) (node (node (lf 26940786647049) (lf 954868679756480552) (lf 26940786647049) (lf 26940786647049)) (node (lf 121509793849541) (lf 9150611986836148224064) (lf 121509793849541) (lf 121509793849541)) (node (lf 1153052362329948336) (lf 1103503965637296166) (lf 1153052362329948336) (lf 1153052362329948336)) (node (lf 1143997877296545816) (lf 8781442893991406600212) (lf 1143997877296545816) (lf 1143997877296545816)))) (node (node (node (lf 1188972293469052932) (lf 1026930675263766600) (lf 7010528450110397169700) (lf 1188972293469052932)) (node (lf 101717107957927) (lf 7822338316140471222316) (lf 101717107957927) (lf 101717107957927)) (node (lf 2040021) (lf 9150611997831264501844) (lf 2040021) (lf 2040021)) (node (lf 2089087) (lf 6272523563778688778248) (lf 2089087) (lf 2089087))) (node (node (lf 696341) (lf 7527046284777389129752) (lf 936853188446388286) (lf 696341)) (node (lf 141300197695665) (lf 8043735279319965663286) (lf 141300197695665) (lf 141300197695665)) (node (lf 140202699612319) (lf 1130525561388253192) (lf 140202699612319) (lf 140202699612319)) (node (lf 3522869) (lf 7674638242969750470664) (lf 3522869) (lf 3522869))) (node (node (lf 6510092313) (lf 981868288764755992) (lf 6510092313) (lf 6510092313)) (node (lf 1477224663142154308) (lf 1117012562409111610) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 2040037) (lf 1103472078994309146) (lf 2040037) (lf 2040037)) (node (lf 3391851) (lf 828755799320117260) (lf 3391851) (lf 3391851))) (node (node (lf 59926403964941) (lf 981896874993221672) (lf 59926403964941) (lf 59926403964941)) (node (lf 14027448519) (lf 8265096218100487585864) (lf 14027448519) (lf 14027448519)) (node (lf 2007219) (lf 1130525563669954602) (lf 2007219) (lf 2007219)) (node (lf 9329000488) (lf 6272586621870053474326) (lf 9329000488) (lf 9329000488))))) (node (node (node (node (lf 1161964990027153412) (lf 918834388870463542) (lf 1071957876451164182) (lf 1161964990027153412)) (node (lf 8707709976289488486540) (lf 123152416636968) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 123709085556881) (lf 9371972920119112007752) (lf 123709085556881) (lf 123709085556881)) (node (lf 8523800631) (lf 134703329247300) (lf 8523800631) (lf 8523800631))) (node (node (lf 774698310208405636) (lf 1026937272333533268) (lf 8191246171619522560036) (lf 774698310208405636)) (node (lf 136902151184537) (lf 8412724198492798189612) (lf 136902151184537) (lf 136902151184537)) (node (lf 104576584825608357357895706) (lf 1144034160576118874) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3195139) (lf 5682272789415183171592) (lf 3195139) (lf 3195139))) (node (node (lf 6715326495144419672198) (lf 918817891968040984) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 14161633475) (lf 9371972910223507357750) (lf 14161633475) (lf 14161633475)) (node (lf 15369789635) (lf 1103490769752735756) (lf 15369789635) (lf 15369789635)) (node (lf 3211591) (lf 8781650052977196253192) (lf 3211591) (lf 3211591))) (node (node (lf 55528357437477) (lf 900814488306286632) (lf 55528357437477) (lf 55528357437477)) (node (lf 58829979623499) (lf 900825485704495168) (lf 58829979623499) (lf 58829979623499)) (node (lf 7315497005) (lf 138001058660388) (lf 7315497005) (lf 7315497005)) (node (lf 3375485) (lf 6125012668180596998164) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1089541) (lf 119856096297018) (lf 6494019610548032061466) (lf 1089541)) (node (lf 35737416605737) (lf 8412535047308448284716) (lf 35737416605737) (lf 35737416605737)) (node (lf 1728659) (lf 981896876067078220) (lf 1728659) (lf 1728659)) (node (lf 2040055) (lf 1130517868430622782) (lf 2040055) (lf 2040055))) (node (node (lf 11879456909) (lf 1117015862219309152) (lf 999900283486847014) (lf 11879456909)) (node (lf 1564735) (lf 918834384642457654) (lf 1564735) (lf 1564735)) (node (lf 6510321741) (lf 9372063008604333998182) (lf 6510321741) (lf 6510321741)) (node (lf 3326221) (lf 6125057697579801018376) (lf 3326221) (lf 3326221))) (node (node (lf 12416393353) (lf 864774698452910104) (lf 12416393353) (lf 12416393353)) (node (lf 117111747322053) (lf 1144019866924613690) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906676933) (lf 101165002874900) (lf 15906676933) (lf 15906676933)) (node (lf 3391829) (lf 6051207673089068548108) (lf 3391829) (lf 3391829))) (node (node (lf 56628540153895) (lf 100062672109608) (lf 56628540153895) (lf 56628540153895)) (node (lf 42336231399437) (lf 8265123235300205346880) (lf 42336231399437) (lf 42336231399437)) (node (lf 1958125) (lf 1130500274633703462) (lf 1958125) (lf 1958125)) (node (lf 83572212318232) (lf 7231871355800711905300) (lf 83572212318232) (lf 83572212318232)))) (node (node (node (lf 13221601413) (lf 1035933476740448320) (lf 7305793443383040573466) (lf 13221601413)) (node (lf 20669939748) (lf 8043645201829859950636) (lf 20669939748) (lf 20669939748)) (node (lf 1728711) (lf 8265123246295321624660) (lf 1728711) (lf 1728711)) (node (lf 2056381) (lf 1103496271471706186) (lf 2056381) (lf 2056381))) (node (node (lf 12013723795) (lf 900803493189976088) (lf 882806693846089776) (lf 12013723795)) (node (lf 139650863194270) (lf 8043681236124437119030) (lf 139650863194270) (lf 139650863194270)) (node (lf 15101321435) (lf 1130500272620437512) (lf 15101321435) (lf 15101321435)) (node (lf 3408169) (lf 7453232278088559411208) (lf 3408169) (lf 3408169))) (node (node (lf 761877) (lf 918817893981454360) (lf 761877) (lf 761877)) (node (lf 179225227747394) (lf 1117004865827602490) (lf 179225227747394) (lf 179225227747394)) (node (lf 16577781927) (lf 134702523662358) (lf 16577781927) (lf 16577781927)) (node (lf 3490145) (lf 6493992581253686394892) (lf 3490145) (lf 3490145))) (node (node (lf 1400875) (lf 105560230330408) (lf 1400875) (lf 1400875)) (node (lf 114912724033677) (lf 1116998268758081600) (lf 114912724033677) (lf 114912724033677)) (node (lf 974899) (lf 1103478677137915946) (lf 974899) (lf 974899)) (node (lf 9328607272) (lf 936849887495585812) (lf 9328607272) (lf 9328607272)))) (node (node (node (lf 684626317392527492) (lf 109960491778120) (lf 7010555471708161441828) (lf 684626317392527492)) (node (lf 101717107859607) (lf 8486421102795223040044) (lf 101717107859607) (lf 101717107859607)) (node (lf 1843353) (lf 9371981933915436531796) (lf 1843353) (lf 1843353)) (node (lf 14093884496544902398014) (lf 7453115184498247565320) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 954846693886673028) (lf 8412490000317058220056) (lf 936856486981271620) (lf 954846693886673028)) (node (lf 1153027620231151792) (lf 954863183674900534) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1843297) (lf 1130484879725854732) (lf 1843297) (lf 1843297)) (node (lf 3522871) (lf 882806691161735176) (lf 3522871) (lf 3522871))) (node (node (lf 2885984291) (lf 8486511163792654336024) (lf 2885984291) (lf 2885984291)) (node (lf 14027399367) (lf 123152416636986) (lf 14027399367) (lf 14027399367)) (node (lf 136354878750920) (lf 1130496975293464602) (lf 136354878750920) (lf 136354878750920)) (node (lf 3285391) (lf 855785093665898508) (lf 3285391) (lf 3285391))) (node (node (lf 11068532859376786292748) (lf 1117004865827602472) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14966972619) (lf 9150539933640156676168) (lf 14966972619) (lf 14966972619)) (node (lf 2023603) (lf 101166881923120) (lf 2023603) (lf 2023603)) (node (lf 94567328596012) (lf 6272631657866327261206) (lf 94567328596012) (lf 94567328596012))))) (node (node (node (node (lf 1335429) (lf 1008906381418037302) (lf 7674728322658879438870) (lf 1335429)) (node (lf 401447) (lf 1117018059967332392) (lf 401447) (lf 401447)) (node (lf 15101206673) (lf 1117002666804592712) (lf 15101206673) (lf 15101206673)) (node (lf 16712130743) (lf 134704134553680) (lf 16712130743) (lf 16712130743))) (node (node (lf 918828891447050372) (lf 1117009265149542484) (lf 828755801064947750) (lf 918828891447050372)) (node (lf 136351858475160) (lf 8486529189186280128556) (lf 136351858475160) (lf 136351858475160)) (node (lf 122610245001371) (lf 9371972933313251541088) (lf 122610245001371) (lf 122610245001371)) (node (lf 3514795) (lf 828744803935240200) (lf 3514795) (lf 3514795))) (node (node (lf 1677910025) (lf 1026904284635545624) (lf 1677910025) (lf 1677910025)) (node (lf 55530505150531) (lf 1116992771199942710) (lf 55530505150531) (lf 55530505150531)) (node (lf 1035953273856082082) (lf 1103503963892465676) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3457353) (lf 6124985642184786214924) (lf 3457353) (lf 3457353))) (node (node (lf 88255274378863047984037892) (lf 1008900880973791272) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 113813212455107) (lf 8265060184905422045248) (lf 113813212455107) (lf 113813212455107)) (node (lf 15906676941) (lf 1103490771363348516) (lf 15906676941) (lf 15906676941)) (node (lf 3473789) (lf 7231817312605183361044) (lf 3473789) (lf 3473789)))) (node (node (node (lf 4630585349) (lf 126453166161978) (lf 7453250302382673575962) (lf 4630585349)) (node (lf 11879686289) (lf 864785690750566444) (lf 11879686289) (lf 11879686289)) (node (lf 51132995625029) (lf 1008918473831350348) (lf 51132995625029) (lf 51132995625029)) (node (lf 1040507) (lf 1103492972534120516) (lf 1040507) (lf 1040507))) (node (node (lf 14027202705) (lf 126453166194790) (lf 7453367402570055188518) (lf 14027202705)) (node (lf 69823350956087) (lf 100062672142390) (lf 69823350956087) (lf 69823350956087)) (node (lf 761933) (lf 1103463281693196296) (lf 761933) (lf 761933)) (node (lf 3277079) (lf 7010501413119470108680) (lf 3277079) (lf 3277079))) (node (node (lf 6107389979) (lf 7822320290746845429784) (lf 6107389979) (lf 6107389979)) (node (lf 125908377247941) (lf 1008916274136809530) (lf 125908377247941) (lf 125908377247941)) (node (lf 61029808136231) (lf 1103489670777962516) (lf 61029808136231) (lf 61029808136231)) (node (lf 3539285) (lf 7674521151578461880332) (lf 3539285) (lf 3539285))) (node (node (lf 127005875298467) (lf 116553870164008) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535388872717) (lf 9150566950839874437184) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040730801) (lf 1103486373450989606) (lf 16040730801) (lf 16040730801)) (node (lf 918817895927611416) (lf 8781397857995132813332) (lf 918817895927611416) (lf 918817895927611416)))) (node (node (node (lf 7231862348606289805445) (lf 1144019867797536832) (lf 6272640672762163413028) (lf 7231862348606289805445)) (node (lf 1499191) (lf 7822320301741961707564) (lf 1499191) (lf 1499191)) (node (lf 1826967) (lf 9150566961834990714964) (lf 1826967) (lf 1826967)) (node (lf 2105533) (lf 1130525566220091472) (lf 2105533) (lf 2105533))) (node (node (lf 7748434236364146507923) (lf 1008889885857480728) (lf 7305793455477668479024) (lf 7748434236364146507923)) (node (lf 4362592305) (lf 9150485880549023481910) (lf 4362592305) (lf 4362592305)) (node (lf 17114603743) (lf 1130507969201946632) (lf 17114603743) (lf 17114603743)) (node (lf 3457325) (lf 6494019600652427411464) (lf 3457325) (lf 3457325))) (node (node (lf 14966579355) (lf 8265096191712208519192) (lf 14966579355) (lf 14966579355)) (node (lf 113812943986883) (lf 1026937269984591930) (lf 113812943986883) (lf 113812943986883)) (node (lf 131407143297191) (lf 1103489670912180246) (lf 131407143297191) (lf 131407143297191)) (node (lf 3424613) (lf 6272640659568023879692) (lf 3424613) (lf 3424613))) (node (node (lf 11544125578) (lf 981894675969933352) (lf 11544125578) (lf 11544125578)) (node (lf 130305886822541) (lf 8043699260418551283784) (lf 130305886822541) (lf 130305886822541)) (node (lf 811091) (lf 138001058709546) (lf 811091) (lf 811091)) (node (lf 116557292929064) (lf 7453367392674450538516) (lf 116557292929064) (lf 116557292929064)))) (node (node (node (lf 900803498022609030) (lf 954875280248963148) (lf 7674638258362913259556) (lf 900803498022609030)) (node (lf 100617327796375) (lf 8043735273822407524396) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101239497) (lf 8412724223781565628506) (lf 15101239497) (lf 15101239497)) (node (lf 9445881521099733975230) (lf 6051198663690790535176) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 116558434312324) (lf 7084369463003828371480) (lf 1071965575314260038) (lf 116558434312324)) (node (lf 4765294659) (lf 8412697182392592056374) (lf 4765294659) (lf 4765294659)) (node (lf 15101321437) (lf 1130488178260787212) (lf 15101321437) (lf 15101321437)) (node (lf 3473723) (lf 1071957875511640072) (lf 3473723) (lf 3473723))) (node (node (lf 12013838499) (lf 8486529178191163850776) (lf 12013838499) (lf 12013838499)) (node (lf 13490512009) (lf 1117018059967332410) (lf 13490512009) (lf 13490512009)) (node (lf 59930564976683) (lf 1130507970409906202) (lf 59930564976683) (lf 59930564976683)) (node (lf 3424627) (lf 936849886958714892) (lf 3424627) (lf 3424627))) (node (node (lf 103915728511147) (lf 1026937269984591912) (lf 103915728511147) (lf 103915728511147)) (node (lf 16040845519) (lf 8486484168583169130568) (lf 16040845519) (lf 16040845519)) (node (lf 1859795) (lf 1103489672657010736) (lf 1859795) (lf 1859795)) (node (lf 918828891312324652) (lf 7231871356900223533078) (lf 918828891312324652) (lf 918828891312324652))))) (node (node (node (node (lf 1597575) (lf 1116992772475125814) (lf 6493992588950267789338) (lf 1597575)) (node (lf 516139) (lf 136347495776296) (lf 516139) (lf 516139)) (node (lf 6107586579) (lf 8265096220299510841420) (lf 6107586579) (lf 6107586579)) (node (lf 2023655) (lf 134706147819630) (lf 2023655) (lf 2023655))) (node (node (lf 1695889) (lf 1035947770391609434) (lf 7305703377987562766374) (lf 1695889)) (node (lf 34638576050203) (lf 1035922479409578028) (lf 34638576050203) (lf 34638576050203)) (node (lf 9224362949183415074970) (lf 1144037459111002208) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3211529) (lf 8191029983444245594120) (lf 3211529) (lf 3211529))) (node (node (lf 101715094462613) (lf 1143997876692008984) (lf 101715094462613) (lf 101715094462613)) (node (lf 55531042086981) (lf 918839882200645690) (lf 55531042086981) (lf 55531042086981)) (node (lf 1603340847750594628) (lf 1130485979774369812) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3457357) (lf 7010429357724455305228) (lf 3457357) (lf 3457357))) (node (node (lf 125355869642914) (lf 1116987273641295912) (lf 125355869642914) (lf 125355869642914)) (node (lf 927853687049044106) (lf 9371864829330008408128) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 69826438324327) (lf 1130517866685792292) (lf 69826438324327) (lf 69826438324327)) (node (lf 3383707) (lf 6125057704176870785044) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4630683653) (lf 139647305891898) (lf 7305703371390492999706) (lf 4630683653)) (node (lf 450611) (lf 981879282807029804) (lf 450611) (lf 450611)) (node (lf 12544200348022960848916) (lf 9150611993433217990732) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 2089211) (lf 1130525565414785092) (lf 2089211) (lf 2089211))) (node (node (lf 5570207763) (lf 136348770959466) (lf 7674737338654227218470) (lf 5570207763)) (node (lf 8523341883) (lf 8265006136212335362102) (lf 8523341883) (lf 8523341883)) (node (lf 15101305045) (lf 1130488177992351752) (lf 15101305045) (lf 15101305045)) (node (lf 3490077) (lf 7674584199774221926408) (lf 3490077) (lf 3490077))) (node (node (lf 119857170497674) (lf 8486403077401597247512) (lf 119857170497674) (lf 119857170497674)) (node (lf 8412670172896167502018) (lf 1117002666804314170) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 13208400242012120989734) (lf 1130488178931875862) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3473755) (lf 6493947545257412608012) (lf 3473755) (lf 3473755))) (node (node (lf 126456052375686) (lf 7114014760) (lf 126456052375686) (lf 126456052375686)) (node (lf 100344827939109294114897932) (lf 1008911876761583680) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 2105553) (lf 1130512369261789222) (lf 2105553) (lf 2105553)) (node (lf 1035911486239457304) (lf 7231916391796985692180) (lf 1035911486239457304) (lf 1035911486239457304)))) (node (node (node (lf 1630343) (lf 954873081494143048) (lf 7305658340891777351716) (lf 1630343)) (node (lf 11437512784544503578662) (lf 8486403088396713525292) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14967005335) (lf 1008922871877861460) (lf 14967005335) (lf 14967005335)) (node (lf 1941725) (lf 5460866824533992112136) (lf 1941725) (lf 1941725))) (node (node (lf 204821) (lf 1116976278524985368) (lf 7674755358550294872112) (lf 204821)) (node (lf 106115691389105) (lf 8412634131997808754742) (lf 106115691389105) (lf 106115691389105)) (node (lf 14967070927) (lf 1130512367248523272) (lf 14967070927) (lf 14967070927)) (node (lf 3391797) (lf 828759097586614280) (lf 3391797) (lf 3391797))) (node (node (lf 999903581552459926) (lf 9150539907251877609496) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 44535120453701) (lf 1008926169741606970) (lf 44535120453701) (lf 44535120453701)) (node (lf 16711999717) (lf 1130517865746268182) (lf 16711999717) (lf 16711999717)) (node (lf 3408231) (lf 7305658327697637818380) (lf 3408231) (lf 3408231))) (node (node (lf 26941055131685) (lf 109958276907048) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707854109071898132620) (lf 918844282260521032) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2023669) (lf 1130512369530224682) (lf 2023669) (lf 2023669)) (node (lf 123154362794024) (lf 8781541973183208931348) (lf 123154362794024) (lf 123154362794024)))) (node (node (node (lf 1663115) (lf 1026932874287022156) (lf 909828290805055524) (lf 1663115)) (node (lf 9076653869361651925158) (lf 954857686116761644) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101141145) (lf 9371954915616207143002) (lf 15101141145) (lf 15101141145)) (node (lf 17249067201) (lf 828743704423596040) (lf 17249067201) (lf 17249067201))) (node (node (lf 152835740336151) (lf 8043600154838469885976) (lf 7305793463174249873470) (lf 152835740336151)) (node (lf 5570617411) (lf 8412724203990356328502) (lf 5570617411) (lf 5570617411)) (node (lf 15101305041) (lf 1103475376589717516) (lf 15101305041) (lf 15101305041)) (node (lf 3375425) (lf 8191210127429340741640) (lf 3375425) (lf 3375425))) (node (node (lf 15235080355) (lf 1035911484293300248) (lf 15235080355) (lf 15235080355)) (node (lf 13490495625) (lf 136347495776314) (lf 13490495625) (lf 13490495625)) (node (lf 109412288176133265261412394) (lf 1130534358689366042) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3408249) (lf 6051207677487115059220) (lf 3408249) (lf 3408249))) (node (node (lf 103915728511141) (lf 1144030862041055272) (lf 103915728511141) (lf 103915728511141)) (node (lf 184723389907016) (lf 8412724213885960978504) (lf 184723389907016) (lf 184723389907016)) (node (lf 2040053) (lf 1130514568956166192) (lf 2040053) (lf 2040053)) (node (lf 1035922481355735084) (lf 7453250300183650320406) (lf 1035922481355735084) (lf 1035922481355735084)))))) (node (node (node (node (node (lf 548869) (lf 100064886734902) (lf 882806692101259286) (lf 548869)) (node (lf 6936768500368374268044) (lf 1117012562409111592) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 123709085556937) (lf 8486529204579442917448) (lf 123709085556937) (lf 123709085556937)) (node (lf 8121147495) (lf 1130534360165761072) (lf 8121147495) (lf 8121147495))) (node (node (lf 112709673787525) (lf 1144026464867303500) (lf 7305793448880598712356) (lf 112709673787525)) (node (lf 106115288719513) (lf 8486484153190006341676) (lf 106115288719513) (lf 106115288719513)) (node (lf 52232909840411) (lf 9150621008329054142554) (lf 52232909840411) (lf 52232909840411)) (node (lf 17248821441) (lf 7674512142180183867400) (lf 17248821441) (lf 17248821441))) (node (node (lf 12282175639) (lf 9371765728147973521432) (lf 12282175639) (lf 12282175639)) (node (lf 13624729795) (lf 8486529194683838267446) (lf 13624729795) (lf 13624729795)) (node (lf 7181475939) (lf 138001058463756) (lf 7181475939) (lf 7181475939)) (node (lf 3195205) (lf 8781541966586139164680) (lf 3195205) (lf 3195205))) (node (node (lf 2751766563) (lf 819749693805658152) (lf 2751766563) (lf 2751766563)) (node (lf 1646729) (lf 8265042170506912530496) (lf 1646729) (lf 1646729)) (node (lf 7315742765) (lf 1103478676735262756) (lf 7315742765) (lf 7315742765)) (node (lf 3539321) (lf 7674521155976508391444) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1597587) (lf 109960491499578) (lf 828753601236353050) (lf 1597587)) (node (lf 1450033) (lf 7822239236948668891180) (lf 1450033) (lf 1450033)) (node (lf 14295916691) (lf 9371900864724097204300) (lf 14295916691) (lf 14295916691)) (node (lf 25233924214) (lf 1130512370872401982) (lf 25233924214) (lf 25233924214))) (node (node (lf 1695903) (lf 1035951068658057312) (lf 891813892429758502) (lf 1695903)) (node (lf 11585104749883086422042) (lf 9372062976718496792620) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6241869901) (lf 9372063007504822370404) (lf 6241869901) (lf 6241869901)) (node (lf 3178765) (lf 7231817306008113594376) (lf 3178765) (lf 3178765))) (node (node (lf 101715094446217) (lf 8265006119719660945432) (lf 101715094446217) (lf 101715094446217)) (node (lf 117111747289283) (lf 1035933474257109050) (lf 117111747289283) (lf 117111747289283)) (node (lf 15369789637) (lf 1130494775867523092) (lf 15369789637) (lf 15369789637)) (node (lf 3342673) (lf 8191020978444014092300) (lf 3342673) (lf 3342673))) (node (node (lf 1368103) (lf 981884780365135912) (lf 1368103) (lf 1368103)) (node (lf 44535388921925) (lf 954868681233039424) (lf 44535388921925) (lf 44535388921925)) (node (lf 17114718415) (lf 1103475378334548006) (lf 17114718415) (lf 17114718415)) (node (lf 83571943735320) (lf 7453223277486374420500) (lf 83571943735320) (lf 83571943735320)))) (node (node (node (lf 13221568645) (lf 1008911878976176192) (lf 909828290133966874) (lf 13221568645)) (node (lf 12282388627) (lf 1144008871808286764) (lf 12282388627) (lf 12282388627)) (node (lf 14295802005) (lf 1117004865827848268) (lf 14295802005) (lf 14295802005)) (node (lf 2105595) (lf 1130525565549002822) (lf 2105595) (lf 2105595))) (node (node (lf 12013707411) (lf 819738698689347608) (lf 7453277332776530870314) (lf 12013707411)) (node (lf 140200551833759) (lf 9371810780636921724982) (lf 140200551833759) (lf 140200551833759)) (node (lf 69825498701915) (lf 1103475376321282056) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195173) (lf 7010510420318724866056) (lf 3195173) (lf 3195173))) (node (node (lf 1812111373) (lf 8265060162915189489688) (lf 1812111373) (lf 1812111373)) (node (lf 8412670172896167501956) (lf 1026932871938015290) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 16040911047) (lf 1103475377260806166) (lf 16040911047) (lf 16040911047)) (node (lf 3342687) (lf 7674539165976971395084) (lf 3342687) (lf 3342687))) (node (node (lf 1333091880732508196) (lf 981890277923356712) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 112713566560397) (lf 9371972915721065496640) (lf 112713566560397) (lf 112713566560397)) (node (lf 1007735) (lf 1130525563401519142) (lf 1007735) (lf 1007735)) (node (lf 94567328481320) (lf 855785094202769428) (lf 94567328481320) (lf 94567328481320)))) (node (node (node (lf 1188989885655097348) (lf 1026930675532202056) (lf 7231889378995314442276) (lf 1188989885655097348)) (node (lf 101717107957911) (lf 8043699245025388494892) (lf 101717107957911) (lf 101717107957911)) (node (lf 1745049) (lf 9371972926716181774420) (lf 1745049) (lf 1745049)) (node (lf 69826438225983) (lf 6493884492663606050824) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 117108257235091) (lf 7822194189957278826520) (lf 999903583229689918) (lf 117108257235091)) (node (lf 869299194305118384) (lf 8265096208204882935862) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 17114587343) (lf 1103512759717183496) (lf 17114587343) (lf 17114587343)) (node (lf 3359031) (lf 8191147077034557440008) (lf 3359031) (lf 3359031))) (node (node (lf 158336117375000) (lf 9150566928849641881624) (lf 158336117375000) (lf 158336117375000)) (node (lf 114912455614661) (lf 1144034160575987770) (lf 114912455614661) (lf 114912455614661)) (node (lf 1876169) (lf 1130493676758532122) (lf 1876169) (lf 1876169)) (node (lf 3441003) (lf 7453250294686092181516) (lf 3441003) (lf 3441003))) (node (node (lf 26941055082509) (lf 1008918473160097832) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966989007) (lf 8412670170690432434248) (lf 14966989007) (lf 14966989007)) (node (lf 2056439) (lf 1103512761998884906) (lf 2056439) (lf 2056439)) (node (lf 136348502523944) (lf 828747003898052630) (lf 136348502523944) (lf 136348502523944))))) (node (node (node (node (lf 1106053) (lf 954863185621057590) (lf 7305766419586253045782) (lf 1106053)) (node (lf 8707709974640019669132) (lf 1117015860944044072) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027432081) (lf 1035937872572366920) (lf 14027432081) (lf 14027432081)) (node (lf 7986798647) (lf 134703463465030) (lf 7986798647) (lf 7986798647))) (node (node (lf 918813498284261508) (lf 1035944471588290644) (lf 8781541981979301953572) (lf 918813498284261508)) (node (lf 105565532897432) (lf 8486511174787770613804) (lf 105565532897432) (lf 105565532897432)) (node (lf 104576584816600607743361050) (lf 9372063002007264231514) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3260675) (lf 6051207670890045292552) (lf 3260675) (lf 3260675))) (node (node (lf 1253401) (lf 954846689523875864) (lf 1253401) (lf 1253401)) (node (lf 15235375299) (lf 1035927976967716918) (lf 15235375299) (lf 15235375299)) (node (lf 15369789603) (lf 1103492968776024076) (lf 15369789603) (lf 15369789603)) (node (lf 3227975) (lf 5534689831825006821388) (lf 3227975) (lf 3227975))) (node (node (lf 2751766533) (lf 918828887084204072) (lf 2751766533) (lf 2751766533)) (node (lf 1486237360156401730) (lf 9150485886046581620800) (lf 1486237360156401730) (lf 1486237360156401730)) (node (lf 1941733) (lf 1103486373316771876) (lf 1941733) (lf 1941733)) (node (lf 3391869) (lf 6272586620770541846548) (lf 3391869) (lf 3391869)))) (node (node (node (lf 872488965) (lf 123154362794042) (lf 828755800259641370) (lf 872488965)) (node (lf 1369129474381414440) (lf 819749697295401004) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 14698569923) (lf 9150566957436944203852) (lf 14698569923) (lf 14698569923)) (node (lf 17249018041) (lf 1130525565012131902) (lf 17249018041) (lf 17249018041))) (node (node (lf 14026940557) (lf 125353654567012) (lf 1071957877524906022) (lf 14026940557)) (node (lf 35738356244535) (lf 954863182198292534) (lf 35738356244535) (lf 35738356244535)) (node (lf 794717) (lf 1144050653250650218) (lf 794717) (lf 794717)) (node (lf 3162391) (lf 6272631650169745866760) (lf 3162391) (lf 3162391))) (node (node (lf 828746454143238280) (lf 9150449835259330035736) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 125907840344261) (lf 918844280247222330) (lf 125907840344261) (lf 125907840344261)) (node (lf 15369543845) (lf 138001058529300) (lf 15369543845) (lf 15369543845)) (node (lf 3424597) (lf 6124994649384040972300) (lf 3424597) (lf 3424597))) (node (node (lf 6912532515) (lf 105557411708968) (lf 6912532515) (lf 6912532515)) (node (lf 59928551710733) (lf 8412697187890150195264) (lf 59928551710733) (lf 59928551710733)) (node (lf 2105583) (lf 134702523793446) (lf 2105583) (lf 2105583)) (node (lf 864774700399067160) (lf 7305658332095684329492) (lf 864774700399067160) (lf 864774700399067160)))) (node (node (node (lf 11074183301) (lf 105562445267008) (lf 7674728324857902694426) (lf 11074183301)) (node (lf 20669939732) (lf 8412580083304722071596) (lf 20669939732) (lf 20669939732)) (node (lf 1728663) (lf 8412697198885266473044) (lf 1728663) (lf 1728663)) (node (lf 2105589) (lf 1130517869235929162) (lf 2105589) (lf 2105589))) (node (node (lf 14161207443) (lf 918817891967893528) (lf 891813893100847152) (lf 14161207443)) (node (lf 1144019871287656606) (lf 8265042165009354391606) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 140202833862875) (lf 134702523547656) (lf 140202833862875) (lf 140202833862875)) (node (lf 3457321) (lf 7674593206973476683784) (lf 3457321) (lf 3457321))) (node (node (lf 1279072873453092876) (lf 9150503878454858579992) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 1468229558448218178) (lf 1144026463994478650) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 15503777959) (lf 138001058545686) (lf 15503777959) (lf 15503777959)) (node (lf 3514795) (lf 7010501415318493364236) (lf 3514795) (lf 3514795))) (node (node (lf 32438613270563) (lf 1116998268757737512) (lf 32438613270563) (lf 32438613270563)) (node (lf 121510062301325) (lf 1144019866924957760) (lf 121510062301325) (lf 121510062301325)) (node (lf 1007715) (lf 1130500274902138922) (lf 1007715) (lf 1007715)) (node (lf 105562176487464) (lf 999900282278887444) (lf 105562176487464) (lf 105562176487464)))) (node (node (node (lf 7379382255801213173892) (lf 1117002667811340360) (lf 7231916400593078714404) (lf 7379382255801213173892)) (node (lf 135802102669479) (lf 918828889097732140) (lf 135802102669479) (lf 135802102669479)) (node (lf 2040009) (lf 1117009263874359380) (lf 2040009) (lf 2040009)) (node (lf 140203773386943) (lf 7674476113383164837896) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 116558434312338) (lf 774702705905336344) (lf 909835988728627270) (lf 116558434312338)) (node (lf 1153027620231119024) (lf 9150539923744552026166) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 6510338129) (lf 1103464381473275916) (lf 6510338129) (lf 6510338129)) (node (lf 3359035) (lf 891813890416492552) (lf 3359035) (lf 3359035))) (node (node (lf 2886000675) (lf 1008889886529028120) (lf 2886000675) (lf 2886000675)) (node (lf 14027399367) (lf 1117015860944044090) (lf 14027399367) (lf 14027399367)) (node (lf 61030211084331) (lf 1130500273828397082) (lf 61030211084331) (lf 61030211084331)) (node (lf 3482023) (lf 882806691430170636) (lf 3482023) (lf 3482023))) (node (node (lf 11068532857727317475340) (lf 1144026463994478632) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 16040714443) (lf 9371900862525073948744) (lf 16040714443) (lf 16040714443)) (node (lf 2056419) (lf 138001058758704) (lf 2056419) (lf 2056419)) (node (lf 864785695783780396) (lf 7674584207470803320854) (lf 864785695783780396) (lf 864785695783780396))))) (node (node (node (node (lf 1597573) (lf 1035927978913873974) (lf 8191246163922941165590) (lf 1597573)) (node (lf 516145) (lf 1144039658134208552) (lf 516145) (lf 516145)) (node (lf 8265082710607389065360) (lf 1144024264971468872) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 17114783975) (lf 138002669437008) (lf 17114783975) (lf 17114783975))) (node (node (lf 1187979) (lf 1144030862913814612) (lf 7453250308979743342630) (lf 1187979)) (node (lf 1116998273120780440) (lf 1026915280154820652) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 9224371956933029675210) (lf 1035951066711900256) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3547567) (lf 7231799291609604079624) (lf 3547567) (lf 3547567))) (node (node (lf 1677893641) (lf 1035911484024504344) (lf 1677893641) (lf 1677893641)) (node (lf 46734412161093) (lf 1144014369366818870) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876069) (lf 1103512759985618956) (lf 1876069) (lf 1876069)) (node (lf 3162443) (lf 6272559594774731063308) (lf 3162443) (lf 3162443))) (node (node (lf 125905692565667) (lf 1026915279751708712) (lf 125905692565667) (lf 125905692565667)) (node (lf 120410416455883) (lf 8412634137495366893632) (lf 120410416455883) (lf 120410416455883)) (node (lf 15906676909) (lf 1130512369127571492) (lf 15906676909) (lf 15906676909)) (node (lf 3506557) (lf 7305604288900155785236) (lf 3506557) (lf 3506557)))) (node (node (node (lf 2483134469) (lf 9060565050) (lf 7674611231267590848538) (lf 2483134469)) (node (lf 12953460881) (lf 900814488306401324) (lf 12953460881) (lf 12953460881)) (node (lf 46734814781461) (lf 9150593979034708475980) (lf 46734814781461) (lf 46734814781461)) (node (lf 1007723) (lf 1103496271069052996) (lf 1007723) (lf 1007723))) (node (node (lf 936845489248239752) (lf 1117019160485757030) (lf 7674728331454972461094) (lf 936845489248239752)) (node (lf 8523358271) (lf 1116992771199549494) (lf 8523358271) (lf 8523358271)) (node (lf 15101305051) (lf 1130484879457419272) (lf 15101305051) (lf 15101305051)) (node (lf 3293463) (lf 7231862342004387381256) (lf 3293463) (lf 3293463))) (node (node (lf 120407194820755) (lf 8043681219631762702360) (lf 120407194820755) (lf 120407194820755)) (node (lf 117111747289221) (lf 1026930672914726970) (lf 117111747289221) (lf 117111747289221)) (node (lf 13208400242012121219142) (lf 1103490770289606676) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3359067) (lf 6051225687487578062860) (lf 3359067) (lf 3359067))) (node (node (lf 100066766635142) (lf 119852807700520) (lf 100066766635142) (lf 100066766635142)) (node (lf 100344827939109294114947140) (lf 9371927879724791709760) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1941713) (lf 1130507971215212582) (lf 1941713) (lf 1941713)) (node (lf 954846692946640920) (lf 6494019607249497178132) (lf 954846692946640920) (lf 954846692946640920)))) (node (node (node (lf 1122439) (lf 918844284206678088) (lf 828753601907441700) (lf 1122439)) (node (lf 34638307680279) (lf 8043681230626878980140) (lf 34638307680279) (lf 34638307680279)) (node (lf 2023623) (lf 9371927890719907987540) (lf 2023623) (lf 2023623)) (node (lf 2007277) (lf 1103512764549021776) (lf 2007277) (lf 2007277))) (node (node (lf 1220629) (lf 1026904284635398168) (lf 7453367408067613327408) (lf 1220629)) (node (lf 175926223028272) (lf 9371846809433940754486) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101321375) (lf 1103489669972656136) (lf 15101321375) (lf 15101321375)) (node (lf 3522861) (lf 828755799051681800) (lf 3522861) (lf 3522861))) (node (node (lf 12819095703) (lf 8412670144302153367576) (lf 12819095703) (lf 12819095703)) (node (lf 15503843527) (lf 116555346772026) (lf 15503843527) (lf 15503843527)) (node (lf 135805189808295) (lf 1103490770423824406) (lf 135805189808295) (lf 135805189808295)) (node (lf 3457381) (lf 6494001588452941152268) (lf 3457381) (lf 3457381))) (node (node (lf 94569476931722) (lf 1008916274136809512) (lf 94569476931722) (lf 94569476931722)) (node (lf 8707854109071898132676) (lf 8265060189303468556360) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 811059) (lf 1130507971483648042) (lf 811059) (lf 811059)) (node (lf 116557561364520) (lf 7674728321559367811092) (lf 116557561364520) (lf 116557561364520)))) (node (node (node (lf 1155211) (lf 954875280517398604) (lf 855785095276511268) (lf 1155211)) (node (lf 105015642742935) (lf 8265096202707324796972) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101239449) (lf 8486511200076538052698) (lf 15101239449) (lf 15101239449)) (node (lf 17249067257) (lf 6124985639985762959368) (lf 17249067257) (lf 17249067257))) (node (node (lf 1237015) (lf 7379517368183718068248) (lf 936859785516154954) (lf 1237015)) (node (lf 5033730115) (lf 981884781439172662) (lf 5033730115) (lf 5033730115)) (node (lf 123710025212113) (lf 1103472078054785036) (lf 123710025212113) (lf 123710025212113)) (node (lf 3506491) (lf 7231979435594699227144) (lf 3506491) (lf 3506491))) (node (node (lf 15235063971) (lf 1026904285038542872) (lf 15235063971) (lf 15235063971)) (node (lf 13490512009) (lf 1144039658134208570) (lf 13490512009) (lf 13490512009)) (node (lf 61030076604459) (lf 1103490770692259866) (lf 61030076604459) (lf 61030076604459)) (node (lf 3473779) (lf 7305793435686459179020) (lf 3473779) (lf 3473779))) (node (node (lf 97318390292621) (lf 1035944469373550632) (lf 97318390292621) (lf 97318390292621)) (node (lf 1712209) (lf 981894677043822664) (lf 1712209) (lf 1712209)) (node (lf 1859763) (lf 1130511270421233712) (lf 1859763) (lf 1859763)) (node (lf 954857688331354156) (lf 7305658333195195957270) (lf 954857688331354156) (lf 954857688331354156))))) (node (node (node (node (lf 1204363) (lf 1144014370239397942) (lf 7305649328194964455450) (lf 1204363)) (node (lf 909355) (lf 139646433312808) (lf 909355) (lf 909355)) (node (lf 12470404363979179180050) (lf 8412670172889455689804) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 16577781943) (lf 138004682702958) (lf 16577781943) (lf 16577781943))) (node (node (lf 1302667) (lf 119856096428122) (lf 7453277330577507614758) (lf 1302667)) (node (lf 32439015923739) (lf 9150620983040286703660) (lf 32439015923739) (lf 32439015923739)) (node (lf 9224371956382669815962) (lf 9372063005305799114848) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3227913) (lf 8781325793804024987656) (lf 3227913) (lf 3227913))) (node (node (lf 10268893333) (lf 7379562404179991855128) (lf 10268893333) (lf 10268893333)) (node (lf 55530505150469) (lf 954868679756480570) (lf 55530505150469) (lf 55530505150469)) (node (lf 1603340847750594596) (lf 1103466581033435156) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 3490125) (lf 7231790286609372577804) (lf 3490125) (lf 3490125))) (node (node (lf 1026915284114751620) (lf 1144008871808172072) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 981897982156300426) (lf 8043735284817523802176) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 7449960551) (lf 1103503965503078436) (lf 7449960551) (lf 7449960551)) (node (lf 3408255) (lf 6272631656766815633428) (lf 3408255) (lf 3408255)))) (node (node (node (lf 4630814725) (lf 900825487650652224) (lf 7453277323980437848090) (lf 4630814725)) (node (lf 483379) (lf 1008900880973905964) (lf 483379) (lf 483379)) (node (lf 1531274456545656852) (lf 9371972922318135263308) (lf 1531274456545656852) (lf 1531274456545656852)) (node (lf 2056411) (lf 1103512763743715396) (lf 2056411) (lf 2056411))) (node (node (lf 1812127763) (lf 139647037456490) (lf 8191246172719034187814) (lf 1812127763)) (node (lf 8523341879) (lf 8412580088802280210486) (lf 8523341879) (lf 8523341879)) (node (lf 15101305037) (lf 1103472077786349576) (lf 15101305037) (lf 15101305037)) (node (lf 3522845) (lf 8781388844198808289288) (lf 3522845) (lf 3522845))) (node (node (lf 981871590588432522) (lf 900803495471939608) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 7822338331541218279556) (lf 1144024264971190330) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040911075) (lf 1103472078725873686) (lf 16040911075) (lf 16040911075)) (node (lf 3490139) (lf 828747003226963980) (lf 3490139) (lf 3490139))) (node (node (lf 26940786663461) (lf 136347495383080) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912724082885) (lf 9150593972437638709312) (lf 114912724082885) (lf 114912724082885)) (node (lf 2105521) (lf 1130514568285077542) (lf 2105521) (lf 2105521)) (node (lf 83571944275992) (lf 7305703368091958116372) (lf 83571944275992) (lf 83571944275992)))) (node (node (node (lf 1122313) (lf 981894678989979720) (lf 7674593222366639472676) (lf 1122313)) (node (lf 11437512784544503578646) (lf 900814490588217388) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1108007568218308758) (lf 9150593983432754987092) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 1941693) (lf 5682227753418909384712) (lf 1941693) (lf 1941693))) (node (node (lf 5704458261) (lf 1143997876691861528) (lf 882809992917844030) (lf 5704458261)) (node (lf 141300197744825) (lf 918834386655871030) (lf 141300197744825) (lf 141300197744825)) (node (lf 17114587355) (lf 1130514566271811592) (lf 17114587355) (lf 17114587355)) (node (lf 3424565) (lf 7010555456314998652936) (lf 3424565) (lf 3424565))) (node (node (lf 532505) (lf 9371900836136794882072) (lf 532505) (lf 532505)) (node (lf 40136939708425) (lf 1026940568519524410) (lf 40136939708425) (lf 40136939708425)) (node (lf 15504023753) (lf 1130525562327777302) (lf 15504023753) (lf 15504023753)) (node (lf 3424615) (lf 7453232280287582666764) (lf 3424615) (lf 3424615))) (node (node (lf 26941055131661) (lf 1117002666804314152) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854107422429315212) (lf 9150503904843137646664) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056437) (lf 1130514568553513002) (lf 2056437) (lf 2056437)) (node (lf 125353654517800) (lf 7674755343157132083220) (lf 125353654517800) (lf 125353654517800)))) (node (node (node (lf 1155085) (lf 1026932874555457612) (lf 936849888569327652) (lf 1155085)) (node (lf 9076653869361651925142) (lf 9150539918246993887276) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16711950489) (lf 1026940568922259546) (lf 16711950489) (lf 16711950489)) (node (lf 2105593) (lf 7010429355525432049672) (lf 2105593) (lf 2105593))) (node (node (lf 152835740327954) (lf 8264961083723387158552) (lf 7674728344649111994430) (lf 152835740327954)) (node (lf 13356277955) (lf 8486511180285328752694) (lf 13356277955) (lf 13356277955)) (node (lf 17248821457) (lf 1130496974353940492) (lf 17248821457) (lf 17248821457)) (node (lf 3408193) (lf 7453367386077380771848) (lf 3408193) (lf 3408193))) (node (node (lf 12013887651) (lf 9150620972045170425880) (lf 12013887651) (lf 12013887651)) (node (lf 13490495625) (lf 139646433312826) (lf 13490495625) (lf 13490495625)) (node (lf 109412288167125515646877738) (lf 1103473179177041956) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3424633) (lf 6493929535256949604372) (lf 3424633) (lf 3424633))) (node (node (lf 97318390243469) (lf 1008926169741606952) (lf 97318390243469) (lf 97318390243469)) (node (lf 184724396580940) (lf 8486511190180933402696) (lf 184724396580940) (lf 184724396580940)) (node (lf 2007269) (lf 1103496269726875696) (lf 2007269) (lf 2007269)) (node (lf 1035922481624170540) (lf 7674611229068567592982) (lf 1035922481624170540) (lf 1035922481624170540)))))) (node (node (node (node (node (lf 286739) (lf 864791193341919286) (lf 891813891356016662) (lf 286739)) (node (lf 8707709976289488486564) (lf 1144034160575987752) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14027432137) (lf 1026930673317609544) (lf 14027432137) (lf 14027432137)) (node (lf 8121147447) (lf 134702926594110) (lf 8121147447) (lf 8121147447))) (node (node (lf 112711552868493) (lf 981901276328181844) (lf 7674728330355460833316) (lf 112711552868493)) (node (lf 136902151184567) (lf 981879283881033772) (lf 136902151184567) (lf 136902151184567)) (node (lf 104576584825608357357961290) (lf 9371981937213971415130) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3162371) (lf 8191020976244990836744) (lf 3162371) (lf 3162371))) (node (node (lf 12282159251) (lf 864774695634288664) (lf 12282159251) (lf 12282159251)) (node (lf 14161600707) (lf 1026920777712959542) (lf 14161600707) (lf 14161600707)) (node (lf 7181492323) (lf 1130507969470382092) (lf 7181492323) (lf 7181492323)) (node (lf 3227973) (lf 7674755336560062316552) (lf 3227973) (lf 3227973))) (node (node (lf 6778298403) (lf 94561892663336) (lf 6778298403) (lf 6778298403)) (node (lf 1663051) (lf 8412616123096857378880) (lf 1663051) (lf 1663051)) (node (lf 7315693645) (lf 1130500274499485732) (lf 7315693645) (lf 7315693645)) (node (lf 3187075) (lf 8191029990041315360788) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597603) (lf 112159514787898) (lf 7305658335394219212826) (lf 1597603)) (node (lf 3288703017) (lf 8043600165833586163756) (lf 3288703017) (lf 3288703017)) (node (lf 1794259) (lf 8265123241897275113548) (lf 1794259) (lf 1794259)) (node (lf 25233924214) (lf 1130514569895690302) (lf 25233924214) (lf 25233924214))) (node (node (lf 927828394321723526) (lf 123154631311456) (lf 909828290939273254) (lf 927828394321723526)) (node (lf 12953559213) (lf 864791188308705334) (lf 12953559213) (lf 12953559213)) (node (lf 761947) (lf 1117019159479009382) (lf 761947) (lf 761947)) (node (lf 3195149) (lf 7305604282303086018568) (lf 3195149) (lf 3195149))) (node (node (lf 10268876937) (lf 8412580072309605793816) (lf 10268876937) (lf 10268876937)) (node (lf 125907840311491) (lf 105560230330426) (lf 125907840311491) (lf 125907840311491)) (node (lf 15369789605) (lf 1103475377126588436) (lf 15369789605) (lf 15369789605)) (node (lf 3277139) (lf 8781316788803793485836) (lf 3277139) (lf 3277139))) (node (node (lf 3691323431) (lf 1026920777309929512) (lf 3691323431) (lf 3691323431)) (node (lf 44535388921869) (lf 9150539929242110165056) (lf 44535388921869) (lf 44535388921869)) (node (lf 140203773452495) (lf 1130496976098770982) (lf 140203773452495) (lf 140203773452495)) (node (lf 819738704125280280) (lf 6494001592850987663380) (lf 819738704125280280) (lf 819738704125280280)))) (node (node (node (lf 10000375941) (lf 1026926277217255488) (lf 936849887898239002) (lf 10000375941)) (node (lf 100067571941522) (lf 7527136367765052981292) (lf 100067571941522) (lf 100067571941522)) (node (lf 9003002017000365523092) (lf 1144026463994724428) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056429) (lf 1103512763877933126) (lf 2056429) (lf 2056429))) (node (node (lf 14161191059) (lf 83566776352792) (lf 909828291207708714) (lf 14161191059)) (node (lf 105565935550622) (lf 7527172402059630149686) (lf 105565935550622) (lf 105565935550622)) (node (lf 192420978090074) (lf 1130496974085505032) (lf 192420978090074) (lf 192420978090074)) (node (lf 3260711) (lf 7231871349203642138632) (lf 3260711) (lf 3260711))) (node (node (lf 6241345549) (lf 8412634115505134338072) (lf 6241345549) (lf 6241345549)) (node (lf 1630279) (lf 1035940071326974010) (lf 1630279) (lf 1630279)) (node (lf 16040911015) (lf 1130496975025029142) (lf 16040911015) (lf 16040911015)) (node (lf 3375457) (lf 6125057699778824273932) (lf 3375457) (lf 3375457))) (node (node (lf 1333088032240467976) (lf 1008911876090232872) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 121509793849485) (lf 9150620994035402981440) (lf 121509793849485) (lf 121509793849485)) (node (lf 974947) (lf 1103512761730449446) (lf 974947) (lf 974947)) (node (lf 100064618266664) (lf 882806691967041556) (lf 100064618266664) (lf 100064618266664)))) (node (node (node (lf 1188989886728839172) (lf 1035937874518523976) (lf 7453250307880231714852) (lf 1188989886728839172)) (node (lf 105015777091751) (lf 8265060173910305767468) (lf 105015777091751) (lf 105015777091751)) (node (lf 1843401) (lf 1035944469642133588) (lf 1843401) (lf 1843401)) (node (lf 14093884496544902529118) (lf 828739306377019400) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 117108257235077) (lf 8043555118842196099096) (lf 891820490707484740) (lf 117108257235077)) (node (lf 9445602264933595545776) (lf 8412670160794827784246) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 17114587295) (lf 1130534357481406472) (lf 17114587295) (lf 17114587295)) (node (lf 3408183) (lf 8781442887394336833544) (lf 3408183) (lf 3408183))) (node (node (lf 1335331) (lf 9371927857734559154200) (lf 1335331) (lf 1335331)) (node (lf 13490512069) (lf 1026943867054456890) (lf 13490512069) (lf 13490512069)) (node (lf 16711983305) (lf 1130494776270176282) (lf 16711983305) (lf 16711983305)) (node (lf 3457387) (lf 7231916387398939181068) (lf 3457387) (lf 3457387))) (node (node (lf 59926403915789) (lf 1026932871938015272) (lf 59926403915789) (lf 59926403915789)) (node (lf 16040730831) (lf 8486457146985404858440) (lf 16040730831) (lf 16040730831)) (node (lf 2023651) (lf 1130534359763107882) (lf 2023651) (lf 2023651)) (node (lf 136348770959400) (lf 7231817313704694988822) (lf 136348770959400) (lf 136348770959400))))) (node (node (node (node (lf 1138821) (lf 954863185889493046) (lf 7305793441184017317910) (lf 1138821)) (node (lf 8707709976289488437388) (lf 1144037459110920232) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15101206729) (lf 9150620998433449492552) (lf 15101206729) (lf 15101206729)) (node (lf 17114800375) (lf 138001998348358) (lf 17114800375) (lf 17114800375))) (node (node (lf 7527046280383705464964) (lf 1035944471856726100) (lf 7674755351953225105444) (lf 7527046280383705464964)) (node (lf 136352328261814) (lf 1008900881645305900) (lf 136352328261814) (lf 136352328261814)) (node (lf 121510733373595) (lf 1026943867457142880) (lf 121510733373595) (lf 121510733373595)) (node (lf 3326211) (lf 6124994647185017716744) (lf 3326211) (lf 3326211))) (node (node (lf 1677910037) (lf 981868287690752024) (lf 1677910037) (lf 1677910037)) (node (lf 8338874188302428700867) (lf 9150620988537844842550) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15504007363) (lf 1130514566540247052) (lf 15504007363) (lf 15504007363)) (node (lf 3260743) (lf 5682263784414951669772) (lf 3260743) (lf 3260743))) (node (node (lf 6778331173) (lf 954857684640038952) (lf 6778331173) (lf 6778331173)) (node (lf 1486246156249423938) (lf 9371846814931498893376) (lf 1486246156249423938) (lf 1486246156249423938)) (node (lf 1941709) (lf 1130507971080994852) (lf 1941709) (lf 1941709)) (node (lf 3416479) (lf 828747003763834900) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1409359877) (lf 123154631229498) (lf 7010528444612839030810) (lf 1409359877)) (node (lf 106114751766673) (lf 9150404810258172526636) (lf 106114751766673) (lf 106114751766673)) (node (lf 14698569875) (lf 9371927886321861476428) (lf 14698569875) (lf 14698569875)) (node (lf 2039993) (lf 1130534361105285182) (lf 2039993) (lf 2039993))) (node (node (lf 11879456905) (lf 1117018061242564708) (lf 7453340380972290916390) (lf 11879456905)) (node (lf 4362592315) (lf 1008906378532044854) (lf 4362592315) (lf 4362592315)) (node (lf 6241820749) (lf 1103458883646619656) (lf 6241820749) (lf 6241820749)) (node (lf 3211543) (lf 6493992579054663139336) (lf 3211543) (lf 3211543))) (node (node (lf 1269787) (lf 9371810764144247308312) (lf 1269787) (lf 1269787)) (node (lf 112713432342661) (lf 954873077803057210) (lf 112713432342661) (lf 112713432342661)) (node (lf 9003074083391570215076) (lf 1103486372243030036) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3473749) (lf 6493929530858903093260) (lf 3473749) (lf 3473749))) (node (node (lf 6912663591) (lf 109955995090984) (lf 6912663591) (lf 6912663591)) (node (lf 51132727140421) (lf 8486484164185122619456) (lf 51132727140421) (lf 51132727140421)) (node (lf 1958097) (lf 101166210834470) (lf 1958097) (lf 1958097)) (node (lf 864774700667502616) (lf 7453232284685629177876) (lf 864774700667502616) (lf 864774700667502616)))) (node (node (node (lf 13221666949) (lf 1116998269764829248) (lf 7453376403172240179226) (lf 13221666949)) (node (lf 169328146415636) (lf 864785693569187884) (lf 169328146415636) (lf 169328146415636)) (node (lf 1827015) (lf 8486484175180238897236) (lf 1827015) (lf 1827015)) (node (lf 2105581) (lf 1130525565817438282) (lf 2105581) (lf 2105581))) (node (node (lf 12013756563) (lf 954846689523728408) (lf 936849889374634032) (lf 12013756563)) (node (lf 139650796011678) (lf 8412616117599299239990) (lf 139650796011678) (lf 139650796011678)) (node (lf 123710025195679) (lf 138001058430984) (lf 123710025195679) (lf 123710025195679)) (node (lf 3391789) (lf 8191102041038283653128) (lf 3391789) (lf 3391789))) (node (node (lf 10671579287) (lf 9371864807339775852568) (lf 10671579287) (lf 10671579287)) (node (lf 179227241021511) (lf 981901273039798330) (lf 179227241021511) (lf 179227241021511)) (node (lf 131407143526599) (lf 1103486372377247766) (lf 131407143526599) (lf 131407143526599)) (node (lf 3375461) (lf 7453223273088327909388) (lf 3375461) (lf 3375461))) (node (node (lf 58827831877675) (lf 918844280247222312) (lf 58827831877675) (lf 58827831877675)) (node (lf 130306155323533) (lf 9372062987713613070400) (lf 130306155323533) (lf 130306155323533)) (node (lf 1007699) (lf 134702523826218) (lf 1007699) (lf 1007699)) (node (lf 109960223064104) (lf 1071957876316946452) (lf 109960223064104) (lf 109960223064104)))) (node (node (node (lf 900799099506311300) (lf 1117002668079775816) (lf 7305703376888051138596) (lf 900799099506311300)) (node (lf 105015642841255) (lf 9150503889449974857772) (lf 105015642841255) (lf 105015642841255)) (node (lf 1646745) (lf 1144030862041235540) (lf 1646745) (lf 1646745)) (node (lf 9445881521099734106334) (lf 8781280757807751200776) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 954846693886673028) (lf 9150359763266782461976) (lf 936857586492899398) (lf 954846693886673028)) (node (lf 1153027620096901296) (lf 9371900852629469298742) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 6510321745) (lf 1130485979237498892) (lf 6510321745) (lf 6510321745)) (node (lf 3391803) (lf 936849886690279432) (lf 3391803) (lf 3391803))) (node (node (lf 11208532131) (lf 9150593950447406153752) (lf 11208532131) (lf 11208532131)) (node (lf 114912455614601) (lf 1144037459110920250) (lf 114912455614601) (lf 114912455614601)) (node (lf 59930565173323) (lf 134702523695130) (lf 59930565173323) (lf 59930565173323)) (node (lf 3359091) (lf 891813890684928012) (lf 3359091) (lf 3359091))) (node (node (lf 11068532859376786243596) (lf 981901273039798312) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14966972615) (lf 8265123239698251857992) (lf 14966972615) (lf 14966972615)) (node (lf 2056403) (lf 1103486374122078256) (lf 2056403) (lf 2056403)) (node (lf 900814492534374444) (lf 8781388851895389683734) (lf 900814492534374444) (lf 900814492534374444))))) (node (node (node (node (lf 1204359) (lf 100064618692662) (lf 6125057707475405668378) (lf 1204359)) (node (lf 909361) (lf 1117019159478976552) (lf 909361) (lf 909361)) (node (lf 1728595) (lf 9372062992111659581512) (lf 1728595) (lf 1728595)) (node (lf 2089207) (lf 134705074077790) (lf 2089207) (lf 2089207))) (node (node (lf 1187975) (lf 1008926172627337306) (lf 828759099599880230) (lf 1187975)) (node (lf 136352328261784) (lf 9150611975841031946284) (lf 136352328261784) (lf 136352328261784)) (node (lf 9224371956933029675162) (lf 9150621011627589025888) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3383707) (lf 7453160220494521352200) (lf 3383707) (lf 3383707))) (node (node (lf 1261021641035644936) (lf 83569997725720) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 55530505183301) (lf 9372062982216054931510) (lf 55530505183301) (lf 55530505183301)) (node (lf 55531981545509) (lf 1130534357749841932) (lf 55531981545509) (lf 55531981545509)) (node (lf 3195211) (lf 6493920523659648335884) (lf 3195211) (lf 3195211))) (node (node (lf 125905692565637) (lf 1035922479140667432) (lf 125905692565637) (lf 125905692565637)) (node (lf 120410282221763) (lf 918839884214009920) (lf 120410282221763) (lf 120410282221763)) (node (lf 15906480301) (lf 1103492970386636836) (lf 15906480301) (lf 15906480301)) (node (lf 3539325) (lf 7674539170375017906196) (lf 3539325) (lf 3539325)))) (node (node (node (lf 4630618117) (lf 9329000506) (lf 8191120065332397817882) (lf 4630618117)) (node (lf 105564995944592) (lf 918828887084318764) (lf 105564995944592) (lf 105564995944592)) (node (lf 1531274456545771588) (lf 9371954907919625748556) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 1007707) (lf 1130517868833275972) (lf 1007707) (lf 1007707))) (node (node (lf 1204243) (lf 1117019160754192486) (lf 8191237165519779430438) (lf 1204243)) (node (lf 4228341815) (lf 7379562420672666271798) (lf 4228341815) (lf 4228341815)) (node (lf 14832853205) (lf 1103464381204840456) (lf 14832853205) (lf 14832853205)) (node (lf 3326231) (lf 7305649318299359805448) (lf 3326231) (lf 3326231))) (node (node (lf 86871821664394) (lf 8265042148516679974936) (lf 86871821664394) (lf 86871821664394)) (node (lf 125907840311429) (lf 1035937872303685690) (lf 125907840311429) (lf 125907840311429)) (node (lf 13208400242012121219110) (lf 1103492969312894996) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3391835) (lf 6125012663782550487052) (lf 3391835) (lf 3391835))) (node (node (lf 126455045701766) (lf 123151745237032) (lf 126455045701766) (lf 126455045701766)) (node (lf 100344827939109294114947084) (lf 8412724209487914467392) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1941681) (lf 1103489671985922086) (lf 1941681) (lf 1941681)) (node (lf 1008889888475185176) (lf 7305676346494193844244) (lf 1008889888475185176) (lf 1008889888475185176)))) (node (node (node (lf 1237127) (lf 918844284475113544) (lf 7010510435711887654948) (lf 1237127)) (node (lf 34638307581975) (lf 8265042159511796252716) (lf 34638307581975) (lf 34638307581975)) (node (lf 1630359) (lf 8412724220483030745172) (lf 1630359) (lf 1630359)) (node (lf 2007261) (lf 1130534362313244752) (lf 2007261) (lf 2007261))) (node (node (lf 172051) (lf 1035911484024356888) (lf 7674728336952530599984) (lf 172051)) (node (lf 106115691421881) (lf 7822338321638029361206) (lf 106115691421881) (lf 106115691421881)) (node (lf 140202833862863) (lf 1130511267736879112) (lf 140202833862863) (lf 140202833862863)) (node (lf 3244337) (lf 7453250292487068925960) (lf 3244337) (lf 3244337))) (node (node (lf 14966579351) (lf 8486457120597125791768) (lf 14966579351) (lf 14966579351)) (node (lf 8486430125394151096454) (lf 1117009263874179130) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9076870067985174806694) (lf 1130514567211335702) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3506533) (lf 828753600296828940) (lf 3506533) (lf 3506533))) (node (node (lf 11476942986) (lf 1026930672914726952) (lf 11476942986) (lf 11476942986)) (node (lf 8117504253868195217548) (lf 8412634141893413404744) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 679987) (lf 1103489672254357546) (lf 679987) (lf 679987)) (node (lf 119855827861544) (lf 7453376399873705295892) (lf 119855827861544) (lf 119855827861544)))) (node (node (node (lf 1269899) (lf 981896878281670732) (lf 882806693040783396) (lf 1269899)) (node (lf 135802505322647) (lf 8412670155297269645356) (lf 135802505322647) (lf 135802505322647)) (node (lf 14295834777) (lf 1008926170412744794) (lf 14295834777) (lf 14295834777)) (node (lf 2105599) (lf 6272559592575707807752) (lf 2105599) (lf 2105599))) (node (node (lf 1252030384833749010) (lf 7527091320773662916632) (lf 999913478834339920) (lf 1252030384833749010)) (node (lf 5570601027) (lf 9150566945342316298294) (lf 5570601027) (lf 5570601027)) (node (lf 15101321425) (lf 1103473177566429196) (lf 15101321425) (lf 15101321425)) (node (lf 3522875) (lf 7305766411889671651336) (lf 3522875) (lf 3522875))) (node (node (lf 11476983971) (lf 9150611964845915668504) (lf 11476983971) (lf 11476983971)) (node (lf 114912455598217) (lf 1117019159478976570) (lf 114912455598217) (lf 114912455598217)) (node (lf 109412288176133265261609034) (lf 1130514567479771162) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3252619) (lf 7674728317161321299980) (lf 3252619) (lf 3252619))) (node (node (lf 95119232770189) (lf 116555346772008) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750395977) (lf 9150566955237920948296) (lf 53331750395977) (lf 53331750395977)) (node (lf 1728691) (lf 1103490772168654896) (lf 1728691) (lf 1728691)) (node (lf 981879286095626284) (lf 7453232285785140805654) (lf 981879286095626284) (lf 981879286095626284))))) (node (node (node (node (lf 1335435) (lf 105562176487482) (lf 7453223280784909303834) (lf 1335435)) (node (lf 516135) (lf 1144050653250650152) (lf 516135) (lf 516135)) (node (lf 1745107) (lf 8486457149184428113996) (lf 1745107) (lf 1745107)) (node (lf 2023607) (lf 1103489673596534846) (lf 2023607) (lf 2023607))) (node (node (lf 1695883) (lf 1117012563684425818) (lf 7674638259462424887334) (lf 1695883)) (node (lf 11585104751532957909034) (lf 9371981911925203976236) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1810525) (lf 9150621013826612281444) (lf 1810525) (lf 1810525)) (node (lf 3260681) (lf 6125012661583527231496) (lf 3260681) (lf 3260681))) (node (node (lf 101715094462601) (lf 7527136356769936703512) (lf 101715094462601) (lf 101715094462601)) (node (lf 97926090784102505085681668) (lf 981890277923356730) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1603336999258325028) (lf 1130488178797658132) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3178833) (lf 7305577262904345001996) (lf 3178833) (lf 3178833))) (node (node (lf 125355399856260) (lf 900819985864507432) (lf 125355399856260) (lf 125355399856260)) (node (lf 981896882577490058) (lf 8265096213702441074752) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 8523735143) (lf 1130525563267301412) (lf 8523735143) (lf 8523735143)) (node (lf 3473791) (lf 6493992585651732906004) (lf 3473791) (lf 3473791)))) (node (node (node (lf 9463472261) (lf 918839886160166976) (lf 855785094605422618) (lf 9463472261)) (node (lf 417811) (lf 1026915279751823404) (lf 417811) (lf 417811)) (node (lf 14295916741) (lf 1035940071595622476) (lf 14295916741) (lf 14295916741)) (node (lf 1007725) (lf 1130514570432561222) (lf 1007725) (lf 1007725))) (node (node (lf 5570224147) (lf 139647305891946) (lf 7674755353052736733222) (lf 5570224147)) (node (lf 106115691372703) (lf 8486367065097252634678) (lf 106115691372703) (lf 106115691372703)) (node (lf 14832804045) (lf 1130493675550572552) (lf 14832804045) (lf 14832804045)) (node (lf 3178785) (lf 6272640657369000624136) (lf 3178785) (lf 3178785))) (node (node (lf 221205) (lf 9150485864056349065240) (lf 221205) (lf 221205)) (node (lf 8412634141899923931268) (lf 954875276826345530) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15504007367) (lf 1130493676490096662) (lf 15504007367) (lf 15504007367)) (node (lf 3162463) (lf 7010456379322219577356) (lf 3162463) (lf 3162463))) (node (node (lf 22542605918217) (lf 139646432919592) (lf 22542605918217) (lf 22542605918217)) (node (lf 121510062301387) (lf 9371954901322555981888) (lf 121510062301387) (lf 121510062301387)) (node (lf 1712305) (lf 1103496269055787046) (lf 1712305) (lf 1712305)) (node (lf 1116976279532273688) (lf 7453277320681902964756) (lf 1116976279532273688) (lf 1116976279532273688)))) (node (node (node (lf 40134925950981) (lf 981894679258415176) (lf 6494019616045590200356) (lf 40134925950981)) (node (lf 11437512780695877238806) (lf 9150485875051465343020) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1843413) (lf 9371954912317672259668) (lf 1843413) (lf 1843413)) (node (lf 1810621) (lf 6051162634893771505672) (lf 1810621) (lf 1810621))) (node (node (lf 5704458261) (lf 774702702684110872) (lf 891817192172601406) (lf 5704458261)) (node (lf 141300197744817) (lf 9150503894947532996662) (lf 141300197744817) (lf 141300197744817)) (node (lf 14967070879) (lf 1103496267042521096) (lf 14967070879) (lf 14967070879)) (node (lf 3473717) (lf 7231916385199915925512) (lf 3473717) (lf 3473717))) (node (node (lf 794649) (lf 8265123213309972791320) (lf 794649) (lf 794649)) (node (lf 44535120453641) (lf 1035947767908483130) (lf 44535120453641) (lf 44535120453641)) (node (lf 2040039) (lf 1103512760656707606) (lf 2040039) (lf 2040039)) (node (lf 3457383) (lf 7674593209172499939340) (lf 3457383) (lf 3457383))) (node (node (lf 24741897609229) (lf 1144024264971190312) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854109071898083468) (lf 9371864833728054919240) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2007267) (lf 1103496269324222506) (lf 2007267) (lf 2007267)) (node (lf 126452897726504) (lf 8781587009179482718228) (lf 126452897726504) (lf 126452897726504)))) (node (node (node (lf 5167751181) (lf 1035940073810214988) (lf 999900283352629284) (lf 5167751181)) (node (lf 9076626847213796245654) (lf 9371900847131911159852) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1117015867118911640) (lf 9150612001129799385178) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 17249018049) (lf 7231790284410349322248) (lf 17249018049) (lf 17249018049))) (node (node (lf 87421443301523) (lf 8412535036313332006936) (lf 7674737351848366751806) (lf 87421443301523)) (node (lf 13624713411) (lf 1008906379203444790) (lf 13624713411) (lf 13624713411)) (node (lf 1153045214564942032) (lf 1103478675124649996) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3440961) (lf 7674728314962298044424) (lf 3440961) (lf 3440961))) (node (node (lf 15235113123) (lf 1116976278525526040) (lf 15235113123) (lf 15235113123)) (node (lf 1712329) (lf 1144050653250650170) (lf 1712329) (lf 1712329)) (node (lf 1941613) (lf 1130494776941264932) (lf 1941613) (lf 1941613)) (node (lf 3449251) (lf 828744804740546580) (lf 3449251) (lf 3449251))) (node (node (lf 103915728511117) (lf 1026940568519524392) (lf 103915728511117) (lf 103915728511117)) (node (lf 184724396580936) (lf 1008916274808094792) (lf 184724396580936) (lf 184724396580936)) (node (lf 2007253) (lf 1130517867491098672) (lf 2007253) (lf 2007253)) (node (lf 94567328989228) (lf 7231916392896497319958) (lf 94567328989228) (lf 94567328989228)))))))
set_option maxRecDepth 524288 in
private def p40240 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x486a91bc23d234148266b585751aed46d647382250c9618ec32291b511ce08942f2863b0bde02940aa81590b5248fc904521d842247161098da691cf084c90d9223238a48dc91d921d2482099c6a18d672486330c08988e6a487010403852418426486c8e8863b059e02942d485470422369a90ed2230bca18ec2f7921d00b2099c16781bb02b248fe2a9845ca477486c31d815123b60b3c011801104ce01c46618199038635fa91bd1c50426486c31d88c3246e48ec0a891db059e04f4008826700e2350c0898cc2a47718f44c88987026648d491d923d815247ea91dc63b1ace32ec1338113059e055469d52398186476a91bc0d5130e0aac318823d049a1b643cd86ed04220a7a8e2c213243618ec91880a502a205540ac85a9246e471491c81410a8e359a91cc54719f1471604c809d238948de2f285ef08ba154c90ed21d1acd48d691a8ceb027e33ca91ac1490282347a918c63b246148ce31d828b05120b22038c0550c7601ac038809b0ac216a2918c2cf050a0b2a917c54508b948b602b81552459239e31e88e70266237a916c2690215486611e9218a31b191c322918ca45702a403551578086455a914c05501620e0c0395227822634ea912c1bd038232fa911c63b02aa09a41675221823e01aa90fc7770d39483e0e0920ea43b04fc692521b842e345a90cc24b22fa0a8290bc79b0dd9485617f83dea427092c908d1930c49483e0178062a41b1b6c125520b9b7a14cc71f46a78f121a9a88fc5d90c86447c3b751ada35a19aa3ccd1ad23291a5e34b8799230147ee03a91faa39f0f848e7470d8eee1c328e7c0750c7a473a904c64b0c8a18ec2f885e504fe0bbc164520785f20d42902cdfb22a637e209ec0770279387668b82171c39480e031800101ed44c60219130a3ef472c6b84e1d9a2e38748fb8deca3ff010403551f78c76099c1678151042e35b40a08d009c3b016470e816f23ee47fa900c7770d6147fe68b82171bd947f610e8dd2a3df1e1c3564e1d9c3a01d48f98d17043a47ba8fdc03f011547e602c91f784ce06d28f7c059036a099c6e94e1d8c96191c03a91f3040e004c70e809901153876325864700ea47cc103863b059e099c70e808aa3bb37b40e18cce9c3b192c322863b013246d268bc64b0c8e477468b807523de479470e91f5840e47ce0bb81d69c3b479470e91f18c760b6c13382c8a3cb372468b91dd23ca38140fa82191bcd47be68b91dd03ee07f46f382111c091a2634486ad01f1474e02a806a9a2f345c8e9815123dd474e8ee91ed0c76474c16551ef828235ea8f6c64b0c8e47ae10591e9841e479e03c817103ad47961098dc8a3c71e1c38451dda3ba38728f0c5f10bca015c02c827f2385477631d91dd1c0a0b6c16591df813208da8eed1d10422379a8edc15123554766024808aa3af049403551d58d5a1e1c34c51d385b638728e8c07903a5473e1e0839ca27301ec89c51cd807e01aa3b1c79d03471e3c3b1413d8c7a04f20cdc19b0026068a8e5c63d239301dc09c51c780ee04f6064813ca38b011c04551c38c76028416751c18c7646fe04c82cea37b01648ddc16f036946e602a8070a36f111407751b585de0b2a8d9c6470bda177402180450a5d46c600a802703310dde0228376a35f19a48d6c7990d2e1e2e3c58642a35718f48d4c0770279443e301910ea34f18ec2d491a5814a0b2a8bcc4a322f1468e33b85a10ce11bae30f8285020a090c13e46958d2a1baa8d0c2a1231f463c376517da2fa1bb28cfc17902f617e2349c4390e62189c3498782a33b180c8ca919ba31e1e628ccc10504fd465e3028622a32b180c8c0516da2da1bb28c9c77b23231e3c36d46918efa1a4437f82d4a31f1a5c3bc8626a31b0fd42e1518b81aa09328c4c15f11d5461e3018626a30b05d401446fb8d2e1bea8c1c60b0cd51b963cd86e4a30318cc335517f8f3245f63cd86d8a27b093436ec643227a1b728bdc23b049945e620c8438a2ef163c3305175847606ac12d47738ee617628b9c40d0b851cb63bf872ca2e318ec30786708d731a4c35c516f8e521cd63cd8734a2db1e6c3bc516b8d221ba412e51698912176439c877f0ee5458e8b185f8a2cf1dfc36e5165846a029a2d5c5ab0cc1458e01180250a25458625f859306660f523a4c4f10efa1dfc3a4515f8c160acc12d515d8022009419e515b80aa4566057806aa2af01541c28070a2ab0a9c51b44f9860a13e28a9c07b07d20c141d0515181d2008c0cf514f8c7619ec8a6c2a70cc1452e38791498ed61aca8a3c05b07d245161ab853f0a9217e28a1c09f014600a28a0c523227f190c3a9913d8efe1e420bac17302ea17e289dc07b19c644e61f583a0a26f0fcc0535135897a0f6a39fc7870e7d44ce25e83dea26301541c1806ea25f18ec5be512d80aa44ae057806ea25301541be806ea24f1c243c3871e89f301ec1f4839889eb13e427a866086cb0f8c02d836505fa0d5a1bbc05501620ddc037512580aa02c41bb806ca247190c16a878d0f1e1bf2890c4a50c6e0e2c2c184870c861cd488fc79b0f1515ee31b8583071615ea88ec6250a3a446e3bd87518f1e1d4288cc6430da61db43c951178bde17842cb9115897a1982889c637094a0e2c246511189421222887c6250cd244363bc910b8f361e62884c6070c4d441e2e5824aa20b18e412082ad053d) (q (ReplayFast.packedGroup 6 0x48d405582671ace08dc0fa82191ad5456612a85dd1ae20a8c0958cbb0382359c13382151ae533be03a80ab03fa47622eecd710bba32a63178296917b18c431d8981122e24ac15892188ddb260448b82b11255177606d86ed197618c448b88bd1ace32a46b2921905561772654c0550546063c0de89751ada46cc8ac48bd922e18ec4c08d7104aa099c15d8d728bbb192c32285dd22b60baa376c2551ae20a1c31d81151302245c4bf86ed0f1e205e3bd91868ddb08f431886ef05760a822eec0d50c9217742f78051088e157606d80e312b109563768255117a157468f881701b646aa40bc8bd0aba18ec12a86ed23ae0ae468f80e308ca31ba2aec2a30dda095445e91d7027a1914325925724be0aac17588170c760ae4934855d1a8646ec8ff8d3e8abb49a48e582b900ee1914325925724be0aac17588170c7a18ec0d58ca90276026409e8d1b00ee00442ae814919de07f4045455d8c7634fc0df818f1972328c2ae806ea4d349a48e5526d8c4a49ae321877b0f1e1e32934c25700ee205c31e92690276008c0da8d25029233e2934c09904ae0ae403b86450c96495c92f82ab05d6205c2ee863d0bda18ec323813b004600440da808b011a34940fe8d7f031e038c6518c6f066614ba92cc76d0d99494e2a6845ca3ff06241188aa2a3eb004409d51d78dda095431d82bb162922f631e88bd00ee491245ec6ed0556495c92f91d7225e34ec06a8d71051647d240bc63b117a0ae440b51f584aa18ec8fa8b15162647de11e912b049947d612a86ed0c76090415c82591a9a32b28ebcd710c5e0a4a8d5c63b12060ae44c051a1813202848ff512f8c96191457fc11b05d1095612a8aff1a7644bc2298d78a25f2bfc31e8b61225e1bb492b925f0556130c33284c51af62dac473c64b0c92191447382ea95ff095441b86ed24ae497c155864b0c7a191409e81390276026400880c305d6346c0a48cef0462022a473c5b309fd095655986ed04ae239c12a91a1106a20dc31e813b004606d469280e315fd4686322864b0dda495c92f82ab04aa20dc55982eb04ae20d415186490bba17bc6b38d1f237606d46b2923501c6004c0c780ab16aa2dc40468333088d095647386ed24ae497c155864b0c8a09545bd828b05d109563768ab304aa44bc8c5912b8dc61c0c3c2918691cf2acc48b86ed04ae20d492b925f0556239c6b882930c9619141758113197611b4057807291cf20dc31e924511ce245c41a864b0c8a3494696829305d6044c0da8cb5002611b489548e7922e192c32280df16aa118c14982e88ddb1bb44738cd31ae618f441b8e09234234c409c863d16c244bc0a98e2d098a043c5b5846b122d468631e8b61225e030c8d581531c5a13145b5812908d20a4a473c6ed054620dc41a88e724b2347c06d80e3122e2bfe2328b5491cf192c32392391ae222e46b68aff1aca06240de88e723ea359a57fd239117235b48e091bb009a359c0e091d7197522e631d82db05911bb6376863b1172468492691c10c7a2bd431d8b15102e488c1678d3b02b235e42628aff08d6119c481807324a546863768d7102a247da376ce09117218ec58a8631047a0a84376879b0ef2461c3178b128e6f1e3c39b48b9a342182c12082a30c6249ac15086ed0de21bdc3cd877f0e061b6437487a30496096c0c781bf035649b445c8ca10cd649a41498e09199e47048d9806aa4db18c48c1926d0ab618f464184c508d23252936c63d18fa13142348c8ea4d7182c31886250ef61e3c3779240a3430904318863b24d632b430391a0a4b318f492c526b8c7618bc704924d1ae149a631d8cad0c7a3224262846b1931499e31e863b1302258c262846912d9499693286ff0efe1df4313526584520b52931c603231d48de3bf877c99a735cc09e8d50854726ec31d8a1d0c96191415182ab05620ae44e589ab05d20a1c1428a1b0c0608f46698d4da4220932669c0db11b10a8e66982a30fc618f46a6923704d234ec92cc151027148de4dd863b143a18c44d582410c160974373878f0dde0a826a6cd4d027a35c2669c63d140618ec50e8cd3246e23640b1810f141611a422f8a1b13ee180c91dc6270832128c3bd84390e571e3c3955237854618ec66982d1059618f4501863b143a05440ac92371af1334e15189cb19a6498c46c923b0f3a1e3c3779258a4c7043c6b892391a5948ee31e8a030c7628742388a1b232a48de262846b1415334e4dd92590dda334c3cd8a1b0db248cc46c810f0fc308f412642a39376192c31886451ae604f46a882a3044a498c4e582e90fc20a2c50d923b19a718ec50e89bb0c621bb43cd877924ca26ac30592368fc31f8446c8113021e334c69880af23fd499614391871435498e4dd86310df648ea151cdf1054608446ea5259937618c491d42a39ae604f44dd863b143a1f8c2f885e50c62072c15186f70e061e8c10b86690c1647cc14189aaa4af0b4492c9257225d498631d8a4115460ac4527525fa4b22c9a92ecd671ae617c42f28d3b0506095c92c8ab2a4b70b6c6b852598c76496415682b91799496631d8b1505622b0237dc2d50df61bb292bc2b31565495620485c2a4a7044c65d5251847a092a927c07703a549360a882ce827b053c09e524b80ee492631e9244a48f01dc31e802f1a624916061813aa483090415c82a0a47708f415051b5a36a) (ReplayFast.packedGroup 6 0x4fc0948d2482730b4408982990006359c15a86ad0f0e1a6409c8d7f0062018c0e18dab247219aa09cc099013a04e4031802b005a33e4677808b1b5607dc90e41398532359c1148dab19de19aa001c299014a0274324863d0c8e1ad410980031ada04e40d88d6523b616fc2d88d7b242a48220d8c1130532029431d81bf02d21a8411087431af61b240d8400384261ad408982b50d5a1e1c34c80031a02476401681bf00c5000e08982b50d661dac36386ad0f0e1a64052863b043235ac0318221000600c447381b1836214c42d44d6b837e08842d888e699fb050467e48e79bce476c6d146b582261ad415a86ad0d661e1c3b586990d8e239c0e081bf23b248fc8ac82191b05239e08980a50c76018c10982190442000c0188d87036248fc29885a91bcd1ad614c8213043235b491f8d6a8533027431e86b50532489c0a98151027a481c6ea9227014a179431d85ef0446239c6f35207a492044c929924902a20294050809d0c7a04ec0118025016e0e8407b86b30ed61c3c10d821d036e389c71785310aa6481c7125277843608446f852758436378a939c5530b51494e35a809d0c7a494c14cd2730532369a939c6b502a2086c6da52718446379a929c25302a604f405085e50bde494c0dd524f89da0ffa924c13d0d6a350c9138d47025e04e4052809d0c7a491c6b085751aae0e84012813aa48f0294901c63b1b37151c2d446b5827a05446a88d9b0d6a07040df91d98432361a6cdcd9b0d6b087c8ec46a18d421ad490151d9a4920544923811323b2018a6cdc12f027205440df924f1b3649c46c74d9b837e054c924813d02a217c42f281a5050608646cd526f822603ea6cdc6490c76191493a86490c7619146cf85b10b7e368c9398d9aa49f06fc924813d02a217c42f281a5050649bc10c92771b0608c4927527782a6192431d864524eb476c6f185b10b7e379c6f0927389fe19942768b02a4df05446c791db04323752924d26f034e4922938d1db1baa029404e86490c7a191c8ac85b10b7e38bc2ba8e27242b0e7490a83a0a4df04f40a88d51843e3542924c15104ae491c08980630d321e1c356924885330a640eb524982a2044c9248d3124d302e407c5249813a4922933cdf104ae3522930c63b2499361e6c391e71b99497e13488b8a3b705c48ed47078eee1c1a92ec1710415495e060922ca48b05046b3524385d60a5a388c6f90e2148e691f8da7043a48e291fc07503ea074a91cc5b11b91489e03c91f2a3f302ac11b51f5828233bc68251db80f207c40ea51bb85b60a0a68dc23104151df60b791f88ddf04cc4b0466b828233e2313d21f0d510ad605e80f6855f18ec151c15105950a66011813a8273177409c877d04aa476c0cf813d0be217948dd80a102a20a0c2ac81b682730ad42ee813d02720abc03b82550546017432585f10bca191c33586ef1a36180c9138283034a47cc10382250c4e07160e2878082730abc15a85dd04aa0a8c02e91f50dde19ac68d8285244e493c6c18d8f24c204e46c3822b230e2c9c3bd8299241b1e3c906413980ee18f411b8099027147d62ee82550efa06648edc13d0be21794011816f23b60a0a3bec0770c7a47d215ac2b50ddd1bee15882d48ddf0abc12a866b0bba017468d8289050a0a8c3188bcb16f60ac437d42b58546070c12a866b0bba017468d8285055e461c377877d047a1dfc59386ff05691bbe15182550bba01743358d1b055e461c3be877f0dfe1dec3c786ef03860a1491c82b5856a0b5291cc631164e0a9410d82a08d9b1b8c38187850c5107163b686cd03890abe31882a304aa177402e866b1a3618ec5be8285179a0abc37dc23d24320a840e186faa44f05449184d1b827a17c42f2812d247209f2335c5dd027a01dc31e866b022a044c9228d1a91cf48fc2d4466b8bba46ec0a981510cd60b4409e863d0c7626044b1922719a63574262866512da239c6b052278bba01dc31e9227016e04ea913c63d12c6245c31d898104aa094c07b86ad0f0e1afc0b284c5057638b28ddd1cb0bb944be3ce8cf38f1e1bba45ed2010d8119ae2ee82a319e646ec495866b05aa070c45e466b922e18ec4c086310dfa1bfc380878f0efe1c0c377877d0f460a842e5866b24ce189c4bf4cf3827a0454089924b1a35177612a82a30c9619146798d6d225e177465d81c11ae2359c133826b1ae60bac69d8113237517768978cf30bba347c322864700aa010403580b12486170a36dc77b0f1e1b6c3f0512f8bba347c0948d7099e7177468f8cf300aa0104057812700d533ce65d8cf324b633cc2ee82550be2179431d912f1a7609f41428287022647fe4c0891723ee25fa8ebc04d02de46ce1188198a25f33cc2ee8d1f225e030415192271ace06fc8d94cf384aa33cc8eb810d23fe489c2f885e5195209ea913c25504d635c28ffccf3244e475a6bcc7250df21aaa679cd7904aa094c31d82cb19e6055469d811300ca476634c87870d5a03ea6bcc5dd1a3e0a8c31d806123ae0b2c0ac8d791ae204a49338296a3af177468f82550be217946b991bb0252047413e51bb8c761bb28d9cd65235701340744cf3805a00c46798d6522b302ac0fe82368bbb45646b680d5246a33bc6b28075235635cc2ee91f3043635aa2eec2550bba35c414282a31ace49740df811f197546ae8ac8d6d01aa35c412a85dd050a))) (q (ReplayFast.packedGroup 6 0x35825a3c6490c8e01f41d383db168d377631d8ddd1c4e074c11882ca968f18ec5a48b4d0b362d1a67ccd4702620fcc6c1822119f138ee1f283ef1c8538de02c80a69c5f0d841fc4e2d80f618f41d082ff00360e743238d95014e02ac8994d478436351a710c44f1c7d38462278e489c0313ac1fe4d478446351a6cdc44f1bb5351e0988d9b1bce01e48f98d469b3718ec1f98d9b0b6237d610a821f1b55356e31d85450b511ace27b8de08d0f087472c41318d0e356c71681310d0e396435982171c011ace001863b0d660b2a6cfce2b23e23852343c6870262367c6dec21d1b05365603d863d1b29367e10d86869b2b0f840598d9507411a1e31e868722a6000c2f2863b0bde356c6cf92271baa368e167827508b9367e0988d5b1b06000c31d8d05042e08841658dab05b636c26c1cd171c5d35861108da69ab704c46ad81311a8f0aac6824d07805a0202343c131090a39443438d01843a3772343c131090a394403c91f3044236f2098c0030c7a3404098807b22a60fb41ce83a11c8a0e8c17882ff1c760d743438e5300f60fb431e8d828d0f18ec2d4853107f6449c68741318b5e340472981311a0e378c31d85a90a6234047278003043638b416786871a8e355e17c8d0e9a8f15147224d0f86be0d32683cd01000601e48f981d303ae371400c80a70466084c70041319a02393c729809f07e2391417c835f1a0e38b40988de3000618ec1658d0104223804359c2db1c311a1e129870f0ed61acc10c8dc504ea343c6ab4131a3e6075c6e2816702e2367c0df803100ce1a643c386870262002a683cd01013e49d48f9821f1b8934062d78d070266000c324863d0c7619143238d011a8e16a46d1807b22a60e741d080270036005417f80a707be021c05584ff0ab215840ce8d611bea0d7c1ae8e369beb18ec59e84c51665368e31d8d470266341c6808485000619243228e271c9a0b2c6d18d8f09fe13b44174da3842237ea6c7d16505b647826a3cd07090a17942f783f107da363c22e4d01890a000c31e863b1a0216a46d1807b1a8e0e846ea801b059645946e685472439368e001863b1c4e3774165807923e6074c6de8231042637ea680c09f07da37748f98dbd042634046fd4d838742006c6d14d3f80f2075c00c8d829a0f086c242863d1a0e34fc03d83ed00360e826d1c63d00f6368c1ce4d838c96191c03c81d303ae029c0b88d829b2b006c0534d619ac236546fc8dc983b646d26c7cd8f1c4d368e20680a69b1f488c7084d83815a083a6a3c07903ae009c31e83ed074134fe2d784850006192431e86471a0e01ec1f6839d0742009c17f83df042a029c0eb80ab1b99341e6ee807923e6087c6de4cd39a7637e42d98e428007000c9138cd3014a34fc6a38d17043a341c6bdd1f11ba535769138dd29aaf35742428d569a8f351c10d821d1c4a34ec7174d47a44e37546ed8d3b1a8d35966a38d649ad7087468b4d618c7a38947169153090a389a69fcd6102b235840aa8d3e9ac335846698003244e35966ea821d1c5d35860018cd31ab7489c6a34d51822603e26a4c559033d351e10d92709a87130c69fc3470bca17bc22e4d31a43e1c8a683c0031a0e34c46f892471c3934ee31d92729a63000c9138d0704363732687c1130569341e001922719a638743b84cd3a48e000a3b8d2770d8f08546ea42998a8a37e2001c29902aa000c363821f042608646698dd50ee237c2363c29902aa1b1a682cd050442088c6da4d059b92087c7174d01a47e05046874771a47e050468346bf82c22dba358c57516c10a660018d43053208846b0429980060a6469d86b11aba0274052863d0d7e351c0eb80270742355c2428d4302e234fc0df86490c8a084c6a485b31ab613fc27689fc8d7f000c10c8d428d63000c0ab8d4302b23542114c5751ba906c611891d082b718bc14841398f1e1dc42ec40038272056c00181b10452094c45c8db0845306c409c815b000605646e282991ace044c15a86ad02821e1c67c86bf247e05946d384ed043a37042d98dc88363056c0ac81390006029431d8dab243616a407a85e50bde48ba001c113000606c436087770d3a1ac411481a700c508a6089800101f106c60d8800302b2044c0b28d050d5a1e1c34c81a700c600ac0168033042638042768099013a34046fa82291bfd34160898d050c8a18ec00182530592192c0d882ef0532239c6b280f9016e02e468f804d1a4b04a40744d058362044c14c86c90d321e1c35688e7042635b2473c0bd01f106c6001825302260a6445c8d71017a06c46c587438cd61b220d8c29923ea35c2001c299042606c46b68d7105b6000a0d8c21302260ad435681410f0e000c34c86c923b20b6c0d846c9837e00c403141b19a0a33bc6c5415b82260a640d886c704261b246b98df1056a1ab40a0878702b6341c34c806519de00c46c746c9843e1b1a0d8c1b10d8f36d43638cf90d92086c6d346c9a47e08546d546c7853249120d8c25701ea1b1a09cc0f50c760b4409c8253059206c412b86c782b61b1c01680311a0e363c677821324cd1b1e14c8d73017a044c35ac0650cd71a2434c415b81ea0a640ad86b51c5619ac710835d0d411ad61af86a1889e3892335c2991ae6026404e813f028234c4683804704530f2c04641b185a218ec09c82530592044c6da82ad056636c448d82991ace) (q (ReplayFast.packedGroup 6 0x1aa67cc0030d4232ea669c64b0c8e0834021915b199f049491a4a858172043c07b4a01804a0d0a4b1c003199d1dde2b4828e8ee305bc359c0590a8e06da14cc16f033d08b614c822d1aca0a62358c04522490a6635982990d611c2602a804300dd1b5e1f285c28d670a646fa46a1828232c234ec019002618c61ba806e8b6702cc1f180a6845302bc114436d81660f9405342298032004c9104119823201aa098c4851c31000e00191cb04520db4001863b059e099c0988d70855f0abc93082db04fd0db600191cb0452000c31d82cb0262359c109925b1ad908a6098836d045235ca1b6ce4d06da08b6913822c86db39346fa422da4ee16ca114c0032395074e8f18698826308a41b681311c3a08b2098c131042204c40e985af1bc201e48f982131b810db609882290d3a1a82098c1d3045204c4001863d0c7637fc36b86b31c0a38746d587091bf218c41f18d3f1b9a15d45b08c8b14060a740df8ded06da2fd4030896324663224895824a8e1338746d58e050c9618f42f685e50c8e0d1c299855719062d7c50081bf1b0e072c2ba81cf1bf62a148e7820a8daf08a46f886b304463812359c22903a616bc6ff4687809e46da318c63d2409074e1fa82290c8a191c2e181d3000618ec31882cf0d0e480c1338e0e8d0f08a434386b30426356c6dd46b387e235ea343cdf907e2356a318c1d3045218c4343869da44e1dc2343c1d30c621a1c0e982150c6308a46f88df907e234ec6fa41d387ea08a432286470b86074c1af81310c7a18c431d85990d3a0aac2d485610abe2fe48878bf68d3b074c90186a08d0f084c6da41d387ea08a432286470b860fcc0e983470006179431d85ef1b4608a493b81d3244e1a1a0e9c3f50452191432381d30b8508b66828cf923c9074e11481d30396487410c8daa83a7000c31d86a105960b441f6809f06be08a435981d703a605c40ec8709042635fc01881c300ce1a743bb86d704591c261148dab1bf6361c17c8031037e019c363c6990f0e1c241a546b3a38a3732350c2290d421ac66da82131be11a861148df48d0f08a42d9c6c71b9908a63508dc5244e016411285b304521a1c6698d17043a000c6f080b3014e01d467e46878d6608746a142298b661a846e2922700b2089409880030d0e334c1148d9b1a8e1ac2114ce2b1b0602cc6ca8229014d351e31e829b1ac220ac6ae46b18c7a18ec6f38dd51bc219940598d468d0f38ec34386b31a8635ac6b086b09ad738ac1f18e249ac318f431d829b0cca2d926a1c6871cae0f8c72446b39bc20f8c6ed468787ce0fc472145b38d42371491380030c76393416791f104ea35842d98d171a861acc3434d619c9a3714001863b059e09d435092271ac2345c6a1868707ca08746f04d61868e17942f78e149abb029c0598e568d4338246e292271c9a35746b092031a2e1a8410e8de29ac33934001863b059638241fa81310c9218f432284c309fe363a6aece4d1b8a38246ae8e111ad647c46b08e189c2339341a38dc5000618ec16782750bca17bc261845c845308a47134d9ba44e04c4001863d0c761ac42748e111c5a366c14d8b610aea3882358c63d1c8a378c72c915305361ac47274d6186be000c31e863b09d213ac6b04e4d9b8a359691385b11ac938266e292271c1247c47268e0f23fa345a707c3f11c1d39367048e4d1a2e08746aecdc523e23572343c6871bc539362f78e091b8a000c31d82cf04ea17941a38e1587e61172704cdc5244e359470a8e4d04363822726cdc5244e374c70ac3f107e6371402c85e50bde168c0dd826b08b937762ba8dd28b6716cc70a4d8f89da225c6c74dc58b620a6468b80030c760b2c16d82211b61369e1fa86490c7a18ec32284ff1b8a13b463d8c770b3631d2114c63d00f208a444e4d479142029a385c70b0e2f1e2438b4d0180f2029a1cec07b07392d1e11980a6853316c468241318532340431e81310c76000c5a384e909ee113c72142999a8e2d1c0988d010532480c6c192270d43113c10e8dda85330fd409880030c8a191c14c86a10b8618ec2f885e505960b3c16d845304fd0a666808b470c7616c42d48545053235ee1098dba8d4334040988d470d413406098863d0c76000c5a384e91a8e34046bd8ddd240638746d34ddd9a02351c6ee8cf91b0537766bd8d010b5e37041098dfe9b4f13dc7154d7b9a0218f4098863b00062d1c27484eb231a0d7c6b04d018262000c5a38d471b4e34046bd8d830d6708743594d9f84ea0b3a359d2270c7a18ec35984e89af716cc6cf4d019b4e000c31e81310c762d1c2748e2d244e13ac6a3835f1ac2360c6bd8d009ac318ec2d485311ac1369e6a38b470b62360c0018ddd1b4d38fe31e83a180f60e826d3c63b043a088468282cb1b4e370416d8079016647840534ddd9a8e2d1c2d88d831af638fc10e8ddc9c7f2d1c098863d0c76000c27484eb06be35826eec3470c7a482c299807b0742369c01381d69ac335841a74d7b86be2d1c31e81310c76000c27484eb05f20d2c6b0c7090f0e1c7c1ff4b4782620fcc1f286450c8e170c001863b1a8e04c41f28b471c560b2c16d8e14968f351c09883f31b06087409883f307ca19143238b470b8533e610b82211b552d1e6a38b47244e35ec6ea4b479a8e04c41f98d8307d60fbc1f2809f000617b42f28557026637745a38cf9247e) (ReplayFast.packedGroup 6 0x932857c50d0a1600a284ec5cb0c4542562108494a0cf109c24b4e45894639127fdc4d309fd3fde071814c9ebb185c3394e598ec21dba72bc6430b8a188a729c6390f1608f490b82a49ca313743394e4f847a0a92726c17103a93926282857c9c8b10642464e438022066271dc65d0cbe0f52716c4b9093538ae025808c9c4f0e741d082ff226538962fe819e9c4300cc1ae834d03a7074c0324e19807e023270ac0172351384626d84270929383e0a780c9026d382611b82df22ed38160578df9808a44a26fac52d06f20cfa6bdc427096a132c24a4d6d806e0ecc0404789826e4724068849485db0e1403741b19af635b40d8909505da3b5c08a8113218e3ee47fd8cdd1be90bb6819810d00aa1e2417641b1843206c26f8c1ff0cc106c66b681b11d96045408990a71f5e3fdc66e821b215d0c1e18483070bf1373625e83d49ae70f8c1ab47398eba1ce42434d6d9b9a35ec6f88d6d1bf235cc8634dff8b4a19ba6fdc419090d35ce8198d7305da3ee466e8ffb017a0b6c8ac874320cd37e66f88dcd1beb087c8644ddd86e601b26b6cdf11af63b5c86390331bba35b26f8c2191b9937b61b483569bcf0b843304de38c2e19e426986729bc31a8c39283fe82af055c0854ddd815e35ae0208d6a9bb7128439345b98b8216e43304dd58cf619c26e6cd7b212a16c410e90c09b8b05641634dc1897e19826d5c62f08fd06c681481b11af640a46d590a69b77056489b4db585e60d2a6d5c0550f12049409f8fae9b4f0c041a0427784ee09c42fc4da3847a0a7a6cdc37b237135ee6bd909d043243126cac027033d363e0ba819e9b0f03e46c1d1490d1935fe1f184148b7716ec2da86609af7084410990949ae704fc8194203840608043304d71a42e1e2a16ec2dd052d22f645e80f89adb04fc7dc4d6b824a474a6b3c1d9011d359614e911e9ac3487c0334d5d87e2356e17e83569a8f185c33742098182042a102c2090cba08126a1c2fd06d20d0269fc52d068134ee39a848686070bf41a0430186060c042fc42b580c6475415a4d178cf2185c269866e9a0b096c37286d899fb01048e94cf98f1a1d2c2784ce7815a022a3cdc61f050509e613c85eb05011e6605e80fc8f2f18cc8d6479580b645123c9c305228d1e4631987988f1f01348a84789815e47322d9c05b0b651e1e31c92188eff18e49204775809a06623b9c633221d1db631991828ed718f489d457d8c6a15f22bcc6350af115de31a8576891718dc24544878c6e121a333c6330ccd0a7e31c829e891b18dc24644898c6e12223b3c63722210a9631c82a4854318e415046698c6619a208cc05702311d763bf87728ea71dfc3ae46e98efe1ba23a6c77f0ea51c663c787748e2b1e3c38c46cf8f1e1b3a381c7870e291c0638187008def1c0c37b46e38e061b8a36ac7030da91af638186bc8e971d343a5473d8e9a1cf2398c74d0e611c763a6871c8d771d3435d47618eda1d9a3afc76d0ebd1c6e3b6871a8e271db438947558eda1d52347c79b0d1d1d163cd87608df31be43a247258df21c9220ec76b08391a2e3c4868a8e0b1e2438246c58f121b12321c7970c851e363ca86428eeb1e34321476f8f26190a393c7910c8517663ba85d88d1f1dbc2ec441d8e4e1072005c68f00151a36346800a8d171a2c0054ce3815200fc8e94ce18c76468a1ccc07b0731024e03a8092811f01d404741b580b206d21cdc07b07350e7e03d839e837301640dc41b780b206da0ddc0590375075e03c81d683ab01e40ea46718c7619c2337c63b0cdd19ce31d8672892f18f424b44998c7a126224dc63d0935125631e849486af016c1ab410b80ae042a036c05500d901ce02a8072811b01d4046408b80ea022a048c075012114be2fe852e888f17fc223406f80aa01ba09bc077026d04ee03b813a893b18f424e406b870e01aa66ec11b24ad336e021912c99af02c48984cd38006339a667c00319c5332e0018ce0998f000c66e4cc38006336a65fc00319ad32ee0018cca9973000c6634cb58006330a658c003197d320e0018cb89173000c65a46d3800632c2356c00319751a8633c86608c63164c33045dd8dbe0e063b686d286a70a9c10343238b2e081a176c1411ec90b9634c87870d5a3542157c71f07f906c60a08f5c827b13a4213849a8263194432f82e682030bb432982e480d708b42f885e500d604f4157406b845a18ec03582c9036201ac1918131020208b445c863b059e18f457a8963007e05648e191c100de280c2d88d1706a6320c0d58da7070237021a9c5ed0bca18c42ab410186461774116863b00d60402098c323045a18ec03582cf02621a82191c22d00d622e42d88ddd1a2d04c691a8127234104061678159117204c2035c22d0be2179466791e104fe334c057810100f2075c009810500d50406669822d0bca17c4667827f020202bc67c4101815e08b42f285f104fe47848fd822d02aa02bc03a80a7007e17c42f685ef03fa48ac0378181020200a4046835306460c3a67cd1e1246a0466020811899a7258c667c22d0c760b6c165809d01420264667822d0c760b6c16580990142027492f86490be217b432385ef19f2334c01f91cd22b201bc092818101a600a40468323080e0f52669c22d0c760b6c165809919a608da67cc0031986086466346a180061a842ee4ccfa47e075c0098cf9199e)))) (q (q (ReplayFast.packedGroup 6 0x227495bc1cf100d4ad603d8077099a1262403c8070282201c03a8079027e3c527a4c07500f205047a44d1d80f6003c03c801f00ee19842f092831c4a126c68e889d0fb206240e78d809a3b01d403b813319e2052468e52b3813a18ec167822ca53301d403c8077026601fc80b8f3b03b63ce2860c07f03163cd282bc4a90f1a1c9c39890c0a0a716144404feb80f2062480b8feb0536415c75981c120d53fae8318feb04ae414a68dc07b00ee12dc68d4f8d9af6204240ec25d1072206c40e8133113e4a6425b8893048201ec03b80e3049a1b6488592a1084e230424e82b91f194a6641c825d103a04cc94c52b1871615f293cc43924e30934930c6e30e65406e79c81e52055405e03a807900ee3cd480c81dd2035346e210849a903b346c40e87e703121e1a68dc81d1036007c03b8d1b036a1f9c0c48fe09a37076457fc00f003e066240ec81b001e007c40082a7103a0ae446081b50fce405c0cf85951a362bfa80bc07500f201dc1068595115e063c7f0d01704ae3f828b5c2571d1606fc7f04f79a526095c7bc81491e512076153807500f21f9c3c38183031e08342ca88ae84bb49c404e927904ba207493082cf0cf600749508617021611c440d889f0482129c09982a10dea1cf48b585c90c1a122445b84c30b4219ba8b5d279103a097404e801d021611c440d824124c20b3c950916b113d4ab60168062a55319ec3395271903a49c229ec53d0bf14a6693f889e9f1b130c3b6481d84ba49e400e809d021620742388f8ca52701d403b8f8b02923cda7c6c81b055a214240ec2ab04ba49e400e809d02163e34229847108b219cc40e4f8d8cfe19ec40e4d718c7235c41524aff854e01d40078079003e453c429ce25041921362c8820a908b16140e782a50af21d84379481d90360ae446047ed8ede1d5428d425d90a649e404e801d25260974155849f0ca2042c3f68aff047a207442292991f1a0ae4401884d100d4a6603d807702664aa27c6c6390fd24a2432186f7054a21360e792aa908b0aac956481d8cbe1944175480780ea01e403b8f3902923e323f6c85324f24a4c12e82ab093e194431c881d0c2e378c3388ce1108a166440382ad109a212c94c87eca55f1d842bc480782c2201a429c25d252649e468d92af103b214c40e82b1100d214e15682b910a54abe03a92930cb6197c03c820b04ba0aac32892ad8c2e16c433852ab90320ae445f52a9a552109c229849ca553228415c8810a54f14242fc52a5841a4a8e007801f033d4a662838585039e4a5e72c85789a37197c32d807500f2346a12ec09d24f24a4c9389297059e4a6412e46e78266227212ec23d2542127c07a86390e32190c37386f7054204cc12e8810a54301ec03b929f884e137424e529d8c721c6294dc07b0fee35ec3fc5299a52649e4938929901ea090494752998cbe196c03a80792512346c3f45297803a02740858f9115ff197c3288afe84bb181c12e52578c72495a930c01d013a498294ad19124a149c604e82c7003a498608580751f22046c9308077207d3e4603a807724e23e428b5c0f522d54a4e93c801d013a042c08e81232526007404e810b08b20474229927f24f203d440892950d06090494782ab057219cc450528f8c0e4a3a94ad2791022181c12080f5013a01d41638843055a097493882a119e61b9a949c133252301d403b8f3d02923e3a947c25d251b188c34ac6950f0945ae09982a122d61bc2945c01d001e03c2944c58510314a1e253913ca50b08f489e5283803a003c2ff80f0a5031314244527f80f601dc93ec427093549ee01680650c4f189c6834845908a0ab44095279900a007404e810b00f601dc23888390c0e1134229846b08ca12744178829105612b420c86230ef61cac07184389e8b052409f8f44a4ef0a9c11882eea21f443c3935275a38610da939c65f05dd3e467c881491e7d49c609f81411e35499e2c3926ca4c305047b5525f82ee06da92dc9f313c20c5c4e841e7a3221c640f38250a4af16140e7878b242e0a7a929c17d02fe17e2924c16f036d37b617e8deca48f0be42998350a48b14cc1a7524187360e8491fc4b920cd48e60a88136a46b182433452339f960d847e3522f808601b2915d11b0c49488e282852090f7488c42a831910f5488e18d831510c548861d383a51e39440e18b838b220548769359108a4331cb43b241d383a60d2a90ac3f10cdd3ece10982171f65482e22783090cde153c1ab5209809a03ba903c0b9017a3c3a902c051240714b40cf51fd8cf219ba117c22f054e165c043820aa3f714bc2c98595012547861f491e09f0f3e1c2278f80a3eb117c233833c811f02ac04751f3a2ce1bfa8f8c5030a391e863a587a0a3cb19fc33040f389761982076c0f3002203b28f0c30506ad476e35e814ca3b31d343b251cf8b1a19821a2c6330edd0cee19d80150689473633e8660a397012c1e282ff0679471611d86e30495470e398878ca383038c21d51b78e561d4428d85d3086d46b62108446a3470ccc22351a1820a463630f845ca307187c13e515184760acc12e51478ede1d842be5145866614ba89dc0c3026d44c6378912da2ce1f82895c61f020a09f2894c5d70499449e2618496a24b1cb4378511f84720932888c4c50915443e3968438a1931dec31150c58d061982860d23708721724311509da13a) (q (ReplayFast.packedGroup 6 0x41920e6c415067a0fdc18a90ea8263204c23887a881c306c407081330dce1fa2070c07b1f1903660d8825d00f615c40f38131102620447c6880f09624a2431c807500f201dc09986430f161af439a8e451032202c03f83891e723ca40a681cd01c203646c18a84903312f47a748119a36204409986e780f201dc81681cf103104c612e81b10ae2079c30381311a361b9c44b84bb110e162c7a79052910f346c25d87ff1e9e3caa3ffc63924d91b9e03a8079003e01dc2538133048218e48168f3d1fca078c32186f70542095c0da9024826315c40f381b102621b9c3ff8889110e12cc7a78874910f073c2c2824124ae35c415c8133112a4ad444347ff839e1614120807500f212c46b881411ec51b9e0f386e7114d1e4632186e311591b9e4488571036204c403d807500ee12c47a788810b1601fc79e86e7256a126445f92ab0f2104c60d8857103ce35ac25a84bd0ffe09040e78585093e18e492b86431ae20aac36a8131205d1ffe2b881e7036235ac25e84b511021b9c3ff4d6b893e35ac25c88970266229c79fc2410b0a4af26b5c1b110f201fc03a807900ee3d8c8198f3c917b1cc421b48ad83224942417c58b20a5079e0f3882f101e11943d4c15f0f511e462618790905f15c40f384ad0c7220bc2c4921c83d71dec8844131826201fc11281ea905f181c256863924da01ec03a857f0b16161482988ad112212fc19983dc83cf15c40d881e68ffb1c643bd862883cf12b43fe8731086218e403a801d001e038c07884390b92188c78c81e70ef51ff631c87830f1a4424944457183621fa43fe87f50962090430386390ae120767c781411e311ffe03d80750042003c03b8f3d208a0eac1d39041208e103c19e457180f601e4311877b0e320eb43f9881d02721ffc2b78571218d207603d8077082e106471687f68ffb06c400f8d1b0fee06d43e287e904ba027403d807900ee04cc81690451fca40940d582570ffa40fc16785a1209215d43ff47d1917a05920d8d2b304ba18bc40e87d1036220ba3fcc24d05371b8c3c29108836320a43f48241012a003c00f8077036a1f140d88f490ff20b5c0cc829b01aa35ac945824d1a361b643fb921702660a847f0916b2046070c74f47f98f8a090431c807b001e007c03b8f3f0ff21a147a68f530fea17fc68d86610fee04cc7a7858d0fe61ffc0ce838b2052407c0de903c9ea71fe4258929b0266090431c86430dee1dfc15088030556378a7a7c58f25753d3603d80750042003c2bf83ad0cc21fcc2ff85fd07ba0f6c20283409e7f181c256921d0afe3d3479f87f49e9b17fc8624f498482181c31c849f1e7e1fd425f87f3075a49b279fc0e31a9906c600f81b510521fa417182db05c206c47a443ad8b061ffa0d8c57f00f601d403c807705364a0c94586611a3612fc3fb87f302663cfc1d681b09e9320a416d801f036a1fa41208639053603549458d1b250e1fda7a3d16704993cee2cc86709e5712cc2538876900f01d40078079003e067c106429b900e3e4414d8f3a9d4301d403c820b040a1654951484d8a3a20c63aa86de905f1f443f58829854e01d403c823110991f7611d80db04991f46317881d2566097400f87d1100a06d441487dd105e12b4884877b0e3218d441b48298b0a20da3eec07b1d424a2c4148f2b0fba35ec41547dd8fba1a143e581d9001e007c4188661097a209c03f8199031201d403b8f35027e3c423eec00f003e17f471287dd01c63482795c7cb03b2003c00f82d703323e440c480e31ef6095c7cd4ea18d0a1f2c0ec8075001e007c2ff8d1b097620ac418866105ae0b840cc81891e923d3495d882700fe3cac12b8f4690631f2c0ec807b00ea003c00f858d0b1e20dc418819d104e062c68ec07f07163d3a459d16724a11f660a08f108fa301d403c80771a3a22cc80b8ea1100e4a2c68d84bf0fb21f44099807f1e713a8600f81d9001e06647a4801f036a01d403c8ea1203240840a08f52a04301d403c81bf0282398a80cc0951ad6201a750c095001e01e403b9021037e3a842b2806ea02f22cc0ec801f001e06743ee8f4980f201dc7a490189ef30ae43b948b39a3a0974317881d003e06d40e788b305b63de279fcf291e6e095c79f4f79893e18e440c902b1e76035494584bf1102162c03f91db0c853cee03a80771ef23e42459c1cf1a3a18bc40e801f036a076400790331e76405c0ce877510321f8c94981ab0ab222ca819c1cf2057127c31c88190dce181c25c88810b1649b27f5c1bf037a3b4a6b4c6dd24a1347612e862f103a0764959800f003e06647f58d6920561a0c68e858d0fba3d22815c1cf0fc60624815502f826621da815c8190c0e406e3118fe3a52a1dea6b4cfeb03b2003c00f8d69039e3f8c79d8199202d3f8e0ec8075001e007c03b82e31a3a163c2c688810fc6067486088ac9ad33fac00f81b503b201ec03a807900ee35a479c8fe3204240cc57f901903ca40ac17182db0b723474817858f206a095c1d3880a9fd701d403c807705c24b047f5901b1e7701d403b81df03b63cea7f5c2d702663fac95f8806a5830b5c17081d9001e007c0cc901702663d247f592bf85363e427a6cf4d03ba41aa7f5c1d9001e007c0cc82e105ae06d404a928b1ad6346c4088feb0fb11f760c481910fb94af60e78d70a57701ec03a840907b54ae6282851c913b) (ReplayFast.packedGroup 6 0x3a23e3c05506b6015c1af8e9506b211fc086812923b602e407c86af0e2e1f1c240813f1d4a124c77e889985f20e323e3c05500b23b1c05180a109d214ae10f8ef5044219b478141a986be016402a928325220d64140835f0a56185c23f810d003600341a085250bfa333c02c805502523a1c22484dd0bf206a473a821f1cfa08843368e888353006c0068359068214b42ac835f00b2015c02a84ef03523a3c11082131d3a16c474841ad814238520d4c0b901f21adc38881ad0352028402c8055002e04fc8d48e9e835302e407c9149035106b644688b506a218a417c87790e6a37ec44c41a9843e01541a481af035206b434687c7007209847594e8780b201543378ecf0b62084c772452b850211fc00d800d068217f419e852b199e016402a92ab1de23b3c0948e872576198495a821f1df54aee0508055002e12e41e891a91cb94ad605082d705954aae140801b001a0d042ac928b01460284274844908fe006c006833d00b2015409492ab239616a495a8e61029239d295ac05504423a240a48e6ea557028400b81371c594a4e00b8019048d4a469488ccf8146028402a863b0c7a13a4667529186b214ac220844525220d7c94992aaa56748343bd52ab85024aa62328296a537063c92846db8db618a2949c5ff0cc2028404b8055002e0034153808b026e39c672e8e5b028239c272ec149027e3972948c35f251514ae00d800d0b1e14ac19f528b80b20154941cec30442084c77985b11db545ae8b48eec850318bc2318280a1370e8c1a142818502005c006847101dd0a06236916b0502006c00692832136476a941d28308e21ec28b5d16b08e24a0c140846d00b6006c00687b106be0d842b1834121cd45ae236916b2513038c42c516ba506015400d800d08e21ed42b1834122d61ee2943c7b707ee163c3d95283802e0034086862f08c649fe0779052a3b7016c8ed927986be0d847e851db80b6015473fce8106b639fa829c05700aa414a8b5c3191dd545a61af836121cd453600d800d0a560d028a1c595229d431e0cf909f8b2a198284dc563068138861798e20908f063c423505b80b6016402a8ec920b6070c84d505d80b20154766905d0386427a860c8310495419606f87d28503015c02a8281021a118c31787c920a73a6c73d805700aa40fe0878e929d37044c08a8f7e8f93005c00680ee8e8f028c04b858f082918ae02b80551d36095c77d428188da40fc315862f0f92016402b801b001a11c423187b70f861ec43da8609095213c43a3910b23020aac14087a70ac61e943dc834103560c64851503f88e2157c3dd4f8590c21ec40b1883c9ad7044c08a8f848f9318bc3e448bf81b635aa3efd2610fc11f26236846308e2016c02c80550036003400c85630682067c3e490ef21523bbc875907d06ba06fc3e747c9801a00643078563033e157c33a85fb00aa16bc2df91710cde112426e87c9058240fc3eb90491d6206f476d47d780b201547619097038641523e4c5bf001a00640cf863b002e091c2fc850120a61f4c3eb87df0f8e1f2420c860d117d414e00b800d01de016402b905320923fc47d481131ad5414e00b800d01de015c02a8e931cf6043c6b5503fa07e1e92824c1c1037e41a2820c1c10f4940fe3ed81630f9940f602b8055206b40240898eeea0670704866502f801a00640cf48538cb2214a816c38500e540ae34f870f06be0d2c0028064a05317cc2fb8180a0470fe46b0cd610e45408601f80a900d9366e0228d9aa03f450c1ab501987e20d5a80bc54d249137fe33b8dfe9fc3026c7c8c66d0b513e3e17f83989f1b18643384f7ba33e06d27b1c429061a17e2708c4b9072a38427a9c0a900dd3d3e19c804d0a5d102e20584fe9e9b0fb4186839a9e931dbc3b085768e771d8439d4f3f9c4e44d2794c7450db135c606d80e312a935ae07187b499c301640db801f014d28063bd87510a3522fe2538637048204cc8b448ad8b42229e30a866e913b107c44ac61f0bf11fde2c387f6910f1a148a64827808246e2409c5050a352046082861f08de2012407c5c90b9649e2405c61905824aa2402c427092a478422e47f7862e146a21ac5d3086a14823f5c76f0e360eea3f4c4a1098a121a3d4c0111401079e0258092839b3b0c851835d214906c684990a70aea42b2098c82901b10386256926c81b306c406c8805003e06d43e581a70fd601ec03a800f00f2007c8498f57214e07740ef909720aa16dc2df819d0a5a0f6485490a3074a209a06cc0e108d2038406c81b110022064441807f0262073c45d413180ea01e47b140e181c2090406c8131039a22ac45d8d1b113e12844008585039e346c44f81331ae1073606c81311126073445584a9100203840d8807b00ea163c0f383db0972227c0998f3f1175079e20381e68dcf0aac35ec61519c115c6155867084bb0ae492b41e79002007c45d81cf036a01e43f381e70ab222dc0d5909283cf1f9c4378893100200840078079003e22bc1a081e6839b06c406c8131039a15943f3888311262004010800f003e22bc1a1819d0636062c83b41cd9106224c455809f012a008400781cd10dd04c623181b1003a003c12e847101d64a440998130871304cc8164131803a003c3fb846308e203ac44e40e181b2206c070813084bb19fc0d8809d24fe4a8432f82cf05d1079e0ce83190316))) (q (ReplayFast.packedGroup 6 0x3b9e41f928a835f20fc0d7805b00aa3b9c7768eeb06b63bba773c1af107e34fc7734f0b86b63b32734ce6d06b639a2751cedf06b63b8a74ed2391d450f3e27e8661079e3e5274cc2131d393a5602b80551d2a0d6c74c487386b221ca773c05523b63a1274ec2191da537c6204808c907f016c02c883f1be2429469f8fac9be337c441f805b1d3a16bc11090f29d3b34fc74e4df19be20d8441f805b21de34fc7ec4ed183ca02026f8c05b035e20fc8738d3f1fa120fe1af835d035e016c02c883f0ff6428c2df8213219520fe0d7835d06be37c4094883e9be306bc1ae835f1bf620fa446c4c70df21ada41fc0591faa3eac2df82131f7506be0d78017001a3c2c41f888c9bcf025c17182370b7a37c2446c88d1da23b9c7e042e385c6379a773c0591f6216c41108fde9da301641098fb0907f20fc1af8ed0907f20fc74ec05900b63eb410982211f7a16c47ed483f9e8606ba3f2c1cf22091f4e3718250835f06bc3e985bf1d391f4e41f81af06b2006c0068ff506820c443dc90090ac616fc3d987d30fca1f6c31484a91dcd402623587c8907f20fc0d74ff5835e111441fc059107d06be02d8055035e11147e1ce7b1f920d7c7e541af80aa0d6402c80571f863fd4777900921521ee483e903d006206fc031869923c647bc07d8d51001206bc1a84ff59f8601541af81a91cf53f0e02d81a91f913ede2fb85eb08b93ece2c4819104a2148e41885229f4712f419e4f95812e00340464e3f80aa38fc65d4f87a42245ea783c01b001a17fc2fe83409b93372465c4e3f8146016402a801b1c7e222e0358cc690f73c1c1d58e6c90e721ec439831711153dd690887e09e87111409487c89e17111409480ea9e0b06fc83e4f018ef646448bd4efb83b20b441544ee78ef61cac21e4ee59f2a050478f4ed180aa016473a822104263a242d88e789d9f188c34787789d67015402c85bf0b5e3ecc73c4ea98a0a160428e4ea78c521efa74ec05900aa3b0c74bc2131db53a2e2db85bd0cc20b8414b4e7d80aa01641098ecc9c2b124c8d44d3f825237ea667c2a7218922d68c88250911b16bc2df888d00b23ecc7d3488d8442084c7e1483f9f5216bc1108fce8ff743bc3ebc35d21d51ee600d800d1a7d1ece82487d68353005c00680f0800f0d64667828100b6016402b80550036005c00680190352001c7068eed214a401c87891690f663f24222847f0682043422884490a4a14b42fc90790d921a648f787b901f51ece003805500ae035409681a900aa016c0038eed00ae401c08880d50f651eee296902e8a57052409f8f42800f14ac1b081a906b20a0402d8057000e1eec1668113201d1f1e2fe91ce8f77001c29581a900ae04540898f86800f14ac1b081a907ee0d6402d805900ae006c00680190f8e1ecc23280070682476c80790b10172354435791490d4e1a7c364920f210a434c3dd819c800f1fec1ac801b001a001c19e47fb86c2016c02c8057001a00648ed900f216202e46a886af22921a9c34f86c9241e421486981990f7707640fe8d071ee9001e2c985fd199e0a0404b805b00b2015c292852d000e3fd485e8fad08a2112401780b90bf2354435791490d4e1a7c031905b25260a1411b81d90b7a341c7ad81a787a237c2003c52d0a4a17f402d8057002e0064003901508a211242fc821f201a098412340078bfa145402d87bb03b2001c364908b1f461144224920f0bf241bc3fd826105b60a3a003c05b0d321a6c8f786c501f203ec000800701723e8c0d381928f77025c02d87bb0d321b247d1920f20de08dc16d87fb843e420a3ddc05b003247bc07c80b9043207547db47b984a6091a3d9c36103520fdc1ac82810f7e1ecc314877b0f021de43a8875f22161eec3dc847f0f87107c3dec4bf23451eee3fd87bb0f7a16642d087c3102b180c33347fb8c0a140c29c851f037e1e923dec05b00b2186c2ab85010a3616043de47c78a560d840d483f7199e0a0409487bf0f664a1c314877b0ef21cac88580d507ea025c02d805909de10f43da85ff097e111488083df2162087c87d91950f8619dc33686610b860b5c0ff82368e17186c2b5462b827e3a9a295c0550352016c02c8ec90442084c78285b11dc10b36094844508fd06a61fb835f03521a0c2d685bd06b2193c32886770a561fec31582cd0f8d18ae02c805511690b36213848100ae01541668493107e3a743858e96859b028402d805700aa3c2c22e85330c3e186c166862b102920fe00d800d107e11941a08559111a14cc0b08848911b0154446483f850211fc222883e8e170be4923870b071920fe41f81610f5922c61589194907f015408782211d111f1e1ad835f07ee0fd414080551dd63c043e3849308ca0f543d98163107d1fee1ac835f06b606a432786510ca619dc2d685bd0a56333c14080a30142016402a9067027a1fec70a8ec68ff71fec22288b1044239f2743c13f1d1539f602a8ea9027e3a22458c05900aa3a7c09f8e748ff7016402a801b001a0d048e585590a5a083c3fd88b1116b3b4410b8ec091630154299888d84263b9a3fdc8b1111a22d43fd863509523496314858524d514ae05180a100b201542748ecf04423c2a0d4c35b06be0fdc14080a3014201540d48eeb1e021f1c69284e900aa01642958ec69c2b08847814d25802e003421084b71a4a111a6fdc017001a) (q (ReplayFast.packedGroup 6 0x13ac0d787b7022218ac1ae803b017203e422f86b708d21ed437c87bf098e0b9431447b7800e00ec3d981af06b21d0c6d580d50142025c02a8017001a107c22384bf096e46a40468e5c800f1ecc317803b035e043c003835900b6015c3a187b708fe3a9c21f87830e96052c2788293098646323a1c4eb035e1ecc317803b021e02e407c92010d8205941688296879f128c20c843685cb1dec251841920110b4e8cd8666800f00ec0d7801b001a043c00387b723ea00ec0d782d3066622fa169c1af021e00ec1ac80070f6e006c006845f068100ee0d7835900aa0b9401d874300fa0b4c7ed8e6885a706bc3d982e505a600ec1e7874300fa0fd41ac84650036003419e914d07b51d0e0d787b305ca00ec3a183591e0e016402a87d11cc21fec4398f5b1d8121ce02a8059002e0854762813f24723a7a3e8c46b035e1ecc172803b079e043405c8471000e03e44549201043e1b04109816509fb1a4431443cf8292016402a83cf1fd239842df84fc879f1d0c1ac8f0700aa39b43fd8e7d1eb63b8a169c03b06b2006c00682d308ca0cf2169c03b035e0f14169814905ca016402a8e610b62088473742d380760f14172805900aa3da43e8403b85ca06bc78182d3079e00ea3e8ce6109fb084c73244fb8bc2176c22e43cf879e0f0402a84fb0292399227dc05900aa05241098e60879f028c00d839a82db13ec27e403b85ca3c0c01d805900aa05b476e821f1d8105b602c805504260854762403b8c560b9408681af0172016402a801902da3b2c77e82f300761f443458fab02d23b5c75c81d503ee07e60a48e6a82db1ecc3a1862b05ca3c0c0d780b901420be41e786530cb2197c16b88731d4600ec16382531d6605b43578a8482db016402a868b03f23a940b6816b1d553a9602c80551d7e05a475641f9803207e40ea4ea380b2015476382131dbd21ce0508017026e3f423a3c1990a5d0f3e3d9874305ca0b4c78181af06b2028c04b8055079e21cc20a874707ba12e4734c1ad1cb921ce3a184fb08ea16ec02a86550bfa33541ee8872879f0d64751805900aa39a41e74ea38146025c02c8055082a0f342dd8e699982084c6644743814248c411644fd89fa1982169c62b05ca1d0c02a810d035e02e41698eff05e600ec3e88fab0d16052476c81691cd23eb475d47d18d5e03e2169c62b05ca01547818ea3021a06bc05c801706b6001c3e882d31dea04fc91c8ea49e0718ac02a82e50b7e16c47858f0286a3452c1a84f039e120d6c7814f0b8c560b942df82210e87016402a8f0b1d8d0b96172862b06ba06bc08683590146025c3a184fb082a0f241e68f511aea3d523a1c2e50c560d740d7810d0e8635d47a585bf1fd206bc7d1813f20713d2e6ba835d1eaa35d47de91490d3e052436485bf0f763d2a7aac1490b7e3d9a6f8c097001a37c23a1c2e50c560d740d787b306b211ac3a180590b5e16fc7ac81491ea93d6602c821702923d827a8c05902923d623a1c0a3012e1d1c20a800300b20f2c6db85af1bce42e410b909885cb18ac1af835d035e00bc00187b3021a0d6402c8fe5201a1d0c7a890b505ca018c7ad87bb20b93d461ac835d06be3f946ba8f5105ca000c3648f5b20e53d461ac835d06be3f9400180b90f763d6c7ef90d68e870d741af874302921eec7bb4743817205241af80591ebe1d0c7a8500d821a3fd6315835f035e02e41ac8ff508821fec6a8802f00b2452434f814900c63d7c0df87b91ea13fd6315835f06ba06bc05080171fea12e48d4813f2099402639584369feb18ac1ae835f035e025c006808d02923dda7f2cf071c693f4602a8e5c9d3b19dc33047b3835e035482987b3035e015402c8ec3002e087c09f8e9d1dd11fee00d800d07a23f423d9c62b06be016c02c8fe50f661fec85486c90f7641f23d9c1af1fca18ac1ae80590f66428c90785bf21951ece0d7802f1fca018c2df87bb0f653f960d780571fea04fc7d18fe49feb0b940d74fe9812e00341e5808c9eb716dc6f34d7581723f7a003c4eb000d0b9605c82e48c573d6c0d780a100b6005c09f862b026e4142315c017014206bc3158361026e35d27efc2e5241d3f6e00d800d09723f46220833c9f8312e41ed4d75827e016c02a8cc3012e01640068d750a56409c821904b011a0f441e98de7042640ea7ddc2b123393da60a481ae9eb706bc1ac80a30142025c02d80171f7610547b48f5b1fa23f6c7e084b9235214aa7edc05b0292342a7e8c0a3012e0d6420a805b079a3f042df82131bed3f0602d8055198616ea7adc0a3012e0d6420a805b00aa330c0d780591b7205247ad8fb1879a16ea7b4c1af00b601647d88fc10b7e016c0a482131ed13f060a48f5a9f7b02e46a84fb18146025c1ac8fbb082a18ac0d783cb07823ec21e7c4fb079d3eee31581af0142016c00b8fbb026e14aa7ddc13f0142025c00b800d011a12f41e583c11f623eec6bd91a89f77016c02a8cc31aea0f3a7d8c097001a022c09f8115005e028402d805900ae005c0fc8201026e413c80e90312096409c7f482f50d9202e47d5869a8c5718ac0d7400789da001a315c05500b6028400b81370c553eb604b800d03ee022a7d5c16d0d153e8e0508017026d3b9e00d800d09763e8a759c00d0032080c0cc4d3f8be6111a41fc58524d906be41f81af1dce34fc7594f9588fe3d0e25f841f088d) (ReplayFast.packedGroup 6 0x4b5e307866ea5ab08ec969d2d30dbe092a969c5050eaa14727a4c5991e914b46306926ca59f0fd42cc85c2a59b08ec12547d38fa6190a965c76f0ec24b1a964c19104a14b0e2c092c28e8f009c00a8746a58f141c2cd8576a58b02cc11b51c5a38a190a536d2c50b12161c53652c5952a162c61c52c38b0a160c53452c1a23207b23a3c30d05fe1d1a95fc52f0aca0cf295ec4b1095a12cc60d52bb8092023295ac4b318454ace2598c20a55708ec93b52938b023b2a948c225040d4a2e213918c9eab0c6c7aa52878b06160461d528381c6203c88852778306092a7cccf9902823c9a923c3e107da170a91dc18f23e148ce0718f86a4631b8437187310c86173c21d4f558c861e3437187311ea944a6894843aa447038c76e4f538b063d4a8e1d1c308793b764078edca21f038c887520f87ee0ed2905c30507d20e6a8fac3ed0b5147962c08718a3b7106482651cf831e473631a85050b02472e89f851ca38f08ec95951c18b023b428d1c6350a0a16047a4519b8b5e19ba8b8c509229b186c2fc50e78c76439a8a3c7e1049a08ec558513782c205744b4512d84762aca888cffd0c45440611c901ca1e30e8420083dea1cf185c2fc4fad854e3eb285ec7650e9a204a7aec6771eb93bfe33a8efea173001c43850b7800e21b241ec007107942660038868a11704cc7275083804a005407750738476093a837c429005139262c08e48a0cb0a5c6c4505d8c160acc334505b861a0e82828c67b0cdd413e30d8556a09b18d428386051d9d412e8be8da2a08318e4942503da25a1d9281dc2b1230e45b46d1503987da075c01383a0a06345fc334502f829e471a76ec6230ef646443958edca04f175c21c501da56618a280ad2370c51404e38c87270ef6459c84e500f9ec60e82806c47101d940268e1843a9d1301847445001a46639ea7ffc6d904953d4e2838f529ffb22d43bd4ff9885617e27aad1c10bae3d527fac2ab23393fce215810723193fb62f9810701a53fa6083842b01a53f9e262919c9fcb16045db4fdf8bf647327edc0dd24753f4600a819e9f9f1a0427f4fcd8bb619827dec40107da1eea7d6c5fb23c93eae727917d24a13e8e1588b729eef05c42974f019e0244223fcc23b01c61fe27b4c3371ecf065c2974f619f8a3f3c3328fcc9e8f3d1c3784f5b84621eea7acc72722ce45ea7aac0e304993d4e31a91469ea30ac43c34f4b8c064472799c0e304a13cc60af89269e5f038c796c43d1e1749841284f07800e2162781c09903ae008c09b4eff8c1e19ca77ec0c301e13b9e5b4859b16dd3b7689484389daf1d847474ed18c663b2e301926c9d8311549054df580a237d2429c65510a5379e2c08de69acf01d46b34ebf806a3b4244ec5ff11393ae625091109c2b054c70a46c581561b12759c68324ed3aae2c092229b3f05546cf4ea785661db23b5c0030ed53a9631e91c902a208b271fc0551c7e01641098cb49d0f19ec74347a58a821e921d6c58b075922b633b88ac9d4700fc7a94e9f8cea45c274ac39d0736108417f84469d1f18e43b74e8d832207b2745c0d504a13a1e1608f8c9cfb062c2c491f09cdf008c008819e9bab185c6ea4e6d82de06e2734c5f704fd398605680909cbb0fcc0ac866d09d1386626e90669be301340784de78636488a6d5c4a712a135d60718be49ad70c6c18c89ce9acf01540549136940302a470c48738a5a05c40ce47fb8842125a3e8c15322750b4e30182d28f771a0c2e1438d85ea0e941c647b98a8a40623dbc17703a91ece00a80e88f4b179c2ef85ed0be61d0e8cf81b68d8b07d4315c04b01150f4e1798d6d0d520df6386834a85cb01141be806c835f02bc81641ad8b0e146a01dc6050a06280431240078e860b9402b80070f6618ac0d783590f6e0d741af87d10d8a00ec0d6887300ae015464185ba835b015c25c81ad07a60f2479881411fcd0f4e02b887280771b141ac83d30ff60f3401d43d386b20d743e8805700aa320c2dd835906ba1f441af805700aa320c02c803b1ff20f4c6f3821320011b161ac811506be00bc02b80a3012e016400d800d082a00ec7fc833f0a2a14b47f681bf02d21b2434d86c50292064c6b38f328e87001c31581af0f4a0d743a147a58f66001c31581af0f4a197c32c865d00ae0154641835f0f721eec8008de710e7052479947bb80ae01641098ff885cb001c31581af05ca1eec3db47d180ae3c1c6a947bb86ba1ee602c805702921ee47f985bf04263ffa3dcc05700b23fa479685bf04263cba3dbc0070f4b06bc3a1c05700aa3e8c74342e5800e0b9402b80550c5600ec3a187bb1d191d0e02b800700aa0b941ac87b3190618ac01d8f071dce18bc0d7846b1d163a4402c8e8f037a1e9422f906485cb0d64315800700763b9c783805700aa320c3d981af01aa016400d800d003200bc1af8ff90c5e35ac172847506821ee428a8fed037e05a4364869b0d8a05240c98f3303b23d6c80081db03aa3ff2172c0070c56015c1af835900763c1c02a8c830f660b94745900085cb001c02b862b06be01648208ff88077015c74a835d06be404a003c7430f661edc00382e50c5e06bc088803b01aa0d6423f841f1fea111a172c03b035e001c3d980d506b2028c04b82e5082a3d0c6d546f9897e111a172c1af0f6e0444315835d000e016427b82e5216e35d46f88f5485cb))))) (q (q (q (ReplayFast.packedGroup 6 0x510e0e7829ea75302649d4544184560722a1fd407046d50f604d8236a8771d1c1d051b5a3a246d40ee8cb8829f053c064810a9c87008c721543985fe00a2a1bc39f0a160bfc29754358026009c95f54338462083aa18d4070f7550be118942d83ae081a6e4d1d11b9141be1858398819b015c066906ea857162c4f2541984f6048c1415199836e46621f7c3ef06ad4546a0c8aa4a1b3182c8a850d796fe0ab458b4ee39dc6435c1ae90d8a8534e5424d5427a48e0e72a12c9dd141a0fdc4f5540b8c3a504c2fc53f3a7e6502aa11c2b115514fe60c48faaa0934fe4758904920a950860c49250a83f2e9c1588b56a83b27ec1e78a06a83702641655419995a073c5bf54178c3e3fe2a0ad37124d9504e121941281430164050445988b211342fc5407813616a29fcd40727f1504e1228028a8230f9420a540f800e1f3a8d3d1a70459503614b8962a8172ca415c8ac29dcf3b9c5b5540996f6166c5bb538d8b064e32a03c1c3037a3b0aa02c61f085609142fc51998c3e4662a01d25116b150060828278a7ff187c2fb827aa7fb468423f53fb855a246a9fcd09720923b6a180c24706014fde02780eea7eb2c7415c8ab8a7e70acc1588ab4821304248c653f1818a031c2fc53ef88520c3a825d2510562412a9f6c23d04762aba7f1cfe3230d457e0d5915ea7d716c410353e9941a06ac64b40a180ae02841658278a65f10b41cd4e2783224cba1c9d1351c4e0e4c89c53e786324c329a5c191269541ee83090810aea41ea2bbc5050aed4f96319863518dd4f7e18d93dea7c7134c45652e583224b929ced39d0f154eee9dd81eea7c34f8425184a518454f8662984af18594f7e18c8bdca7bb0c6c18c8bd28d2f130c34b53db8a0e15e29ecc68305d54f5e90e8ed116154d9e31a84a526cd4d269a4851ca7ab0c9422353d38b124f4a97fc5050b024bfa755c31121823aaa9e9c1910e4e4f063a6916704a2092c06a85d52782111a88dc58122354f462c783dea79f16242c08aa0a79b19dc33953cb8cee19c29e4c6771f1942f685e93bc9d9f181c76752b98b12160453d511b8c46446c95c51778cee45da9e3d26108754f169ce86d89a7734ec3a752f183224bc29e1c5c90ecd409e393913d0e5a409a9e0c3110a414efe2c78fdea77b14142bc52d5831e4b52986c63526194eee36a8758a77312a42508be0a76f0c641e753b583224b4a957c76f0a0a4aba9d9c1ab0a6d4ec6722873b8e7615da9d7c38b07694b0e0c489d694db4b0c53653ad8c6a44fc6f353ab847649c29d4c0a508294e9e2cc84c325ad4e961f5839ca74710a42fc53a187c20e729cfc38706220f529cec73509114e6e31b8635185549c606f927122f14e6626185770b324b5a9cbc6330c6a32b29cac3eb07354e4e06f9178a2570a14895539189124e3e2618672a71b10641c5831507ee10dc1da871b0e5d4e2e26188aca7131d243115387a70e162c2c18a7aa70f30842c28a628f3704143cd51138832444a9c2c013004e0cf2953c5fd254d4d5631a9354a707395c371824b0ba2172c936528188324a02619cc330b0616145334c339866162c547538193ba062452f537f8c6e18d4628537d8c0e1814574537b8476181c12d537984560b529bbcc79083231729bac0070f614dce254843ca6e3180c303860516214dbe1f583ed25ad4db620f90e6830314340c0536b855619ca9b4c6370c6a322272bc7851cad43c687883dca6cf1e2c39a91129d3b17f42c68e9ca6cb0ccc9b1c2ff073545fe8bf824ca6c34d842c1858514e14d86551858b188d4d7e9af85830b0a29ba9afcaa10b1631128c5c4170bae462a9aec18904954d6e2868509203d462e8c58446a6b305d40cc5357831e26629aac6330c6e322a9a9c18925994c0631b9300961b18143038b0ca6a3036c128534f85fe0e7a96bc67525ad4d3630186071629404e80985c50ba235329a5d2e7230d4d262e590c0a68f3ff431451c58b1247129a2c191031e264a9a1d343094a128461a534398f212ac61651c583224712288c61d0a2217e29a0c191031e266a99fc4ad094e31e299cc5f30bd24ce299ec3f709e14cee2c28a82a67306cc2ab5337895a2ef2621c6030c0a310a99ac1891411447688e93338b964072998c0db124d4bde2c092f6a65f2134128532d896612b461a532b88ca25da993c4ad264d4ca625684b317254c9e2598c30a64b12b42598c36a64712dc210932180a2013422347478b1a1d1a98fcc5714ea39f44f8531d8b06160460e4f779eee07527adc58d073a0e7c1f083ed1eb61d1a98dc5911eb54c6625384ad18951a463488624a62f166498ac2250b854c4e3a49186a62312b4765522b8b0248ac4094763a58e1d8c981530f8b121c6245ec8bd0ead26260c8818f13114c3689f8812a0af038c82b530b836a155a984c0df08713dde2868f76a20f1b8c88352fb87c24bea37fc74d0dfd4c1e0288340a60b181493653038b3618243335301883249d2767c23b1d9d4bfe0c5911ca5fb037c76e52fb88120e7297cc1910b121f4a97bc58514994bd62589222a5e749c421e52f1831e2672977c01303694bb636f875523e14bae11d860d0d1d4ba62568c58a5cf1dec8c8824b0baa4472972c18f131d4b8e06d8952a5c318cc2c28ecaa54f187c95352df8322471e8e39108a5bb18cc32152db81da348296cc40909fd) (q (ReplayFast.packedGroup 6 0x3df424a553d895a2e7aa9dc64129e954e625384b1169d1a8631d86a096b7129c2568b5aaa6f12b42538baa9ecf165419c8f66aa6b0834a99c0ab011908fe26e8d4681af08fc06b824caa6312b438c552f86be364aa96c5ff2a57038c47c55299aaa38846a95527803e01e4007807510a603622ead20d0baa147aa92c58725cd4d161588b529b2b01446ca8340a66b4d1499a8a8aaa47175412555218292340aa8fc0e312b546de2c491b6aa3b08841098e02aa37021c1075519878a0d0aa8bc3cb1c55545628187eca61b1604986551389ca37faa88c0e318b9543ea4f8a52aa1b17f42ff8302aa1706444bb550981c631a230ec61d0505541e22e84612031541611e81cf0549540e0c78fe2a76718349d95105855a441416a81cb25215406258913c89230c2c24883a0a9ff035436d54fd9c5a53ee3e884948ae316642b851b783224b9a864d1b7219153e60998786a9ef011c04954f38ab225a4469855f12de53cca7ac18f25cd53ce2ac89690b0225b2a0bd417005141be30b84e70ce51a5615c86070c5a1a548c347ef884e41ba316c1ab0fdd0b7631682dca697180c2c4934aa9e30b0408054ef8bfe18f425b8660902b131440a53c38cb6197c1054f3d947e063c4c34d3b89461064282831b035a0e2c69d4f378572090414f40c78186031c24b4dcd881237325e4c1491e792c960a4813f1e6d2afe5e48b2505722afa451c60d0356228a333c4c522161cd49e18666a9db19eca438672a9d712c438c4cf1827e05246784f41827e05247a04f8b9f163c4a7c9c1411f253e2e0a08f8a9e7b04fc79e54e9831e062451554e78aea21aaa72c03100c9538e72180e884db06ec0db826d233d538601180e8a9bf4fc407454dd82ee1acaa6dcea50d5953660168064a9af01fc47754d5826e533e00894cea9a709041504f7d82a604da748cf7d1d2239e2a68d17d0541533e012833e8603009c0128300a99b05dc0da54cb808203baa64d4c9177e057c49754c982c205744b854c78f4a49242974d8385fe4e521a9c59106a5097e6c1825ea98b12d42668496a98712dc70c534981aa47da973d2e70b8e4d22973d2e70c4953062588edca97f494451b41a180a2068212fc0f904bd52f61f58398a977166498d54b9894e1c62a5bc4b31da1527e28287550ec2527c28e53d9854e08c49ec54b5a42e0a82a59cca10b0e3112a58d19f037152be17c834a9efb04540898f7c8ff712dc3fd54ab85820a4aa51c591229d4e3e155938e8f5b12a476e403b80761844a51403b8076005c0068621295652bc3d6883d0c3e1184148927ea95f00eca55846f107952b615694a4a95705843ed54a981c645eaa53c23b291d529611e82a08fdf090412d47a7825e1dfa01dc7a70076184423090b680771e9c30d800700761184433403b8c3e1e9c003860108c2202411d803b0fde3d0c667c0d51a991fbe3d38617000e118443887db0bb638fc0518097082a21542558ccf0fde0a9ca52857f0d064c6c3308599096e0b4c262885ca94b1e9c30f861708c2001c3ed8871101212ac319921c999f162c768403b800e185c23088710c66187c40487db0bb600ec42a84ab243a215400d800d067e025c2bf858b0fde0a9c046852d286500ee18880071c7e0ccc25f8863007616242bf8ccf0fdd1e9e30887a729471f6c85b846f101b057c3df47a78fb6187c00394a31012203423784a925fa1e9aa51c6010c461dec8c8800722f622fc2379288a943109c26e845ca92f12c421e48a98bea179c13f48a58c7208f43474861a32218e411e868f0e32127c8c5482d9d8614cc77647db8fb620b445480070ad22182451c241055a096a416c00710c215944519497114a1814312877b23224a6c416549fa77a060c0e58206a92f001c2b08860a92717d414154859a7e14baa2ac10f24d115de2c08576a77b16049de4e9d8c763a7298cc4b126313da62cb8f689027160440951458b2645126b3c1591acd484625a921087b318cca2a43d787b2196c1eb47a186c200cc03241d3822640ac1af91491aa2002400081d289e313c43d09180961b527c25d8aeb292611a45899497290a2bd47ed93e31619527ea4b8ffb8cf23feaa4ec4a50e4d521633c84b52909526e8ae80eaa933010403654978b5e345aa4ac0e30fc1524e2358902a92308f4a47c0db1a9952362d280a6a9170e5424a548989ae37faa43c2c3014d521626684fea90713143b65481808a46e2a3fc07500f60f72a3ec07700f6126aa3dd1e11ae60f52a3cc10704fd505ea099416a8ef17dc8c1530189464c02a3acb890b362e2a748c115021e3a42a39c5f50bce09f2a38c419087551be15888f0a8db056416543e187c21052a35d1b912c551a60db8278a1af435c5e75467a14206fc77454658a1a50d2a31c58d041a14bc28681d6a747187c9d15461a80e170aa2fc1d7041951760e78e52a0630ac4818925083d3073c0f452118996419a81fc60524213a6e74d903f1cf546d60e794211e533ca42bc46d3997646d4369545b847a5132a2cc46b052d515e19983dea8ab18e431a8b7ca8a70ca42118446a8a3162c2c28b48972f162c2c28b96a89f072c6d14ff98c363fe2a1ac58d286950e603d9438a88f18f4a23544d85620a826e4ccbb045a3724658544b812a08daa24c27b0f360a5aa23d413112b109c44a413d827a1262a22c7470735) (ReplayFast.packedGroup 6 0x3fe2fd82311a26043414b80fe9a27214c06485ff03b234540788015009e344c93d83a30cae17842df87a91a79345668a85bf1a7134562df81491a21214e2c8865906ce060c10680c90cae17f42fd85ff06b216fc2d8856b10a6344472a82211b7e01642a681771c820d7471a833b07b650e40278cf7829234e2429c5fb0bfa0d642b585b106ce03242ff823106c20d7c67b8d151a46043414b88531c1a4fdcab584570222352a691c5fb0bfa15ac3648d230a9a383414b81291a6b052469a4d238bf636b414b81290292348a68ac35f06c20d642fe85ff03b21a6434d873f0d4e341c1d183f7074e0cec7198e3109f2113c24084c71c7133de68a8d0b0a9a088467b48538bf6214a69ece350756392a689c5bf1a2134262fd82971a05214e14b8e0a8f530e6c9ca839f014a04dc24b45b38bf641921b6c04b0bfa17fc3d443678bfa17ec2c885bf06da0d9c1ac85b10ad616cc0fe8d911b325434a9745b38b6636646d0835f1b2615341108d7c8b670d640f8955b1bae087471e436786da16fc06485fd0bfe08c40ec85b31b3238d48ac81f100a20d9c6888853213649ea2d9c36d019217fc2d98d131a7a34240a48df11a6534f62fe80510bfe07c442983430746032411881d906ce37c493d8ce9005e0194351872507f5344e2ff8d9119ea05246908d0d809e03c23d4c2ff2a3116ce1b681fd1b22012c11885b3019217fc3d48065005e03c469047a98bfa17fc351872507f60e8c35ac37906750db62df823100660db40fe8d9906c216cc032921f0d461c8c35a86a91b2d1ad60fe8d99019217fc392924f1b3a0fac35a839d011203c470a8d21027e358a35ac4930d6a358a2d9c5fb0b651ad62ff813f1a4219ae02380f086db08c42df80330622032432b859107be0db46888cf506c207c41b3885300ca1a8c392924f0cd6344a354c3a507f519ae9ca83fb074a34321b6c0c9046207641b683610b62366472a81f1043a377a1b6c0330bf60db46cc8d6d0d52487c03285b3821a41921b6c0330bfe0d9c032869b02921a9c6f88d6d1a710d9e2ff810d022a4824ab54257aa4255aa081c5fd0cb208cc2c88b471a0201d495240c98bf608c4064810302520a5a081c0c90bfe040c08680ec820703240608d4b2ac6095c0818e0a84af009400885fd0bfe1ea41a08367080e38340e98e128207558c06480c11a9602dc33587a101ff16fc70940c9802e007401185db0bc617ec2f08233046203fc14b956b020603240698d4b06da029c0a8827d1c0e06d4a9682571b590db606481032ac608c42fd80ff052e17f47378d890b7e384c05b80250022008c2ff8d40819317ec11880ff052e55ac064813f1add040eab1823101fe0454ab540ff8b7e008c08185e30bc203fc06981510bb608c42fd956300ba04b41478283036e054c32b864d0bfe13fc2a693fd0046040c2f185e101fe034c0a885db046217ecab1805d025a0a3c1418561036d040e08180b70bfa39bcab18017003a2d1c1b6810d004a00442d98d991a4234f40178d5506b21ad26aac5fd0bb617fc2f083411b220d843d086a30e4a0fec1d28d9707d60fa422e45b3816e17f4ab18017003a2d1c08680250022008c2ff85b31a8335541a085fd0bf616c42b58d411abe1a64a7286c90f420d7c6db854d1c61357e2fd85fd0ad647bc1aa85df0bb64c2c12980f69a8314c46af95290a9a08846a04d55aac600c405b80250022008c2fe85ff06b20dc403286990d4647bc39283fb07460d0c2d88561036e03e46af8d551a8214cca9445b3816e0db40868d590cd6558c01280110bfa17ec2ff94e50d920d646df83410ad6153471a835d1c810db600b801d0bb617842d9836d2adb040c22e556b8bf60a5c694556981c6233aab1c01104660bb4ab1556588de01baab1c23104665594ab155678bf60a3c6665565802255840948cccaac716c46728cb3029232bc0fa821d198955868e9955c806b33a46908d391a6e00d41d380811af335e41fd555fa4be4924106555d8bf60a5c6664853804e0054429550d80965432aadc6570bfa17fc19d805107b60bfc1a055598bfe04340768297022a34a2aabc009069551bea3788f29193555c4644aaf85620acc557555782be05744e348c991a60584464555589d204f40535553825648a2aa8c0cf026d553e0db8282a8470acca11554d95de2d641568ba8939326244e4554b815e04ac0395501815e4d9e022806ea56f02bc03941a18682009c0d052998026009c1a0514d896212cc60f509d8b064d9a7c4c41f22993ce6071909c8fc7038ca8047c58f8a4adc3f148798b2621e2772c1cf00f601d403c807700fe3d9479c838b026620da43ac4b1096612b443a881911113b4e06d901290f312fc199947e905718dc31c882a90ef3b4c43c84a110ed3b4e25284ab112d3abe11e92709ccb12e424c473b8716160c39d8486827b18f404f809d00f601dc09e4e6383be07747cf4e5f8582378a1ddc07f0775228608990028fb31f647c4452b8a563b92442ce63110a397c0ed8e64910b07740ef8eae9077027406c82c6900720ec45088852532200a0a2c145049d3ab690b94a49cc7398c75681e51da55526213849caa8f063c7fecffd230d55160138025048d550e2c88fde9a7f12fc1998d3f2289550631a858309661c6296ac58125a954fe25684b116a138b6012842d1c5a))) (q (ReplayFast.packedGroup 6 0x33a4032835f1e3e1e946844001800a000401880f71e221adc92487110a62343c78f85531ac534f61fc83a309f2131e24084c69a6b0884793470f8e4a493a1f3c01500d9047e08f8f1307ce358479343e7823e08847894375957e3c5a1a8c35b1b690bb692981d6823f047c0aa8f1b1ade286408fc11f01320d44176434d9a6e3c6a176c2ed07ce3c9c786809906ea3c7c1a685311ad90dd61ba854d036d0f9e35980990026047c69a91d2823f3c3472d811f02260f9c79386b302de3c4401880630d3247bc6ec8d5f1e350f9e72d811307ce00c46a78f1087cf367408f8d97056a3c3c11181511e350bb60da809905d9047e04c870f1e1a36941f38d3d036a004c08f91d29a7b1c3c69e4da58e1e3c3404c810d1b4a396c8e98013143206d26d2c70f1e1a36747938f191b4a09ac8de470f9bae1c3c72d811307cd375e0dd85471bad376607c8151240d375ea668f151b6f0874793470f9b6e14c404c85470a9a3c9c78f834d06a30434816434d813237e478e8253069a3c8c1c18350869b0bcc1ad8223069a3c6c38781512292481c07e4db7813235b60db82ed80260bb21f3c3e703763c641338d6c87cf151c7938223043a0f9c78d4d5f842a357a6d2cf110386357a6cec1131e1a05541118f1a9b33115c78f4d9784a653346c8c21d1e2935bea66821b1e2935b672d8f1b1a9e3c440e18f170b62358e1118f269a9f396c0b7901724923c7c2988e21240a3c7269cc21d1e4e084478b85471a9d0f9e69c8f14871f08541118f171e4e02cc1f38e3685eb0bd41c74d618426357a1a8c0b106ee01bc78e801305e606dc298835101f5357e2d88f169aab47549374d4f84323c4c6aa8f1f1a9e06da6aac0af1cb602cc0e98f229a9f08647898d4582f205ec6758ce91a11350602a80af014d34f678c826b1e191a7669e869d1e2d34f61c2954b1e312afe2d88f268d3b084410982171e2a3c4ca6e8f2686eb1a7404d8375004e15341ab4a1984d63c62185d2ef00dd08a611b85f703e2489c7898f110be617a40eb830b014a0fb41f483eb1e4e3c7c2ab8f251bfe14cc1658f1b0cca2afc50c93ff050606fc1148e5a86170c2c21383a089230fac2484d39a99a34de1338f189a6b04ac78c4d3382463c6208fc11f1e3134be89894a49a4f04ac8ab453d8a8614f2691c3690f71345633b80a7291a1b5c6ff41b38c6a06ca689c5890b0e29c25e4c41f2a0d20765e4881c96f33e8c5e14b11a68a2e8255fcabf16f20ab45884d1196162f141568b74957b344455e82b91645344615982b11561342622a844b0bf133c648293fb125d2416a378904995f4fcc86b4a85a2122c2a472c0e3174d2246071895c86cf504c8c1429981b6038c47242578cee41ba0d9c6370c722d820b3d2211fa9046e08d8fdd07563c8a08dc3b3074a3c8208cc11920be085483141198422086c83540ff9ac21aa2064c02702f650d41a1403f81c6224201ac0ff019217fc118803504a6559c1b382310bf600d4129828f1a5200fca904103a402515201fc231006a094c07f9567046600fc688403581fe08c408d8119006a5574ab38103025a32cc133814919a232bc0fa821b1989040e11880ff006a559c08d80c90cb2164414c955f0366040c0268e248207046c2c88659244e083201ac0c90bfe0d9c08d82570462342408c86590b2200d4a6681b51a963624694820d02ce02e454280391d461abc1b9837b0d1638341798e0a806b046c12b82311a1204642df805901fe03242ed85e30466076413e8d11002600fc02281b70a9a33dc4299239070a344c0ac810307d633c4699835b0069344e32b864d0bf617fc2f084ff27f93446ab2956084af010c12b411981fe08cc11881191a210a662ff866a84af17f414c411b81fe08c408d8cc11a1236b208dc11b04ae08c407f8d11aaba0414ab34257823608cc1188119823204846848ce304ad34262fd8d0890a734d4685411b823603fc2fd823110a60a5c6888caf029204a46594d11846217ec08d88531a1304ac14b4d03802a0d5a67bccf71a21214e07f80c90bb6178c2ff823104fe559c68181491a520d9e09394ca823707d42d88d0881ff17ec11880ff03ea046c147836704ce16c44298d09843208846f248539b4a08746e3436790a6046c2fd8231052e048c1b3821b1a9d0d9e42982310bf6046c14b812906ce086c697436786ce214c0b585e30bb608c42fd811b051e0a5c091828300b2094c08680ff00ea00c406485fd01722a1435791490d161a7c178806506b215ac2df81b30a9a00a40258d09043638a2684c7a106be38c2429c5e30bb608c42fd811b051e0a5c09182830252094c08680ff03ea0d9c01885fd1a8a349c54291490d3e01941ac856b0b7e15346ef835f1bb11ad68f79268823703fc0fa8dcf0b62087470d40ff86ce00c411888531a2a019434c91ef01fe340c68485fb051e046c1298ce902462a14676411b8bf60a3c1298d09023603ec67640ff81fe214c1b380311a2a019434d86a703b249ec6b683a30d6a08c468a885303b2344c07f83670062019434d86a71ada1a648f780c90bf617fc14782530292348c078811b009e03ec6a94d239a2a214c0ec80ff24f60e9c1d183670062019434d86a71ada032432b85e11a6634dc3d4c2ff0f511ad62fe85ff0d6a382a689c5ff1a25345611885fb2ab1344e07681492ad5) (q (ReplayFast.packedGroup 6 0x142c9ad524589464e3291cc4a325011446121851088171a142054fbd8b1e3ef2446c88d24d146160269184a443012c17f83c5067d39a60a88d0085bf0b6416f86608bd317a4734516ba2d643ba909c15f02c224aa864c4ab063643221d4c4190f1a4c0439e83a9090d18b6306862ca413156440252078b423a1a902c4e11bfd47562c882311caa50ca8e9c4ad0e4d1bae3758285036e50028dec4bd0d41460e2538133273945662849144a27f140c9d9509f8bfa427a89ac2ad226304fca6947f78a06161c89f87f6a24b04bc90840f38bfe03ca88cc681097a4b6288ac08707250b9e153868305cd435e0719496834301440d050cf86760d040259134a13714744188f2491432284774500ba016044c779508f8972164c1cb832707b9420e2c08589149d41ae283859b0a6d41960718ba88f131e2424c506380fe12cc88c81eea0bf17ec30887ef0bf1405e06582469fbb075c1024fa38b1654c26ebc4451bad3cbeaa283068dfb1bf437d4f27809e1114a4d4f25847a093a791c463201909f6309828710160b042af845304fa09e412181b69e431d0c13f4f1f9fe2044c7614f1d8572290a78dc18f1e293c6631c824102713c5e26e84b910213c563b786430eaa1b8c7884f138b1206443a891911e23548c28e4f0f8f3a464467987e11e1b04fca264e8d974e11c44904e5ba9ea26ba72ac19b033e164492e4e4ba1b6423c0de90be9c730dec19d4e37a24a5292719c4ab267938862c093e69c2b17f47b494469bf3521c12b948c9bbb169c3374dd98c0a484a50cc3eb143136de09b813b02a612526b5cd6b1b6e279a6ebc04f21060d026dbd25b1ad60c544eb4d6b9ad6496a4abc0e301b6255a6d2c4b11e5d36661ef84b907420f5a6cbc2c70ce533e615682b9171d0ea61d283a919f136463638d6c8a371c9c2e6851a9adf161c2c18ca29ac70a9c2c894ee9abf53ec93e4d57808e023264dcc9b0976118c2328c9d02be260a64dc4bb1aae326c232815f1301355e25f84bb1aae30dc232815f129d355e25b93550b06127c3fe4d558b9249b26a7c617279535162ab859905a52c5e9f98b169a7330b42c58a8899e3063c67882509a6f3b6c8678361219534d602191b89a674eec28e4d2382b21af2675c58f0d024452079c68101e531ee2c092ae866b0cd437c4c758ca20f7a3d9cc8b18f6181463a86bd191627f4645860518ea348c675857f0c0e322c5788c7b058a225c3ed87b30c0216242c38a81184e19dca898b4722e63452691cc8b0c0a31d4a7a8ceb8ab231ca645cc7b0f66345a63dc6050c06172c2e38c7b190e322c6408a07031e092c36f87550a3e33ac2b08bf899e320c428f4c8b8c0618142ac8c868f671ecc3018605190e322c2ac86031902180c50385810b96063c9694ceb8632117c62a47b38b421eca674c597040a083c32f903907b5338606d913c957f0f7c1ed8a1985fe0e82482c5c50ff91ece3028c750c0a2d7c6f182ab08be313c2e585c9096218a43bd8cf30e560a8409f84388f4b00943d946b786e215348f04405880a44ca173c23105cd1a762108603088e0c449154145847a16040c89505039e051474645b7a88e0a3a21ec4b101c61f7c21e45558b1601fc25992c0871f165429743758dba4d4a1a6c1cf1e6d0ad625884ad18b908a62fa85e704f507c608680ed1d3505de06191a8823f241467882b30572241a015c0411bb90006000825306ea375c78940018d3a00040158f170aaa02d2015c3751e2608a47868001005634e478a402b871e3c6c1ba8f13023e08a4786869d1cb6044c1a6817724723c3c15a802b00623c440f88198871f088c6af8f26823f047c7898375842608841ba411f8002025434e8e5b023e16dc78d838f1e4635146b745b79a6e08a478680010d3a396c0dd91bd1e22070c78b80b30a9a3c8c0e98f1e845308a42db8f128d5313b426445b79b321aa48f180010b6e02cc791869d1cb60d7c9228abe8d531c7c00085b701663c8c34e8e5b08ae114c78f8f2506be493a2dbcf170b6e08a61a6811f1a662864085406780660d840334001800208a42dbc2131e2515562d785548453000411485470aab085c79342298002353c0db40019e2e000411486b71e2508a678b800100b6047c1148d0107e234d2114c2191e2903fe019836101fd00062df8001023e155478a8079045115562aa8f211e3e1a7472d8f2306be000408f82191e2633846918e370ac2539c79345558002047c03d82299c6e358a000cf1f1aaa33ac67485b70cb6197c0008d970b6216fc7938f2304423c4c3d2955f1b22152c2b085590d523c8410e8f15045215542fc46a98d3a396c1af8d570e1a1c8c35483fb1e3a0e8c6cec4410675365e11880009b2353348de820c800316c4793869d1cb616fc791943d04423c4c78c82db1e3600046b745b799d633a46c8943d0b6e365a6c8c5b719d633a42d88f270b7a19840f98d909b2f0b8c78c4d6d86be019a6aacd551ac73c4c2d88d349ac3016c053802106ad3556298925f1e2a16c46db4d4f82ee084478a4d459e320006129826b04ce098c78680011e35348e2a38ce09a1f0bf469146b78a9a35140db455584c63c622a8c5510aaa17e21a6c6b7004606d435b8d0f1e4e088c1a64d0f8d6e008c35946b79e26086478a802303ad03de1f69240800b090c99c85108003044c0008d5519d6) (ReplayFast.packedGroup 6 0x3f1412c82b31a9a2dfa708c0e301b62432570c16116a12af61208f0f1d4d1ea60718b548e1745fc3b646b18f4e48420f9d4a916a5055e2138c3d09ba08fc9f3942e81a7118c0f98e110cbe118421386590ca6055c06984dd298650bc7078ec12319034e1538157157a028432586590cbe07cc1cb870b084e51f4358833527aa00a4a0983670546034a358cae1157a197c230815708ca1ea43c786b11c591b262a8827e8d63209c06a93d5089e1ac4833913b02a209e436485530446402a716c1f3054e055c55e80a10cbe3844213947d08be4f548c684df168e341c10280872aa9341e165922704f12b8623087a90ad52af623288a1854e0a5a358c6b10b0247fa358c97712f247dc4894157854e0a3c1538653267a0b243d484610cbe055c35886c9821a4f54450882721291ac655e85810d624d3406d86c882af07cc3a587a908ca055a364cd4d1eea44b2358d3f31959055e32e865f054e194c99e86b10592109c08f8ae10f1e41d436490031c1e03040ab84968d9311844138ee90c96076436486990d3647bc3538d511a0e02dc7b5808901d11b2636490a1037606d40bc817b1c592b8621386f9078a2b82358c2c908c2109ca7e849509361be4232844f1c1e1ac474d811f15c2400c86f8ee90796074c87146b1a0421ac47e0533d89ba530c910c6170ce6447e0a88d96a12b3f14087900295c30b2408f8fc502923daa385c61f084e090c8cf93d504fd07ce3d484270cbe118457080d5088e4d943d4846308c21c2c3d4865f08c2109c57080d5088e0bfc19f800d1bea48849ea81f3040a4d6c5cdc42728fa136c26f8b4683e7197c2138ae101aa111c3d4865305fe19740f9939508c2109c06a844705fe0cfc00893d508be419c22e81371a1e4ea42e14ae1854e1d2c230846308be109c32c864b129218a43bd919115c2113c84a911f0f252b8632f82a70e964e3422f846312922e6c570846527aa109c8c6933d088e357c3d29394a67b197c3d48461084e4cf49b2d4cf1b6d4cf632f82a70e964f549c6845f08c625245cd8ae1084e360c8c64b9b973647dc58d4ae195c238ce0b08b4295c308f48fb8d4d0c0e2b824a4cb9902c230d23d4c4650f51251610f821b21251ea63a587a90666197c2318461271a0ca421386590c964f54222894509be11444a485f92aa24e5493e4dfb8c06523a4a4c4c306660ce428491b91bf6252c4a7894d1292166c1694dfb854e0a5c74d49458cbe42549ea87a90666109c9ad865f212a0a9c22f87a9088a4f5423083330672118c3a5861f05224d9404d806d1d36247c0b089448f53109c32f844708ca37ec2f384510f5137ee32f846108c6109c223845f08ca4f54a3e8e330a12201426d84df1bf538ce32c864b1ece537a6fdc2a70cb2192c2fa850d0a12149c6fd82971e4137ee15382911bf6209c0dc8b4720922322577d213177605744b6474b8cbe4cf43a58463074611849c6842728fa0a9c32c8aef08be111ca29846527aa0ce42928e3305220b2429685592902232474d811f1dd241d40df81bb214138cea23829701412bbe32f933d0e96118c1d18461271a109c6af845f08ca4f5422287a524162bbc213939523192bbe1538291059215648f0882715de53249f98ee921be228486e835d127d2bbe9b886250ef6464406a8aef27da0932577c583054e484a3d4cf67018e03a23a5d33d0ac651bc99e85830f5238cc3a5864124451d2e2ac82a70cbe194c32e86290ef61de43c1919119e61b943a58b550746109c928818315de14bc26e823f27cf3d3424a4e338b0631b42c18b7b28de160c9f38c128f5351bc1d184270cbe45743d48db695df1f847198f0d13f631ac45180db15de257440884cb2937058462f4f0d847a3c32719c9c317022e8c5d480db0d2a248455c88110986132c7198b9ea92f4a048e386290ef64644928824b155a08e444a546f8aca4cf2a1ad261049d50ce1b8845ca85f109c26e8e190c2e19cc87393fb82a255429d6d3d510094cf62c3933d275a11ac6b8864108d2119c2c193fb1dba31829fdcc6316e64f9c60453ada67a161c2c193fb275950060718ba0a7f7161c99e82a708e211b49ff93fb02c22d9a9ffcf31176d4fee0b08c5717f64f9e18a843ca7ab114c7079066a79722c4688d2f518c92af655e8d10a77732440b08bc2a76b4bd460453ad99424e7697a8c60a67b0a9c32f933ca24f04bc893533d8746117c232933d29924e3621384dd2986185c84a8e0f26b7482c22e533d88c61194230845f0b0e4d6c301938d267a130c833812f0b0e461c3bd8cf3273a516c0af8912a73b161c798538d96ce52444b4533d8b0e19048ce91870f061d2c9c6933d05622e1a9c6c5870c822cd499e8b66a6b72f0c648816312ed4d165a992f516e54ce62f585e30be217dc176521589ca48526dbcdb7093541ae067813a9f13182483540f7861a03da716c5ff1f110e5e1cb8e2c83d316140f44ff789623fda17ac3a505e9358e3418d62991713ac645430b815e0c2a015c12700554c2e25f93d48da747b43694dcd8b1e37321a9c23106a5496e2c8925a881712f42055095896e4252977c6172a254b660569516a5a71644a1743d386b60f4a960c2a728bd4afe2c8945ea55f160496952a58b0e4eb2941c58d257d4a062589282a4f716149da48958c7a225292dc2a7286542f62c090bca4a7)))) (q (q (ReplayFast.packedGroup 6 0x2860ab80a1026a132c06982a709e211c49dd858118da304c5bd85b7863210f2278c65f0b6e028409a93d509be136c26584c3023e096430f80d3084e51f423f8281111a2d1c14082a701da197c1cb864128fa1964325865d0c5e157c74d8f212aa2504c0448d07040a01441ef83f50b5e13c42c08d7112e625e42cd8f9889e325b44bd89810dda1824278488d8cbe197437ed021290248a41ef45b782ae028409a865f27aa132c08f82590c3e034c3a58427054e2524238855f01da0a9c32c864b0c5e3c8412185b700e63a6c4a58581128d16dea0d946882af055c05085518c4215aa0abc0a10cbe4f5409a84c3023e096430f80d30e960a9c32c865302ae16dc2fa8551233a0aac2a082828aa32f1468885810aa208f45be41578c42153c37e8fbb02ae160462346fda68a16045a445b7826a113c26f84db0986047c30f84270cbe51f4329865d0b6e0b4c6a2859900b22e6c8b980a68b6f197c1cb82a701a6188409a84cb08fe4f5426f84db023e0964213947d0cb2192c10180070b6e502c5a38d07011208140268043025916de32f8397023e196444a8135089e137c26d842728fa0a9c0958263209e16c42d785b7014e022405a4203a5ea2fb2050c135089e197c26584c3023e096430f80d30e961904213947d054e1964325865d0ac6028410186fd111a2284953850904c638546a290b89143228450e82d324462ae65d1859b1749287697a8ba8914322840b092f518bd22868ce82d305620584773488d8cba196432f82a70e96034c08f8259026a080c37e84cb0986109ca3e90b71c2a1424389c71310221f8447280e302c23172408cb6d0f47058459447138db2442c3898161178e2f2c9818bce8e27325c64c930319391bf626589490a9e1bf43d14203823e109c32f8659004e006c01280150a1636dca1c820311291bf626584c30dfa142462186230ef2442c4588161186d1bf62658895047218a4389877b03064644679872b0a5e0934786831121ae3092050c0d3026a132c2b1847f0cbe4f5426f811f04b2187c21382a70cb2192c05086fd2aa2090c122927d04063434a1c804502591e8e97a8b3e8f274bd461242038bea04d4265811f0e96109c32f947d054e196432586530cba14bc0c18203032e504c8478713a202252237ed2a71e4104d609a84270cbe047c8338e0f231a187c1b892088a9f4bd45c84135826a047c213865f20ce383c24a918d0a9e1adc13c45518c521dec8c88cf3049a092c3d48f0d031e28721b1c581178a2f2c5939503139507ee931945a826b153c213865f092a047c8338e0f231a0c1402d812f04b2187ca3e82a724161e8c2388811026a0c3411c941301124ce40fd82050b02060c12586e30f0a18a46568b7b1ea22f2a0fdc11f084e197c8338e0f231a1254905805b060a51f430f854f0f4620441869413011208e4094812b08d611c412c80d3054e4d140fd831100a6060c12586e30f0a0d8c0b08bc51fc62f0a1b1c62919210c3632c864b0aa20a0a0fdc2a7023e109c32f90671c1e1e8c238846b01a611bc8c68259025e4d141a38362826b109c08f86590c96197c3d188110a22419c7078129025611ac2378471231a125415380d304b20fa4182834700b604bca3e822503fe07ec5a381350052014c188853f0f2608e4186934506c71bf4314877b0f021de48c88cf30e26442c12694a51aea50041588363279613b464946fd887a318a186c581061a063ca4b920d195a2dec37e8bca861b0c3421e89f68f4f4bd44f947a38c5e2282374cb1118c9153e08f84270cbe419c707918d092a196432581512aa20dc43c9430d937216044dd42598c3e109c32f86590ca6137411f8e190ce650bc162849507da383c1868137231a008c760854f0aca144a08fc2a70cbe194c08f84dd2442386208fc0d30c820a9c08f82590dd20ab4158954d01c63b7458b847108d25322374c2a701a60b2432f93d509021ba427584cb08d211ac14880ed212a400c872888d1f891ba612c82a701a6047c374949b0f462b94385815d18ba11c44a947a382c20962374c259054e190437494c908e2038c0b08edd19391ba612c82a701a6047c32f8161047a190424087a3157a130c833812f295a1bc48b386e9049a4364087888c8f47038c0ae8edd11fa11c4580470b8c160ae432f919d0c46130c3bd906719e61e9a12cc2a701a6047c32084270cbe1c2c12c922315711c2e38582a70f462b0c479846902be2aea3d1c2a701a6047c7a387a308d22f3c9f98f0e8f47197c7a39067025e034c38582a7023e0b249ea94c9054e0ae4305877f0dee1e8c334859901da0a3484a8bcd1ec13d1e069870b01da0a9c08f82c90cbe4f54265828d29920ae484a8fc5179b038c4904bc5978a16045e64ea79fca2eea385c2a701a6047c11e84711d4e2f3c56188e527e63c3c261870a9e1f0a9c06988e5158608f432f9067025e3d1ca694ea7854e034c08f865f084e0964716d2f51571096630386231eea1dec3bc906519e6442c15c877f224e1db208fc65f27aa190408f8b2b154e2c7430580e304b211c476e8b2884b308ec483948f165211a40af8b20823f190412c8641023e11c457080e31dba0ace0b08b6c82b72d6497a8b7e823f03b4708815b05923f14a64811f02c62aba12cc2c908d211ac1488259155a2ad47088edc84b303b411d8e111efe) (q (ReplayFast.packedGroup 6 0x9649c9415b8cc6180c0ad89231242241c25181330832038c21c82598e52485c15d94a482b7036c34a8f750c82052e76e8b1c81430a9c05084db0296056c1f4845f04b21a5634a869d0962248458e8ba701b647da34ec6330e4e459c768869c8d2b2ea4507892f09623b4a1f4c46b0295056e0a5846b08be484409782a704b2056c1f480db112207ec70843e982b6052c23582a704b2028422f9211025e057480984b112ba07ec486415b89b6197c0a5845f08d6119c9088e0f09960a9c12c80a1084e283c0ad861f231a201414b83e88aa7036ca8f43e981da383c36495510132054413c85531ec201cc74d951e82b703b4164829127e63f14a8f8e0f2129052e15384db0142056c34a87970fd61e5c15380a109b60fa430f815b0d2a18040a5870b1641052e9f68aaf0fa21ffc0a587e10db2050ca5a4797854e028426d83e90c3e056c34a860104b21e5c5b793ed0ffe052c6a6479787d2187c15382590142136c0ad869502c22cac56284ad0d6f18e490e469584b22c4434a8bbd02ba254a34ac63302c22ca4256823d227a036c232892c82b70fa430f861b0c02136c15380a10d2a09640ad863304b2197c256878b242e1adc3cb84c320ce04bca0a87a28d6f18cca0a93f28d2b0fa430f82a709b6028412c861b02b618cc9f686950fc62d4234ac3e90c3e4fb415384db0142096430d815b0c661f8c1f4861f054e136c05082590c36056c62e8c5915ca1a544f8415b82b62dbc62f93ed0c721f8a0adca0f0d6e18e40ad46b7895a50521f4c4db054e096405083e91022283c12c8a1d16de1adc62f4a1d82b618e482b81611751223606d889090230fa4153825916f91d8e06d86da87d30fa426d82a70ec6223450e888d0cbe136c15380a11022109c24b84c30562119458b84ad02ba25ba58bc6330f2e172c0b08ce112dd28765de88b188ca057c496488d8cbe109c44684968d3b1a74594488d854e028426d84c30c660ad4408888d05621e5c2e48161221e3172446c633056a1c9c8b3869c8ec71d8c30180a10c6603823b1c7630c060a9c0508b21047a523c492846501a63b423b1c763095a197c21383e9092e130c7dd87632a7e1f46232815d12211d8e0508ed087d3028409783e909861f443b18a1d1da2180c15382590cbe12b425884b3111a2c845cf823d08ca523c492488d8c06109c458953f1686111c3e18311111a48ac5b548b1916244bca2d4a1d854e096450e84ad09622df462f4a1d8ec6136c1538259014228745c8815a943b1d8c1538259162e53242328a1c962f0a9c12c80a1162e2df623294c8962f18e411e87e329351d8e26d82a704b22c4409784db054e02844088763177a12b411e8b168ec70ac431994a50de21bdc8b3864302961f8234ec8e50fc10fa609784db054e096405083e908c211bc34e82b5141e18cc58b823d0ec62d5a507cb7f18e21ade31c811e8d3b0fa42378461054e04bc12c80a129923b44a9f81fb01a50fa634e84270cbe1254707845d060a0fa402d812f054e0284a3e86590c9620143ca853f0d6e08e4a098b7d0c521dec8c8824d01aa283c7688bc503f6034c19a920a978b54fc2598335173712b45a14a0f89b60a9c12c80a1141e2dbc0ad84ad17233b4c232891a941f035415382590142109c32f947d0c721ff49928e15066a3444a7a84ad141d2df61538659084e192c3ca8259047204bc26d80a116fa2c5c5884b7d89b60a9c95482b4962f18cc3c59217227a1f8c06d8b1728b624642328b56962f24b42328e8c962332740b08bce957b12b45b64abba9ea26fa364c6590c961b2235bc30507d2383c35b879527f609e234ec4271c1e11741b8865f1c1e04bc4028559054e09641ec84db01421a749dd888d095a4f5a446cb67176e07ec649469d84b20f644468abd0d3a2dbc5df8b03295a45b4884469da7da197c76886031a9a035455d953f0d3a2daa55dc1fb0e171c2c55d4abd977a2db408f897382ba25b662e895388ca25ba446c259095a1e2c3939217246e18a43d1c7a3156a2c5ca5247a38f461dfca568bce8fd712b476846bf895a317a12cc65f0ca6137470c861704b1136e153865f0ca6184423484db09ba386412cc67304b2447a26dc2a70142136c44686bf08c60a9c5708b1c8d7f118c446953f0d7e2c6c5958b210c661fac2b48b188d7f118c44686bf01c654fc81346bf8c661afa4a5cb93062a2e123f5c31507ee470c0a487ea911b118c238823d0c721f8c44680db114324840b08952911b08f489e80d3095a20d60ae89528ec73844813474b81a60ac4a9f44db854e028426d47138bea3c8226dc46908e2118c076862f0cbe4f542b48611084e196432585630abe22344028e9b0986137c1b1927d070e136c0698927123a2484710892a89b705844b8896b0ec625b21b1d55122c604da09ac23d031e4aba08fc4b101c64a12069c4b12a7902860508569026a132c261811f04b2034c3a582a706c6252426d92f502c22e4226dcb9316863eec3c943638142101c2b287130cbe0e5c09a84df09b6130c08f825901a6109ca3e82a70ca61974450858106c6252c169919d0b320ac42e18835168d252e97a8c6e9143159420384c30ca6197445085990b8607fc1bc8d9891430b4c6884713814204d426584c3023e096406982a70ac21c4a376c3070f2913c662b858118b5055e4aa858112b1) (ReplayFast.packedGroup 6 0x83a562d0d701c650d255fc043249205bc6a44aafa4da1e2c2e48735091205843d94aada746505a216c63d0bf210bc2168028880b165c2024a1d8086067a507cdf11a1a14ba4e3c3d11c552716024819e92e7104c2e149718962038c3e9496d87da0e6a28fc503031e147a4aec5ff1b81252e884910d20b923f633b85c30cde02c41c19410916312c495a48359cc600023d7c15502151cce017811500c51c2e918824c8c5706446ec461b87b618ac1ea456f8ade30ec2c58a968adf16242c38a6e87bb4f3c54b85851941056e0c792ed2535052e3d28e948143060c92840818986448201bc15b0296028401b83dd01022db499f897318f204cc329843101c6525430d86d916021cd490b861f0f5d132630484c523010ace0fd87ea806f00dc040c16107b900de050815b0566118c98c83dd03b200dc238815d12bd00de231803716a22da407189b70102158c5b340818a0633c418c8569166500de01b8471106900de099841901c6525436c86e10e6a485c35d87311c8a1224a2d8ff708760eac01b808109921cfc35243dd8566052c0ad80a1054e197c32e95370ade2c845d58bbd177204cc2318b9f01c61c2c5db8567292a038c20c86d90dc21cd435d87311c8a3fdc21d838700fa0c441ee894a8e17140c4e3818f1e4a1b7c3aa85690a3e0c645c2456f81420a9c159814b0ade2ecc5d78b1f08c62e74071870b175a2714281818f1e4a1b7c3aa85690a3e0c645c1470b8ade0284153814b0ac62eca2b7c14b0e160a9c2b788b1174d1c2e153814b0ade118c0af8e8c8adf0a9c050814b086215bc08684710e162ca22b7c8f30e661b8c07187e10add23ce07191788fa349848bc47678ac635c2068c13b239240bc0688025014a0d5c22e46f58cbe197455f466799e61cdc15085d70ecd15ce0a991c885670a9c0a5855f05662ca40508bb30266056c5de933f0dea2f3c2b982a7165218e4729878d0f161cf43338eb90aea2f2a37ac2a70296157c1598b2901422ecc099823d0c72056c99f85730f16485c37382a08ae72f2c2c0855917850ace159815b02c211942b9461ba2f645f4a5642b38dea056c0a580a10abe4cfc30d82b30ca61f8436c8735242e1ebc099816118f11ebea52945b02c20aac64e8c7926ee4e4237ac15b0296157c07180db02c225b22b9c15d29e507ae30b82fd242a0d5a0a5c14b03d61b6a0a5c573054e056c0a587d1164115ce0ad81eb029602845ad8edd16a1052e0b085730142056c5ad81eb054e052a2b9c2a702c211942b7c15f120d122e67485c2861b508c59e4291882e0d1c8d041fb82760344012861f20d6472481780a502a604240a8830d06ad07ae0f580d501420a9c32f864b03f6122c148841f088e11942309453067215cc41e856f01b623ca2b9c0db0f5d15be20f9413113a4a9c85787eb239202940a9835702110a4614881fb01420a9c0718b9d0ade1724099823d231e23f22b7c2a703f6038c14880a1173a04cc0ad848b2a6e08f431c895d0de21bd437b873d0c8612345d2856f0eba15642b9495d826608f447ed4a504360a922b9c6051745122e07181fb054e122c2329331054e07ec32f80d508ca107c223831102b60284a9b930d01b624aa245c2a703f62e8424585811749122ea7a89c283f7058447e84650522056c05081fb01c604cc62541fb81c60a44050815b11fa119498c895d055607ec11e863903d6194c6258ae518be187c33984c30c521ff43bd8cf30e6e0a94245857318b52576a528921a02a1bc247ec161052207ac0ad80a10ca6036c47e895f0c3e129c09981fb12e253cc4b58605232e1dec3c08cf30e6e1d7ca5282ab0ce63e3426185990912174c10f85368523056c49084650522254e06d891085230a9c0b08290925f036c484492181c624820f5c0e3054e07ac148815b01b624bc0b08910925f11940f5892182b60a9c57082908d2b141c9d9429181c6036c58e8465120d07ae071815b01420a9c49095370c72181c32f865324da188c3bd873705223c640f58b9d026612342b78ba483d7197c153860702b6248432980a10482107c23281eb291e24aa148c41703d62e942329213177507ae06a95370c42094c31c860724da188c3bd873719e609040f5813f05560ae4a9b82a50ae60a4434a8b9d0c2e19cc261848a8523111c23282912992185c339906f143247248224921855a07ae0f58cf32261081603a820491cb117c0764811804a005407847eb8bea3fb23efc133278a1f823d1d4a9154d1e5e310828e82b711ac0ad470b9d1a2ecc47282ba8d93038c556469d80a214b46a14695976a2ea483282ba8a7f457468644db81b62f321f4c53f1bd9096607182ba82b709640ad846908be02840ae83e90aa6038c70881fb026625421f4c3e912b647dc48643e989623b744b2891922f208f40998729242e513212cc15b08be11a4050865304b212c40718edd07d2185c2698673055605744b2891922f204cc71b43e982ba260a12cc2590556378c0ae895c84b305744a8895b121a257409984d3294a1bc48b3923704b21f8215dc7df22f109668cb88ad12ad056e22f846901420a9c0ad845f0ca6096497a8b9d12422ea458e80db0c2e134c339823d02661f8415594d084b3117c234865317662e9c2a98bcf165245e430b84d30ce604cc39482ab1d59056e153815b17662e9c594892d0266))) (q (ReplayFast.packedGroup 6 0x5c5f48581260a2abc9c58be680b7016c9da828125ea2fda140c4a3023e1604140411f802e047a14ec5890b02297204bc585180d020600584bd0812016c04084b1002e0a042c0809717ee322c9364281a446304a04bc4190cee04cc07191790e521cd424484c309fd02065f88c09094635d476e405ba5ea2cea005c29d0502002c5ed8bd3165a2f445eb85050b020204563828705820b9c02d8a508103128c20c80810abe2f62040c23d0b02141400b80970c1a0c742cc8e9f05560ea2005c29d050202045f08b2f17ca2fa425285050626202c743855f098616645f3873b0b92002a189c9d125aa2b2204bc507012d0a061408bd3165a2f445eb8bdb139e160425180170e4e459c94d4281853a02045f08be517d22e041c584a508e224cc14084d302c62f8a140c5d925ad025e120860d0eba1ce43b2939881030a74040809705022fd204bc31b0b0e12bc1cc80970abe3032040cbf10832020445684c32242301a040cbf1083212bc6028c070a0e0c4c04092d686270e2c2c180171e910a7614e831317a10ea628280170eba1bc418e85751b450c7600b875d0d1e1d943a793bd1d52072c0e7818306a62942189cbd308322f5c59680170ad622b42618bdb0b02460a005cbe90a0a0e2c2c385990f9215dc189831d0eca1d343a991f10a6a14dc0b483a90836002c388834a8753129400b85670e750a7614e8bf117c24f74257930d17e90a763bb8017094a1ec42c3829d17d22fac1c5878d0e7a1ed45f388ad09863554243429d853a22b426185871a7622b426184a5002e0ea49f18bfe853b19dc14e45d98b32468a14ec4190636161c25280170f9a0e2c2828d3b10261f24261874f0eaa166433787350e8a1804889857d053a17623e6c0172a2a30323e4c38b17591ed600b93048f6312943bb801717ca302420c8c070b060e2c84e9121098622b460286050a0e35947a94777966a2cc4597831b0b0e4c022b3c75d098609044058ac887330c6c1c58d3b274e2eb2140c31b095e4c32051c2ab0541025e00b951480b70644071909a80b30a9c177405781c6283c000405586723d3c223403b97d64f7c604401b899a47f200cc61720ce053c40240178c7218d459c400d8b1e44ca003c7b508d21ed4236801b00761ed400c8017001a001ca078863031e118c23880ef10b24dd406f8fa08037006c3da403b8ac61ed200cc7b500ae006400dc4630075006600c800d0f6a067c2ad80070036159c433401b8f6a0064006819f0ace003402a87b500ae025c33f8777097a023425d828b0f9222fc00080a3003612d41cc8007050e060c02c87cf1012216442a823b03562b141d58fae80af1f346598ca903061ed402d805708d2118c30887db0502130c22e8417084e001c3d8885910124ee406f930924c241ca3e6c7b508d21ed43e68280996711b43da4ca988e21ed261bc35d216921c6179831e8d2717142e7869290d3060c8e348498b1e25723e6c4c310911ed63da90b710d2001c3da87cd1012208e30394a68f9b1ed443487cd000e015402d8057083e4634261882305560b048ce8870904721a400387b50c3e015c02c82830472208ca4786050d7a219a411c869000e1ed46fd88708f9b001c0868f07104611fc3e68de310e2180c42ec0df1ee91f36003805505560b044388603233a130c3e68fdb10b921a63da937508d630dc3da87db10d23c1a61bc7b508ca4dd23dac4610f692f1683f84ed20f921b60de8cc0901b3bc42768eee8f6b119c23787db101a1ed4434c4a924451ed60af87b48f9b016c02b928a8eef003400c877703311e5e089810f19651dde02a82a71c7e003400c8e25218d06a67d38e79037e3e7a01dc05505160a1c003805b00ae0a0401d84c308da1174783880926ea109c9d5885c80ab06a402a8ca8851312dc8d6405588de015210dc58324d9015600387cf0f2e063c43185590eee06a414490b7000e1f3c3cb87cd00b20154433860510d2098410d8691038606f4762421b8352001c3bb88691046098414490b70f9e1f3443391970f021d7c302879700aa006415888710cee3e342cc85b12132075c283853704363faa434c777000e1f3402c805710d20aac141861910e20ac4411486983521ddc14490b7000e1f3c3e688670c0a49923cbc1a90eee0a2485b80070f9e1e5c2ac88632a7647344344797800e42dc43391970ef64644128846525111dde00387770f2e21b431781a8909f18dca4e48478b2e083a3dfc58721911dde3bb81a88f2f1e5c0d4cbc503521efc42787b48f7f11bc42341a9908e06a42378431117d06a60d48847178a11bc23387bf0f5a1f6a5e2c10d002e003493f884f88c2211a424c05b00b2015c2f4918c908f211c06a81a9216e005c006884f1e0e2124077484f800e117c2328f8490933b74254846b0fb5211e02b8055025a3a6c9ba483d907a41e20d4c05700aa211c23c81a90259211e2b4937520a6118c3e4483d8a66420240fc681081e170a3e6c83d0ac221245e2884f0aca1f344238dd9047a207a5e6c4a725392f162b4883c8dab1d3c3ac92170daa1b8c0a249a98c0a181c4d44bbba46209342e885d720112ed63af93b284af0b1412b4baf9bf2521c6a74bad90262d0e8ec85768fb32d0c3ec4b91828204fc0004b85806e081a5bec1331ca52d0e0a4813f1e692cae03f8000962f38741164ae1806e) (q (ReplayFast.packedGroup 6 0x358c40448bf917e470459c4acda32252524cfc76d0c56181c8c3877b0ef233cc372899f05722f824cfc62b0eda461c3bd919129522cba3b6c62b0c0e002c00b8c0b0eda267c60184ad17f649b24cfc00b0c0e11d4a5389408edb002c3fc8bec861b002c186876d159a267c22f918716321dec3bc8cf30ec6534c0998b83970605845f7499f80162e3c4cf8bf097f7160460a499f88ea267a566cab702ba058447a847515992abe2c394b68edb002c186876d0c0e2abc311877b0ef233cc3728bfb17c22c6658c816116652fee5c78bf182c2300a557c76d001611ac303830d133e461c3bd877919e61b945578be184823cdc10c825a955f2c640ae8908933f2e3c0ae89408edb002c1868ad5159e2aa455b8ac90c06467425884c30ffe05842c3876d1599219615c91870ef633cc7f192df1b46060c3c88a548f9f1604a4f479183960d4a315c00b15aa2b3c3158aa88edb446456347638572442c90b876d0986534c09787fa8dcf1a14177462baa06267a186c30d156e0c3467c8b18861b0c34156942315a9052e0a59394812f082c0ba89c48017002c231809717c1159e11a9172812f025c2b3829d0ec6025c2b3863b001619dc15388490951159e3b187910dce1f3c04b876300162194557862b095a159c00b8acb1442108425b93d28c572fbc3158acc955f005c55489d32439219600585ff002e358ca518acb093e4872315caaf0c551b9e3b186e70f230b043e646e790ca025c00b8bf10266129c3c8878b242e534c15586bd25a2005c8e28a5a8c57090452b81910c561b9c3c34791802e1e44510462b94ae18ac5fe4bf18ec6219400585ff2946127c09980170f16485c5f2d4a517c70aac9ec48659cb6025a150c23b1bb1025e1508865012e2962432c63b001619dc3b182a10afe0a9c4ae8bd70b06301a150cb3510ca1d8c00b87cf17f60a8452c84ad0f16485c5f18be517e2322c90e8ace991718644058285240a138c30094f097cb04cca828c0697c72fec2568ed312710a8611e8677001617fc00b8d63054e08c4a518bf1093e04cc3c5921705420aac17547638ec62f866048677001618ec3e78be10afe16242c38a5f17c62f725f0cb3b002e300425686430dc64a6c4ee431d89ae0c723b1c76308ca002a5eac13317e11d8e3b18677001618ec49c8bd511c216445f0858712622f8e01b895c97c353d44654bd5a36e24e23b1c7cf002e1d8c6048c01167612b406d823d227a2f4e2c08c128ec705743b18b18975f0aac5c0c6171ca12d1e0e793bc965b1d3c3a293bc958b129c2598bd2955f04bca614aad895a2b324e9c4ad166522fe2538b3090f712cc2568bd489131374244486789ca029a431c23d24f50eae1d5885b90b60e9c1d28f6c90b743a41d98f7090b321ec1d283b31cd50eae7b990f5075643aa41dc2c110761cf242ac61709ca3772418d18b1d9d202655492df14691f6e0aa845c8f9f117c00547cd8d7a15aa3dac2350eef4bbc3bb442d81560242003c00708591ec60038aac8f5f001c8c2478d800e39a23bbc007175d0d9e00383668ea7001c68a474d800e42ba39ec007290d1cee003948c8e73001ca094735800e3402394c007168d1c460038dba8c03001c8b240a7800e029a014c007005117662cc85c98556353a2b3c017243910be38c87270ef6459c79c405b8b12016a0d6c31b1261016e0c889708017002c02d860f240a17ec33b863b035a12e421384dd047e3bfc456842f093a03dc905839b20be1174012847104e21eba0d6c1ad001510be0a88137085e0d8a29bc4cd298a4cbc24c405b8016016c189c4b9035b137429b405b800e19dc0d6800b002e016c42d8be517a2161c18984b30ede2fa430b84dd25de08fca7688ad0b3208d42448c7b0cb6197c0e7950e86272f442c38beb170212cc94e877b062605845f14313899a0c4a02dc00b0962159c9da84dd115a016a2bad20b0939016e00b84a90e4e48dc02d803b261a304a02dd19717b2016c5fe45678016133425a8537915a1222254c5870b022f6a244c6172759121e2cb914e8837137440541ad966a06b4005841b165a157c59b85030c7612e49df8b2f08d22ccc25484870b1200dc51a4487802e1dbc3aa851d031e26ba20dcb2f095e161c00b8f1b135d0ea62cb8fac87331dec12cd191295106b659d92f5165d016e257831b0f7e171c2e488bd0359002e02d800b04fa09645f289d115924b545f442598732016c005827d04b20ea21ccc399165d096612c8acb13a64b545fa43a997e235d415d439980b6002c00b8b35166226bc2af8419166e0e6413e8aa88733063c281823b25d63ffa005c00b165e2f9411e89d1031e4abc5f4400b80b6005c005931907320ea45f889d3031e35a42c08bf487530ea4757847112390ea60b0815d08e224da1cccb35135e063c8e68b388017016c30785fb0016163c25e86a129120aa488c831d800e2064204858f0cee13645a385c3222a5232140d29b106239f2040c4a30832037ca1a930880b70a0402d8be1165e2f945f58a530266064411e8dd90f0e1b9c5f3405b8502016c00b808126320c745f88bf714aa16243939237232e2fcc2d08e8722122b2a18ec28104b22cd459d8a350b12396a140c00b00b6001c41492ef175e103498d85a10ad5016e02d8b2f17022f8409982808627465c4568be685032f842538beb17ca) (ReplayFast.packedGroup 6 0x4af447c926c890744243bd8cf3232218d4241932722f6487489a8feaa0134ca431a8607030e49b42c184650a9d3fae2c08e9f8b062d1251bc583146d2b0632f865d29092a9e68d88769493129c639492baa821dea481ca7f26a627ea480cc1f0356278247fcea31c0a083a47cd2f5263923de1888288919b52a452448c5a9522e82448c6351fd5213e21094290ff51a366f18c6e8bb30c4498642ad8b0a160c4714187830e0ab4481815d15810ab60c388231256236430386230ef21b943bd9191122e0ab40fe45c993d2213c501441d98c227dc14ac18f2599061e0c3841d0c521dec8c8954111ee0a5447f92f511f212fc199855923162404826823d11e10a5614a88c4883b05740c380db0db62a9a14ac5050b02063c88e41fd8c0e4b3434881bd26f5061e34685c903fa061c30386230ef646448bd829526a6117c14c4295a3224b340c1917b01aa1f74a549541119e34fc46641fd830e188414a841d0c0e188c3c0875f0ef646448bd85590bb2117c4ab8507276607f42cc87dd1a2e22422ecd19108be1f74a5488ce883b181c311877b232216342ec80370839176626d917a830f21a4310847f0ab2061c46486070c461e043af896b0a0e07f40d593b32992176474f41878c0e188c3bd91910c6a45ec06a8d3f0fba061c2c1891e8b93159434645178b06263216ac2250b62172416a441d897603cc28b841ca00716441199339040d3b3e39482068d1b181c311877b232202ec3468d7122f51a3622f8fe48a2f366c4b144838c0e188c3bd8751102616048c886350a2d10ce25687fc8177181c311877b0ea23aa440981a30b02464431a926d05ee02ea20ec0f30bde258c2238473104d0bde2c091090ef218d4303823b086649b20c3c0e1124902ee01e85050c6a45ec0c38ecf05ee02ec346841d09063ffe2bb821d1c91219e27388669fdb16142c18a229fd71614a984517a43a127c28b4831a8a2290228bd1c70622145c4184fe5a26e4ffa7e2c28529e13b067e28ec0899f12d426745678b1e159a18ec4cd063925ce3408972819305bc0644fdb82a24722006c40900193f1630b9214872f12e41cb4c0b8016302a6a4c6791a91108e211930a9f8318d494b4d338b1234ca7d7c2a725a536461af8d9098f718d463d40c9802603227d6c6391ad13cc625792a49d4f2bbc2c091371e623a9a7d5c0db11fd3e9e2c880f29f3f0054044804f21e11a4e3fe869326fd32ce645839b014a44ec6594ca986320c5c4a1468f814a32a2219c505245610cc3474f99895a316a7c5c3d90ff92b8e25884a715c528a62568a289f0b129c2598c2a89cb3754272873c9eff04fc91c4f71896630f24a5c64f0ca6081a0fec59b1295023e0fe808e9cc712cc7314f6b81c634ac3f14c19894e30627b0c4b125d13d4e25892b29ea312cc56d4d4789ce351a582c6070c0a2c126ddc2a70b2236ec1a94f4f895a488c5d44b25964a3e2a7a4c6390c6a26ea68ac4b11a292b6625684b315b1309625884b318493d1e25884ad15c9279625984ad13c93ce679c8a2b0b0228b279cc5850b122c1a5e0d08325ee2f02792c04d0051328e2c28ca29e334ae453b858518c13c3e25884b315ad37ee2588dfa9e1b16144f44f0789662e52778c4ad0962315a773c4b1095a27c2385c23b01c60c6c3854ed38962038c9794ec58e7a16a275cc13305492f6e0998faa94a32f6c528858314b92f6e2c2858b17b53ab62cb895c9d3f4a349bd4e79815a082a735d2d90252111a734c0ad25752fee232829289bf107c25b849509362fec26f95509cc7129c6144e5b9e6e2dc272bc0ed0001102e6f184d308161cf2729c4b1221d39462c2945c9c8b12d46db4e3f9b76081a71bc6070476037c6a64e2184761f8a70ec6390c6a29026abc0ab1aad03ae9f880ea9c2b00a43a693a29c2316544434dfb896627826e0cdc124d92a7e3028a9e899f133c27f4c0d981a161452d4df98da608b26eec15909d137068838e5692d705740b0896a9b774aec1054d658e7222726afc40d0802029a6aac5f52331352630c82c509b219ca6a2c58307164b2a6a1d1e127f930fe2c38581187d34ee25a8660833b009c00a819c9a2b12cc60e499f8c72267a683d42113fd3406a3b874299f3107c22e4cb38ff60fac6454ca9851253543fd4c8b884212dc6af4109884e137c0844c079c1e5522601c2a723a92fee2ff863d084217e2369c88b0da52f5e01b820c89532f5c2548c06938b081c4e2820a97e300d48ef4bd78952160c5eb4bef820e03a25f0c603094213149c44bd5855608b25e9c639261d2f462c590628fbf129c3ef4b8fa4a247cc37d4b198c6618d4651499f8c6a2dc2404c0c104fd1e2e15f80a68edb1ce42fc46b1896212cc5e8462b8dca4dea186c00b002e0c3460b8c0915a62cec3b686b1180212b4315866717ee358c3b18a5f0b121e2a333c2b92906131409986670f3918ae1868ad316762fac1208c09002e18aa358cb3b0016305c604845f17d620245fb94a90db2485c35848098482182c00b813308321dfc378875d0a0a304a251c4a308324f1c3f0476d861a2e343b6816118011db61868b8d15a6057449f8b3b048211d4604801717d618ae5e987e2861b0c34315876d1012267a432c2a7109120268c3877b0ef233cc40482b929a61d8c099886517a920264048b34917f2f8ca414809917e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x501c83f4c2b9ea630ac9c383cf14ca160c543510fa6c21ff2156c2ad11d9443692f9048a2131a1469d510793660f3c4da51058b0e162451151018b0e16244c650ff968a162c51f4a378c0618cc8c3926d0ef626549878587131920c64189451146d26564ca858b13cd41d6a339074973712cc5cd50fd951e160454547cb85564f223e2c7c50f9543ee15688d8a1e3338c91483d6a1d31ff4872c1611865437e25c90b4a16316c485850d9803e008428950d3858a029a734ce69278543261d687fca18f25941c5894ca177048c22e50b993d601fc4cd50b791aa057c50450b58c7645da858c5af016a1cea596cb2d1d5142be0e792570ae23f02047c049011d1efe4d989b70f7e26c284ed2872965426631d82eca12b12cc2538c2ca11f062c8e5508981aa1f0a841c4a7096227ba83fc42d1cc2170a839c0a5026d30ae9c3858b0b0a0f3c6154a49895a29223ffc7ff14793b8e62e831b186939ce2568c9899973b8c7398ccaa0cf109c8735065896231b2831c4ad15212afe009808a84f72afc13d806ca0bf02540364e4589663102347c68f299e391201dcc3b00752de65bc8ca49dcb22ec41c880111063b9444f4d9788a6365a82ec6390c6a2dea82dcaa1261a2a5a0a9c67723363f3a0a8d1c902a2054c3394ce7a1e2011c673808b07aa026c82d50579ea618148a64f53a4da188c5dfcf5309622efc3bd4d6d806235b27cec8351f3909eea0d827a9d2b022c05590269a27344c74a42b3a80a118415946bf89621afa5dac4b11769414e25884a714e5411625b84610911409ea0389729d2b30f42c58a9892df12b44b74d8398262f741c58bf6835b24cc0d689388d1f4d3c6c1868f1d29402e6368c690b3631c2804d40916fd353e6368d4f16ad0c3e2fb830e886b1dbc8e192750eaa10d27f5cfeb0b0e16245314fd9aa6a081a61dcfd91876318a7f5ca770b163072522c4b1094e314a417c13318a51fce5a6807f14890eb641783ad0fe530ee18a831918753f6618b831918453f5640081cf107115d622785749fa7057c0ae8bbc9f3325bc0b0892c9a7718f469d4c27894e12b4613492592461314492492992d624a209ec397097204f40144dab896236aa7c9c58d0a5d215e03d80750756215a7a0cc57062a30c277cc3170632306a77bc52d0ad53bd61ae90889dc3135426886008fb31f647384ec99dc23b241ae836121fd3b8687e8ef506be43ea742c52b1ce20d7473fcf411f26000273ad2791faa0d747ec4e7386c20d7c86941679cfe3a1208dc11b02ce3f4a0dece73037a39d276fc025068137fe1ce93a51bfd3b369128cb4964b1634286852e8fb31f640df8b249d933bdc1ad8ef890d721ac7614ec78976221a435d0a506be42a21f0c04f06810efe1df83e090bf0f2419d4825a0f20d7c83e47f190d6215c41287f11dca217a75dd0551eae077c8494eb7a19a432c1ae8eda986f30dc7634eb59d6e3aec1ad8eb49d8f3b1c7664b4396863aa2763cec706b63b2261bcc3706c20d7c8584c37986e42ea016c02f005a0002665cedf06b63b82633cccb197e0d6c66147d7a2d6319c3eb8eee9e9f164c4ae4e2d816201ca187c5f5061d35960e78fc09a9f073c53e4c67a2d20d6c7754c1f836e09fa12ac13304a930663a68d64863b102418e8fce977f550460c4bb5894e3152546c4b3094e299229bc4b3094e2d0200dcd490c3212d4266801b0f120fb41cd8537004a04da2bbc7510346204c9cf857691ef12c42538c4c919b0e5c39c48c58c324f320c3d45b027e1f8205dc0bb08d6061a3f2c5651d45039e2538af081cb21e469f914501ca039c3a640bb9fd602ec3f292f515c9228e97a8a248fcb02ec7f581611c591a8611e91da8d1b18d43fe451b8b02160c56d448381c629ea21dc4b11f311076a5489f6873318943bd92370ea2146a0fec4b50d4102ee30383990c4a1de4372877b232202ec11d843b09061074a54855913ee319c0fe915f05561a3220ec6070c4a1dec8c894a90839120e22f843b873202ec30386250ef646447f594a902c2316a1ccc0bb030e4bd42328ba485f7174c21d425981aa23da05dc399030e02ec232825908d60bec30386250ef21b942ac8161147a2a34451899285f7181c312877b19e618d42c287e52a7e487212cc18705f60e6430386250ef6096423280370b1e058423586070c4a1e14380877b19e6120c5a847a380f201d4106462b9d463b0a05dc18708d602ea241c869220902ee0c383990c0e18943bd919108ca02eca548635243a058427840bb81763bc21ccc1870732119423580d30c6a181c311877b232234944664399830e11ac462818708ca181c3d18483177e18943bc910b07322e745cf8bb51029120e23286070ab218ac91986071746270c3128507090518ae2cc8d4f05561fe43038ba3138618940d5862b0ef11e8e462803705f612e474e81870c0e1194312877b0ef246448858bbf183e19a47bc87a327e9307ea548bb4977f3d3c5df4bb59752156455c48c5830e11ac7f580d30c6a181c312926d0ef616048c888c49203141c2cd93b285f7061c23582fa900f16444034483976a1e0217dc607090618d40c3810d1fd64af4936858322121de43c0875f0ef6464430391c722f600e42ac92f504761b9431a89e1183e240406b81850a0e4bac29c82fb04bd3fae23281868907402430384830c6a) (q (ReplayFast.packedGroup 6 0x127c3738603221d1b9e93682ad8d9a0ab21a4c4650327015411887150c4211fc01c805503261b9c38a80ed085a17f42c69465046a14bc0db80730bda142c11488a905be383c25a83488e2b1b9c0c980390b1a51946aa852e8cbb0ba432e852f298e08a2373c62100720a1423f819300723e4c2f3805505b617b42fe85f304da17d41418e0f0a16143414280ed05c210b42c682351a7601cc1a4c457020e1c520c9c6210692064c23f44e98b623a1a0c9c4e90a7e015401c823526ce064a274c3490072188437342ad8fd60ab21a4c4e922ba4e1429f8055007208d49b381b70692197c16c82790b7e0eee2298fce869316343428311085a00e42fe82e91a760b0409d81b30692309423583ba89d345749c2853f0622015401c828505b60b84a408685085a00e42fe858d1a7604ec0d9822d036e0d243e3849f1cbe0eea26fd385164901562ac805484c732cc14440558072015415382630cf60b0417542638b2a0a9c1078faf00262c9404692d92861015601c805529e217f401c826300aa1a0c3ff84e910ea163489b8dc905de197c26f861f083e47448898a23100621dc7c98b250bea06dc7908ebb08ae084c75b487783f63c9c40e44df8c3e107c9ea871309bd13a6232826280ab00e414282630b1a1a0c3ff887509d218ec16086191016238c32f89a1036600e42fe841f04da114c14185f51f260154194873910ee4322471c80b0c320b0431d85fd050a1a0c20f826d11c6114ca498f9289d321d401c82850d061ffc13189931342200c1ec803909d22b0406a86290ef646443f587fd0fc22d6a511ca51224d200e4018603153d13a620f864b0bfa3c9c19483390566149460c889d013a027c6f6826509d246324d0c65f0c9617f465984211b6e2b04292940493271a0c175803904c609a415586830b1a0a142fe841f11c63e4c2f6850b0cc2326c8ce8773098616648c68d730f75238ea4084411b921f1a43ac45f04c5200e1ec8a8d055a49b23ffc58d248e5112156c83129220ab23f5c8310b0a162ca1089e884c7188401c82630fd611fca3286830b1a04148cc85f5048a14bc5078101025a0b043f8c37722391fae310826300721b9e142847e8d874bd44e842638b1a098c297850d0d860a9ca1646c38bfa00e4131852f0bea179c2f685f30d863c8408382630a5e17b42f385fd0be600e42fa86c31e420414373471580a600a474287f08d871b0c13180390a5e0a1407686e70bce1fac8e484d501a11b9e361826300721a1472f80ed0a5e142c2869113204e01cc029802910ea0eb476888028d87097c01c4689850a1b9a131c58d0072397c8138e2b24b6149401c8e5f0b1a097c29f915d0d0a444c131851782762072131c0391cbe163434291130bfa097c9aa853f0c3e0c4414294811b921a24131906b069230941ddc5170c0a188c3bd872b07751a269aa85f9082e0d2461285170c0a188c3bd91910e56507421b8a7f0312500a28bc9571dba31aa1ddc7d928390d2630191870ef61cac615425f8c3e12d426593ac84372df45034193820a04b20c6c0db121500e601c855903264df40c68f0f15ae2bac31a821a831b02ec0c6803928ca3eba0c6c5590072064c9be825f0966188c3bd9387246e063212fc9e12242298a111cac70b062b420c9c0390ff23c3c911418d8e4e4a7431a8b548073159401c40d7815e083a01cc03901760634310925b06a608c475194cd17f6412201cc559135218943bd8517017606342ac89a90c4a1dec8c880d70fba4b348bd803904761de437281d90a2a4f64155937b251e05a40c986890d8506361a4818d144618a43bd95411459063630386230ef60d2405d818d0b1a1a0c3ff8a650956387490e418d86920eec471845f186629442ac86070c461dec8c892cd030a063411d87790dca1c5453581ab0fba035c9bd822304bd1c562ac81bb0c0e188c3bd919122f610b41fb8583153606ac0a48ad886930eec890845f0c520d243bd858b23223fb21ddc5591352188c3bd83bb131a55044cc43bb8ab226a4311877b0776145e4d0954113550eee22f85591352188c3bd8517232245ec06a871513ca1ff489386370c7218d46f58311132626c41fb83ba932718e44db45178a2e264a56cc5bf1ebd299e312877b23224d4c9ae8ad90ba249b2471c0bb0b1a1a0c4718dd10c521dec3ff8a6714cb12b494e843322aa18dca778a6494cf238c6e887ff0956238c6e88e1d0ff91ffe2ac845f14ce2bf425987fe9ba3238c6e8845f06912bf6302860715f90d2631491931e19097e0d587790dca1e043af853b0692097a471cdd10c521dec8c890fb0ab245345358a230c0a3e1c23288e2a29b3744314877b232243ec2c18a2d0c5237443bd919121f6160c411846511d943ee2c593531fdb50845554f0d83124d4c56c93829ba3117c2ac89a913ca3c3493684651ba137ae1448a029ba318841498deb04223744a6682131b5d3c362328fec8a2f3c3428b89989e1b18fc7d18f0c932750ac4c94feda1f6208c7f689aa9a3b062468e513b8b2a083a89bd481104e2b041774cb38f4a32ca899d39b184e1c62898d1670fb9238e06d88e28c4f189c956512f8cbe083a896c24720cd449e00b887b0ff944860c491c6944352a4510511f83ae3f624d2c9a51406281c4c8834d136934ee3408d3aa23b3814a309366a22b16fc1eb51138122) (ReplayFast.packedGroup 6 0x30fc1508adc881f103c079417f8c4203cc0c68353055a0a6c20785a103ae4ce4582817f055a267c993926d0d1e12be2ff936c881f496c174c829263602b43bb429b85361684759829308f615aa14dc8290462164498d89730806103c39e87cc831b03cc156818d05360ba49038a6d095e27947a491b7260a265a14dc2e9031a0ab414d865d13ca1ada14dc29b29e91ade8db89870d6e261214dc715053644120c6c0f3055a0ba40c682c1240e1cec37590b68e774c9c536899f24da190c2e586050dc64d74549418d855a0ba4993818d0cba26e435b89a6831b0ab4993818d0c0e2b6c51594e91562162c7d6418d855a29b4993926d14ce0632174c0f327c60ab431084670ad5063631c8a3e81e703cc0c6421ba4561dec3bc831110c103ce22f821b01e61cea10dc0f3055a30f46b78f7108be2c642178c64831b03cc992818d05d20d4c0e5873b1ac61e4c2c38abb29ea086a3c9c9ed169a30bc0c78bda8e771e4c3e286efa5ea27ea0c6c0f305d20ab41a981cb16ea4bd46328d63190204cc4908e4e81e703cc8c3877b19e60ba4156835303961cec37787bf1ac621742c387f12a060634aa347bf90ee1efa377c8031ac6461c3bd8cf32322215c3f08e4f01b61bba42bc91302be2d9a39dc0f30e76215c42eced129ea279242bc73b05d20d4c0e580f3230e1dec67985810b0e1efc6b187f12a062d223f8c9b12116278a3dfd1870ef6464430189050fe252543df47f1831e4a0239dc2e924b628041a981cb046203cc8c3877b19e60ab49938ed1244e1a3c6b1873b168a422c614473b8b061cec508828520911a3e47c939c8b9312ec210847319661a3c13140f3a30e1dec8c882e9054e164492d8a0108d6215c2e4885d01e6358c3f894db136204cc4f1485d8c06238c48280df10ba44440c789b0920b2cfca8189e091c7242ca4a89428b93215c1749187246e1dec2c388771ac61fc4aa085c890ef161c43ad4f51bf63b4242bc2e924b611ac5008591054e0ab440180f31ac61fc4a6d89b9026627fa401cd151ae247dc48992fd16a51ffe98d85990f9d1fc6153859104620d4c92d80f3244e28047668cba8fd720549678be08e77160c72d8b0685d30ab4174873b1a2646dca7a899c8e770ba4156873a8f8b161ca7a473ba6962abc4c684af94da53d2174c2ad05d22a6450a81891a263dc49c142e9855a0ba48c3877b232218cc25787eb08be1cea174c7c514d20ba4a5b47eb8cba508487f44af895e461c3bd91910c0618cc68a926d1fd6062479947c588be2a2c2329188895f279c4f984af146d1e0e758835d20f11cee99387188e2b0a5488246e79df23d0235ccd7103220a6232ed10113290e3eaa28f6280ef01dc03d849885d34bd47f542df8fae215a138c895084e09c2156c559007108a60838f20822f181480d4083808e447a01cc0390106045c22f82df08ca4114114862922661dea114c62912562bba01cc08308ca117c16f8229055a045c01c86190106117c31487850e0215fc20f85fd21ca00dc16a9099040d0ab65c9815f123d08a62c18aee822f020c16f845f08ca532401c80830aca1194156850d05be17f4310838f0cba06dc8c387830d72117c30f862105d20a5c07a826304520aac3b9919d022e2bbc2cd896a822f51d449280db022e0184464465d806e17b430f858d0bfa0ce47ec80790566119408382e8871f00e416f91870ef60ab4041856508be0e3c38a86e708ca098c32e4715954e1c52373c339230e1dec30f874d020e1104373865d8cba1c5432091328e2b18cc87446e78c66201426190e91f762e6a32ec633096643a21c7d1870ef64ca47688b97149e550452342e9852e0ba2156c0390106159422f858d05be188429783390652197444e82430e722a9c2328297071e0ab232ec6450fe21194a06454f96aa160c59f43678bda14ba138c27108b9020e32e80370072187c2ca85fd01060d9c12b92ef1d3a130421392a109fb426476740838cba00dca32859500720d9c12b8d1703ae4afc7ec807501050d9e32e946506ce188416f829700720e3e01b85fd257e01d4500896309fa0e3c373871489fb06dc30f82e90452055416543678cba00dc01c859528ca11ac3f58367058a19dc74e81d7257e13047ec8075047e020e041873a86cf11ac95e836705be197423592bd0a9e519427e87c48fd700dc0db879b0bea400c95f8e2b071d1f1631f92bd2446058462f8c591836316c6a28c4a8e2b17f41c7804b0f6113f601b8595036e00e4082861f257e1c542fa82830556075c94884fc8e2b00dc2fe838f112a1b9e8018e2a8a9f153c2c192231749197632e858d0bfa0b7c37384e90d2718a45df86928dcf0aa469d44e98c8213a232ec65d257a1b9a389c4c105523a72373c7fd0c7218d43d490128d271a4c3fe80e326fd197695e84e9a4464e1a1b3c90524da488c9f243498aca11fa174c5f30bda1c4a170c59b0a0e359216fc56500a90ace19c8329183107ee11682db12c501562ac805483274fc4507405580aa08c402a803909d20d2402a823500e616340c985fd05c20ab424f896305be07ea156c2ad1f1507ee1a480550072064c34182e1046a01cc21685fd0cba0ba419c83290c96197c793836703f60acc60c801f0f8a06dc3ec43679a364f541b342ada6c2180c15642e18d0616342fe82db05c253bc9aa822d0cc2))) (q (ReplayFast.packedGroup 6 0x27a67e48e7b06ba3f1a404c7a501d21ce440447838f0641da4f3c24522c500e669f803893cb542c47749e39faa22ea4f0ca5f04562f424d4cb911e8a3e5a4a1c9430a5d08a62fe85f30bda142c11449a58b2a004c0cb8089258108a630f8739045200a24d1c1b7110126862ca850d032a14ba4cec63d09720ea2440c61f1101266630c863b087f17f4292843e81931634a6380c9036d265e1228fe8932b23bc4a680ed0aa6024459549939c8646aa4c6cd5f07b50bde07182f722de45e2170c58505c1260607282ac92ab108431e85ff26464d624a3c6330c6e32024a1c0530e991db619383370e7110fe19c843f06521db2495c0e318c9249620486f49243063c50b47cba42e16643e58da2923f038c6364905895a283247cc0e313f1238e0718a7c9173157445c478989721e22468c0870169230e25684b114e9229e0c788a6917b0c6421a48a78322266213cc6130bf6340413c4835800220d40f28fb4914706440c788c291030914a3c41679cea059a211c7a5084521f67b1839e90ef2a440af88ee8b9f18e431a89168a4316240c891ca886b10d42e685cf117a148243ad085210e0d7c75a485d82662cea42bc4b3184d213e25388d0880b0b146af432f81120cbc202483b870e0c445d64803801e00841a0947e8fff02942d4420580f208123f8c1cb21791386270948a8f9b0a4c3eb45a789c2169c45347c5a5de20ea2ddc5e51f9915de27693348867009c7e8442f833603ca1ccc589211d0bde09992388437086c05d4255806e3ab210dc5bb0732095431a858105ee17fc25f842f0436165c8a785770c0e10ca2bbc42f0732086c2cb82f7097e17fc8a785bb04aa14142c0863524560c44312877b23220e6425f918b027208ec219c4331605086e21782550b0218d48db821b0c0e28a43fe421b84aa10bc8db82f70b0218d410d80e11479086e282858104361892217c45f05ed102e2cc857685ef09542c08635081610bc30380e125aa0bdc4f8442f881609542c0863525ea10cc572441d854e165c11884070ffd102e1cc840b063a095420e92d50b7627ec12a82f7083b160431a841d29ea268a20ec4b1085d102e12a85810c6a102c8db88a30c0e08ec07087e314e9102e1cc80d9083a4bbc205441d84aa16ec2c08635236e29fc7108a3084ab16ec1cc87c50b2e095425f85ff229e2c5411d934d291e11944c042558c521dec3e283992322095414a841c8f8b46dc5169357238d171697a8a7a8b77461c3bd87510f9a3aa40c185810f8a0a9c1cc859703461e04310868304620d4c92d87f10f9e072c2cc8e4926360e1c1e685bb109217bc7598e6b052516ee8c3877b0c661714153863d0b7617846db80231f5d1fc61538597046210243ff47cd87321f148c3877b19e6464412a91c7052a060c1a981cb1e6e26ea12ac683054e4bd45758d631d5a2acc12a8af48f8b1f143f885150f9a4d2c3df8ed10b023ce487e8a8705723f9a3f8c7c5230e1dec8c887790c661f349a587f129d61c645148763095a29d23f8c5151e7252a43b192b88f9b461c3bd86332696290451e85812a611f161cc87c50b32133c8c3877b19e614543e687f1179a04cc3bf8f388fe3198ca8189a48f9b461c3bd8cf30c06198c31987cd094e4c3c768858114811f3651d8b6125fe26923e2c39905a6130c88c44cf8812133c40c84bd0b1e103c3dd861b072a1802073c4ad01cd1efe25384ad15011a3e7bf91788b8b4c6438c43998732006c0c192e70b02471c56e44fd8b3244fa1ccc01b0306549200dc399055a006c61c86350f7e30f42e2868f18624bd460e887d0866107c30c85ff0afe13f453647bf81e60ab400d8399172a0ab48c38b450d1b1dec8c88cf3030d0e6600d82ad0d1a0e6422f93272026036c3df863508ca25d23dfc68d0732117c156801b264e1ff21ccc3990d1a006c156858308be0584647468f88be1a3600d82ad1a2a1a3c346939c8d1f006c156868e87330e6423282ad01e6006c49380db0db62c8a1ccc0f3055a006c78383988e7700dc1544399a4462e8212cc3871ffd020e041945e80371cec3e2801b0f9a53d412c863913ca1ff212ccb9b0f7e0e6412c90128f9b006c2ff873b0b8a0ab42bf85810f9a29b44408c470c32107c27ec03704ae4bbc27e47cd8f8a006c39d80f3230e1dec67991910c061f340c3823d291e119448f47cd9c662c6a3e2c45f00351efe29b87fd0c6e2d0200dc73b00364af43e246938c6a16043fe401b8b8a1efc3e68641184a006c34947cd8e761f163e294f52026038c4f047c58b02488c61047bf8e761efc32088748f7f461c3bd872b23223b442c08c210f27038c128851922511cee259858729ea0e6418d87930e760e64188901301aa0a24a7a87fd0c6e26d23c9c9b30e7718e43fe45c7a6aa1ff22e2c0f301750e661cc85c70b8a1fb2385c4b30b0e1c2a38ac9690fba2bea1fac3f529751bae768888d20251ade4a38955062a24e20d6cca9035919760719012863b12f418e4567896e213a267c685099d103e341856686c73a941b142e98c6a35120a5c3eb02950a86328927284db08c46dd418d84da0a0a0bfc61720a103ce0c680f302fe0a6e16093d882ff03cc0c6835324b61884156829b054227940bf81cb05d216642d08c7b1e9226a493389e8854303cc0c68353039605fc0c7840f0b32168459694f50b0e) (q (ReplayFast.packedGroup 6 0x37b485142099d863c7c08a82091f5108ae33a860f25ae371433841ef8dfe39f20f4c1e911661b42069c49f26324af431e80d303de3bc410d82b50b1e3f7c38d8ee701a607bc778821b056a3d1c14a86df0eaa39f42af8f6083df08ac95e849f0ab60ad4a9f93190c7a0ea446181ef0d7e034c7a3843b069a1bc48b393531dcd156e115849f263218f434187c7054e230ca9f81ef0fca1afa115c0d30ac602ec15a41ef83de3bc42ac849f2632159424441ef81a6086c15a855f1ec21904a9f815b1dcd034e95e931904563bc431e849f01a64efc0f782b4845710ec11585591ec108ae98c863d257a127c06993bf056a3a7435f87c70d06166c3a5877283df54ec77340d38e36034c2ad8f611dce08ac0c481ef1de2140c73e8d330eb21b8c3be41ef8ab63d840f7877b0ed507be77380d3031208ac32086cf232207bc3bec14904a11dae8cb876a81a7156c06982a72a7e3b9c11e88c31ec24d7436f86e30eaa1e1473e91971de21dae2b182b48ab71dac06982a70ab6481c35f455baa7e230c3be8ef10ab60ad43f2cfe303123b9a3bed53f047a230c93d843a8ed73bec38dc03711851b763b5888a8cd3038c06d89328713036c46742b792d624a2152cebd211a42440e98fee848308b4369877d12c507f60fe8241032a075a120c1fd244e192c31e85f10bda17942f7859517720cb447f8cb50482083c44590390442334a120d227196a07d4106c213197507f62f68f690c9616540fe820d23f60c8c702822d19720aac2d88dbc83fb192c32485950a5a07f467787e51976084465c41fd841616fc1ef40a383fa325c0518161178d07f60fe82ab01462f1c5bb82b11bc632aa0fec6dd16ee525436c9217294a04bc099921119090536116866081472ddc0a68b0f014632ac15c860b0d060a944908595054e07f464294ef18d252a436c910b242e19a410e8f3683fb053458782a51242028c65582b90b2a17f40998667056e1e1c64b8c69030611cc763925b1d46536a051c683054a24842ca82a7029a2c3c0518c6929de32140998be50de2459c3ee897c8147053458782a5124216542fe914f054e0e2412080e329521b7c36c86e10e36485c35d82b7190a07f425c8c971882028c09784dd194e1594aa48583181e0e1c18a920e856f053458794a90db2485c09982b72949248664f8ca7142e24842c085052a12426a50bcc9f054a358c642813317ca053458786f122ce0a5450b42a5953a0a9464b815f12fb11944be4a9d953a329c2c28635054a325c0a69509161e12b47ac42fb8e620bea36ec45f18d10a9623582a5190a0534587897d01b61f74370873108be45e463442a5953a329c5bb81cf029a2c3c11d9211025e11ac152897d22621bc215fc58b0e4d05365bb82bf1882053454e858b1c8a18e436e814d153a2ddc11e8bbe829b05341428eb2829b2ddc11e82bf1c8a31044be80db0fc21b6437092170d76028c0978133190a48440af8c968147028c0a64bcd894e3eb215fca1716ee329c15f8a9d044e177215fc2bf27b10e2625684a7192e442464242bf857e0b045e68ca716ee22dc2c78d5f17b62a740e78bd1081e1eec16d82d91b9e374c70484b9190a47241c44bd196ee329c54e81cf195622dca0385a90e220fb430d8bd1097212f464291c9192e131481b4bdb857e22dc6af82ab16ee08bc1a9931b014e060c38883ed0f0e2f4609781331cca32125e6cca716ee22dc0e58bcd05560afc8e88da31abe1bc4379931b22ce1d842cc87e1277a0354a8487c3193d2f369ec91d0829b053403f93d915392efe9ae8a16977317f429786470bf12eb66b8821b0aa52e5e2b1800a95af15942ac8ad714a249aa5cac0e315d92e4e6298c2d062a2fda5c8c4a313792e364f5818914dd124e24994bc906b20d47ce4b7d802653825bad0f91de60d7c8794a13a682284c0c48a9696b7328c54c4b498ab2501a5a2c5fd1c292cf60c18fe2965f1cac8c894eb0f2712c43c94b2b8b0a46d2591c2b90c592c6e2c281cf1e521f8258ac22b0bbb06240f485dd28412c0e007905e95fb160c9634ad9953e158c2b28559070e2b641568c1717ba303c2598b3b1826160c76b92c695df1b8c37b818693c327845c64ad98a5a060c2b28a9f0ac615641c38aef166e2cec8cb877b2322094406a80e3125e2cbc144847515b12bbe0c18a9f0aca156457785650ac62f7425981831f5a160c6094aef9fc6304481f8adda4a22cf256cd1910e6e092c92885d716662cc43f48b3c95af18948c3860518212b460cb819500512b1e319888d1a5506362f385f5031a51ca560c1730bf12aee78e8a2e9567236c80d88c682e705cc80b43778aca1634557852f06ee38142e14aaf99ae336c2e14a9f9eba13749d24a9b981e305c2cd8c12952715642b291e08c9f193c63a4a4da66a058c4e4c989139206245264a8d9a0646e2545c15f266925ae086896b02be2ee2531c60f0cea114c5318efe8b5b0144025945e8b5716b42d545a38b46155a535cc8515ee06ac5024a69894a0ba2533c5bf27a1102e2048681097a163c20585c294cb23bc0e789188b7300dc2dc820e858f02641634a6382aa365a527c3a51c5d291e05880a907ad28de8f791e32aae03e2514c591145128c60088ede945b12c44674a2999c6035c03949a99ce226a41af852a94473dbc733835d1ed928465c6815d127d) (ReplayFast.packedGroup 6 0x44405b402fa14a00247d4805d005e1a648f181491eae4b6485181cd1b6900be0048fa9005e0174034873300ca073417f8df5017d0446004843a821f49a47f840f98f4234c45274009801211ac47240c187460fe205fc5bf209102de5008f5680570da48524009801211bc07c80ec8013002407c900c8013030485180f900d211fc093811d1d863fc4019802b00ca002434c91ef24de354412980b7017e36bc10d8df117d6415428c8e5280570304851802b018e42a2004c03300d2019c03286990d361a8c8f191ef0e0a1c946a8800906420e8c08790a91afe36d4852410f82ee493c85540c1818203e468640c58ad616fc1a740c39c563d5a060c0c11fe2030c81280f922ba28c406290a5021e11fc0938ec303a642a41e583fa821f36b46d886110a4a4fc2062c04f01f236b46d8830305fa0cf41d1810f204a343401180c501823fc408885091ff1044617e806923c20fbc6ae90a72156239c24286af0e2e0e440eb81b0821f03e40278efc81f3118406390a901f2118c232810e81f3119406390a9088a428c015843100d2019ca4c8ec300661e8434c869b23de1c14438831f214a002422b80f91fe100ae033835b06c242940158ec2821f111485180d500d20ebc1d983b11eae40847618361202624fa063c5af0b7e0d3485640a981821a1a034c10d00ce01a476180a91fe2043c67e8fa8815301a4761810d015242a403382e52146115c1c29157035e42948109055212e3d5c0f283d2815301a4761810d245101a602e8f1f00d23d5c0a08e0f204901a602e81151f52011c78f80c1021a03a2033c0950132019c2f580c71eae02a47618069021a04541048fa9008e2022034c0c71eae02a476180ab212e044485583a921520ad4108909306f607dc82480690e1e1a8a1bdc06702fa0752063c1491f520dec04c8141018d0dee1bd902507d20fee0a08f5687d30444033837b0ff6409409f8fa9018a19aa1bdc06701325542088c3a92152044485183e906f63b0c3d0869923c60d441c643e986f61afa1c6c44f21490dee08890a301520fec7ab411180ce0ea4854838d089e114c8528ff102220dec761902b22920fa21bdd0a5015e0dec2489096822304346cd810d00ce3b0c0888fa9018a1a1a1f4c8e727f640921c6d0a1071a0ffc761438d875242a40bbc44f071a4292063c1772049019e1f48f57018e019c85183fb875242a41d980af212e0ad41fd87210d4e1b3a228c4c707f10ffe0578215212d019e06383e91eae0ea48548067008a0dec1ff83a3074e429c17f8493067a4094222813f1f510ffe06380af212e0fa47ab83a921520ad41ff90551af23afa1ffc0c700ce0ad46d68db106f601142288453089209fc2fc85291b4e118c18640c7818e42941ff8066898f1c8c386835087ff3b0c1d4838d21510fa61d490a900ce031c85280a91d860e3622981d31fe10d3e2969048818f113c033c0c700cd05c61b8845508961bb2063c3a9215213b48554067a156031c85280671eae05c415a834f1d8602bc84b821121260ffc39187210e1a1a9c1c694af214d0e361d490a9071a3afc8f39054871b0e8c1d9896d05fe428a1a7c3a921520ad404d834f0e461d041fc83a3074e0ecc85390a3098e3e3a1a7c05d056a0ea4854870d243e53640868f1f022a3ea406083510d0e428a0b8d0ad056a0ea4854924f0e461c7c0b8873f0b3e1aa217ac4811f1d05c615a870d069d019e06390a50156425c03386d1214e0be4055909701523b0c1d490a9056a166417a817121450bd60198a4f074a408c391872103861c1c38b821106422cb417a41718156425c3a5804b214e02ac05483a9215205c41c681f710e50e3676190491ada41520b8c2f9056a1b1a033c3a921520ad46f080ab212e026c108909300ce0e6c01381d680cf02ac84b8211212602a476183a900ce42a2063c3a9215242ac1c690a7060a031c7ab80a901563b0c84b821704220ffc85690930e4625b490f8067810e0f1472690a32092019a063c0c70d561c941ff40c7a1560e348538305012a0fa476180af212e085c10890ad212625b41d191531d7e052425c90551f52031c0b88f2487d30e3485383a921520ad41f486990d461cfc3928d3c87d3017415a83e8871b0ad41ff87230e42487c38b838d212e02ac0578f571d860fa62ad94d8871b0ea48548215042e428485683e9071a12042428fdb20490ffe15a83a907fe42a21f4cd0f21450ad637f8359075242a404d83e91a1e151422782b523c242ac05780a910b6425c7ab86cf0d4a1cfc35486630b510fa637f809b1b5a36c429e90a31bda0fa42a486d1212e02ac7ab81491f5211149f88d0c8a7b1c0c85583a921520d8476180af0152425c7ab83b30a7a1b3a381c44f0dff0d641d490a910d64294057835b212e428c248c4910da3085c8564491815e425c1d490a901523d5c36886a5042a428435587250e061bfc38d90ab0922429c44c84811c023972248c0af212e08548508dad1b6212443a5c21121251c6e057909701523d5c1d490a90da21bfc29ec6ab0e4a13b41fe4491a672124429e8fe08dff0ea4854809b07460e9c9b190a68da3011436783a3074e429c17f8149067a11147d446cf9d7e052482a8fa9024e455a1d4c3a90b5e42b235fc4531e3d156e22b8f1e887705247d443a981660d3610b9096856b3b0c854886b06c2)))) (q (q (ReplayFast.packedGroup 6 0x220c45d837d10a1015604a807904da01d4007801f0332015444f888311761f9c68e880087270e9c04f809d012a003c00f808b0b1a158c26983f90ab20f041c9819905590fe62ac85630aca134c04a800f00de008400f84c3011616342fe8681036e1b741e082ad2366512c01b83ef89e619821e0c8b71182166c45d43a78b320fe4171856309a2135439483c107de1564051808b274a0fec22780090a6643bc1d390ec87f71564045845f01910e9e2168f6f074e167462243c18782158ca2c43ef8b7e0fe21e0cee107f10b8e2b2808b274a0ab4171808f19b60902171c2e309aa134439442e381160ab466d808f05c615642df852d23620fbc68b808b0c424e94a2c83c085c7156404582ad23620fbc1fd93a509e6022c156852d0b7e17f42c68cdb011e0b8c1e043fb89ae136430043e98b1a1a041f443778b1a170c2f68b17045a0ddc0ac86d30726398203fd00907f6166c6228c8914362a84099807f03123cd21fdca1f191a2a948a8813327f10fe634085990b1a0fa627b85c287a70e448d88d72872700dc39a8e3e811712f42048ffb01150be63a39138855f2ba44fa935314f10806829908322422b8a045d119081212f42c685fd0d0208042ac808b1a7619842dd85ef0bda17c40fe8bb914320aba045d1190ab2102434084bd006e0abc2c682f9053e0fac045801506960e8217cc681081244642c6834b07250806100852d001908061e984bd04020be21e9c4bd0b1a17f4340866103fa0be21e0c3ab0fae29445628ed117bd0ece59d8c1314be27741d8c50716550ebe2019444875315941b486b115ad0e9644d887f106612947d643919ae60d941c843959daa430c0e1906087230c24297438d8a1614ba1bec59b0c12160c53491af05622d8a1bdd0d12102070c7794373813e16a21b5c03708be154c7e1805686d30da44ee405797ba297c03f8beb0b1a0cf402b4369802e27845ee4351967653e45fb434f852e1f5a1a6d4d712990d2e25a84cb09fd0cf600880251c864a0a195c333065615aa190c61f28910c7e2fe917085f310242c7852d0ab24f440248e9485cb53a44c28191134d04769788a1503122a62054c11d01510b56aa9812900a5031e45180c6856b4cd40b089c8855f163c1ed861b053f02aca30421983062cb2104c5531cad074e2fe8e10839b095c6af41b18cee163c2e184051f1905fe0d5800882ef17cc2948446824f3bcc0e090d0822320b477940f9822203e462b411193e2063c5a8823d255e316a07cc56301f1043e10c904a820704cc3bf40f981f231740818ae50c0e18943c0875f01a6317c7688c5b021e316448089f081f331740818ae50c0e03e453a81110afe049c62b85fd16a205dc8e38f870c4a060c3bd8cf3226a2e7c8a784b9189604cc3c88e4e82ef049c62b810315ca31740a0c8690559049e62e821b02072d440818b9f18b63174069812718be3b4481d856d0241049e0938c5b02062e7c62e8889022215fc27885831836156433b93c918b20aac16286050d22357c98a411198b618d462e80d324da181462c85590221049e0818b9f18b618d462e80d30b32048462f812724da18142d08c58824f08f40908c5f0c32316c07c8a7509e2160c2fe8c1b0ab23164302904d0c4a105c3bd878521324644380803705aa49440c1832282430ac43b9411198ae53d44f8410396a2317407c8a750536317c0819186821f156427841038ef633cc8c880f914ea08f492887e103060d4c0e5829f05560b9c14292e281f32d440ec80f913e208f49ae86df0eaa157c2b1931f18b103e662e91b718ae156462c86050c4a1dec8c8942113e1031e475818911a9030e5068bbd19322a4458a8b6c818306ec30a8f7a817f038c5dd40b78aa6046c41a8a6e80d300dc89d406789ca05fa017c3ab13d606ac56f402b87e63e42004c06702223d5c03490a300120e8c715400982223d5c03490a300123fc405b802b1a1e42b410b821d212e1b14849402b8056031c0888f57214a00bc4358121204100be01790a705f20df205bc0c7016e42a4276872307f900260048fa9016e031c85484ed07fa040c39140698056031c0888f57016e42a4276802f214e01a407c862a805702dc06390a909da00bc8538069017e429401590a301f20dcc761402b805602fe1ac80c702223d5c05b90a909da00bc853806705f20304851834b0e1a02fa060c02f214e0be405b80c7215213b41d283f906fa1c8a05fc723018238aa05bd0ab089e02fc05b80c30222043c43540c3816e42ac05f844f00123ea406181cd0292043e7518f56818742ac1f280bf09ee019c20a80091f520f2c0a48f56816f42ac22790a5005e429c00480b71f5102fe22790a5005e429c0048fa906b202de22994af021e3fc2017c0b7005e0f0485480bf215613b41d180c3055d02fe1c680bf024e01ec03380a702b242844a28215212e07d455f81d4817f00bc1e090a9017e428c1ad83a3215613b42284127805e0f0485480bf21460d6c1d180091f5201a41f58395215613b41fc813f0e3e409451b902f1fe1043e8a59454805f00bc85480bf214601a45008ec30f42030c34c402f817e428c0048fa900d2019c017836b09f247846bf82890ab211ac0d68d70818702fc85191e323de0d4485280091f5201a422b810e817f02fc0338111018502fe1e280b782223d5a017c02f1d86) (q (ReplayFast.packedGroup 6 0x471c58640bfa44631ac08b8b58816f190482b407f83ae38fa03ec08b00aa0ab40c1933300aa188c3bd91910c6a022c156818308be3d4c02bd28124a2153a02ac07d00aa117c045856327c21564051856500ae27e44ee8a05143611ac18a88db01ba032202bc07d0ac601542ac845f016e1594045807f1eb602fc0758c5317d60e2c235895b0aa603b402b40eb80fa15942b1855908be028c02a808b017e160c2cd850701d62fdc6c1885d276103ae2b2856308be01f404580bf08d60c542c1856327c2154c5dd40c9871651c490c8afc817f32246098c6d062a038c2518b7a80ff01fc5e5846b02ba25fa03fc58327c2028c1748b93017e314a03ec45f0116158c61180e30ac6022c22f8c2300fa30b202ac45f0ac6022c02a8c2d1846038c03ec2bb1695015603e845f0ac6015463883150ac6117c6388c8d01c6128c5bf405780c23a0a02ac05500ae072c03e845f01160d1c05b80910b1a345c2d883c10c2e16bc0a9807f0cbe081c296808f9996084c61b407f8ac6117c02a808b1a2e0d1c05b807f1a92353c4f190b101c653dc0f3816680ff0d1c235855301da0a4c7e1407d8ac6117c2b28bf717d6038c15d8b3a80af117c04585630ab2028c2b2805700fa2fdc6098beb1b06141c2c1857d0eca1cb4479407d8ac6117c03e8c8918da11ac2ae82bb16f501f62b185590146117c2b2808b0a0e160c03e838b1a2e2e4c2cc85790eca1cb403f407d8b06158c2ac80a30a0e015422f808b27c202dc2be87690e3a023c1ad835d076e01f468b92ef0b5e0e7442c408f80aa117c045856327c202dc1da83b906be01f4977846b073a03b40fc407fa1ae314a02bccad18e2323460b85070b060c541c5857d0eca1cb41e7405588be11ac076809104ca05b42df86810aca158c235845708aa03ac68b84ff093e022c22f85590192478405b8055002200948ae953306ae026c02b931b067a0ddc2fa91bb0525015e14b888106d101562b2856308d609940b685bf01d6117c05b808b00aa023ca99842d055a012c98d8553052e4004508405588be158c048826502da16fc340856508d6115c22a844b01d6345c27f849f0ab2478405b808b0192222c112858d0bfa0c2402a931b046a0ddc14982db069e0a0c0c68001047203441c8811b0a5a0ab40518057217201fc744411ba6aa250c08d818307260e9c616808118450e4e4f68a71169a17746234391a6aa265415681830a5a0e9c08d894e86ef4d5474d8995055a0ddc0c1852d20020e9c4464309852e145a0b6c0eb0aca15648f080b7011616342fe86810b8625cc1c88d73002a0234120816d006e46c2075c5650ab2478422f8563016e024404585fd0d0213ac2d885af1aba0f043dc84ff08aa115c00a83090852192432f846b0bf203ac1f480091d2e0ea474d8393042634da1f4c29304c2490a1d4c3e907de0fe410990b302260ea21fcce91075243521f7d0111f0604541d443e9a1b6084c85f43c18ab21dc4a3281b684cb11ac13243a98f420d846f042658aca158c22f80b7011609941d4861f05263bb480381131b560fa487783ef22d214b479382ad07810fbe1bb893e87d3158c1d4861f052602dc7768265200e044c2ac808b25f616fc87690cd06fa084c1568e6d00110ea6048845f0aca02dc661808b0b1a17f41f4816d006e3984076855907510fa622f85630aca0994048845d1f6e022c2fe80b7198621f434080ed07d20ab42a98fd71d023e04089837c87d3158c07685590a5a0fa47e487d70cd10fa62c68cc3085603b421485fd10fa0a4c14b880b00aa2b4488983a981a214aa132c8e508be158c2b280b719861564048808b0b1a17f4340902f07520ab4a1b946507820a4c14b82651fe6202c7d7805508b2444c29289428783154c7e443a9998617f4293845904ca3f2409f904284cb099414943a79ffa180c2ae82990b0a3d4a1c9c935127a0e2c49841f983f23a0a1bed0c712fd0dde911893286d70c546d24369817600be01780a2816f11ac05b402f805e002205bc5650122022c2c686812042158c91492b7237234d4a40882709fe509c00982ad09763f740ea80b6869f0a642ae855325c22232171c52d061e2b42048c37d0726022c9d284c30b1a134c1d3855905c63b848138091069e0ab41f481831c860b4c29685270b5e117c507846b111a000408d87f31886406a1a7c56309a60df41718ee10aca16342b9808b074e1564051902701220e4c1d9834f0b5e117c227846b205a03b44d4434f86fa0b8c77083e885c70e4c269837d074e0ddc2ac8563069e50fc17183690aca113c235829716ea28421b4c56508d64ada1a7c58d0ab2134c2b29027069e11ac039434f88be158c1be83a70b1a1a04045855906ee0ea415685c3234e15941a7938106d10d3e04582ad0d0216342e184d3222615941a78d5d0a4a14fc2b18565011617f4279846b0b560a5c1b5434f8ac6113c235834e8753134c268808b06fa0e9c2ac868106ee16342b191130aca4d5426a818308be390c8d88df1075246a41ab89a886ef0df41d3808b274a16342fe86810b5e134420985bf06ee0aa427a43a789a6134426a858d0e520e9c2ac9026874f134426a80a686fb022c9d2858d0bfa1a0403c800f00ea02542b2806f06fa00dc5eb824107dd0df604593a50ac6134c2b280551e56003c9aa801f0ab2066415688b71182) (ReplayFast.packedGroup 6 0x39642bd40cd820a05cc06685f889b308ec682917a88a3140c2904229828202842b189130ad2095423184d883634dbc1cd41418362244c0a0891b1232245c248805501d506c60a0891b1232461c3bd8633165e24340d889190282246c301863301c2117c07541419232050448984c704510afe9778257014d08a697381b18b02245a0a0c919202a24640d8814100aa23c411d860704524bd44864229999e11420a0c1b111e2050448c41b1923208a4487801901d606c448582ad0956060c15f88df0b164e0a15fc0190b2a00dc33b94ef069106c63d582bf0362237a15fc229121e245c2e7801901d616148e942298f5618dc02a80eb094208a40d888df0e4e161448b41b184ae4bbc05380370e52021c2b281b1067a42c2114c9190f56156448a86050c4a1dec8c8805501d6128433b8637090218ec48582ad03060afc46f8037053606540cb909f052e08a4260824b04722272248c4f30b06124400d8b3d121512462798581102e22446799191092213c4489925123ee05840c18d71124e0d4c6b181cb21162582278c4f30b02205c8c88891092213ac27a84f909e2058448344f98c4213ac1a444f58c420a9c0fe86831e9e0d22248c8eb11be49448fb818301aa124414c44f38c6a4c42278c62126921142272d29d10c2034a270d159007107be0f7937889b3243418c84b109af038c17dc18f04a233c417d86e084ab095449e44d5a2463eb4321822503061bdca27820684ab242412a828b026a028212ac56304a9131e0c780a084ab24fc00b80a1098e250431d800b0cee156402a893b126e181497a80e1126616142c188e104aa24c2263d1870c061dec263891d0d06135449b805505161604282818f1e951356aa08931002e4bd4070889112661604470828b09a30a9c0fe8f4e898f461c34689088947161c2558f1a87131d440c785d481bb03741c440a18142118c26840a1894628b446d84c711ba461c3bd87510ef2180c25186410142235446c850510260c4443088c6898f128c2638019095a234a268ca2d0945131e42784a3918e128c46d86390ffa028426388d4899b162478a44a38ad2118c1d484a3119d132e0c885891f59131e2c088d88947028446a8319261a236221dc63712e10c5618a8ed28143158c46d843b0c521dec8c880a111b6231c5598f750927060c06a84919a7e0ab2050c60511ae1424050808a88a30ccc2308f948877236c97a88ce81430284463442d818e4942202c1830559100e6cd90f0876f12941db43ff8bfe3b1a1fec4b909c10fee55380d284f7010c13d43f9a17611fa1f7c41b225909c630f827081a315cc06843b78b064eba1dac44b0ae90ebe071841902661f7c9c78d2e87530e44234839113aa11c40af88ca8727158c1454391802e27741c889cf13b6160c00d84b3030637021c8c39107250e9e02a828a872727741c989df230e270434689ae87270e4c4ea805500150e4e275839313aa27040b1846511950e4e36189dc872327741c889df001615644ec860525ea18944e8877b0ef212fc199919107250e464ee8603230e1dec3bc919107220a2c97a89d1097e0ccc1c9c9af23160dda1c8c9dd230e1dec3018017236e262c118839113aa276c2c080e08723102c4ed4377a4a222940c185010115080e1018c1684470a2c11188f50ac61564569937129222aa2111cad5051601542b18ad3155a461c97a877b159246444c0818304a203543e1801704463b2a145cb3507220a2c5c3815d08e224e2145c3910516494436c8c0b07260e9c56786e506ed0e9e1438eb303350e4e1c8828b24a21b643728393050e118c6ba900d1f410e4e1c88c0b159e0dde4eb8b230abe3012145c37718160e4c56782b9030608c492d835313ae3a8c0e594cd1b464124378828b22ce1f7449c439383060a1c4eb855f03122964118925b06a63a8c8864391981630248fb8d7501b6119449c4377a58629621b4c59b20610d3e9f48b00869714b44e3925a867b34d4514430981ba03e2174c58325610b16162872884cb209475841d182661f8436c921703a2393a027c653009e011ca31425f839e038ca4a8b1b0f961b620fcc5fd2285046e5a38571288503ae08d80eb0ad22db2075c0eb0ac2046a075cb690c0a046c0fc856501d62d9a0fcc6250ef646440fc8f3301f107e6230811a831b012c95f416d8c5e3f2a08dc18d0236054e069922301f1046e08d815316da26dc0fc818303120ab40458a3d01ca17b4488803710921a0c0b641f982a62db40fc8b690c0a188c3bd919104a211944a941f98ab2046a0c6cb6d02a7158c08dc11b16da18a43bd8153031a2d9a0a9c1531222038c23280f8831b03ac45a415382a605b60ae8b2082a7046c5b68b67043626dc0c78153147a0a6c5b7860322362daa0a9d34b1e262dbc3bd92070c4618145b4411b8abe2ccc5b389b716d2118c28180f90632038c6784117862e161c0c78523052903ae0c789b680331334456846b01d6133425a8467003103ae233825e81930a5c60f40bfa67e3382048c18f11b5022e8a282ac80fb25fc1a6837d14ca3d9202ac08b0bfa163402a8d3b0d020d2c6bd8037075d0156045855908be015403e80911f0a0ab40c180bf1da23f8c911854e8123024402a807d01163e14156818308be032405d88c50556488c5aa94f918a103260458055055a01f404881831016))) (q (ReplayFast.packedGroup 6 0x90c0cf80490f1e0fa440e425f848600dc15f81d7046627120fac46508be0b5413093d9052d020e0c68243006e107c0fa84470b22020a0fac46508be006c12180370cb6517c12f81f501560b54136829685ab3acc00f425f8cb6090c2f8861f006e107c2ff82ed138907ae0f5846501d23d0a0c6c18d0486091412f8075005217c41598433064a00dc801808c84bf00dc0c6824324064afa0c6c243006e01440c641eb806e107c2cb8089066a0134a2f416f8b720f7a06bc729041d01b681080d700d9032600d801e818709540af8c00804b27340b08a0c803f3f4c7cc401d803e4bbc30c802500fa4d8c00e80b589ba301ca50401d803e01f400e82bf0c7617f405a80b3015a03242d785251d0e030a064c52d00d102d603e801f003a19dc31d80b5006e427c4cc84c0816b007c00e807d0a5a0ab4188858d0cee18ec2fe80c90b86158c292940505660f0405a8fc51b364fdc2a98136816b18ec2fe807d0a4a501400f801d016904de0d482f88193007c00e807d25de095c31d85fd0c021494061d405016b0acc389407d804a007c03e8a9f01864f2400e8563016a095c293816f0092010c858407d816a15642ba807d004a007c2c686770c3218ec2fe82c10e761f1c06485c30a4e00ac13884c1083e09dc67c40c98c7619dc160873b0f8e007400f8563016a0afc12b92ef0c3217f439480ab236251147218137253e130420f84650f5e0a5c40e40c38a164fba05ac565003a007c01285590aea01f42c6852f0ac602d416086770c322c940eb92ef0a160e6c2fa82ad057e095c31d873b0f8e030ca5080c908ca1302061c73b01460414083922d0012030c2e1883d0e5202ac1d58b8c818716642d8802b040e030c1d28bc50fae2e3467183aa816b18642c6852f0bea15642ba88c508a60a0a03ec07d0b5e4f2203ec0250c32095c03e8137020e3fcca50857280fb186403e85af0cee114c337407d803a007c01281eb0c3201f4160827f0b5e158c05a82970252265a05ac01d057e02b433b86190ac619bc14b80b50a4e0b543a640b5804a007400f81eb00fa17f405a407d857e02b405980b10b1a19dc30c863b0bfa17dc11c85f5048a14bc2b185af030619c411f826104ee509c18782e30f5e04b474d901d00f907ae2c68f77027f26840eb4025803a0afc2ac858d25de19dc2b286190c7617f40f58357004e005428583070a5e066401b80252672116a012c677003a15642b292ef06ae009c00a858d03d6142c2978199006e18ec84f86190bfa0c1c12b87290306158c0db8429004a007c54981d727863a8c09b929f0982113c33984650556098413b88091d3609540a09001027e1e1a00fc01d057e15642c6825725de19dc2b28d5f003e07ac1ab91e1004e005428583d70a5e021c0cc401f8ac6007412b8d5f057e156400f808707660eb42bd8579014627e44cd8a1b137a141c12f457b803a0afc00f80ab04ae15642b18d5f076615942bd43ad84ae00742ac8563057e007c05586770b1a357c2e183b30b32021c2b28ea3075a15e42bdcfc508fd15e62fe801d057e007c33b80850c761cec3e384f5078e15e418787388af300742ac86770b1a095c6af82bf003e02ac2e185fd0ac61cec27a85750c3218ec3e384b90366159404391d10766034c0428ea3289200ac7f993fd168a105c8148183011e1ff4606857925022fa22bcc585209a08f451a4575a4922c940db43ad875a0e921d9d2ef08ca4584822842307410eb605186190cee0eb41d98a9114860ebc0af8a891e2e23ba1d9c2571abe0eca202c5851f810ece069818901c63cb418887d702ce04a423f43ad94fa2d5c1d88c6c85f328145c889f8803f007412b8d5f25de19dc30c85fd003e1ca42d8823f0cde0be41eb85250eda02d622490e6803f007412b8d5f057e4bbc30c863b0bfa007c19b83330a4a1db4a028895201e03c48d480b5080604ac40e43a58766028a01fc72900d1007e2c686190c7617f46cc83df07ae197c7b187472672082a00ec01d254201d49778677003e0b0474385af0b621bd4175401f803a21e49508619074a007c41b803f0db5007e950801f1086058444b401f803a186495083a50ab221e400f884110961a84410401f8c324a8400e83a50ab221e42c6801f02c203aa00fc075003e0eb444787d50c0a2c5480d87f503060fee01b945e875b19dc1d743a58ac621e433b889f10720ebc449401da5420254977856507f6105400e85630ab20eb420283a510a222ac44f888310de49140b1889308ca1f021d6c01f0ab206dc2b1807b1d0e20a42d88aff055a22ac44f88bb110621bc3f3838b07ee392a00ec3ad006e3a8404a800f0aca01bc03a858d003e517c97784150042007433b86190c7617f429385590a5a16c480f86710cde0b7c13084490bf1101641b88bb080a3eb21d2c3fb10560ab40c1926d0c0a0e922b8c643227a1b8c11e8251137a0624521445b8b7e39e20b7c63b0bfa501430c8739005217e40b794490506116c405456d9a5234b4330455ba66a057c063454f83963ae22a4c33b0682012c423453f81b654aa29ec231033514ae1cd8db68a47037c78545218fc203aa0dec42319cd06a60d481bd038607047cd4519838641e228bcf051ddd13e682487d7075113d61e890b4845716c411544f38f4a0d5a278d25101d51296515821b145d05ce2c18635094a) (q (ReplayFast.packedGroup 6 0x51e0a381ec80d701ac1928c8c80d701ac97a8c5480d701ac2308bf880d7281c1a28c8d0c521dec8c8806b1902063c1a4406b868a3234314877b232201ac955806b068a3234314877b23220ab497a87dd18aa03944b3406b868a32341ac8af90ab20d34156859325ea3154045803901ca0cac25f850b00d6339a1a6c345191a18a43bd919103060d269288b64868b157c23885631902281c0c789670ac632045038c8726a21b7c3aa851f06320d12192c56319020c941a2c46318a90c962188325176a0d12192c43106490d16503856917f20c6417d80df08e2259a192cc5501c62ed464687ad0f66404c312863f165e1dea0efc32503be07946e543259b0207746c24323831a287218fc18f19410c3e25c8630841346c4721852a83d708d408041d382c603e20cfcd7301620f9a0a2c3e302e1024604881f712fe23bc5328145129a25fc31a831f0aa90516048806d12fe07ac496819f13061a0c0a289770ab225bc05185070b3613444778a65080905164bf8581012207ac4968229047a01b431a896f0ede190c1c086e30dee051447782a71f5a358c118818312ca153c191419f83d624b404884bf0bfe121c477897f0f8208a40cf897713ca1b54754419f88461564822877725de0e8420691608123154c03680d312fe18d40cf89770b02190c371809104a1067e1a4806d868a01b40cf837d03a623bc1a6845f0aa603b44ca82090136024c055839d00263efc7d281d503b63ee20e9c06d033e0df44b2834503d624b40e9859107fe3a9411481330d5a35dc500839f004e4b020e9c1d300aa25da0e9c95b00da2534187897e833f01544bb809100aa25dc036894d12fe3cc42e4895a80db0504192806d11de117c4ad84b112fe1614820406d864a12f41a281eb125a0a9c2cb806d01da067c31e910903a60e6a0cfc1eb125a0d144b28133033e074c443839b92ee0244690419f9d4a347a036c59703d624b41538325068a1a142398ead29de3a944b281331a3e1ab40cf806c868b050411e81eb125a1a141cd82a7068a445c1d980d512fe01544bb81830aa63aac37c434583060eb43ac86e306890ece0a0897f00aa25dc28285810306426a1d6c05512ee25fc0c1894d1bce117c4ad439b80aa066a1a2d25104510cd62098591010e3cfa192c45f0aa50c7e0c488da83d7050411e82d1052e07ac168895b003e03b47b5805512fe16044bb430f81223cc2182c05500390be60c1898085bf156414f42dd8ec20d1216ac4b9090d0ace16182310b221d4a144c58f24a909ee3f08228845b00dc7d3420d88c607da04bc097040d07de02481f7017611941498eb283ef119402482931d6607ae22f801e81af00dc2c892ef01ad063692e820e82ef012410d40bd991e057c4ba402f851e00ba024c461009e012405e40838c7609ec4b1404988ca05dc0c1804f08c6020c01b841f031a22740f581f708be4c84024865b041a08c48f5420d8a020a5c4548453115a007c7f28ea71e9653220fbc41f0bfe0634027861f1b1e05da0f5c18d0106150444e418d82ee11940c681f708be07aa0fbc5ed0c3e026c91789630b46099c11641eb8c7a18ec30f822d1bba3fcc67c8d35051106360bb822d0c7a454c00184651a6a258c1338df9196a222c0fb8e9882ef1194230806b08c600dc20f81770c8e1924223818d03d6083c702940c83d70634810940c831b191c1188207041e489c810820d196905de2c8803708c605dc1038231031a00dc2de8eac831b117c064417782ee107c2ff851103ad05de02780bd88c615aa035c591006e063403580bd02ee187c20f80830bfe2274027919f0a82144a0bbc1eb0c3e020c141806b113a22a401b85ff08860b7433040bd810601ac44e81eb006e17fc013850f0886198405e88a90c3e020c0bb40bd80d6020c44e850f004e06da035c1eb006e01b4222845f04a632c465f8c83007a01ac178924b0d5a1e6405e86af0d1605a40b58cb5244e32e2035c9630c7a18ec322841f00d60acc89c822d04ce3774015888b0dad0ace4b1863d0c3e107c22e8bc922a608b490d8267111632ea035c9630c7a187c159845d22a601aa159c63d0bda187c227822d04ce39742ab428992c648b411641f590ea3ad41b08ef483d700dc5f7818d802606320cfc4bf1f3d0636023945e82ef06dc16e8282809f020c0c6889d08ca05dc027850d08c63ebc14b41778106063444e85290aca013c285841f063e118c14b81770512067c4148ad0833f187c068899682ef013c2318297031a00dc2218683213d013e2308083031a2274285850d083e0c7c231861f006e17fc7909199020e013c25d84bf02ee2b4475980c882ef16540078095013e2c0c3d19253082a14a416f404f8bfe187c041841f031a0c7c7908107113a165401b804f088e05dc3d182b2809f063401b909f0bfe187c041841f063e3c84083889d0a1a4664074804d009d06362f68f6708c21194a35846508c217b47b3819f237206320cfc64903fa18f42ca861f083e0e7ca1b8305269e4e849d294531a4e319c22e8cdd15b106364b1806b845a099c65a8cc700d60832041c463010606342fa85950a5e11940c1845f0472067c759826127b1067e80e801e8107118c041818d048a090c0f5408388ca063422f8245048600dc20f826310ae06cc09d8083033e4c8432881f505aa08c475387fc85ab) (ReplayFast.packedGroup 6 0x12400f9465020a06dc0678f930be617b42fa86610f3613048d282a328da05c4202849c819f0314024946500aa007401b829f0ab2165495f92d9019d0a7e06285bd12960124a3281d682e7012444a84c0819f0a7c71540c58ac6001c14780c4819b028c1a781ab02c22b0a062c5590aca06ec06680c52a023a8c03440c58aca015415685630ab20334004834f018a033a0a6c5bf00d1031600480a3035603145698adf07ee145a067c2ad00aa158c0038024819b15942ac89a103723e4c2858563000e0a3c0668ea300aa0ab41a5814d00120d3c0518595019e05cc2e181ff1aae53bc1a881ab15a62e548004351875223e480041738b7a41240b089cc819f15942ac89a103723e4c2858563000e0a3c0668ea300aa0ab41a5814d0012028c53580cf0cee16f44a590490396286c4f58a1f0b3605ca1a5cea30b7e080e8248024829b16c43dc84f8819f158c7c98055019a17b42ca85fd0b8607fc33081f7098103362ca89a107f5001e02a85950bfa20a41538683019a033c101834b000e1e2c1a8814c800f165411884df0f76001c5a44351809213021a5c5950462137c3dd80cd069608bc043903924b614b41eb434b819e20a4101878b27b1080e2ca823109be1eec2cc80cf0aca001c2b180cd0d060a9c02a85fd01360fc404681fd09a22694330806f069626840eb83530306080c142842284070b9c3eb82ab06a21dcc101408d9c7e075c009808d0319137e11882a70b2a137c4d085790aaa026c03f457989be268411882a70b2a17f40fe8fb103ae082a2aac56504620a9c02a8595082a0b5605691ea819f033c98d84df1342075c16a44df8a5a4b6492d43ef9d46496a16fd2470b510b560038231054e16541a9820b05aa4aec8df93d885ab165411885fd054e082c0fe8fb10f76033e00385590ffe0b3c9ec40cd8aca1a0c2ca85fd054e18f4330830f000e08c406693c304da155416f40cd8d0617f4153863d1ac60c3c26f40078af217f416a8d6310520c1431d85650c2e137c2b183531d660a4c0cb81950a4e033400383ef2942033c1da457990521ddc10680550bfa528c11882a70b2a1304117808723d115561188e6906a5137e0eb91e709bd04fe34182a70b2a17f41a9801b24b607f433083d1027d153e31b8dda899b064426644c59386153c5d08563098a02ec5d344c5898a15cc4e1854f003a2e82262c579174e2ea426281831fc62c72262c57301f22ea42bd84c5173a130c2bc8ba70aaa15f405d8ba10c3e0ab42b284b9247e383c402457d8aaa2ea45d28579174e18cc2b980d31746465c8f2877a8af715e45d38ba90aaa2ae416945799386158c5d0854f831e15e42b9854f1d1915e6314877b2322494458e4573938601545d0818f08d22e9c314877b0ea201545d08ea9174915562ac8ba1163a157c5d386290ef64644928818f1385010e97785fb006e437c021454f82be03e2273c4e70fb641ba1e9c987087a263a1d2cc99152207a407541d18e124d9c7c940c38182015400e80bb08ca118c00f402f817600ba060c41f08ca156482280c3066601542b185250662156477b808b012218ec2fe8ee513320304149800902be0d3a061c559208a015406185a50c2e50ec00e80d90eee02642b281d107a6107c02a801d0b4a16642ac858d0bfa158c2d7854f0a5e0ab42858465074a0d5c41387cc8a9f013425743d3883e111c231846500aa007406c8777046a0a4c15041d19abe4582061c1d11d0e03642b180550ab215d42c686770bfa185c9778d470eee107c300840f0aca23f43dd907f07a612bc29782ad018512be31d93588187149c23282930186412485c8a2283a33a1c06c856300aa15642ba858d0cee004425785e70ce20b0c977877708ca1804207829311fa41fc004852712860ab482480d514d6286c0e889bc895f3a1c0098011048e12ba295d01b10621ff2216c42d0281020e2f880831b1514a62c994568a3f4c8c60c45118a222e9c28f816101f1147e5ab805518c6218c636451183b231b42c28b571a9e144437886f322ce1d8428f82c115da4d4c4fc451f9baa1af42cc93db0145144611e867b288654141558b81105d064e2fe81928a1f26a43ec83a88a03311453781cf1695116e74d812d01211116222818f0751111622f810d088a461c3bd86691169111628a800b17da037c9a34431a4a22ce2211c04908fd10163f7918c87ff4464388828886ab46941aa954e87d3038c3e8824e87cf348c45643e387c6057c0ae8baa87c7248c0b0895e875b18bc3eb40438cea1ca42c88d5f014e23442e1808719d21bd40218e5484b701ac12d83ad001615a46448c7f140a119c99f91ce87bf1d5491d8a04875b15945cb8bf6864b161411e90ae84b7188419283ad07be15645f9860507c60e448cb87790dca0a6c565823b03562f8c12d43e3875a15645f986050c42295431283910ef606248c8925116610f7e1928565075b0eb400583df04360a6c8db87bf1322473c54343dfa5ea118462643ad80aa119c0054325875a002c23083df16ba15845af8605064a0d221efc23d07664bd44f78561031e376462743c1a5ea29ca1d9d2f518990eb62b2805517050e6e0cd801a86fb4bd4628434d8c4a1dec8c8834904a2422419543498c4a1dec8c89251068b4bd45a7432b8c4a1dec8c8925116c255045a04325831e26d20f6d2f513dd))))) (q (q (q (ReplayFast.packedGroup 6 0xa405d40c18a06141c65040298052001c0a64029829a0c14060861701b200a407fd2ef0b5e033203bc7c308ca264c0454029829a15940a680c101b201dc30b85fd25de03fc8b085930c4219ec31d80291c760f5c1ea8777019a16c40b7808505420bac11c82930cda06a47c9818304764d1c11e86c882df01dc30b814d0bfa4bbc07f80c10b2600a41ea83d71c7603648b086210cf618ec2ac8777019a16c404282a105d60a4c336816f0c461dec8c88181035249dc7c941a98bfa17cc285874d0f2a55b20c0c5fd0bee17d42578f928053053406080d900ee185c2fe92ef01fe458410081b323a218ec1888327066e15640dd80cd02de149429685990c461dec3c091910e561d7c01482390352069c3fe40298bfa17e40c0842b005106a69ae85c507820f3c5128695055d069e1e9858521ae27da0cbc3ed01fd022e2c991590116039425f8039066606f20bec637297105be97a937c8183053402a8077018206cc42b84e90ff90306060814c82b31d24314414d82de01dc331814d06b2096c31b81590c520a6c3bd9191032a128438c92f5032e3c620acc17d02b2086c5828197043618845d686230ef646448a3419788c205320cad33509e105f6237814c82df119c0a641598ac205320aad3070a9105362a8814d02aa1af409885a10c2a006c21791e7054e1644118931b1cf20aca0aac14d0aa204c42d086150cf62154066414da40e154209ec7dd156103fe31d838f0741033633d8671081e1cf203bc4dd01fe01dc405821b019a006409e812f0ff6034c00d8183238e2c1c573851b0cb904f630b80ff00ee202c10d80cd003219ec33982ab00364c9c09e8183238e146c58340778cf612e424380770bc2176c1fe84970ce61cf4781822e827b267c32186f7243a529455840ff819a0e6c25c80ff1c3104de79c87f91e3103fe45684b91c1e185c213845d06e22012066c0cd0bfa19ec20d846f047e2e04161810f01fe12e42448509285d043e30b929f016a5544760906681ff185c2fe863b071e25b2066c0ff019a0064310847f0836137421386170bfa18ec2938ac1286503fe15680cd0032188407f832d08fd03fe15684b90b260334310852f0be6179c00c847f09ba4f54a1940cd896e07e4060409d896e10848d88e43041241cc2b3407da59a49445554069856200dc26a401d80fe001c00e852d00aa01a403e80ba80d301fc02a80070ab2158c00e814d1cda0a3c034407f8ac6001c00e855900aa01fc066406980d2002203fc055000e158c07f801d0a5a149c0ca81830aca156404e807f070e043c051932d07b204f436f86e30ec2190c0aa8159026e326457e8c3482b331242c18cac826f056457e8137173105660b08bca82ab2dec5bf8afd169504f69288b7b16fe2d2c57e858305b9043e8f08387030617f4314877b23221cdc278824b04a249442eb82390b9603545cd889506560e743f4848d01362b7409792bb0e123a1204ec09d036e0b2c087901d04720c82087c0a31072230445d813710a101fe003856301fe00740c185650ab2012403f8239048a0b8c1a3901d021e312460b831518e1043e051824b0dbe1d7c0878a9b0b36402c1b58c44821f182429a853b0a0e2f2c0878b7a80ff156407f801d032a00dc0db8527032e15942b180070b2a17f43d883210c8a469c03f8aaf111501fea0d807e81ff04f400e818301fe07f42968527032a065c2fe8037203a08e43d8807500f64454750414d8a5a01f209ec563003a03fc0fe852d0a4e06540cb818300aa17f40a6813d00fa2dfa09ec8390cc60124a0287b116ae04f411c83e916c505362ac8563014603fc003801d0a5a060c02a92510dbe1b643af910b029a2f2c5de850702be24b40aa86090b364c0c452853509860a420aac05500fa2f3a0a6c563003a060c2ac80a301fe14b402a8161193204dc03e8c9c826f18241b440ff8ac6001c00e855900aa0336736828f001202ec034c0cd004900fe119951a803b00740fe85650ab216542fe803f00d203fc09b80230a1a2c940a681550b7a381401b8bd72abe0c3c0be813b1a12283c2874155841e194c32f85c323ea0f6a0a6c069029904de0348037257d03fe00e81fd0b2a17f425f833302dd01a601f801d03fa159400385fd00ea022403480ff13423e4c285874d02aa012409b41558bce17d42f98795020e0d5209bc0ff1f26179c2fa85f31342001c2b28069007e158c2ac8055036e108c9fe946d283103fe01b8055003a0ccc06983c525b20f44292806900ea1db418880070aca3a8c0438563007e07f42ac85950bfa1f1c2d585bd1296072c92f8321055646943c681d7059605540ac8ded0046126450793fd082e03fc0d481370c521dec395843702e303e409cc161098904de1ec80a31622182448f859b0a0e48d4152879d049204e207fc0ff11f204da07fc6290ef633cc3958da3220d01a600e81fd0bfa01a401b8fb080d3158c01f8007017632bc16485651d4600740fe85590b2a17f403481bb0b7a07fc0d38661078e0a3c87090e320ea437407f8ee880d315640dd8563000e02ec02a828f040500fe33b801d0aca16542fe80370c2e4bbc3d1803f09ea021c7c985f31d82139c053403f8b2a00dc3d192ef0cee01a401f85b11a8d033e27188c4818b19dc7c682c50b85007614f80c5055a158c2ac800700aa16542fe8037003a) (q (ReplayFast.packedGroup 6 0x38941a183cb031900c602d85df006200d422b85b1209d00d6018803501be016c2ed85e304fe0b6c30e403180620194079810d0bfe045408980ed1a3103ce08681af0bfe32dc076879680cb00d406f85fd04d6019429e8d8880cb00d406f805b0a8e3a1c0c18231040100c601a81a501be08942fe85fb0062041403280fa806300d406f85fd006204a40b280f31999059632b85fd0bf638141c282311d46284c533842e825300d40d280df044a17ec07d828508de362466d8ccc8063037c01a81a5044a17ec02e803101f60a1409691d71b1103ee04880a1038a18a2018c03501be17f40188d4b01e70a14032c231018d00c6018805b0a9a13ec261803501be151c743825305a217f42f185fb0bfe03ec90091490d821a7c0b2806509d60d64118847f142604747fa912a806b037c02d85fd0bf600d411a819b2a4e1ddc2b085bf01e60b6c149846b025207d408e85fd0bf6284c31981b483eb363410f8d7c836b17f42ff8137030104a606f82db002e17f40cd805b0bf617fc0da830b0a9a004c013834103ea3b2450982e5023a0ae410d8a3f031226e2079c05b0ac2005c2df85b101be08d4a9387770bfa00d40cd85df0bb617ec6c48e13142604748c3877b232203cc2ab8e0d06160d7c66640f381be17f401a819b0bf6362450980f3089e385c88c84ed0329047e0df800881bf2fc401a92c5289650f46a080df08d6047c2fe819b23f2080c67a812902923482101c46b0bfa0ad208fc5fd03360ad46c440df8bfa066c32b85fb052e55742d989c9023e031a02dc05b0bfa17ec1c2856a8167284c690405b81be016c2fd80350cae17f40cd85b32aba0a5c06389c9046e02cc08fc11302c6352c1dd933480b700d42fe85fb046a066c02d80290eee284c03c89e31b01016e2fd80df0bfa00d40cd85ff00b602445098cbd022a4b6a02dc03500b617f40cd811f1afa16c41108da0823f00d402d80df023e17f408e805b0412080c0044209806a17f402d85db0bc617ec16d8283040616fc2b5845308ce36fc2bb8dc28407088410f8772823f17ec2fe819b0bfe0a4c6668d890012284c17280c7037e086c71b89f281df384c1af8e0c81bf17f42fd846f0ad5016e01a805b249217f42ff81bb036e004c01180af08de03bc06f8cbd199a031c1358797196d037e23780350bfe037c05b86290ef646442d8811f040317f4135827508a6362470d8e071c2e199408e411f8bfa17ec2168113022a346206fc0350bfa17ec5098091022a3482057c5fd0bf615aa02dc1b7015e004c037846f22b5005e00b8469023d005e1008203002e092412a40178412005c5f98be701be0aec59b4017823e158c104801704062ff40b08b88802f0a2c08f855f0752047c104801717fa2f9c02d84a314b626745ec42098496047c1c98239049a047c10482ab0c5e0b9a104c24d041208e411183a9031e005c28a8f1b09520a443ce811f133a2fd4118867f246a13242cc828917fd0a468c884308497047c2b1824b0515093611186090412093408f83a90ac60a2c0c791cf171640c459c424d823e158c14583a9044614c42cd94751672063c5c782112095088e08f839304463054125c209002e16043b7875524760ea211cc11f0752118c08f8563023e082400b828b0336063c2288a531e4618bc7d080df04710926238811e847311c412a4223972e047a104c641023e158c1458209075248ec0c787590dc609444e9847d125d082608f8563051608f41d486412476063c86042038abe047a100c463023f047c1008203074e005c314877b0e3216042228255165e11d45f44203823e08e402a8201823e088c145820301a60914100804915590806111828b0406034c08f86290ef6464443d82090f8603541008250848b471c2498f008407047c12282230516005c1018629060a1dec3bc91910e32294412486030496161497a8a53066612fc8c583771469092e1458a5d25ea0ea45f481891d161f0a101c11f0516005c05d82d10406181c936862514a21dec8c8824b26a60e42125ca21259a45ec529818301aa1382124cc150b0a2982122c223003a0a2a111c11f002e086c314877b246e088c393829d0b022cbc0248be88447088c08f42398516088ea9d8390841312b452b4203844600a455b420183120e4208fc201023e297a100cb3b04022fdc1018055180212840998e511825080e1008bf7051616240c88bcc8403080402a8c01095a047c52f83a903122cec7d685851825080608f8a5f0c7a005c145820100b62fac21084b727a612b42598c0117ba1a0415488488403047c52f828b0322162400b805b17d6108425b93d3278212b42598765167630045ee84cf0b322d1c609411f803a0c34609828b0b0201245f5811f1675002e10085150406002c0698319087a135c4dd420388de02dc2b48c9902be0242100c0f9040202dc2388c6c8403057c4ac41fd831e26ea0fcc30501b105c607c949501d502de05b802902e202dc069922283e707cc36441bd8c7e4e0a0d4c6390ba218d43d4824c8303034c3fe416fa5de031205bc0b7029b102425e8ffa816f006c0c18019016e1b340a640b78036060c05b805514da4e0a0a6d2510a6d02de0148055016e1cec40340b78b22036430b94891a92006439480a712e60cd42d086290ef600640d980b70e32015e00d81830c521dec8c8805681b3) (ReplayFast.packedGroup 6 0x2542020ca050082001c63f818f00622d8c02582a704621a2404880db0fc21b7c3aa8ea91911012e0258c7f16c608f49b4805b0122014405f405ba6d22d8c0258c7f00b61194629405b847a1f8c028c5811911012e00380418082028c544803116c6012c63f830500aa01ac99f82e11911012e02080a3151216240c8925107be1b7a020ca8916c6010402a8c7f0b12064492886df0db20e0490b8c89039e54140a38fac80832d8c99f8559099631fa018c0310082012c0288af718fe2914629823b00c62a2402d801704b618cc3858b2f185a1d6c20385612636281427e80a280c7038c2c48191049e1b8c02d92dd04b5016e18c8ed280a3012c018821b0765012e018804b04362bcc0318c73005201ac8e3918700b6060c3bd835319e6072c0284063809600c410d8af31e02036c23a896080b72a0c014806b0c06251c8e3918701c21dec0f08cf300a33cdc5ae404b8062010457b8c7f140a4b54644404588e6005a018c04100622bdc11d800700aa2a2499f8045018601ac5b1825d19110116022804100aa4cfc0038a8915ee314c025806b0aca182c00b80e315ee08ec502917b1da6062436f86e124b21d7c39885590872028c53585d3038e0d7429c404b98a6038c0038a89113e185c2ac8c8901462d8c28392ef019a166458d40458082015499f800715122bdc69c936906ea2812018c02900d6180c319800700aa01148e38245230e0f040c480310ef501160738a27107e2bd2020c46908e215a400b8463008a2bc407c823b1da60c64020404582be118c2b4801712a223ec11d8ed30632158c4b040418ac631ca01ad31b046201c465d403383165102018c9911406015444889fc805b35bc61e8ea9188d00ae12980ba8003000401580b1070600040398ea300de010409586550cb2195c32695210ad900ae01580310c9a19542e1402b805a0004015812b006a00ac00080310bfa19642fd85ff0caa34d4810820f0aa600cc059403580560004016812b0002195c32a8d350dfa006a019c0010bfe0494076402b805600b61c28000805700ac32b85fd0bfe195400b85af1c2600b47068d0f0a8a382c8f0844f07aa385c27686e6805b384c00b802d06b6382a016c0010cae17f42ff8655008a0cec1a082ff1d460f6a015c5af0cae19340158e0d089e13fa015c03100020e1400b8de91c26195c2fe85ff0caa0d6c7058e39008a0d047e782ff07b6359c10a8e06800300b4018864d0caa00d40008033005a158401540338062012c6f78033042636ca025c6590062193417580330062178c2fd8321051e08546f4403586fe170a019c02d06fe00b400084c30062196432686550b8615843b8859924be081c0198d8504223602019c5fd0bf617fc50980b705a60472016c02d0066336400b803519aa0d6c02d8cde806b02bc01680350bfa17fc19d80311992193432a83cb0b86151c1098cc0806b17fc2fe802d1b2a00c466486590caa083c109821119821edc6624033889e0002016c001089e005c00084c30bfa17ec2ff802d00660d841ae8c3b1c8213dc06981590dcd00ce00b85fd0bfe0cec019402d802e00c4016803506c20d747208df70b5e063201ac017006700c408980f4805b0e8c00080310bfa17ec2ff802d1bee00cc27b83cb08fe342c08680350c4e07640f281a11b2500d60188df7038600d46c94033806237dc2ff85fd0caa195c32685c300660f6c0258341004e1acc1098db8806717fc2fe82ff06da0f84429402d8bfa17fc32a86571006005c018864d06be00b420482890066433c01380311bfa000410a8e290e22084446881d51bbd00ce2fe85ff05fe0db41f08cf6805b00b400b835f006237f432686550b8602bc2a382131b7d00b620680010bfe17f432a86571006219c1e5800107ca005c1af84c3005a37742ff80d3006217f432c85fb0caa00d410791d10232284c99a9313023900b61de85ff0bfa28c432b85e11b6d000607d85ff0bfa048c07985e10bb617ec019833b08120fe417e930707960d941818013006219640aa82cd03aa0144077802d08fe043422b83a300ca018c313869919da1ad400040658a9a0192091c03301f603bc09185af002e0d740b28129031b085c72341298426085c1088dc7025237920b2c0311bee16bc0188e032a3a08746d48dcb0253153492f41238062044e6f985af042e38f207dc37f006503ce01980311bd216bc10b8e1a81df00cc02dc031199216bc10b8ce4806700cc666803301e632dc2fd8123052609a4135816519a100ce07980310c9a19542e185fd0bfe03ec02d812900660d641af8361022628c468780ef1bee48b40d24033802e0dc400b803106f206347068e0b1bd20bcc0198d91038607046c487710011063601885fb052609a4135818d1be6085470f418d806206346fb81a5842a388a0c6c03305e636440b280311b6607046f741658062087c10a8da8825317ec709829304d209ac714821f1b7d016e018864d0caa170c07980fb08de115c091805a8227115c07a40fb8bb617846ac943309f6005c68783611aa503d67188e3506be3352079c0f50062193432a85c30bfa176c2fd85e1286613ec2a2856a81bf038c573406580ca037c65e81c11af9037e0e1886c80cb00c46648d85037e36a202dc0ef002d014601881df19fe33d40ed8cfa806b014401885fd0cb217fc32a819b0866))) (q (ReplayFast.packedGroup 6 0x4346488b7302ba329401882f72656318a0dac2d127762dcc0ae81cf05a206d4652415d83c202440ed815d1785078623581db2775077e30b83ae83b732845b981db0062129c4578777047a04cc0ef84d31ca22a5c153820d023a164463184c107d2060c01f41df847a076c01886170cee18d4405866f115a3d74584859901460aac3068507294a21143788a970eba083420c8c6283b722bc3bb809925de185c31d842709ba106c45680fb253e05d492041cf85a22de45b982d1039e34bc0979211277507662c78683015d073e0718c6301b64caa05fc45f12ee036c2bf8c63039e18f425a8b730fc21b6437092170d7648440ae812f1786393c7fb80bf03c62a5a0e7c97700622dcc7578c62838f057c64841c59a5e1f8409786d90d2e125a0e0d04116e506d60188bc3056204cc22f8c63035f038c69741a78b2e12f405f41a596262dec15c8cac834315042a5809c832f066c07682650d723f0a06ec0dd2ad1063632d912e83030c5c1db40018002065a0b9c00102e5043e000810e82eb00041c741458002051204bc001012d05960008f2e82b300042d541478002279a09ec0010e8504de00082708257000469d412980024262092c0012169048e0008458823b0004a514119800246f2089c00104ed040e00082ec81f700041b140f5800233aa079c0011f610016000800481df000418040e7800252c2070c0011b4d037e000889481a3000487340bf8002221a059c001060d02c60008174815f0004330409d800217e2037c77b23220652036c013002a144a032c05100aa01b400e80650a1202dc31480d302a64bd403793e513ee34944c7408b897200c2032c0510ab2014400e806d00aa1634045852f030602dc9b886230ef6464404e8153259a01944d5409d816e4dc4311815300df4bd4037408b80a20154036831102a6007405b83d926e2188c3bd872b00aa034c3fe81a700de038c9b9406f8ef64644157806f15d62244512406f8f021d7c3bd9191016e06ac4818f0126a63e24241406d80a201b4061855926e2015403787c301aa188c3bd91910a42022c4c0815f04f5022e3ba846516f901be028805500da030c156809d10ae4d540c1855926e214aa036c01d00a10196448898480a3086c015c065156200ac032820d047a0b9480e402b80a200ac058406580560146032806d043600a4057877b232235c4a60805080db117c10d806500de3eac10d806500da00c401480af0ef6464438a8029043602bc3bc910b01160af4a41406d843600a4057877b232201b43f08f01156101b6014821b015e01b43bd40afa30e2a12036c21b00ca00a48c8808b00da1de48c3406d8c4201b47d58763011501b609e814080cb119405980af00ca01b409b802904362c6430386230ef646448a381f312563de42cc84cf030102ce10d80b195ce037ca6040af8436119423580af01622b9c06f87ac816300a410d846511ee251c0328137243901be10d80291e022c2c8fb8ab080db10bc032c01700ca01b400d81830052086c03791c7161501be00d81830436461c3bd919125024b3457d8adb15ce0fdc6b18be1006101b6014821b00ca01b4045918700de1dec8c8871481172c2c411897880df0a9c2cb808b0052086c6b88d11230e1dec8c8872b00a245e40378030815f086c57d87f901f1022e0458d630061022e8c3877922162f841fa881480db01942328153000200a410d8d110b2e0a9c97a8ae7011601b4018408ba30e1de488588be80df0004036c63d09724312032c21b00520194585823b0c0e353406d892b08ea25e2032c001054e086c0328597221200c403691871e021dec06d919119e6040c0f98475045101b600082a700ca165c8848031097a221c10d8ab10266536c7f1818307dd019610d80291632006c0c191c7160e3d4428d8dc080a345ec57340418fae005a018c04100aa00c4028806d18fd014602080650062014423e8a0480c7158400b405180c6063c02880650062010423a847b148a314c45e801680a300c4031806f00a101b623e806580ca00c4020846900d901ae18c80168063022c05b80310c5201ac3468344806318a43bd9191011600c42629495163d022e22f804080cb010422f806480df0154020406580c600c4032815d1765019602084eb0f6602dc0358633230e52443bd8065165e2d3a032c04125ea0154626406388d2010601883e308e200c40208bab176600c497a84c501762ec4314877b11220124525404182c231e4314804100c601aa020c1f90c521de43bd8c770f6631cc2c0922b0a0a010407540638d1a03aa028c05118fd012ea7f8d3e80830c44272403180ca018c02580410c5200c4540877b232227f4a1080ea80c700c40258041005201ac02a80630c521dec8c8934b1a0e2d72031ca831476540c4c840318062012c020802900d6180c0248349030604fc031818f03d90196275804b008200a4035803100ca171c06980490f7e01bc9a58a4880cb012c020802900d600c4314877b0c820194024806f01162d845438bd318f9022e320863325264cea037c04b008200a40358603069a060c045801a80cb19040258041005201ac319837d2526161403180070781018e02583b30081012e238846301da00c414386130ac615a42af801701a2012c06d805b1cf601844ff89ef0b6e26d202dcea31039012e4b082290b6e) (q (ReplayFast.packedGroup 6 0xd601a804b80e20032022c023134500d6015800d0c521dec8c8801b01a601940229421031206f400386290ef6034c01a4045801a00ac00386290ef6464400d80d3005215942e28635006a08f42ac94950c521de488587810ebe188453f8a790c06141c981859b209a14d42618417068e4ff201ac0350e3100b600386290ef64644156818324a20f644188718805700a4006801b0056019403f86290ef64644016803528421dec8c89495098a1a3453f4035a5ea28e42c28b54805b18a43bd91910c42012c075815f08ca0502015c6290ef6006c006802b055a060c94a8b9b270500ae01486290ef600ac1ec87188057003400d86290ef6464406987c301aa12b4290401b80aa00360068035003600a4016400d803600d4768802b230e1dec8c8860300ca003402280b701b252442328490806b00ac014800d095a00d4022d1870ef64644015801b08be065201ac45f192500b63149237001a2c645ad8726805700a4032801b25ea00346329187001a1dec8c881c714ed006e014801b00560034688402b801a0124230802a8037003400d802d25ea31840068465017900b6006801b005a31848c3877b232252545b8402d80360114006835900a24bd40248c608037015c006801b08ce00aa00dc03700ae02ec118868908ce16440958065067a00b400d835324b603d4204922701123b3401a40bb8b22015c09591870ef6464401680df009202ea06fc00d25ea01245a940bb803610243408121292a15ca016c1830d02461c3c092590052019401680f50006072411282890b322f543b9402da30e1dec3a8800d1cc600b49c14057801a015c8c3877b19e6464403280eb2a8230c405d80df02a613c429084bf030e060c06d8bb724b625a4153823103b23a8c14291dc81bf4644230949501f102ee006802b01762bec20394bb1ef1015e0148057017608c415386830b22461c3bc910b0fd600c431e80af0972006c9ec91bf23ce09b202bd1870ef2442c02b82ab232a130c014813f006218f42c880370c3e109c06f8103012d037e11882cb0546042491f83b480af00a409f80310c7a109c9ec84ad1da201243108057072e05c406f832102f6068428941718b2218f401b8ed10092015c25c80af100e109c30f8243119a16b4044864f020617044e2413f9fce04fc155800d00924f6437440d9801a508454a402d801a00b47f18e9f16e102de5b88585147d00a60fc80d90c3202dc014863b02e212ec6a48177003608b40cd4177a91200640928819124a0aa404380a682e307e40b886290ef6464405b820d032905c605b820d02e1033e86980cf014d05c606c8629246e186405b81710062153c06180b7005229b425f81c082e302dc01484b712aa070400d413fa30e1dec39b872b0d1d019600680650f4e019400689b90c521dec8c887e101b6119446a406582e204fc314877b2322012c03289bf005205844d64065827e18a43bd919100ca060c12880d502e2012c31987c313623e8c0b08987000e26b2032c171027e159403286290ef6464402584eb0c42260421189bb1122261a025d2510306012a09fc17702fa3f8c0c18171230e1e143bd92f515de13144fb8891027e263a0bec0b70ddd05de97a89b282e305dc314877b232205c40be852101d6036c92882f9014105f602a817682e305dc314877b232201540b84177801a28244dc86290ef64644006949508be27ca025c04b055901c62b2806480df1304057400d843607cc0e786290ef601c40c19191001a54940374071801a006a037d251167d003610d806f00920034314877b034601c43a88813062205f406940718d26003600684b90c7a086c314877b23221e140378049016e06a45978c6f16aa2bbc0ed84c4801b05dc314877b232207d4928818f0e56003400b8031276e02dc4fd86290ef607d48c881fd24a2063c0d9929300e107f6314877b232207d4928818f02ee420a0fac06f04360124314877b0e56003400b8031276e06cc05b8b5516b21604a9c8eca83e70124037417782ee01ba0f6c597041e194c2454071965e27da006c46f08c218a43bd87510f0201bc31081ed065e01c414b81f31026102c188915b001a258c07a41f3a32207ca038c32f080e11840768597034e08c43dd841d00e222e20f6c4610c521dec8c8878100de07b420e81f38aba22d43f081fc83db118405b80d30dd6145475341218c521e1438086fb262e0482006c00d03fe102a037d1b70a2a18a43bd919100de3cf4a4a818f0fc24b9406d8465014101be0378515085e18a43bd919124a222d44c38389062203540718f431471079624a803083c71fec018406f8c521dec8c881e324a201bc0b0898883c701bc8db8161146505f612c8dcc80df18a43c2806f0552078c0be857f023216042c4851517822a8c5778a4082fb078c15486290ef605f431e80f482fb05f401841e38c521dec8c887510036060c0f185871e21078e00d81830c521dec8c887511e221624a5f406f8a2a01bc31441cf8c521dec39591910f2612c432e41c7a8422d4a0e0c2a9024906d630b920502bb51142ac86170cee0c1431e80b5047e05942b29018817f057463180e3096202fc0e0415d88be057205fc15d08d602fa0aec15d038e02420aec1cf08de005c0ae8b73047a06d45e18ca50c6618f42328c630fc610f461d84b907ba076e15381d8839f) (ReplayFast.packedGroup 6 0x16402a80bf006a16040188de3055602dc0999041035e036c0d18475012101662348019006200d41c58469006a015405f84671a2e01642cc8b4280b300d40c180170a2a006468b845f0062166402c814d03ea1f240c8819280b3005c68b859908be00d428a8591006e04640fa90bd03964faa01fc3f7002d00ee89181868053145431b80d30e4e1fb4396831901f202fc9db8138804f04d40974007884a051a002c683046220a40028007034e4f648f6808707fd001e9ec8007007e083419d803b0b220a9c00b82310d06009c2e18067013201640148353041615ac5008e6f0b4215146f882cf02ce0a140ef402984621a0c2c885c30b32001c01480be80cf08c43418591004e170c2cc8007007e083401d80bf054e38fc014c1cb217a00d2013c005054e08c42c884130119001601f8029041a001c05f82a704621a0c2c8802700760cec65f80af098200142e185990ad6150c21380350fe2025a002c027007e083434182a70b22001c19d8029007632fc05784c10b5e08fc9ec85af007e001c2b58027041a1a0c1538591067600a401d8cbf015e130411880671c7e50446bf83bf011e00140eb408fa49a5522033c2a70462164416a402780ce083401f82a70462001c2c88155004e075c4e24067807e00a400b8007017e019c18c820d009e034c00380bf239e00d2014c2a7000e164401483ee80cf00fc00b8007054e08c43418591197e02bc03383cd0b8615ac2a28547011d019e92d80071806013411882a70b221a0c65f80af09720bac7ed8e7e8097005c14984410fad00fe01a8007017e0a9c11886830b22012c20385c30b32019c11780bb007d019e00380bf0d0608c402585910ac2028c20385c3083a1e7c39786df08c2019c05285a51f7a0fcc9ec82ab0f1200c488c846f03be14848bc84c90179019e11886830b22012c20385c30ac220a476293d88097012c98d8411027e20a4033413f84620a9c2c8804b2636104471f81cb103e07142b08007017e31ec051859b03f204d409f404b8ac20a9c11886830b224f6402c804b2956501c046404b84621a0c02c82a7000e02fc2cc85910f9e1b7c142804b292a52a404440bb83960862025c007017e012c0c7846101761d64371925100fd02ee00380bf0096063c754803480a3037c0d08667016d012e230804e806b012c0be805108be012c0be803500a305840b84035817600d4028804b02fa0ac412a803102f644940d7425980aa02fa12ac0bb02f600d4028804b02fa0ac409981ae801b0034a8840bf801a02fa0f0c00d03c1030600680c0849f00341d2424d801a1442125c00d0a010926006845a848b003447c4091801a0242012c00d0049090e0068948847700342b84239801a0d3a00fc00d003d08de0068aba814700340514235801a284a116c00d2849088e006887684430034482421f801a238a10dc00d213908560068ee28423003484a420f801a2af2104c00d20b5081e00690628077003401d4203801a4172100c00d266d07fe0068a4483fb00341ee41f9801a40220fac00d187507ce00688b083d700342b741df801a154a0edc00d283d0766006915083a300349cb41cf801a4d7a0e4c00d2685071e006933e838b003499641c1801a220a0dec00d103506a600688aa834b003459441a3801a308a0d0c00d15bd064e0068a6e830f00345cc417d801a2f2a0bdc00d18d905de0068b1282e3003464c4153801a2b0a0a0c00d141904fe0068a1e825f00343f34121801a29f2084c00d152104160068aa48207003440040f5801a2f3a06fc00d189103660068c9c817b003463840bb801a2dea05bc00d169502760068a428113003455a407f801a2d5a03bc00d107101c60068a2e80cb00344de4063801a27aa02bc00d133501460068cac809f00344fc404b801a2dec027803100960144006804f0062015c64c803500962dec6568667123e01245894057801a012c5bd804f0062014448f80db08ea0242028c13317c634ba027c00d009e4194636863d00960a9c01a93970d06001c2c880bf015e12e4622909d1ea9013e6b1804b801a2a845bd8039017e0f740c8804b08be00345bd8aa100720f7405f819124a21b7c3aa8c6d20ca10d48f8831900c6028a025c00d1ce63eb201cc00d00724d7c0258c6d16f608f401a93970fc500e602a800d0096247c5bd8035195a326401c8b13034a182c3338031084e12e40e24039801a012c636891f193200d42c9906500722dec65682850c3e041417b880f0062159431e8427072e12e400b81c5087a0aac18881eb28e615640e8819328f627a2025c46500730034048800d00aa057c64c4035801a2dec0068039162600b401a8bcb0cf6001c2ac80c3014631b448f860d14360aec0d58031175e136201cc305005b0034016800d14360c7c05f8035179619ec31d88bb09d6002c01c8b7b24a21b7c36c8755242e48ec05192070c2a22b435e85a116260aaca69812f026600c425b84210b4e126c0668175272900e600683dd10ca427201ac00d02c200b664c800d16f6117c0068019006219e40ef8c6c8057003418283dc80533a8c66d83228037091c04e400d801a15640258035001a013c01a80290c521dec8c8801b001a00ac01c898101aa09ec0af8520805700d468d863d0096003472191b10a3d00a6015800d000e00c425380350056003401480770059)))) (q (q (ReplayFast.packedGroup 6 0x21249fe80e1148e0eb2031c4c10126367423183ab0485016e30c80b48087003c33b91e100862e0426e823f091e03dc09b4043801e478403d92ef060a18646ff83a1039a0f0c00a80170ad611c48dc83ac8043185c0108000804f412409681f10141008600e800f00b201d431a8043014602fc2c0805b240a00840e2856b00de009c23b8262804f018ca8a82150636128c0274021803a02fc01084b90b22073401380c50132021c2cc93d110762632037c3112a29016e00e806f00b2010c05f8075038e47340c180770b5e16c40f6808700b501de037801d0086003c2b5801d0b22101c010816e80df01642c886770c76012401b806e80c702dc0ad8062808715a400e859100b219dc31d8049006e095caa1880704be010c2608173047e3d340874075803a0164038820d001501c601a8c8f02be11c44ba4025804a31845b88eaf12e9009601288a700e202845058163139501c60388075164e058c48b4075847a494436f875500ea29ec93888ec80eb39f403a897a80e303ac64a8281151d00960698071031e01dc07580f9047a009404088e880ef160431b80751ad208a203ac163098a148c9c94071814201c411e802524e2263a038c0eb02c626b2033c193004a02da02dc037100e0afa016c4b70842052c6db40278c324814067402180ee00d401380be803708d48e6400180020084307800f0cee18ec2b492ef00e2298c03a801b089219bc7ae82c700b6005c2b1862f0b5e40b401687d680b7008430780010cee01c431d800f0ad24bbc03a801b089219bc214801700ce158c01b828d067a016c2d781550fad01d60b2835680374bbc010860f0ac619dc31d84e70036164401b88070e5204a404b401b8042183c000807100ea003c03e8569002e158c02c863b0c5e016c04287d72372004c008801a810b066c91490490f0629340504075804215a4033860f0ac6003c31d80ef14620d04009824700da0342038c4710041019e231802080b700041158020803701b400d40018042118c000402d8336005c6eb8d9b1d36031c1324001a5de0084307813100b603fc31785690b1e00b42b1863b019a00042d8810105420b0c39e898d07aa0214077834080b700b433b80210c1e054403380710c5e11c4076805a80e301c4010856300ce0cec00781bb005a0164260811d033618bc8248d6b08e203b406e8fc680e304c43da402d804215a4010807100ea183c0078677005901f631d80e6805b18ec11f802d016901d6307863b02ea06c2038c31300cf15a4010402d82ca4062012c19124a21b7c36c8761242e08f408d4021801e06ec010801d001e028c0108005051e002405f802d004900e62c08034805b06ac044813502ed008600780a3006a141c01080c3017e08d40fe884d0059008600780a30a0e016433b80d30c2e0084032832500ad008630b800f014619dc010809d00e206ac306821f00724dac26c40398242185c1d784dd0061008600780a30a0e00842c78189007206f40448b15076207a40a98599044a414406683e50f7500e600780a30cee18349a986df0db21d7c372917505563cec9d94021801e028c33b802100c602dc0d0806702fe0a3c002819326a61b7c36c87550dca39f431680bf055600e430b8f3b0761019e00781ba8043008400e805900ce01d40a08109044e093a03ac021003a030c2b2807d002e00d49228075006101f6126812080eb008400e81b480cf008400e8565002e0164061803500ea06240848067024101d6010801d0aca005c061803500b205040278067a48a4bbc0ae8030807706240bf8070804302fc0108235031e009600280590049008605f8587001e028c97680bf00760a54010403b817e161c00780a30a0614743aa8059028201942558e8e805b00b49288064805b4b54010d2510111003e02c86770b4222b435e8067001e156401082c10ac2005c01d855f03d602fc0cd8235047e00b401881c9274a1414754874f0eae1d643a2871d0dc601f418b838b05d2060483883b903ba08b408b84a4807700842af80048043019c33b85a1001e156401085910abe00ec2e188ad00b21584a0880ad012a02fc1f3802d239a060c06b403b80b20712010c0210abe066c007823520d2168410b90808043066c2af828f0d7a08d41338297001e157c2b0806708ca005c19d81f520da084c82c400f8ac2168433b823f25de003c2ac855f017e019c02c81c90d7a00c431b8017044a0aac1f387290c0207ac11a9141062e00ea007c01700ce0164007802100f6025404f8415254200c42af8559035200d40e080bf067e0fdc881406780ea019c2c783e7115a016433b863b0abe02340028233006e2574069801f0ab207844038d5f014e0fac1eb808f8bb200d2046c6bd00ea019c2d08677011a0b64a1e92c5047e1bd2046c6bd0b42023420787c4811b157c02c863b0cee163c4ae80d3003e15640f08235239a00d203ac0670b1e0f9c2d080590cee18ec2e18401081a157c2ac8735017e00d431a85810a0a01d44ae820b01a608d48e540758b1e19dc2d0855f0ab202fc1f385c3006a141431a856100b2197c6af81a910064a8c0978d1b040a00c408184a10731019e2c783e70b4219dc03a80671abe170a033c075115a02ac4334059829a117c2348055017e01640338193032211a400c81a3006a160421d803080cf0064234831d0422) (q (ReplayFast.packedGroup 6 0x14c402c9303246a130c11b8d4303c9004e01080130139008600f80550026048417b8108803f000408280138b0a00d2008c4cd017d002e07180bc800f118c0fb80110336119422f802d001600442318005046a02fc01a91cd1d5213bc00387588017118c010800b00261024232801e8043002c0108f4301aa118c0088019017e0004002808903a24be2010c01108c6006404780be8017118c008846108be083400080bf003201dc0058465004e0082009c46508c6004c149907d041a118c0088234805b118c04b4021810e024a008c4650026118c230802108be1f0c2ac8011005a053ca40829312c61494000812308a6032c0dd81e30216002405293a904720bd403e803f00a100b6a408293049100462ac858d08c2118c00080210026107c232844705261944008802d005e012c03992b728c100be9148248805b004c231846100421f0c2ac8465083e111c00886490526115454980e7005e00b4124402f8526092481092b7054200ba008c021083e111c23287c308be1184231801308ae004404c93a9205a012a008c293003a042c00891b91c86012c2df82a1019100862328021009a0074a71402188c6008400e81cf0002074400c80ae8043118c2ac80a30b1a000400c844301aa1184009833301ca2c940488293003a00d40e886fd0372015c030803b1d61004e010856308ca029c01080490122004c19883330652520422f81e7006600c40278063048207ec6e44033800201e404a809f0ab206a40e0812f06e61054051803f00c202b2018c0210c3e10fa009c0210b1a107c024861f0042004c01980350c6a0244297838d0a1a011c2218461237200c2023c021083e012430f8013006614bc28485f5008e029c22380e90d061f1c083804505ae15d414140478c8e0d9a019ce43033203a40588649088d004e010856508be008419c8015002602440538049083e00040e88053006648f40238031088d014e02480130002074400a8091083e4c8469a8775006312fc0188019006a075403180db00ae018401a8e77010a3a0a019c0190672004c048803503aa00cc71685bf00a6035402b8061110a088a02bc0570b0a08ea019c3390ab2163400c8033039e02ac02980af81aa08ea056c0351e123b642cd81d88157000495b943100e5029e232809788be007a046d0eb1dde01c4877402188c6008425f804903d602fc2328091009212ec046815f021102360188637093e1c9c8b38465011a0242010c4630041024e7d981088043008400081d10032012405f841f27a6022600c80d5013a07f48204021883e118c0108088811b036c9644021803200040e880208113118c024841f088e0c4400c8208810f057c048407f81c601fa042c38b049501f603e90f48047004c01180f081070064820402980521ada040c46b08be11a40ef407da1ee1214823407b80321f4a03bc19301be18cc266407580b2079200bc35b002d01c61ae801680df0d7c00b406786c2005a02fc05f002d0186030801680c712041cf405b890204ea018c4b7006101662138030809f18f401840438bca020a019c4bf0a5100b61b7819e805703b456340298a2a06b2012c01d043500869e980be8033006422f8020803300940108259006a00640c5802909620482014c1f303fe00842cb80370255006600c81f303fe008428284b100fe00a40ed81430f0d00a603f863d05a2069c26780290b322caa014c121034e131200cc02103fe006425880bc804b12c40274021804a071c0e280d3006a10843de80d5004219042ac820f1916028c1c3903d258d009605f820f044204d401a4021800212b406c401b80664c3c365400f88e248a2003c6e303290006003800080170c5c00b4007801e0c14012800704fa15aa003c01b0c76001c0ac80210551001e0128017003600841828619001e016433b863b1d0e19bc154812514da00a4015804300e2002c453800708f200b40d98f1480870164007861900420c14012867700363a1c1548125002e00a402184711fc9010e31d8059001e18640108305004a19dc337801b1d0e0aa40928017005200ac15a91cc8057034c42b800708f200b2014c0a3006a02fc10181c500cd00960108305001e016433b8569014600d405f8235004a3e3474391cd0556081c10081ef04410096010801b0c760564154856900420c1405f82350b62003c051802b23e21d643718fc50051006e0108305093e00942b48035003602fa014c251004f036c04840258086003c30c825700420c1401292ef06ae10a407d929f0c7602cc0ce80151ac237b432f80590cee113c22b866f101623142d785b104c209bc0318849148e204401340258086005c32f8305001e19dc31d805b006201bc03a884908a60094336856b001e18ec3178278804b008430c867723a20c1400780591d0e00a4238862f0336100c01281f1018e41ea014ce8700420c140078059005101d633b804300b601642608021001e0c1430c80310c6e005c24f8463014600d405f80678fee019a037c04300b600c400b865f0c32016431d88c500de01d4260841f022633e203ac80b00420c1400780590cee18ec42480750053028c05f80c1005600a203ac6770c3219bc2d78021060a11c4201862f032d01be46286770c3219bc2d7880b0086016c00b865f00420c1400780590c7617cc2fa90d900da463415f826900c6) (ReplayFast.packedGroup 5 0xc02e8013006200842da85af0b7e008c22b844d001e066c0588037138a497c0248046801f115c001805d001a001c00580312092003c13980710246006403680e0804716fc2d785b50042000c011804c803300e400c4023801600c4011819b016200dc01f89c4809b01741bd904924be08741ca404b802600d201fc00b0062489c99c827e80733bac0e190ca800b002c01f80048047002c92485e88017001c0108013001a009400f80350016255c29f81ab03760022005c03501a600e4011800a8093002409381110a6640ca007c5192199002e007800a808f003c15b4043801e010a01fc00f2349001613c80048077003c26d4039801e3f9201ac00f119100ceaa180048063184c002402f8cfa0012016c62f000900760028569000a11c40028469000a003c003802f1f9600744508031005a43aa018c005000e158c007801d014236547f2818f20f900be00380ec803b00bc00e8eee805f0014236810d19c63dcc41381491f950076002805d022a40d47e580a908ae11b40464011806e0cf2007c0050c5e0014008800708d203e40af80050ad20074009800701da003c050401d800a158c00380130022036c06e80010102034c015801d02ae3c6a010c5630009004600285690042038c008402d80d61d9a008c0050026001c076800f8022003c0b64011800a001c00980ed004a009c73d8d2d0c22019c0088fc708961a747d0813d023d009ea40922900e646e47e38fcb0136005400b83571f9100962af8004804701ac17d401f88d2001200ec005000e11c46b8400f800a0004003867f0ac6157c759801f001e066c2df82ef0202192c0109049036e367c0bc801d03e2051409680c70031008600285631d66066c003846908e203b406e855b1f41003e0078004803f0014003856306760f241de8a311a1a4b6440e8f7d00b601d200ec0070045006683c907700e23ac2009c4710009004673d806f1f9100362b48004801713140e988a0800b001c0068001001600140e8801101a6004c11d400d80160914002821f0022062400640118002002c0408055000a08d40e8801300f5003606980131f5a01fa005c00b000203d431984c50026006432186e3292a0692005c00b02c20032005c0110016015411a80bf0032038c00080130fa618cc2e68e270209003600c8013001a410407540118016058407c80010242006405e863300aa0042005c161000207442c880190026007404180690015007600081d10032004c03f80eb0e4e01548b380bf04a2063c03240138026073c0128013802600e405f4013803a01542b2801f0026022c01a858502420274566879d0042156405140218b36))) (q (q (ReplayFast.packedGroup 3 0x3bac0208eb11ad616d42df904924be2e145454011802600340088013001a209c01380210006001c0698013005600d46b88299003600ea00cc00f005e000c009800d0b1e006491492b708060b7c2e140198b1e0084006896300823ac42df8a8b006e03cc570400f801601140108003002600340038d9b0d0e365473d8eb10d72004c6cd8e7b000e00840068d951d62003c1848963006e00cc42f81f108a62032007c4c71ae1000e006800700ba000c025806100be003c00e806f00ce008400c80411b2a4a6483c81bf036e002200cc013001a115c0028d5b09e60d5c8028fc705e210cc05c9077030a361a007c00b0096) (ReplayFast.packedGroup 2 0x5e00580431d62001454640118016060c2198043000a0d5a003c00f0006004c00680071a6a01042d785bf1de6085c76d4007801e00840018013001a004400380c71d6241e483b9229002e0072003c021002600340038037067a258c7758041006600a42df80f30319004600780210006003400380190022)) (q (ReplayFast.packedGroup 1 0x84007800708ae004400b80090136001403989628013002c12984f306ae005417891b91dd63a4c73d803d017203f4357868b02d205ac004925f1da9) (ReplayFast.packedGroup 0 0x168001003e00940018013001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40240 : (runProg 6 (evenMask 217) (s40240,get4 s40240 0) p40240).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1.H4 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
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
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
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
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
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
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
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
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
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
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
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
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  intro h14 h16 h23 h26 h28 h30 h64 h78 h84 h90 h93 h107 h108 h116 h117 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u23 (R u7 Z305 7) 23)
  have u5 := (R u23 (R u7 Z309 7) 23)
  have u3 := (R u23 (R u7 Z312 7) 23)
  have u15 := (R u23 (R u7 Z314 7) 23)
  have u39 := (R u23 (R u7 Z316 7) 23)
  have u80 := (R u16 Z758 16)
  have u87 := (R u23 Z1129 23)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s40240 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4248,Z7243,(R u1 Z5 1)⟩,⟨Z1119,(R Z5167 u84 84),Z1119,Z1119⟩,⟨(R u120 Z2059 120),Z5691,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨Z3018,Z6524,Z3018,Z3018⟩⟩,⟨⟨(R (R Z270 u5 5) u8 8),(R Z4540 u117 117),(R Z7530 u28 28),(R (R Z270 u5 5) u8 8)⟩,⟨Z1392,Z5285,Z1392,Z1392⟩,⟨Z2295,Z5827,Z2295,Z2295⟩,⟨(R u126 (R u120 Z3304 120) 126),Z6741,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨Z522,Z4808,Z7800,Z522⟩,⟨(R u65 Z1694 65),Z5492,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2507,Z6060,Z2507,Z2507⟩,⟨Z3619,Z6860,Z3619,Z3619⟩⟩,⟨⟨Z859,(R Z4900 u117 117),Z859,Z859⟩,⟨(R u108 Z1862 108),Z5588,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u62 Z2777 62),Z6354,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3862,Z7046,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4372 u93 93),Z7320,(R u65 Z30 65)⟩,⟨(R u23 (R u7 Z1148 7) 23),Z5210,(R u23 (R u7 Z1148 7) 23),(R u23 (R u7 Z1148 7) 23)⟩,⟨(R u121 Z2115 121),(R Z5713 u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3071,Z6572,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z327 71),Z4648,(R Z7588 u28 28),(R u71 Z327 71)⟩,⟨(R Z1470 u30 30),(R Z5308 u117 117),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u62 Z2351 62),(R Z5858 u117 117),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3357,Z6767,Z3357,Z3357⟩⟩,⟨⟨(R u108 Z581 108),Z4828,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1735,(R Z5514 u93 93),Z1735,Z1735⟩,⟨(R Z2585 u58 58),Z6114,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3690,Z6895,Z3690,Z3690⟩⟩,⟨⟨(R Z915 u90 90),(R Z5091 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1923 u117 117),Z5611,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u120 Z2856 120),Z6398,(R u120 Z2856 120),(R u120 Z2856 120)⟩,⟨Z3885,(R Z7085 u28 28),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4432,(R Z7354 u28 28),(R u65 Z63 65)⟩,⟨(R u57 Z1248 57),(R (R Z5231 u93 93) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 Z2173 108),Z5745,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u62 Z3191 62),Z6634,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u65 Z415 65),Z4732,Z7622,(R u65 Z415 65)⟩,⟨Z1586,(R Z5439 u117 117),Z1586,Z1586⟩,⟨(R Z2396 u78 78),Z5978,(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3471,Z6807,Z3471,Z3471⟩⟩,⟨⟨(R u16 (R u14 Z654 14) 16),Z4848,(R u16 (R u14 Z654 14) 16),(R u16 (R u14 Z654 14) 16)⟩,⟨Z1762,(R Z5534 u93 93),Z1762,Z1762⟩,⟨(R u116 Z2643 116),Z6182,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3753,Z6924,Z3753,Z3753⟩⟩,⟨⟨Z976,(R Z5115 u84 84),Z976,Z976⟩,⟨Z1954,(R Z5639 u117 117),Z1954,Z1954⟩,⟨(R u120 Z2924 120),Z6432,(R u120 Z2924 120),(R u120 Z2924 120)⟩,⟨Z4044,Z7123,Z4044,Z4044⟩⟩⟩,⟨⟨⟨Z161,Z4486,(R Z7502 u28 28),Z161⟩,⟨Z1368,Z5257,Z1368,Z1368⟩,⟨(R u108 (R u107 Z2270 107) 108),(R Z5775 u117 117),(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨(R u126 Z3210 126),Z6718,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u14 Z458 14),Z4772,(R Z7735 u28 28),(R u14 Z458 14)⟩,⟨Z1643,Z5463,Z1643,Z1643⟩,⟨Z2441,Z6012,Z2441,Z2441⟩,⟨Z3569,Z6832,Z3569,Z3569⟩⟩,⟨⟨(R u16 (R u14 Z774 14) 16),Z4877,(R u16 (R u14 Z774 14) 16),(R u16 (R u14 Z774 14) 16)⟩,⟨Z1831,(R (R Z5562 u93 93) u117 117),Z1831,Z1831⟩,⟨(R u120 (R u116 Z2698 116) 120),Z6232,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3801,Z6970,Z3801,Z3801⟩⟩,⟨⟨Z1083,(R Z5138 u84 84),Z1083,Z1083⟩,⟨(R u71 Z2007 71),Z5664,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2952 121),Z6476,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R (R Z4174 u84 84) u117 117),Z7174,(R (R Z4174 u84 84) u117 117),(R (R Z4174 u84 84) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4322,(R Z7252 u28 28),(R u1 Z16 1)⟩,⟨Z1125,(R Z5172 u84 84),Z1125,Z1125⟩,⟨(R u120 Z2070 120),Z5696,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u57 Z3029 57),(R Z6536 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z292,Z4564,Z7547,Z292⟩,⟨Z1430,Z5290,Z1430,Z1430⟩,⟨Z2318,(R Z5833 u117 117),Z2318,Z2318⟩,⟨Z3318,Z6747,Z3318,Z3318⟩⟩,⟨⟨(R u107 Z538 107),(R Z4814 u93 93),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u65 Z1701 65),Z5497,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2535 121),Z6070,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3642,Z6877,Z3642,Z3642⟩⟩,⟨⟨(R u26 Z875 26),(R Z5060 u84 84),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1876,Z5593,Z1876,Z1876⟩,⟨(R u62 Z2790 62),(R Z6362 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3868,Z7054,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4384 u93 93),Z7326,(R u65 Z34 65)⟩,⟨(R u23 Z1187 23),Z5215,(R u23 Z1187 23),(R u23 Z1187 23)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5726,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z6582,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),Z4666,(R Z7592 u28 28),(R u71 Z361 71)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u93 93),(R Z5419 u93 93),(R (R (R Z1547 u78 78) u90 90) u93 93),(R (R (R Z1547 u78 78) u90 90) u93 93)⟩,⟨(R u62 Z2360 62),(R Z5865 u117 117),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3375,Z6778,Z3375,Z3375⟩⟩,⟨⟨(R u108 Z588 108),Z4833,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1746,(R Z5519 u93 93),Z1746,Z1746⟩,⟨Z2596,(R Z6130 u28 28),Z2596,Z2596⟩,⟨Z3707,Z6901,Z3707,Z3707⟩⟩,⟨⟨(R u23 Z924 23),(R Z5097 u84 84),(R u23 Z924 23),(R u23 Z924 23)⟩,⟨Z1930,Z5616,Z1930,Z1930⟩,⟨(R (R Z2877 u87 87) u117 117),Z6406,(R (R Z2877 u87 87) u117 117),(R (R Z2877 u87 87) u117 117)⟩,⟨Z3992,(R Z7097 u28 28),Z3992,Z3992⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4450,(R Z7361 u28 28),(R u65 Z67 65)⟩,⟨(R u26 Z1296 26),Z5237,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u108 (R u107 Z2216 107) 108),Z5752,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨(R u126 Z3198 126),Z6652,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4755 u84 84),Z7654,(R u65 Z424 65)⟩,⟨(R (R Z1601 u87 87) u93 93),Z5444,(R (R Z1601 u87 87) u93 93),(R (R Z1601 u87 87) u93 93)⟩,⟨(R (R (R Z2426 u15 15) u39 39) u43 43),Z5986,(R (R (R Z2426 u15 15) u39 39) u43 43),(R (R (R Z2426 u15 15) u39 39) u43 43)⟩,⟨Z3505,Z6811,Z3505,Z3505⟩⟩,⟨⟨(R u16 (R u14 Z663 14) 16),Z4854,(R u16 (R u14 Z663 14) 16),(R u16 (R u14 Z663 14) 16)⟩,⟨Z1768,(R (R Z5538 u93 93) u117 117),Z1768,Z1768⟩,⟨(R u116 Z2647 116),Z6192,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3760,Z6947,Z3760,Z3760⟩⟩,⟨⟨(R (R Z996 u28 28) u52 52),(R Z5121 u84 84),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1961,Z5646,Z1961,Z1961⟩,⟨(R u57 Z2940 57),Z6448,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R (R Z4134 u84 84) u93 93),(R Z7130 u28 28),(R (R Z4134 u84 84) u93 93),(R (R Z4134 u84 84) u93 93)⟩⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u8 8),(R Z4498 u117 117),(R Z7512 u28 28),(R (R Z166 u3 3) u8 8)⟩,⟨Z1373,Z5262,Z1373,Z1373⟩,⟨(R u108 (R u107 Z2274 107) 108),Z5781,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨(R Z3233 u64 64),Z6723,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4777,(R Z7742 u28 28),(R (R Z487 u78 78) u90 90)⟩,⟨(R Z1655 u80 80),Z5468,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2451,Z6030,Z2451,Z2451⟩,⟨Z3575,(R Z6839 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R u1 Z814 1),Z4883,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u116 Z1847 116),(R Z5567 u93 93),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6246,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3808,Z6985,Z3808,Z3808⟩⟩,⟨⟨(R Z1098 u30 30),(R (R Z5144 u84 84) u117 117),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u71 Z2016 71),(R Z5668 u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2956 121),(R Z6494 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z4196,Z7181,Z4196,Z4196⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4340,Z7266,(R u65 Z21 65)⟩,⟨(R u23 (R u7 Z1132 7) 23),(R (R Z5179 u84 84) u117 117),(R u23 (R u7 Z1132 7) 23),(R u23 (R u7 Z1132 7) 23)⟩,⟨(R u120 Z2075 120),Z5701,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z6548 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4576 u117 117),Z7560,(R Z297 u78 78)⟩,⟨(R Z1443 u90 90),Z5296,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨Z2332,Z5841,Z2332,Z2332⟩,⟨Z3333,Z6753,Z3333,Z3333⟩⟩,⟨⟨Z548,(R Z4819 u93 93),Z548,Z548⟩,⟨Z1712,Z5502,Z1712,Z1712⟩,⟨(R u121 Z2548 121),Z6082,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3651,Z6887,Z3651,Z3651⟩⟩,⟨⟨(R u26 Z882 26),(R Z5065 u84 84),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R (R Z1895 u5 5) u39 39),Z5598,(R (R Z1895 u5 5) u39 39),(R (R Z1895 u5 5) u39 39)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6370,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3876,Z7059,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4400 u93 93),Z7336,(R u1 Z38 1)⟩,⟨(R u120 Z1223 120),Z5221,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2136,Z5732,Z2136,Z2136⟩,⟨Z3124,Z6602,Z3124,Z3124⟩⟩,⟨⟨(R u71 Z367 71),(R Z4694 u117 117),Z7605,(R u71 Z367 71)⟩,⟨Z1557,(R Z5425 u93 93),Z1557,Z1557⟩,⟨(R u62 (R u14 Z2367 14) 62),Z5956,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3425,(R Z6796 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u14 Z606 14),Z4838,(R u14 Z606 14),(R u14 Z606 14)⟩,⟨Z1752,(R Z5524 u93 93),Z1752,Z1752⟩,⟨Z2613,Z6136,Z2613,Z2613⟩,⟨Z3713,Z6909,Z3713,Z3713⟩⟩,⟨⟨(R Z941 u3 3),(R (R Z5104 u84 84) u93 93),(R Z941 u3 3),(R Z941 u3 3)⟩,⟨Z1936,(R Z5628 u117 117),Z1936,Z1936⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z6412 u28 28),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,⟨Z4002,Z7102,Z4002,Z4002⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4464,Z7378,(R u65 Z71 65)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z5247,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u108 (R u107 Z2221 107) 108),(R Z5764 u117 117),(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨(R u126 Z3202 126),Z6672,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4760 u84 84),(R Z7696 u28 28),(R u65 Z431 65)⟩,⟨Z1606,(R Z5450 u117 117),Z1606,Z1606⟩,⟨(R u107 Z2432 107),Z5994,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3530,Z6817,Z3530,Z3530⟩⟩,⟨⟨(R u71 Z745 71),Z4860,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R (R Z1791 u3 3) u39 39) u43 43),(R Z5544 u93 93),(R (R (R Z1791 u3 3) u39 39) u43 43),(R (R (R Z1791 u3 3) u39 39) u43 43)⟩,⟨Z2655,Z6200,Z2655,Z2655⟩,⟨Z3776,Z6954,Z3776,Z3776⟩⟩,⟨⟨(R u23 Z1038 23),(R Z5128 u84 84),(R u23 Z1038 23),(R u23 Z1038 23)⟩,⟨Z1968,Z5653,Z1968,Z1968⟩,⟨(R u57 Z2944 57),(R Z6455 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨(R Z4148 u84 84),Z7145,(R Z4148 u84 84),(R Z4148 u84 84)⟩⟩⟩,⟨⟨⟨(R Z191 u84 84),Z4510,Z7516,(R Z191 u84 84)⟩,⟨Z1379,Z5267,Z1379,Z1379⟩,⟨(R u108 (R u107 Z2278 107) 108),Z5788,(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,⟨Z3259,Z6732,Z3259,Z3259⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z4799 u93 93),(R Z7751 u28 28),(R (R Z491 u78 78) u90 90)⟩,⟨Z1659,Z5481,Z1659,Z1659⟩,⟨(R (R Z2475 u44 44) u64 64),Z6038,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3593,(R Z6845 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R u65 Z843 65),Z4888,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u116 (R u108 Z1852 108) 116),(R (R Z5573 u93 93) u117 117),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨Z2726,(R Z6256 u28 28),Z2726,Z2726⟩,⟨Z3835,(R Z6995 u28 28),Z3835,Z3835⟩⟩,⟨⟨Z1103,(R Z5150 u84 84),Z1103,Z1103⟩,⟨(R u71 Z2022 71),Z5681,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2960 121),Z6500,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨Z4208,(R Z7217 u28 28),Z4208,Z4208⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4356 u117 117),Z7308,(R u65 Z26 65)⟩,⟨(R u23 (R u7 Z1141 7) 23),(R Z5186 u84 84),(R u23 (R u7 Z1141 7) 23),(R u23 (R u7 Z1141 7) 23)⟩,⟨(R u57 Z2089 57),Z5709,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3057 121),(R Z6560 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4630,Z7580,(R u71 Z320 71)⟩,⟨Z1458,Z5302,Z1458,Z1458⟩,⟨Z2345,(R Z5848 u117 117),Z2345,Z2345⟩,⟨Z3351,Z6759,Z3351,Z3351⟩⟩,⟨⟨Z574,(R Z4824 u93 93),Z574,Z574⟩,⟨Z1726,(R Z5509 u93 93),Z1726,Z1726⟩,⟨Z2579,Z6102,Z2579,Z2579⟩,⟨Z3672,(R Z6891 u28 28),Z3672,Z3672⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5069 u84 84) u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1919,Z5606,Z1919,Z1919⟩,⟨Z2825,Z6382,Z2825,Z2825⟩,⟨Z3880,Z7067,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4416 u93 93),Z7345,(R u1 Z43 1)⟩,⟨Z1235,(R Z5225 u93 93),Z1235,Z1235⟩,⟨(R (R Z2159 u44 44) u58 58),(R Z5739 u117 117),(R (R Z2159 u44 44) u58 58),(R (R Z2159 u44 44) u58 58)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6618,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4714 u117 117),Z7611,(R u1 Z389 1)⟩,⟨Z1566,Z5433,Z1566,Z1566⟩,⟨(R u126 Z2382 126),Z5964,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3437,Z6800,Z3437,Z3437⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),Z4843,(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1758,(R (R Z5528 u93 93) u117 117),Z1758,Z1758⟩,⟨(R Z2637 u52 52),Z6150,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3737,Z6920,Z3737,Z3737⟩⟩,⟨⟨(R Z967 u84 84),(R (R Z5109 u84 84) u93 93),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1949,Z5633,Z1949,Z1949⟩,⟨(R u120 Z2920 120),Z6422,(R u120 Z2920 120),(R u120 Z2920 120)⟩,⟨Z4026,Z7112,Z4026,Z4026⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4474,Z7493,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1360,Z5252,Z1360,Z1360⟩,⟨(R u108 (R u107 Z2225 107) 108),Z5769,(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨(R u126 Z3206 126),Z6708,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u14 Z447 14),(R (R Z4764 u84 84) u117 117),Z7713,(R u14 Z447 14)⟩,⟨Z1634,Z5457,Z1634,Z1634⟩,⟨Z2437,Z6002,Z2437,Z2437⟩,⟨Z3563,Z6824,Z3563,Z3563⟩⟩,⟨⟨(R u71 Z751 71),(R Z4864 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1818,(R Z5550 u93 93),Z1818,Z1818⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6214,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3783,Z6963,Z3783,Z3783⟩⟩,⟨⟨Z1076,(R Z5133 u84 84),Z1076,Z1076⟩,⟨Z1973,Z5658,Z1973,Z1973⟩,⟨(R (R u57 Z2948 57) u58 58),Z6466,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩,⟨(R Z4160 u84 84),Z7153,(R Z4160 u84 84),(R Z4160 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4528,(R Z7524 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1388,Z5272,Z1388,Z1388⟩,⟨(R u108 Z2284 108),Z5821,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨(R u126 Z3293 126),Z6737,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R (R (R Z515 u3 3) u15 15) u43 43),Z4803,(R Z7762 u28 28),(R (R (R Z515 u3 3) u15 15) u43 43)⟩,⟨(R u1 Z1672 1),Z5487,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2488,Z6052,Z2488,Z2488⟩,⟨Z3613,Z6851,Z3613,Z3613⟩⟩,⟨⟨(R u65 Z851 65),Z4893,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u116 (R u108 Z1858 108) 116),(R Z5580 u93 93),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨Z2741,Z6284,Z2741,Z2741⟩,⟨Z3858,Z7037,Z3858,Z3858⟩⟩,⟨⟨Z1110,(R Z5155 u84 84),Z1110,Z1110⟩,⟨(R (R Z2052 u8 8) u39 39),Z5686,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R u121 Z2964 121),Z6508,(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨Z4228,Z7222,Z4228,Z4228⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4252,(R Z7248 u28 28),(R u1 Z6 1)⟩,⟨Z1121,(R (R Z5168 u84 84) u117 117),Z1121,Z1121⟩,⟨(R u120 Z2064 120),Z5692,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u57 Z3019 57),Z6530,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z285,Z4548,Z7532,Z285⟩,⟨Z1393,Z5286,Z1393,Z1393⟩,⟨Z2300,(R Z5828 u117 117),Z2300,Z2300⟩,⟨(R u126 (R u120 Z3305 120) 126),Z6742,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u107 Z523 107),(R Z4809 u117 117),Z7803,(R u107 Z523 107)⟩,⟨(R u65 Z1695 65),Z5493,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2509 57),(R Z6062 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3620,Z6862,Z3620,Z3620⟩⟩,⟨⟨Z864,Z4903,Z864,Z864⟩,⟨(R u116 Z1863 116),Z5590,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u62 Z2780 62),Z6356,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3863,Z7047,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4374 u93 93),Z7321,(R u65 Z31 65)⟩,⟨(R u23 (R u7 Z1149 7) 23),Z5211,(R u23 (R u7 Z1149 7) 23),(R u23 (R u7 Z1149 7) 23)⟩,⟨(R u121 Z2117 121),Z5715,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z6574,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),Z4650,(R Z7589 u28 28),(R u71 Z329 71)⟩,⟨(R Z1471 u30 30),(R Z5309 u117 117),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u62 Z2354 62),(R Z5859 u117 117),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3359,(R Z6769 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u108 Z582 108),Z4830,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1739,(R Z5515 u93 93),Z1739,Z1739⟩,⟨(R (R Z2586 u52 52) u58 58),Z6118,(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,⟨Z3691,Z6896,Z3691,Z3691⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5092 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1924,Z5612,Z1924,Z1924⟩,⟨(R u120 Z2857 120),Z6400,(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨Z3886,Z7088,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4440,(R Z7355 u28 28),(R u65 Z64 65)⟩,⟨(R u121 Z1276 121),(R Z5233 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2175 108),Z5746,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z6636,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4751 u84 84),(R Z7633 u28 28),(R u65 Z418 65)⟩,⟨Z1589,Z5441,Z1589,Z1589⟩,⟨Z2401,Z5980,Z2401,Z2401⟩,⟨Z3488,(R Z6808 u28 28),Z3488,Z3488⟩⟩,⟨⟨(R u16 (R u14 Z656 14) 16),Z4849,(R u16 (R u14 Z656 14) 16),(R u16 (R u14 Z656 14) 16)⟩,⟨Z1763,(R Z5535 u93 93),Z1763,Z1763⟩,⟨(R u116 Z2644 116),Z6184,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3756,Z6925,Z3756,Z3756⟩⟩,⟨⟨Z982,(R Z5117 u84 84),Z982,Z982⟩,⟨Z1955,Z5641,Z1955,Z1955⟩,⟨(R u120 Z2928 120),Z6438,(R u120 Z2928 120),(R u120 Z2928 120)⟩,⟨Z4046,Z7127,Z4046,Z4046⟩⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u8 8),Z4490,Z7503,(R (R Z162 u3 3) u8 8)⟩,⟨Z1369,Z5258,Z1369,Z1369⟩,⟨(R u108 (R u107 Z2271 107) 108),Z5777,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3211,Z6719,Z3211,Z3211⟩⟩,⟨⟨(R u26 (R u14 Z459 14) 26),Z4773,(R Z7736 u28 28),(R u26 (R u14 Z459 14) 26)⟩,⟨Z1650,Z5465,Z1650,Z1650⟩,⟨Z2443,Z6020,Z2443,Z2443⟩,⟨Z3570,Z6834,Z3570,Z3570⟩⟩,⟨⟨(R u16 Z777 16),(R Z4879 u117 117),(R u16 Z777 16),(R u16 Z777 16)⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z5564 u93 93),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6238,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3803,(R Z6972 u28 28),Z3803,Z3803⟩⟩,⟨⟨Z1086,(R Z5140 u84 84),Z1086,Z1086⟩,⟨(R u71 Z2010 71),Z5665,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2953 121),Z6484,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R (R Z4176 u84 84) u117 117),Z7176,(R (R Z4176 u84 84) u117 117),(R (R Z4176 u84 84) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z4328,(R Z7256 u28 28),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1126,(R (R Z5174 u84 84) u117 117),Z1126,Z1126⟩,⟨Z2071,Z5697,Z2071,Z2071⟩,⟨(R u57 Z3031 57),(R Z6538 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z294 u78 78),Z4566,Z7549,(R Z294 u78 78)⟩,⟨Z1439,Z5292,Z1439,Z1439⟩,⟨Z2319,(R Z5834 u117 117),Z2319,Z2319⟩,⟨Z3319,Z6748,Z3319,Z3319⟩⟩,⟨⟨Z540,(R Z4815 u93 93),Z540,Z540⟩,⟨(R u65 Z1703 65),Z5498,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2541 121),Z6074,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3644,Z6882,Z3644,Z3644⟩⟩,⟨⟨Z877,(R Z5061 u84 84),Z877,Z877⟩,⟨Z1879,(R Z5594 u117 117),Z1879,Z1879⟩,⟨(R u62 Z2792 62),(R Z6364 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3873,Z7055,Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z35,(R Z4392 u93 93),Z7332,Z35⟩,⟨Z1193,Z5216,Z1193,Z1193⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5728 u117 117),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u116 (R u108 Z3105 108) 116),Z6584,(R u116 (R u108 Z3105 108) 116),(R u116 (R u108 Z3105 108) 116)⟩⟩,⟨⟨(R u71 Z363 71),Z4668,(R Z7594 u28 28),(R u71 Z363 71)⟩,⟨Z1553,(R Z5420 u93 93),Z1553,Z1553⟩,⟨(R u62 Z2362 62),Z5868,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3380,Z6793,Z3380,Z3380⟩⟩,⟨⟨(R u108 Z592 108),(R Z4834 u117 117),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨Z1749,(R Z5520 u93 93),Z1749,Z1749⟩,⟨(R u116 Z2598 116),(R Z6131 u28 28),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3708,Z6903,Z3708,Z3708⟩⟩,⟨⟨Z926,(R (R Z5098 u84 84) u117 117),Z926,Z926⟩,⟨Z1931,Z5625,Z1931,Z1931⟩,⟨(R u120 (R u116 Z2905 116) 120),Z6408,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩,⟨(R Z3996 u93 93),Z7099,(R Z3996 u93 93),(R Z3996 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4452,Z7370,(R u65 Z68 65)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z5239,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R u108 (R u107 Z2217 107) 108),Z5761,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨(R u126 Z3199 126),Z6654,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4756 u84 84),(R Z7689 u28 28),(R u65 Z427 65)⟩,⟨(R (R Z1603 u87 87) u93 93),Z5446,(R (R Z1603 u87 87) u93 93),(R (R Z1603 u87 87) u93 93)⟩,⟨(R u107 Z2428 107),Z5988,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3509,Z6812,Z3509,Z3509⟩⟩,⟨⟨(R u16 (R u14 Z665 14) 16),(R Z4855 u117 117),(R u16 (R u14 Z665 14) 16),(R u16 (R u14 Z665 14) 16)⟩,⟨(R (R (R Z1787 u3 3) u39 39) u43 43),(R Z5540 u93 93),(R (R (R Z1787 u3 3) u39 39) u43 43),(R (R (R Z1787 u3 3) u39 39) u43 43)⟩,⟨(R u116 Z2648 116),(R Z6194 u28 28),(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3762,Z6948,Z3762,Z3762⟩⟩,⟨⟨Z1023,(R (R Z5123 u84 84) u117 117),Z1023,Z1023⟩,⟨Z1963,(R Z5648 u117 117),Z1963,Z1963⟩,⟨(R u57 Z2941 57),Z6450,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R (R Z4136 u84 84) u93 93),(R Z7132 u28 28),(R (R Z4136 u84 84) u93 93),(R (R Z4136 u84 84) u93 93)⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4500 u117 117),Z7513,(R Z188 u84 84)⟩,⟨Z1375,Z5263,Z1375,Z1375⟩,⟨(R u108 (R u107 Z2275 107) 108),Z5782,(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨(R Z3234 u64 64),Z6725,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z488 u78 78),Z4778,(R Z7743 u28 28),(R Z488 u78 78)⟩,⟨(R Z1656 u80 80),(R Z5469 u117 117),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2454,Z6032,Z2454,Z2454⟩,⟨Z3579,(R Z6840 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R u1 Z817 1),Z4884,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u108 Z1849 108),(R (R Z5568 u93 93) u117 117),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6248,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3823,(R Z6992 u28 28),Z3823,Z3823⟩⟩,⟨⟨(R Z1100 u30 30),(R Z5146 u84 84),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u71 Z2018 71),Z5670,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2957 121),(R Z6495 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z4200 u93 93),Z7203,(R Z4200 u93 93),(R Z4200 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4344,Z7267,(R u65 Z22 65)⟩,⟨(R u23 (R u7 Z1135 7) 23),(R Z5181 u84 84),(R u23 (R u7 Z1135 7) 23),(R u23 (R u7 Z1135 7) 23)⟩,⟨(R u120 Z2076 120),(R Z5703 u117 117),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u121 Z3048 121),(R Z6550 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z298 u78 78),Z4584,(R Z7568 u28 28),(R Z298 u78 78)⟩,⟨(R (R Z1444 u84 84) u90 90),Z5298,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2336,Z5842,Z2336,Z2336⟩,⟨Z3337,(R Z6754 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u16 Z551 16),(R Z4820 u93 93),(R u16 Z551 16),(R u16 Z551 16)⟩,⟨Z1718,(R Z5504 u117 117),Z1718,Z1718⟩,⟨(R Z2556 u117 117),Z6090,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3656,Z6888,Z3656,Z3656⟩⟩,⟨⟨Z887,(R Z5066 u84 84),Z887,Z887⟩,⟨Z1898,Z5601,Z1898,Z1898⟩,⟨(R u126 Z2815 126),Z6374,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3877,Z7060,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4404 u93 93),Z7337,(R u1 Z39 1)⟩,⟨(R u120 Z1224 120),(R Z5222 u93 93),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2141,(R Z5734 u117 117),Z2141,Z2141⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6606,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4696 u117 117),Z7606,(R u71 Z370 71)⟩,⟨Z1560,(R (R Z5427 u93 93) u117 117),Z1560,Z1560⟩,⟨(R u62 (R u14 Z2368 14) 62),Z5958,(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3427,Z6797,Z3427,Z3427⟩⟩,⟨⟨(R u14 Z609 14),Z4839,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1755,(R Z5525 u93 93),Z1755,Z1755⟩,⟨Z2632,Z6138,Z2632,Z2632⟩,⟨Z3715,Z6912,Z3715,Z3715⟩⟩,⟨⟨Z958,(R (R Z5105 u84 84) u93 93),Z958,Z958⟩,⟨Z1937,Z5630,Z1937,Z1937⟩,⟨(R u120 Z2914 120),Z6414,(R u120 Z2914 120),(R u120 Z2914 120)⟩,⟨Z4006,Z7106,Z4006,Z4006⟩⟩⟩,⟨⟨⟨Z87,Z4468,Z7489,Z87⟩,⟨Z1341,Z5248,Z1341,Z1341⟩,⟨(R u108 (R u107 Z2222 107) 108),Z5766,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨(R u126 Z3203 126),Z6680,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z436,(R Z4761 u84 84),Z7705,Z436⟩,⟨(R u16 Z1614 16),Z5452,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u107 Z2433 107),Z5996,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3531,Z6818,Z3531,Z3531⟩⟩,⟨⟨(R u71 Z746 71),Z4861,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1792,(R Z5545 u93 93),Z1792,Z1792⟩,⟨Z2658,Z6202,Z2658,Z2658⟩,⟨Z3778,Z6959,Z3778,Z3778⟩⟩,⟨⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R Z5130 u84 84),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨Z1969,Z5655,Z1969,Z1969⟩,⟨(R u57 Z2945 57),(R Z6456 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4150 u84 84),Z7146,(R Z4150 u84 84),(R Z4150 u84 84)⟩⟩⟩,⟨⟨⟨(R Z192 u84 84),Z4514,Z7517,(R Z192 u84 84)⟩,⟨Z1381,Z5269,Z1381,Z1381⟩,⟨(R u108 Z2279 108),Z5817,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3260,Z6734,Z3260,Z3260⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z4800,(R Z7753 u28 28),(R (R Z492 u78 78) u90 90)⟩,⟨(R u1 Z1663 1),Z5482,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u108 Z2481 108),Z6040,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3594,(R Z6847 u28 28),Z3594,Z3594⟩⟩,⟨⟨(R u65 Z845 65),Z4889,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u108 Z1853 108),(R Z5575 u93 93),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2729,Z6260,Z2729,Z2729⟩,⟨Z3837,(R Z6996 u28 28),Z3837,Z3837⟩⟩,⟨⟨Z1104,(R Z5151 u84 84),Z1104,Z1104⟩,⟨(R u71 Z2023 71),Z5682,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2961 121),Z6502,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨Z4212,Z7219,Z4212,Z4212⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4364,Z7309,(R u65 Z27 65)⟩,⟨(R u23 (R u7 Z1143 7) 23),(R (R Z5188 u84 84) u117 117),(R u23 (R u7 Z1143 7) 23),(R u23 (R u7 Z1143 7) 23)⟩,⟨(R u57 Z2102 57),Z5710,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6566 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4632,Z7581,(R u71 Z322 71)⟩,⟨Z1461,(R Z5303 u117 117),Z1461,Z1461⟩,⟨Z2346,(R Z5849 u117 117),Z2346,Z2346⟩,⟨Z3352,Z6761,Z3352,Z3352⟩⟩,⟨⟨Z575,(R Z4825 u93 93),Z575,Z575⟩,⟨Z1729,(R Z5510 u93 93),Z1729,Z1729⟩,⟨(R (R Z2581 u52 52) u58 58),Z6104,(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,⟨Z3675,Z6892,Z3675,Z3675⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5071 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1920 u117 117),Z5607,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2836,Z6384,Z2836,Z2836⟩,⟨Z3881,Z7082,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4420 u93 93),Z7346,(R u1 Z44 1)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5227 u93 93),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R Z2161 u58 58),Z5741,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6620,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4716 u117 117),Z7613,(R u1 Z396 1)⟩,⟨(R u23 Z1568 23),Z5436,(R u23 Z1568 23),(R u23 Z1568 23)⟩,⟨(R u126 Z2386 126),Z5968,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3456,Z6801,Z3456,Z3456⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),Z4844,(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1759,(R Z5530 u93 93),Z1759,Z1759⟩,⟨(R Z2638 u52 52),Z6172,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3738,Z6921,Z3738,Z3738⟩⟩,⟨⟨(R (R Z968 u84 84) u87 87),(R (R (R Z5111 u84 84) u93 93) u117 117),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z1950,(R Z5634 u117 117),Z1950,Z1950⟩,⟨(R u120 (R u116 Z2921 116) 120),Z6424,(R u120 (R u116 Z2921 116) 120),(R u120 (R u116 Z2921 116) 120)⟩,⟨Z4030,Z7120,Z4030,Z4030⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4476,Z7494,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1363 u28 28),Z5253,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 Z2228 107),(R Z5770 u117 117),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u126 Z3207 126),Z6713,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u26 (R u14 Z452 14) 26),(R Z4766 u84 84),Z7718,(R u26 (R u14 Z452 14) 26)⟩,⟨Z1637,Z5458,Z1637,Z1637⟩,⟨(R u107 Z2438 107),Z6004,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3564,(R Z6829 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R Z754 u80 80),Z4866,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1819,(R Z5559 u93 93),Z1819,Z1819⟩,⟨(R u116 Z2694 116),Z6216,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3786,Z6964,Z3786,Z3786⟩⟩,⟨⟨Z1077,(R (R Z5134 u84 84) u117 117),Z1077,Z1077⟩,⟨Z1974,(R Z5659 u117 117),Z1974,Z1974⟩,⟨(R u121 Z2949 121),Z6468,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R Z4162 u84 84),Z7157,(R Z4162 u84 84),(R Z4162 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4530,(R Z7525 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1389,(R Z5273 u117 117),Z1389,Z1389⟩,⟨(R u108 Z2286 108),Z5822,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨(R u126 Z3294 126),(R Z6738 u28 28),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R (R (R Z518 u3 3) u15 15) u43 43),Z4805,Z7769,(R (R (R Z518 u3 3) u15 15) u43 43)⟩,⟨(R u1 Z1674 1),Z5488,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u108 Z2491 108),Z6054,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3614,Z6853,Z3614,Z3614⟩⟩,⟨⟨(R u65 Z853 65),(R Z4894 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u108 Z1859 108),(R (R Z5582 u93 93) u117 117),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2743,Z6292,Z2743,Z2743⟩,⟨Z3859,Z7039,Z3859,Z3859⟩⟩,⟨⟨Z1113,(R Z5156 u84 84),Z1113,Z1113⟩,⟨(R (R (R Z2053 u8 8) u39 39) u56 56),Z5687,(R (R (R Z2053 u8 8) u39 39) u56 56),(R (R (R Z2053 u8 8) u39 39) u56 56)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6512,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨Z4234,Z7232,Z4234,Z4234⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4316 u93 93),(R Z7249 u28 28),(R u1 Z7 1)⟩,⟨Z1123,(R Z5170 u84 84),Z1123,Z1123⟩,⟨Z2067,Z5693,Z2067,Z2067⟩,⟨(R u57 Z3020 57),Z6532,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z286,Z4552,Z7539,Z286⟩,⟨Z1426,Z5287,Z1426,Z1426⟩,⟨Z2310,Z5830,Z2310,Z2310⟩,⟨(R u126 Z3306 126),Z6743,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u107 Z529 107),Z4812,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R u65 Z1698 65),Z5494,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2512 57),(R Z6064 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3633,Z6868,Z3633,Z3633⟩⟩,⟨⟨(R u26 Z866 26),(R Z5058 u84 84),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨(R u116 (R u108 Z1864 108) 116),Z5591,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R u62 Z2781 62),Z6358,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3864,Z7048,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4376 u93 93),(R Z7322 u28 28),(R u65 Z32 65)⟩,⟨Z1182,Z5212,Z1182,Z1182⟩,⟨(R u121 Z2119 121),Z5716,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6576,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),Z4654,(R Z7590 u28 28),(R u71 Z331 71)⟩,⟨(R Z1472 u30 30),Z5312,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u62 Z2356 62),Z5862,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3372,Z6771,Z3372,Z3372⟩⟩,⟨⟨Z586,Z4831,Z586,Z586⟩,⟨Z1743,(R Z5516 u93 93),Z1743,Z1743⟩,⟨(R u116 Z2589 116),Z6120,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3696,Z6898,Z3696,Z3696⟩⟩,⟨⟨Z917,(R Z5094 u84 84),Z917,Z917⟩,⟨Z1925,(R Z5613 u117 117),Z1925,Z1925⟩,⟨(R u120 Z2859 120),Z6402,(R u120 Z2859 120),(R u120 Z2859 120)⟩,⟨(R Z3978 u84 84),Z7089,(R Z3978 u84 84),(R Z3978 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4444,(R Z7356 u28 28),(R u65 Z65 65)⟩,⟨(R u121 Z1277 121),(R Z5234 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2177 108),(R Z5748 u117 117),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u126 Z3195 126),Z6644,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4753 u84 84),Z7637,(R u65 Z421 65)⟩,⟨Z1598,Z5442,Z1598,Z1598⟩,⟨Z2404,Z5982,Z2404,Z2404⟩,⟨Z3489,Z6809,Z3489,Z3489⟩⟩,⟨⟨(R u14 Z657 14),Z4852,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1764,(R Z5536 u93 93),Z1764,Z1764⟩,⟨(R u116 Z2645 116),Z6186,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3757,Z6927,Z3757,Z3757⟩⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R Z5119 u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1957,Z5642,Z1957,Z1957⟩,⟨(R u57 Z2938 57),Z6440,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨(R Z4124 u84 84),(R Z7128 u28 28),(R Z4124 u84 84),(R Z4124 u84 84)⟩⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u8 8),Z4492,Z7504,(R (R Z163 u3 3) u8 8)⟩,⟨Z1370,Z5260,Z1370,Z1370⟩,⟨(R u108 (R u107 Z2272 107) 108),Z5778,(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,⟨Z3231,Z6720,Z3231,Z3231⟩⟩,⟨⟨Z470,Z4774,(R Z7738 u28 28),Z470⟩,⟨(R Z1653 u80 80),Z5466,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u107 Z2444 107),Z6026,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3572,Z6836,Z3572,Z3572⟩⟩,⟨⟨(R u16 (R (R Z783 u8 8) u15 15) 16),Z4881,(R u16 (R (R Z783 u8 8) u15 15) 16),(R u16 (R (R Z783 u8 8) u15 15) 16)⟩,⟨Z1845,(R Z5565 u93 93),Z1845,Z1845⟩,⟨(R u120 (R u116 Z2704 116) 120),Z6240,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3805,Z6976,Z3805,Z3805⟩⟩,⟨⟨Z1088,(R Z5141 u84 84),Z1088,Z1088⟩,⟨(R u71 Z2012 71),Z5666,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2954 121),Z6490,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R Z4182 u84 84),(R Z7178 u28 28),(R Z4182 u84 84),(R Z4182 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4330,Z7258,(R u65 Z19 65)⟩,⟨Z1127,(R Z5176 u84 84),Z1127,Z1127⟩,⟨(R u120 Z2072 120),(R Z5698 u117 117),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u57 Z3033 57),(R Z6542 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z295 u78 78),Z4570,Z7551,(R Z295 u78 78)⟩,⟨(R (R Z1441 u84 84) u90 90),Z5293,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨Z2320,Z5837,Z2320,Z2320⟩,⟨Z3323,Z6750,Z3323,Z3323⟩⟩,⟨⟨Z546,(R Z4816 u93 93),Z546,Z546⟩,⟨(R u65 Z1704 65),(R Z5499 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2542 121),Z6078,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3645,Z6884,Z3645,Z3645⟩⟩,⟨⟨(R u26 Z878 26),(R Z5062 u84 84),(R u26 Z878 26),(R u26 Z878 26)⟩,⟨(R (R Z1893 u5 5) u39 39),Z5596,(R (R Z1893 u5 5) u39 39),(R (R Z1893 u5 5) u39 39)⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6366,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3874,Z7056,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4394 u93 93),(R Z7333 u28 28),(R u1 Z36 1)⟩,⟨(R (R Z1208 u8 8) u56 56),(R Z5218 u117 117),(R (R Z1208 u8 8) u56 56),(R (R Z1208 u8 8) u56 56)⟩,⟨(R u121 Z2126 121),Z5730,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u108 Z3116 108),Z6592,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4680 u117 117),(R Z7596 u28 28),(R u71 Z364 71)⟩,⟨Z1554,(R Z5421 u93 93),Z1554,Z1554⟩,⟨(R u62 (R u14 Z2364 14) 62),(R Z5871 u117 117),(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3422,Z6794,Z3422,Z3422⟩⟩,⟨⟨(R Z593 u80 80),Z4836,(R Z593 u80 80),(R Z593 u80 80)⟩,⟨Z1750,(R Z5521 u93 93),Z1750,Z1750⟩,⟨(R u116 Z2602 116),(R Z6132 u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3710,Z6904,Z3710,Z3710⟩⟩,⟨⟨(R u23 Z930 23),(R (R Z5102 u84 84) u93 93),(R u23 Z930 23),(R u23 Z930 23)⟩,⟨Z1934,Z5626,Z1934,Z1934⟩,⟨(R u120 (R u116 Z2909 116) 120),(R Z6410 u28 28),(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩,⟨Z3998,Z7100,Z3998,Z3998⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4456 u117 117),Z7372,(R u65 Z69 65)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z5241,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u108 (R u107 Z2219 107) 108),Z5762,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨(R u126 Z3200 126),Z6656,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4757 u84 84),(R Z7690 u28 28),(R u65 Z428 65)⟩,⟨(R Z1604 u87 87),Z5447,(R Z1604 u87 87),(R Z1604 u87 87)⟩,⟨Z2430,(R Z5990 u28 28),Z2430,Z2430⟩,⟨Z3512,Z6813,Z3512,Z3512⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),Z4857,(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨(R (R Z1788 u3 3) u39 39),(R Z5541 u93 93),(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,⟨(R u116 Z2649 116),(R Z6196 u28 28),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3763,Z6950,Z3763,Z3763⟩⟩,⟨⟨Z1028,(R Z5125 u84 84),Z1028,Z1028⟩,⟨Z1965,(R Z5649 u117 117),Z1965,Z1965⟩,⟨(R u57 Z2942 57),Z6452,(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨(R Z4138 u84 84),(R Z7134 u28 28),(R Z4138 u84 84),(R Z4138 u84 84)⟩⟩⟩,⟨⟨⟨Z189,Z4506,Z7514,Z189⟩,⟨Z1376,(R Z5264 u117 117),Z1376,Z1376⟩,⟨(R u108 (R u107 Z2276 107) 108),(R Z5784 u117 117),(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨Z3257,Z6726,Z3257,Z3257⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R Z4780 u117 117),(R Z7748 u28 28),(R (R Z489 u78 78) u90 90)⟩,⟨(R Z1657 u80 80),Z5471,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u16 Z2463 16),Z6034,(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3589,(R Z6841 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u1 Z823 1),(R Z4885 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u116 Z1850 116),(R Z5570 u93 93),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2723,Z6252,Z2723,Z2723⟩,⟨Z3830,(R Z6993 u28 28),Z3830,Z3830⟩⟩,⟨⟨(R Z1101 u30 30),(R Z5147 u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u71 Z2019 71),Z5671,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2958 121),(R Z6496 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨Z4204,Z7210,Z4204,Z4204⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4350,Z7275,(R u65 Z23 65)⟩,⟨(R u23 (R u7 Z1137 7) 23),(R Z5182 u84 84),(R u23 (R u7 Z1137 7) 23),(R u23 (R u7 Z1137 7) 23)⟩,⟨Z2078,(R Z5704 u117 117),Z2078,Z2078⟩,⟨(R u121 Z3055 121),(R Z6552 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4588,Z7572,(R u71 Z318 71)⟩,⟨(R Z1445 u84 84),(R Z5299 u117 117),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2342,(R Z5843 u117 117),Z2342,Z2342⟩,⟨Z3339,Z6756,Z3339,Z3339⟩⟩,⟨⟨(R u16 Z557 16),(R Z4821 u93 93),(R u16 Z557 16),(R u16 Z557 16)⟩,⟨Z1723,(R Z5505 u117 117),Z1723,Z1723⟩,⟨Z2560,Z6098,Z2560,Z2560⟩,⟨Z3661,Z6889,Z3661,Z3661⟩⟩,⟨⟨Z897,(R Z5067 u84 84),Z897,Z897⟩,⟨Z1899,Z5602,Z1899,Z1899⟩,⟨(R u126 Z2816 126),Z6376,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3878,Z7061,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4406 u93 93) u117 117),Z7338,(R u1 Z41 1)⟩,⟨(R u120 Z1228 120),(R Z5223 u93 93),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2145,Z5736,Z2145,Z2145⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6610,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R Z386 u80 80),Z4702,Z7607,(R Z386 u80 80)⟩,⟨(R u23 Z1562 23),(R Z5429 u93 93),(R u23 Z1562 23),(R u23 Z1562 23)⟩,⟨(R u126 Z2377 126),Z5960,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3428,Z6798,Z3428,Z3428⟩⟩,⟨⟨Z638,Z4841,Z638,Z638⟩,⟨Z1756,(R Z5526 u93 93),Z1756,Z1756⟩,⟨(R Z2634 u52 52),Z6142,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3733,Z6918,Z3733,Z3733⟩⟩,⟨⟨(R (R Z964 u84 84) u87 87),(R (R Z5107 u84 84) u93 93),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z1945,Z5631,Z1945,Z1945⟩,⟨(R u120 (R u116 Z2916 116) 120),Z6416,(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩,⟨Z4010,Z7107,Z4010,Z4010⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4470,(R Z7491 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1353,Z5250,Z1353,Z1353⟩,⟨(R u108 (R u107 Z2223 107) 108),Z5767,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨(R u126 Z3204 126),Z6686,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z440,(R Z4762 u84 84),Z7706,Z440⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5453,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2434 107),Z5998,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3534,(R Z6819 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R u71 Z748 71),Z4862,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u107 Z1808 107),(R (R Z5547 u93 93) u117 117),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2659,Z6206,Z2659,Z2659⟩,⟨Z3780,Z6960,Z3780,Z3780⟩⟩,⟨⟨(R (R Z1074 u93 93) u117 117),(R Z5131 u84 84),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1971,Z5656,Z1971,Z1971⟩,⟨(R u57 Z2946 57),Z6460,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4152 u84 84),Z7147,(R Z4152 u84 84),(R Z4152 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4516,(R Z7522 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1384,Z5270,Z1384,Z1384⟩,⟨(R u108 Z2281 108),Z5818,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R u126 Z3291 126),Z6735,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z493,Z4801,(R Z7754 u28 28),Z493⟩,⟨(R u1 Z1666 1),(R Z5484 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2482,Z6046,Z2482,Z2482⟩,⟨Z3595,Z6848,Z3595,Z3595⟩⟩,⟨⟨(R u65 Z847 65),(R Z4890 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u116 Z1854 116),(R Z5576 u93 93),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2735,Z6266,Z2735,Z2735⟩,⟨Z3839,Z7009,Z3839,Z3839⟩⟩,⟨⟨Z1105,(R Z5152 u84 84),Z1105,Z1105⟩,⟨Z2030,(R Z5683 u117 117),Z2030,Z2030⟩,⟨(R u121 Z2962 121),Z6504,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨Z4216,Z7220,Z4216,Z4216⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4368,Z7313,(R u65 Z28 65)⟩,⟨(R u23 (R u7 Z1145 7) 23),(R (R Z5189 u84 84) u117 117),(R u23 (R u7 Z1145 7) 23),(R u23 (R u7 Z1145 7) 23)⟩,⟨(R Z2105 u43 43),Z5711,(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R u121 Z3059 121),(R Z6568 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4636 u117 117),Z7582,(R u71 Z324 71)⟩,⟨Z1464,Z5305,Z1464,Z1464⟩,⟨Z2347,Z5852,Z2347,Z2347⟩,⟨Z3353,Z6763,Z3353,Z3353⟩⟩,⟨⟨(R u108 Z576 108),Z4826,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1731,(R Z5511 u93 93),Z1731,Z1731⟩,⟨(R (R Z2582 u52 52) u58 58),Z6106,(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,⟨Z3677,Z6893,Z3677,Z3677⟩⟩,⟨⟨(R Z913 u84 84),(R Z5072 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1921 u117 117),Z5609,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u23 Z2838 23),Z6390,(R u23 Z2838 23),(R u23 Z2838 23)⟩,⟨Z3882,Z7083,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4422,Z7347,(R u1 Z45 1)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5228 u93 93),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R (R Z2162 u44 44) u58 58),Z5742,(R (R Z2162 u44 44) u58 58),(R (R Z2162 u44 44) u58 58)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6626,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4718 u117 117),Z7615,(R u1 Z398 1)⟩,⟨(R u23 Z1571 23),Z5437,(R u23 Z1571 23),(R u23 Z1571 23)⟩,⟨(R u126 Z2388 126),Z5974,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3458,Z6805,Z3458,Z3458⟩⟩,⟨⟨(R Z651 u93 93),(R Z4845 u117 117),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1760,(R Z5531 u93 93),Z1760,Z1760⟩,⟨(R u116 Z2640 116),Z6178,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3739,(R Z6922 u28 28),Z3739,Z3739⟩⟩,⟨⟨Z971,(R (R Z5113 u84 84) u93 93),Z971,Z971⟩,⟨Z1951,Z5636,Z1951,Z1951⟩,⟨(R u120 (R u116 Z2922 116) 120),Z6428,(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩,⟨(R Z4034 u117 117),Z7121,(R Z4034 u117 117),(R Z4034 u117 117)⟩⟩⟩,⟨⟨⟨Z141,Z4482,Z7496,Z141⟩,⟨(R Z1364 u28 28),(R Z5254 u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u107 Z2241 107),Z5772,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u126 Z3208 126),Z6715,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u14 Z453 14),(R Z4767 u84 84),(R Z7733 u28 28),(R u14 Z453 14)⟩,⟨Z1639,(R Z5460 u117 117),Z1639,Z1639⟩,⟨(R u107 Z2439 107),Z6008,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3566,Z6830,Z3566,Z3566⟩⟩,⟨⟨(R u16 (R u14 Z770 14) 16),Z4867,(R u16 (R u14 Z770 14) 16),(R u16 (R u14 Z770 14) 16)⟩,⟨Z1822,(R Z5560 u93 93),Z1822,Z1822⟩,⟨(R u116 Z2695 116),Z6224,(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3787,Z6965,Z3787,Z3787⟩⟩,⟨⟨Z1079,(R Z5136 u84 84),Z1079,Z1079⟩,⟨Z1975,Z5661,Z1975,Z1975⟩,⟨(R u121 Z2950 121),Z6472,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R Z4168 u84 84),Z7158,(R Z4168 u84 84),(R Z4168 u84 84)⟩⟩⟩,⟨⟨⟨Z247,Z4532,(R Z7526 u28 28),Z247⟩,⟨Z1390,Z5275,Z1390,Z1390⟩,⟨(R u108 Z2287 108),(R Z5824 u117 117),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u126 (R u120 Z3301 120) 126),Z6739,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R (R (R Z519 u3 3) u15 15) u43 43),Z4806,Z7771,(R (R (R Z519 u3 3) u15 15) u43 43)⟩,⟨(R u65 Z1689 65),Z5489,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u108 Z2497 108),Z6056,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3615,Z6857,Z3615,Z3615⟩⟩,⟨⟨(R u65 Z854 65),Z4896,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u116 Z1860 116),(R (R Z5583 u93 93) u117 117),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2744,Z6350,Z2744,Z2744⟩,⟨Z3860,Z7042,Z3860,Z3860⟩⟩,⟨⟨Z1114,(R Z5165 u84 84),Z1114,Z1114⟩,⟨(R (R (R Z2054 u8 8) u39 39) u56 56),Z5688,(R (R (R Z2054 u8 8) u39 39) u56 56),(R (R (R Z2054 u8 8) u39 39) u56 56)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6514,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨Z4236,Z7233,Z4236,Z4236⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4320,(R Z7250 u28 28),(R u1 Z15 1)⟩,⟨Z1124,(R Z5171 u84 84),Z1124,Z1124⟩,⟨(R u120 Z2068 120),(R Z5694 u117 117),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u57 Z3022 57),(R Z6534 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z289,Z4560,Z7541,Z289⟩,⟨Z1427,(R Z5288 u117 117),Z1427,Z1427⟩,⟨Z2316,Z5831,Z2316,Z2316⟩,⟨Z3317,Z6745,Z3317,Z3317⟩⟩,⟨⟨(R u107 Z535 107),(R Z4813 u93 93),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u65 Z1700 65),(R Z5495 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2518 57),Z6068,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3635,Z6869,Z3635,Z3635⟩⟩,⟨⟨(R u26 Z873 26),(R (R Z5059 u84 84) u93 93),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1871,Z5592,Z1871,Z1871⟩,⟨(R u62 Z2789 62),Z6360,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3866,Z7050,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4380 u93 93),Z7325,(R u65 Z33 65)⟩,⟨(R u23 Z1183 23),Z5214,(R u23 Z1183 23),(R u23 Z1183 23)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5725,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6580,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z4660 u117 117),(R Z7591 u28 28),(R (R u71 Z333 71) u87 87)⟩,⟨(R u126 Z1541 126),(R Z5418 u93 93),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u62 (R u14 Z2358 14) 62),(R Z5864 u117 117),(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3373,Z6772,Z3373,Z3373⟩⟩,⟨⟨(R u108 Z587 108),Z4832,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1744,(R (R Z5517 u93 93) u117 117),Z1744,Z1744⟩,⟨(R u116 Z2590 116),Z6122,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3703,Z6900,Z3703,Z3703⟩⟩,⟨⟨(R u23 Z922 23),(R Z5096 u84 84),(R u23 Z922 23),(R u23 Z922 23)⟩,⟨Z1928,Z5615,Z1928,Z1928⟩,⟨Z2868,Z6404,Z2868,Z2868⟩,⟨Z3990,Z7096,Z3990,Z3990⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4446,(R Z7357 u28 28),(R u65 Z66 65)⟩,⟨(R (R Z1282 u90 90) u93 93),Z5236,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2187,(R Z5749 u117 117),Z2187,Z2187⟩,⟨(R u126 Z3197 126),Z6650,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4754 u84 84) u93 93),(R Z7646 u28 28),(R u65 Z422 65)⟩,⟨(R (R Z1600 u87 87) u93 93),Z5443,(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨(R (R (R Z2423 u15 15) u39 39) u43 43),Z5984,(R (R (R Z2423 u15 15) u39 39) u43 43),(R (R (R Z2423 u15 15) u39 39) u43 43)⟩,⟨Z3503,Z6810,Z3503,Z3503⟩⟩,⟨⟨(R u14 Z661 14),Z4853,(R u14 Z661 14),(R u14 Z661 14)⟩,⟨Z1765,(R Z5537 u93 93),Z1765,Z1765⟩,⟨(R u116 Z2646 116),Z6188,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3758,Z6946,Z3758,Z3758⟩⟩,⟨⟨(R (R Z994 u28 28) u52 52),(R Z5120 u84 84),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1959,Z5645,Z1959,Z1959⟩,⟨(R u57 Z2939 57),Z6446,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4130 u84 84),(R Z7129 u28 28),(R Z4130 u84 84),(R Z4130 u84 84)⟩⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u8 8),Z4494,Z7506,(R (R Z164 u3 3) u8 8)⟩,⟨Z1372,Z5261,Z1372,Z1372⟩,⟨(R u108 (R u107 Z2273 107) 108),(R Z5779 u117 117),(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨(R Z3232 u64 64),(R Z6721 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z481,Z4776,(R Z7741 u28 28),Z481⟩,⟨Z1654,Z5467,Z1654,Z1654⟩,⟨(R u107 Z2446 107),Z6028,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3574,Z6838,Z3574,Z3574⟩⟩,⟨⟨Z811,Z4882,Z811,Z811⟩,⟨(R u108 Z1846 108),(R Z5566 u93 93),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u116 Z2706 116),Z6244,(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3806,Z6984,Z3806,Z3806⟩⟩,⟨⟨Z1095,(R Z5142 u84 84),Z1095,Z1095⟩,⟨(R u71 Z2013 71),Z5667,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2955 121),Z6492,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z4184 u84 84),Z7180,(R Z4184 u84 84),(R Z4184 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4332,Z7265,(R u65 Z20 65)⟩,⟨Z1128,(R Z5177 u84 84),Z1128,Z1128⟩,⟨(R u120 Z2073 120),Z5700,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u121 Z3045 121),(R Z6544 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z296,Z4572,Z7552,Z296⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5294 u117 117),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2330,(R Z5839 u117 117),Z2330,Z2330⟩,⟨Z3327,Z6751,Z3327,Z3327⟩⟩,⟨⟨(R u16 Z547 16),(R Z4818 u93 93),(R u16 Z547 16),(R u16 Z547 16)⟩,⟨Z1706,Z5501,Z1706,Z1706⟩,⟨(R u121 Z2547 121),Z6080,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3647,Z6885,Z3647,Z3647⟩⟩,⟨⟨(R u26 Z879 26),(R Z5063 u84 84),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R (R Z1894 u5 5) u39 39),Z5597,(R (R Z1894 u5 5) u39 39),(R (R Z1894 u5 5) u39 39)⟩,⟨(R u126 (R u120 Z2812 120) 126),Z6368,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,⟨Z3875,(R Z7058 u28 28),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4396 u93 93),Z7334,(R u1 Z37 1)⟩,⟨Z1222,Z5220,Z1222,Z1222⟩,⟨(R u121 Z2128 121),Z5731,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u116 (R u108 Z3117 108) 116),Z6600,(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩⟩,⟨⟨(R u71 Z366 71),Z4688,Z7599,(R u71 Z366 71)⟩,⟨(R u23 Z1555 23),(R Z5424 u93 93),(R u23 Z1555 23),(R u23 Z1555 23)⟩,⟨(R u62 Z2365 62),Z5954,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3424,Z6795,Z3424,Z3424⟩⟩,⟨⟨Z599,Z4837,Z599,Z599⟩,⟨Z1751,(R Z5522 u93 93),Z1751,Z1751⟩,⟨Z2611,Z6134,Z2611,Z2611⟩,⟨Z3712,Z6906,Z3712,Z3712⟩⟩,⟨⟨(R u23 Z935 23),(R (R Z5103 u84 84) u93 93),(R u23 Z935 23),(R u23 Z935 23)⟩,⟨Z1935,Z5627,Z1935,Z1935⟩,⟨(R u120 (R u116 Z2910 116) 120),(R Z6411 u28 28),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,⟨Z4000,Z7101,Z4000,Z4000⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4462,Z7377,(R u65 Z70 65)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5243 u117 117),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u108 (R u107 Z2220 107) 108),Z5763,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨(R u126 Z3201 126),Z6664,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4758 u84 84),(R Z7692 u28 28),(R u65 Z430 65)⟩,⟨(R (R Z1605 u87 87) u93 93),Z5448,(R (R Z1605 u87 87) u93 93),(R (R Z1605 u87 87) u93 93)⟩,⟨Z2431,(R Z5992 u28 28),Z2431,Z2431⟩,⟨Z3528,Z6815,Z3528,Z3528⟩⟩,⟨⟨(R u71 Z742 71),Z4858,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R Z1790 u3 3) u39 39) u43 43),(R Z5543 u93 93),(R (R (R Z1790 u3 3) u39 39) u43 43),(R (R (R Z1790 u3 3) u39 39) u43 43)⟩,⟨Z2651,Z6198,Z2651,Z2651⟩,⟨Z3775,Z6953,Z3775,Z3775⟩⟩,⟨⟨Z1032,(R Z5127 u84 84),Z1032,Z1032⟩,⟨Z1966,Z5652,Z1966,Z1966⟩,⟨(R u57 Z2943 57),(R Z6454 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨(R Z4142 u84 84),(R Z7136 u28 28),(R Z4142 u84 84),(R Z4142 u84 84)⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4508,Z7515,(R Z190 u84 84)⟩,⟨Z1378,Z5266,Z1378,Z1378⟩,⟨(R u108 (R u107 Z2277 107) 108),(R Z5785 u117 117),(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,⟨Z3258,Z6730,Z3258,Z3258⟩⟩,⟨⟨(R Z490 u90 90),Z4782,(R Z7749 u28 28),(R Z490 u90 90)⟩,⟨(R Z1658 u80 80),Z5472,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u16 Z2469 16),Z6036,(R u16 Z2469 16),(R u16 Z2469 16)⟩,⟨Z3591,(R Z6843 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R u65 Z840 65),Z4887,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1851,(R Z5571 u93 93),Z1851,Z1851⟩,⟨Z2725,(R Z6254 u28 28),Z2725,Z2725⟩,⟨Z3833,(R Z6994 u28 28),Z3833,Z3833⟩⟩,⟨⟨(R Z1102 u30 30),(R Z5149 u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u71 Z2021 71),Z5680,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2959 121),Z6498,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨Z4206,Z7214,Z4206,Z4206⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4354 u117 117),Z7307,(R u65 Z25 65)⟩,⟨(R u23 (R u7 Z1139 7) 23),(R Z5185 u84 84),(R u23 (R u7 Z1139 7) 23),(R u23 (R u7 Z1139 7) 23)⟩,⟨Z2083,Z5707,Z2083,Z2083⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z6558 u28 28),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4624,(R Z7578 u28 28),(R u71 Z319 71)⟩,⟨(R (R Z1446 u84 84) u90 90),Z5301,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2344,Z5845,Z2344,Z2344⟩,⟨Z3341,Z6758,Z3341,Z3341⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R (R Z4822 u93 93) u117 117),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1724,Z5508,Z1724,Z1724⟩,⟨Z2570,Z6100,Z2570,Z2570⟩,⟨Z3663,Z6890,Z3663,Z3663⟩⟩,⟨⟨Z909,(R Z5068 u84 84),Z909,Z909⟩,⟨Z1902,(R Z5604 u117 117),Z1902,Z1902⟩,⟨(R u126 Z2818 126),Z6378,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3879,Z7063,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4408 u93 93) u117 117),Z7340,(R u1 Z42 1)⟩,⟨(R (R Z1229 u84 84) u87 87),(R Z5224 u93 93),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R (R Z2157 u44 44) u58 58),Z5737,(R (R Z2157 u44 44) u58 58),(R (R Z2157 u44 44) u58 58)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6612,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z387,Z4704,Z7609,Z387⟩,⟨(R u23 Z1564 23),Z5431,(R u23 Z1564 23),(R u23 Z1564 23)⟩,⟨(R u126 Z2380 126),Z5962,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3430,Z6799,Z3430,Z3430⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),Z4842,(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1757,(R Z5527 u93 93),Z1757,Z1757⟩,⟨(R Z2635 u52 52),Z6146,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3735,Z6919,Z3735,Z3735⟩⟩,⟨⟨(R (R Z966 u84 84) u87 87),(R (R Z5108 u84 84) u93 93),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z1948,Z5632,Z1948,Z1948⟩,⟨(R u120 (R u116 Z2917 116) 120),Z6418,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩,⟨Z4022,Z7111,Z4022,Z4022⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4472,Z7492,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1358,Z5251,Z1358,Z1358⟩,⟨(R u108 (R u107 Z2224 107) 108),Z5768,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨(R u126 Z3205 126),Z6688,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u26 (R u14 Z446 14) 26),(R Z4763 u84 84),Z7707,(R u26 (R u14 Z446 14) 26)⟩,⟨Z1633,Z5454,Z1633,Z1633⟩,⟨Z2435,Z6000,Z2435,Z2435⟩,⟨Z3547,Z6823,Z3547,Z3547⟩⟩,⟨⟨(R u71 Z749 71),Z4863,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1814,(R Z5549 u93 93),Z1814,Z1814⟩,⟨Z2665,Z6212,Z2665,Z2665⟩,⟨Z3782,(R Z6961 u28 28),Z3782,Z3782⟩⟩,⟨⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R Z5132 u84 84),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨Z1972,Z5657,Z1972,Z1972⟩,⟨(R u57 Z2947 57),Z6462,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4158 u84 84),Z7152,(R Z4158 u84 84),(R Z4158 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4524,(R Z7523 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1386,Z5271,Z1386,Z1386⟩,⟨(R u108 Z2283 108),(R Z5819 u117 117),(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨(R u126 (R u120 Z3292 120) 126),Z6736,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R (R Z514 u3 3) u15 15),Z4802,(R Z7760 u28 28),(R (R Z514 u3 3) u15 15)⟩,⟨(R u1 Z1668 1),Z5486,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u108 Z2485 108),Z6050,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3596,Z6849,Z3596,Z3596⟩⟩,⟨⟨(R u65 Z849 65),Z4892,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1857,(R Z5579 u93 93),Z1857,Z1857⟩,⟨Z2740,Z6272,Z2740,Z2740⟩,⟨Z3854,Z7011,Z3854,Z3854⟩⟩,⟨⟨Z1108,(R (R Z5153 u84 84) u117 117),Z1108,Z1108⟩,⟨Z2041,Z5685,Z2041,Z2041⟩,⟨(R u121 Z2963 121),Z6506,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨Z4224,Z7221,Z4224,Z4224⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4370 u93 93),Z7314,(R u65 Z29 65)⟩,⟨(R u23 (R u7 Z1146 7) 23),(R Z5192 u84 84),(R u23 (R u7 Z1146 7) 23),(R u23 (R u7 Z1146 7) 23)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5712,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6570,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4644,Z7583,(R u71 Z326 71)⟩,⟨(R Z1469 u30 30),Z5306,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2348,Z5855,Z2348,Z2348⟩,⟨Z3355,Z6766,Z3355,Z3355⟩⟩,⟨⟨Z580,Z4827,Z580,Z580⟩,⟨Z1734,(R Z5513 u93 93),Z1734,Z1734⟩,⟨(R (R Z2584 u52 52) u58 58),Z6108,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3689,Z6894,Z3689,Z3689⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5090 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1922 u117 117),Z5610,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u23 Z2843 23),Z6392,(R u23 Z2843 23),(R u23 Z2843 23)⟩,⟨Z3884,Z7084,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4426,(R Z7353 u28 28),(R u65 Z62 65)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z5229 u93 93),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R u108 Z2164 108),(R Z5743 u117 117),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u62 Z3181 62),Z6632,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4720 u117 117),Z7618,(R u1 Z402 1)⟩,⟨Z1585,Z5438,Z1585,Z1585⟩,⟨(R u126 Z2391 126),Z5976,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3469,Z6806,Z3469,Z3469⟩⟩,⟨⟨(R u16 (R u14 Z653 14) 16),Z4847,(R u16 (R u14 Z653 14) 16),(R u16 (R u14 Z653 14) 16)⟩,⟨Z1761,(R Z5532 u93 93),Z1761,Z1761⟩,⟨(R u116 Z2642 116),Z6180,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3750,Z6923,Z3750,Z3750⟩⟩,⟨⟨Z973,(R (R Z5114 u84 84) u93 93),Z973,Z973⟩,⟨Z1952,Z5637,Z1952,Z1952⟩,⟨(R u120 (R u116 Z2923 116) 120),Z6430,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩,⟨Z4042,Z7122,Z4042,Z4042⟩⟩⟩,⟨⟨⟨Z157,Z4484,Z7501,Z157⟩,⟨(R Z1365 u28 28),Z5256,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 (R u107 Z2269 107) 108),Z5773,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨(R u126 Z3209 126),Z6717,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u26 Z456 26),(R Z4770 u93 93),(R Z7734 u28 28),(R u26 Z456 26)⟩,⟨Z1641,Z5462,Z1641,Z1641⟩,⟨(R u107 Z2440 107),Z6010,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3568,Z6831,Z3568,Z3568⟩⟩,⟨⟨(R u16 (R u14 Z771 14) 16),Z4876,(R u16 (R u14 Z771 14) 16),(R u16 (R u14 Z771 14) 16)⟩,⟨Z1825,(R Z5561 u93 93),Z1825,Z1825⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6230,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3789,Z6966,Z3789,Z3789⟩⟩,⟨⟨Z1082,(R Z5137 u84 84),Z1082,Z1082⟩,⟨Z1976,Z5662,Z1976,Z1976⟩,⟨(R u121 Z2951 121),Z6474,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R Z4170 u84 84),Z7166,(R Z4170 u84 84),(R Z4170 u84 84)⟩⟩⟩,⟨⟨⟨(R u14 Z267 14),Z4536,(R Z7528 u28 28),(R u14 Z267 14)⟩,⟨Z1391,Z5276,Z1391,Z1391⟩,⟨(R u108 Z2294 108),Z5826,(R u108 Z2294 108),(R u108 Z2294 108)⟩,⟨(R u126 Z3303 126),Z6740,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z520,Z4807,Z7777,Z520⟩,⟨(R u65 Z1692 65),(R Z5490 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2504 u80 80),Z6058,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3616,Z6858,Z3616,Z3616⟩⟩,⟨⟨(R u65 Z856 65),(R Z4899 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u116 (R u108 Z1861 108) 116),(R Z5586 u93 93),(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨Z2772,Z6352,Z2772,Z2772⟩,⟨Z3861,(R Z7043 u28 28),Z3861,Z3861⟩⟩,⟨⟨Z1116,(R Z5166 u84 84),Z1116,Z1116⟩,⟨(R (R (R Z2055 u8 8) u39 39) u56 56),(R Z5689 u117 117),(R (R (R Z2055 u8 8) u39 39) u56 56),(R (R (R Z2055 u8 8) u39 39) u56 56)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6516,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨(R Z4240 u117 117),Z7240,(R Z4240 u117 117),(R Z4240 u117 117)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40240 ok40240)
