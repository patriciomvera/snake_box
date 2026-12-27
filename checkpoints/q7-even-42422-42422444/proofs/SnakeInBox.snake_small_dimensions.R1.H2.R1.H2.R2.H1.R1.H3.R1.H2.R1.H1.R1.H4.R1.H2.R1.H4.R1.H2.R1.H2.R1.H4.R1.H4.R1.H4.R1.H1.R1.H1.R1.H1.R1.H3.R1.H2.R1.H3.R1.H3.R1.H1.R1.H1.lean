import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s34840 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293535) (lf 7969741127546529169444) (lf 57349)) (node (lf 123708011454621) (lf 1008911876090232872) (lf 123708011454621) (lf 123708011454621)) (node (lf 1679437) (lf 8855446078252865290324) (lf 1679437) (lf 1679437)) (node (lf 1603338648727339076) (lf 7674728314962298044424) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 352267) (lf 327691) (lf 999917870841004080) (lf 352267)) (node (lf 10994466657705893576714) (lf 8265096202707324796972) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 132505178579089) (lf 1103500665089097736) (lf 132505178579089) (lf 132505178579089)) (node (lf 13503584176538181550126) (lf 1044912086343614476) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1812127763) (lf 126452897726518) (lf 1812127763) (lf 1812127763)) (node (lf 11437512780695877238806) (lf 14362116182) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 8191327264458147414166) (lf 134702925594672) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1121530463204868280) (lf 7453367392674450538516) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 8043618172539944263818) (lf 7896071240443822080028) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 14161600707) (lf 1144050653250650166) (lf 14161600707) (lf 14161600707)) (node (lf 105784551419033653416149022) (lf 5682272789415183171592) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3260711) (lf 7969876227838769135638) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1138823) (lf 3408231) (lf 101166076510244) (lf 1138823)) (node (lf 11476983971) (lf 1035945568885194792) (lf 11476983971) (lf 11476983971)) (node (lf 114912724033677) (lf 1080981565830103126) (lf 114912724033677) (lf 114912724033677)) (node (lf 128108608413863) (lf 666609713886167052) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 95118293049477) (lf 136348770959400) (lf 108864000081990) (lf 95118293049477)) (node (lf 26941055082509) (lf 14362001462) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295916691) (lf 1103486372243030036) (lf 14295916691) (lf 14295916691)) (node (lf 974899) (lf 8191029990041315360788) (lf 974899) (lf 974899))) (node (node (lf 117108525670547) (lf 1144031962157006934) (lf 117108525670547) (lf 117108525670547)) (node (lf 104466155389082) (lf 15435874404) (lf 104466155389082) (lf 104466155389082)) (node (lf 123709622509781) (lf 1103489673596534846) (lf 123709622509781) (lf 123709622509781)) (node (lf 3187075) (lf 8191048005539336503318) (lf 3187075) (lf 3187075))) (node (node (lf 121506840682651) (lf 1080949679992897564) (lf 121506840682651) (lf 121506840682651)) (node (lf 1630279) (lf 1008908577824047162) (lf 1630279) (lf 1630279)) (node (lf 140202699612367) (lf 693629112627183624) (lf 140202699612367) (lf 140202699612367)) (node (lf 3408183) (lf 7969714100451206758426) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1409392645) (lf 3506545) (lf 891813892429758502) (lf 1409392645)) (node (lf 11074289796) (lf 11543167020) (lf 11074289796) (lf 11074289796)) (node (lf 5302214727) (lf 9372026973210245202010) (lf 5302214727) (lf 5302214727)) (node (lf 66528037642341) (lf 7231799293808627335180) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1302673) (lf 13690830855) (lf 7969930296323065118788) (lf 1302673)) (node (lf 7449485359) (lf 131953878499386) (lf 7449485359) (lf 7449485359)) (node (lf 117112149942421) (lf 1103489671583268896) (lf 117112149942421) (lf 117112149942421)) (node (lf 2040053) (lf 8191075026037589147668) (lf 2040053) (lf 2040053))) (node (node (lf 86871553228934) (lf 837755296490520604) (lf 86871553228934) (lf 86871553228934)) (node (lf 69823216672799) (lf 1080966172666970166) (lf 69823216672799) (lf 69823216672799)) (node (lf 1558295504352788506) (lf 1103509466014089296) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3326217) (lf 7674584207470803320854) (lf 3326217) (lf 3326217))) (node (node (lf 2080595991) (lf 12885426216) (lf 2080595991) (lf 2080595991)) (node (lf 14564335815) (lf 8855401031261475225664) (lf 14564335815) (lf 14564335815)) (node (lf 12986944728738332016672) (lf 828752500516749320) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3293511) (lf 8191093047033168429088) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1105927) (lf 3383707) (lf 8191327237512327004198) (lf 1105927)) (node (lf 126455045701766) (lf 7527109346167288709164) (lf 126455045701766) (lf 126455045701766)) (node (lf 53331750395921) (lf 9372026979807314968678) (lf 53331750395921) (lf 53331750395921)) (node (lf 15839346858) (lf 828750301761896460) (lf 15839346858) (lf 15839346858))) (node (node (lf 5435957261) (lf 15435874315) (lf 5435957261) (lf 5435957261)) (node (lf 62126769446929) (lf 123158993305676) (lf 62126769446929) (lf 62126769446929)) (node (lf 103367511405016791359471638) (lf 134702523793446) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 17114783975) (lf 7969741118750436147220) (lf 17114783975) (lf 17114783975))) (node (node (lf 1261056276323024904) (lf 117658213859356) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 1441187619047604256) (lf 1035944469373550646) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15101305037) (lf 7674476113383164837896) (lf 15101305037) (lf 15101305037)) (node (lf 3424537) (lf 936831191234248726) (lf 3424537) (lf 3424537))) (node (node (lf 1318945) (lf 6711328808) (lf 1318945) (lf 1318945)) (node (lf 1044953874766020804) (lf 8043735291414593568844) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 1013431976446263456) (lf 891787497708060680) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3391829) (lf 891813892027105312) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 155659) (lf 3408225) (lf 101166076002340) (lf 155659)) (node (lf 1008911880453079196) (lf 963882476215304232) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 44535388872717) (lf 9150621005030519259220) (lf 44535388872717) (lf 44535388872717)) (node (lf 1892455) (lf 7674755336560062316552) (lf 1892455) (lf 1892455))) (node (node (lf 1400971) (lf 9328574504) (lf 936853188446388286) (lf 1400971)) (node (lf 11611234467) (lf 963864884968865836) (lf 11611234467) (lf 11611234467)) (node (lf 132506252353681) (lf 1103463281961631756) (lf 132506252353681) (lf 132506252353681)) (node (lf 62129856716849) (lf 972878683977744396) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12013707411) (lf 954865381221548043) (lf 12013707411) (lf 12013707411)) (node (lf 16644571321) (lf 139652339056726) (lf 16644571321) (lf 16644571321)) (node (lf 9076798001593970114710) (lf 134704670638128) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16376496348) (lf 8191246162823429537812) (lf 16376496348) (lf 16376496348))) (node (node (lf 18143888236557) (lf 9371864809538799108124) (lf 18143888236557) (lf 18143888236557)) (node (lf 55531042086981) (lf 8265006138411358617658) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025195735) (lf 6272568599774962565128) (lf 123710025195735) (lf 123710025195735)) (node (lf 3457321) (lf 7969903249436533407766) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1204363) (lf 3342697) (lf 8191291207615796346916) (lf 1204363)) (node (lf 15235113123) (lf 123152013983784) (lf 15235113123) (lf 15235113123)) (node (lf 130305886822541) (lf 9371981935014948159574) (lf 130305886822541) (lf 130305886822541)) (node (lf 1108013067185963174) (lf 7305577262904345001996) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 6346382602072256233604) (lf 11543863340) (lf 972891881070067792) (lf 6346382602072256233604)) (node (lf 130303739125925) (lf 15435874358) (lf 130303739125925) (lf 130303739125925)) (node (lf 14698569923) (lf 134700107415572) (lf 14698569923) (lf 14698569923)) (node (lf 1666396739890462770) (lf 693635709696950292) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 116558702747794) (lf 1117015860944044043) (lf 116558702747794) (lf 116558702747794)) (node (lf 483357) (lf 131956831289446) (lf 483357) (lf 483357)) (node (lf 136904298930391) (lf 1103500669115629636) (lf 136904298930391) (lf 136904298930391)) (node (lf 3293443) (lf 720658406972850198) (lf 3293443) (lf 3293443))) (node (node (lf 121506840682637) (lf 11543085096) (lf 121506840682637) (lf 121506840682637)) (node (lf 12027736550504854511622) (lf 1144016568390025274) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 9371954918371161194702) (lf 720650710391455752) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3244349) (lf 7969732114849716273178) (lf 3244349) (lf 3244349)))) (node (node (node (lf 4630683653) (lf 3252619) (lf 999900283486847014) (lf 4630683653)) (node (lf 56627600613411) (lf 116559775957036) (lf 56627600613411) (lf 56627600613411)) (node (lf 7449731143) (lf 1144037459110953056) (lf 7449731143) (lf 7449731143)) (node (lf 13282160193960349040680) (lf 8191029985643268849676) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 1433739) (lf 14227767307) (lf 8560262136579375169606) (lf 1433739)) (node (lf 4228243495) (lf 116561118134336) (lf 4228243495) (lf 4228243495)) (node (lf 9003002018649834406036) (lf 1103475378200330276) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8121147495) (lf 828752501322055700) (lf 8121147495) (lf 8121147495))) (node (node (lf 963857191810515078) (lf 94568469331996) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 140200686117051) (lf 981890277923356726) (lf 140200686117051) (lf 140200686117051)) (node (lf 122610245066907) (lf 134704670818392) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260685) (lf 828753600967917590) (lf 3260685) (lf 3260685))) (node (node (lf 6375596055) (lf 14630469672) (lf 6375596055) (lf 6375596055)) (node (lf 14564253833) (lf 8486484164185122619456) (lf 14564253833) (lf 14564253833)) (node (lf 123710025212113) (lf 7674584199774221926408) (lf 123710025212113) (lf 123710025212113)) (node (lf 3244363) (lf 7231871362397781671968) (lf 3244363) (lf 3244363)))) (node (node (node (lf 581639) (lf 3506559) (lf 1044926380397887526) (lf 581639)) (node (lf 22542605918217) (lf 9150422824656682041388) (lf 22542605918217) (lf 22542605918217)) (node (lf 12396716465226540220432) (lf 1103463281693196296) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1941709) (lf 7674566187574735667212) (lf 1941709) (lf 1941709))) (node (node (lf 3288604689) (lf 16643981319) (lf 3288604689) (lf 3288604689)) (node (lf 91882494649641645491159056) (lf 136353133035596) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 135804653084887) (lf 1103496269055787046) (lf 135804653084887) (lf 135804653084887)) (node (lf 2039929) (lf 101165002260500) (lf 2039929) (lf 2039929))) (node (node (lf 50031738724379) (lf 126454307012636) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115624272032) (lf 1008926169741606966) (lf 106115624272032) (lf 106115624272032)) (node (lf 14832738461) (lf 5903624711100845686792) (lf 14832738461) (lf 14832738461)) (node (lf 3195163) (lf 855785094336987158) (lf 3195163) (lf 3195163))) (node (node (lf 6509830173) (lf 139646432886824) (lf 6509830173) (lf 6509830173)) (node (lf 1044953874766020744) (lf 8265105227498765598796) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 6778806339) (lf 1044909887320358920) (lf 6778806339) (lf 6778806339)) (node (lf 3539285) (lf 1044936279357980704) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 548883) (lf 3514795) (lf 972867685371478052) (lf 548883)) (node (lf 1335331) (lf 1008922871206674472) (lf 1335331) (lf 1335331)) (node (lf 114912724082885) (lf 8486484176279750525014) (lf 114912724082885) (lf 114912724082885)) (node (lf 61029808136231) (lf 972852293685411848) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 80999653353768227677749252) (lf 117656804573224) (lf 909834889216999492) (lf 80999653353768227677749252)) (node (lf 12550758563) (lf 8486511174787770613804) (lf 12550758563) (lf 12550758563)) (node (lf 6107603027) (lf 134702523580428) (lf 6107603027) (lf 6107603027)) (node (lf 1657386792259289136) (lf 6051207677487115059220) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 14161207443) (lf 1035933476472012864) (lf 14161207443) (lf 14161207443)) (node (lf 1531963) (lf 131956025983066) (lf 1531963) (lf 1531963)) (node (lf 5973401685) (lf 134702926594110) (lf 5973401685) (lf 5973401685)) (node (lf 1720444884563640382) (lf 8560226080294565445652) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1946378253) (lf 8043744272225569259548) (lf 1946378253) (lf 1946378253)) (node (lf 11953940561512599404548) (lf 7822338323837052616762) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 123710025162959) (lf 7231799291609604079624) (lf 123710025162959) (lf 123710025162959)) (node (lf 3309867) (lf 8560262110191096102934) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1597587) (lf 3285391) (lf 8560289139485441769508) (lf 1597587)) (node (lf 55528357404707) (lf 136347495727144) (lf 55528357404707) (lf 55528357404707)) (node (lf 8707854109071898132620) (lf 1008926170010091610) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1108012517094375590) (lf 8191020978444014092300) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 253969) (lf 442379) (lf 999917876880851032) (lf 253969)) (node (lf 129753983303844) (lf 105565599039546) (lf 129753983303844) (lf 129753983303844)) (node (lf 46734814781461) (lf 134702523662358) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007219) (lf 7969687075554907602964) (lf 2007219) (lf 2007219))) (node (node (lf 1237015) (lf 1080990363466727526) (lf 1237015) (lf 1237015)) (node (lf 1423172670513840156) (lf 139654083887216) (lf 1423172670513840156) (lf 1423172670513840156)) (node (lf 16711885013) (lf 1103496271203270726) (lf 16711885013) (lf 16711885013)) (node (lf 3482023) (lf 7969714098252183502870) (lf 3482023) (lf 3482023))) (node (node (lf 990879889489084556) (lf 963864884028997672) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 15503843527) (lf 8043699256020504772672) (lf 15503843527) (lf 15503843527)) (node (lf 9371954918370892693662) (lf 7453205256490795139080) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3547567) (lf 936849887898239002) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074084997) (lf 3449251) (lf 8560145025396877279270) (lf 11074084997)) (node (lf 56628540203047) (lf 11543543852) (lf 56628540203047) (lf 56628540203047)) (node (lf 14966989007) (lf 9372063005305799114848) (lf 14966989007) (lf 14966989007)) (node (lf 16175145191) (lf 7231817308207136849932) (lf 16175145191) (lf 16175145191))) (node (node (lf 1433759) (lf 14362435670) (lf 8560289168072744091736) (lf 1433759)) (node (lf 12819226795) (lf 12885721152) (lf 12819226795) (lf 12819226795)) (node (lf 1761367) (lf 1103489671851704356) (lf 1761367) (lf 1761367)) (node (lf 8523800663) (lf 7969732111551181389844) (lf 8523800663) (lf 8523800663))) (node (node (lf 2214780937) (lf 774704904525938716) (lf 2214780937) (lf 2214780937)) (node (lf 140200551866527) (lf 1080969471201902646) (lf 140200551866527) (lf 140200551866527)) (node (lf 999920078253801626) (lf 5682227753418909384712) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3244303) (lf 7969741119849947774998) (lf 3244303) (lf 3244303))) (node (node (lf 12819112095) (lf 16107044904) (lf 12819112095) (lf 12819112095)) (node (lf 14027366537) (lf 9371954901322555981888) (lf 14027366537) (lf 14027366537)) (node (lf 123710025113761) (lf 828753600028393480) (lf 123710025113761) (lf 123710025113761)) (node (lf 3457357) (lf 8560036935707285307424) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1630343) (lf 10469212167) (lf 108863999754288) (lf 1630343)) (node (lf 57727112241161) (lf 8486367059599694495788) (lf 57727112241161) (lf 57727112241161)) (node (lf 123709085573325) (lf 1103472077786349576) (lf 123709085573325) (lf 123709085573325)) (node (lf 15906480301) (lf 747674507178983436) (lf 15906480301) (lf 15906480301))) (node (node (lf 10805715085) (lf 17046757502) (lf 10805715085) (lf 10805715085)) (node (lf 12550824099) (lf 123159530176596) (lf 12550824099) (lf 12550824099)) (node (lf 135804250415255) (lf 134701315375142) (lf 135804250415255) (lf 135804250415255)) (node (lf 206716307046488) (lf 882806691967041556) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 102815008792731) (lf 837755296490635292) (lf 102815008792731) (lf 102815008792731)) (node (lf 4765294659) (lf 1144037459110920246) (lf 4765294659) (lf 4765294659)) (node (lf 53332690034767) (lf 828743704423596040) (lf 53332690034767) (lf 53332690034767)) (node (lf 3178785) (lf 972878684648833046) (lf 3178785) (lf 3178785))) (node (node (lf 6510092321) (lf 963872580610506792) (lf 6510092321) (lf 6510092321)) (node (lf 12175202411205714526218) (lf 9371981929517390020684) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1892579) (lf 909828288926007304) (lf 1892579) (lf 1892579)) (node (lf 3490135) (lf 8191327234213792120864) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1138821) (lf 3457381) (lf 936849888569327652) (lf 1138821)) (node (lf 11208532131) (lf 1144030862041055272) (lf 11208532131) (lf 11208532131)) (node (lf 130305886871749) (lf 8486511197877514797142) (lf 130305886871749) (lf 130305886871749)) (node (lf 128108608643271) (lf 5903624713299868942348) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 112709673787525) (lf 131948911853575) (lf 936857586492899398) (lf 112709673787525)) (node (lf 26941055131661) (lf 12482723894) (lf 26941055131661) (lf 26941055131661)) (node (lf 5839151123) (lf 1103472078591655956) (lf 5839151123) (lf 5839151123)) (node (lf 16175136976) (lf 7010438369321756573716) (lf 16175136976) (lf 16175136976))) (node (node (lf 1220629) (lf 1035944471588290644) (lf 1220629) (lf 1220629)) (node (lf 105015911211163) (lf 126458870415456) (lf 105015911211163) (lf 105015911211163)) (node (lf 66526963769429) (lf 134704671424600) (lf 66526963769429) (lf 66526963769429)) (node (lf 17114775742) (lf 1044916484793237524) (lf 17114775742) (lf 17114775742))) (node (node (lf 1946329101) (lf 8486511165991677591580) (lf 1946329101) (lf 1946329101)) (node (lf 14295867589) (lf 8265096210403906191418) (lf 14295867589) (lf 14295867589)) (node (lf 140202833862815) (lf 8559964864919107715080) (lf 140202833862815) (lf 140202833862815)) (node (lf 3211569) (lf 6125039693076896153626) (lf 3211569) (lf 3211569)))) (node (node (node (lf 872488965) (lf 3408241) (lf 972868784883105830) (lf 872488965)) (node (lf 10773348921001831055364) (lf 1144040757645852712) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 5436465227) (lf 1035947767908565082) (lf 5436465227) (lf 5436465227)) (node (lf 57731273498665) (lf 6124994649384040972300) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 647215) (lf 12483387450) (lf 122058139615326) (lf 647215)) (node (lf 1433647) (lf 119859250413626) (lf 1433647) (lf 1433647)) (node (lf 1531270608053633044) (lf 1103472079396962336) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1859795) (lf 7231844334202947633172) (lf 1859795) (lf 1859795))) (node (node (lf 5838725143) (lf 1144046255808168048) (lf 5838725143) (lf 5838725143)) (node (lf 69823350956087) (lf 981886979388424246) (lf 69823350956087) (lf 69823350956087)) (node (lf 52232909840411) (lf 134703462858822) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178761) (lf 6272631657866327261206) (lf 3178761) (lf 3178761))) (node (node (lf 2214846491) (lf 1080958476085461032) (lf 2214846491) (lf 2214846491)) (node (lf 14027382981) (lf 9371864829330008408128) (lf 14027382981) (lf 14027382981)) (node (lf 53332690018337) (lf 8560009900915381501960) (lf 53332690018337) (lf 53332690018337)) (node (lf 3162439) (lf 738678303040503840) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221601413) (lf 3187075) (lf 8191246172719034187814) (lf 13221601413)) (node (lf 88859811120685952419553286) (lf 139649520484396) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 999913480378728646) (lf 1117024657037197412) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 15906463915) (lf 7969687071156861091852) (lf 15906463915) (lf 15906463915))) (node (node (lf 1187857) (lf 1106020) (lf 1187857) (lf 1187857)) (node (lf 35737416605737) (lf 139650862661696) (lf 35737416605737) (lf 35737416605737)) (node (lf 48934106488855) (lf 1103509463061299236) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986667575) (lf 7231871355800711905300) (lf 7986667575) (lf 7986667575))) (node (node (lf 5972959253) (lf 102265050841116) (lf 5972959253) (lf 5972959253)) (node (lf 1144019871287591070) (lf 112156897542198) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 14832853205) (lf 6272523563778688778248) (lf 14832853205) (lf 14832853205)) (node (lf 3227925) (lf 7969759134248457289750) (lf 3227925) (lf 3227925))) (node (node (lf 14966579355) (lf 105557411676200) (lf 14966579355) (lf 14966579355)) (node (lf 15638143185) (lf 9371981922920320254016) (lf 15638143185) (lf 15638143185)) (node (lf 123709622460577) (lf 8560036922513145774088) (lf 123709622460577) (lf 123709622460577)) (node (lf 3260753) (lf 972865486348222496) (lf 3260753) (lf 3260753)))) (node (node (node (lf 79174032212100) (lf 954848888546885643) (lf 12348932144) (lf 79174032212100)) (node (lf 57727649128457) (lf 8265060173910305767468) (lf 57727649128457) (lf 57727649128457)) (node (lf 16174948557) (lf 1103486371437723656) (lf 16174948557) (lf 16174948557)) (node (lf 13503584177088541540398) (lf 7969759128750899150860) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 14027071633) (lf 116557292929078) (lf 14027071633) (lf 14027071633)) (node (lf 34638307581975) (lf 136353669906516) (lf 34638307581975) (lf 34638307581975)) (node (lf 122609976533143) (lf 1103500667370799146) (lf 122609976533143) (lf 122609976533143)) (node (lf 1121531563521933528) (lf 999900282278887444) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 120409073885339) (lf 7896044218846057807900) (lf 120409073885339) (lf 120409073885339)) (node (lf 13624713411) (lf 1080990361923141686) (lf 13624713411) (lf 13624713411)) (node (lf 53332690001951) (lf 7969660047360073564168) (lf 53332690001951) (lf 53332690001951)) (node (lf 3227941) (lf 7969849206241004863510) (lf 3227941) (lf 3227941))) (node (node (lf 123705863954589) (lf 1144016568389681192) (lf 123705863954589) (lf 123705863954589)) (node (lf 14698520779) (lf 9150548947436481200212) (lf 14698520779) (lf 14698520779)) (node (lf 1859747) (lf 1044936277747367944) (lf 1859747) (lf 1859747)) (node (lf 3473755) (lf 747687701318516772) (lf 3473755) (lf 3473755)))))) (node (node (node (node (node (lf 90117) (lf 3318163) (lf 8560036937906308562980) (lf 90117)) (node (lf 123708011454609) (lf 105559827677224) (lf 123708011454609) (lf 123708011454609)) (node (lf 44535388921925) (lf 9150593983432754987092) (lf 44535388921925) (lf 44535388921925)) (node (lf 1603338648727339044) (lf 8560172030501967134728) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 614411) (lf 1138728) (lf 1044953867785797680) (lf 614411)) (node (lf 10994520702000933650442) (lf 8855392013067104190508) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 16175079633) (lf 1103503963624030216) (lf 16175079633) (lf 16175079633)) (node (lf 1974385) (lf 882806691430170636) (lf 1974385) (lf 1974385))) (node (node (lf 3422773267) (lf 131950455947318) (lf 3422773267) (lf 3422773267)) (node (lf 11437512784544503480342) (lf 126458199326806) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 9076798002144061571222) (lf 134703328297008) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2007277) (lf 7674728321559367811092) (lf 2007277) (lf 2007277))) (node (node (lf 8043618172539877081226) (lf 8486367050803601473564) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 14161633475) (lf 7527136375461634375738) (lf 14161633475) (lf 14161633475)) (node (lf 105785658228184424664121374) (lf 5903633718300100444168) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3309863) (lf 8560172038198548529174) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1204359) (lf 3424615) (lf 7969876235535350530084) (lf 1204359)) (node (lf 12013854883) (lf 1080981565829988392) (lf 12013854883) (lf 12013854883)) (node (lf 121510062301325) (lf 1117010363385938006) (lf 121510062301325) (lf 121510062301325)) (node (lf 127008828350631) (lf 828743704692031500) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 112710479093893) (lf 139647037456424) (lf 936859785516154954) (lf 112710479093893)) (node (lf 3288702989) (lf 14630469686) (lf 3288702989) (lf 3288702989)) (node (lf 14698602707) (lf 1103490770289606676) (lf 14698602707) (lf 14698602707)) (node (lf 811091) (lf 8559964871516177481748) (lf 811091) (lf 811091))) (node (node (lf 117108525670533) (lf 1117012563415990362) (lf 117108525670533) (lf 117108525670533)) (node (lf 102816283967642) (lf 16107044964) (lf 102816283967642) (lf 102816283967642)) (node (lf 14564384981) (lf 1103490773108179006) (lf 14564384981) (lf 14564384981)) (node (lf 3195139) (lf 8559982887014198624278) (lf 3195139) (lf 3195139))) (node (node (lf 121506572230805) (lf 1116978477548732444) (lf 121506572230805) (lf 121506572230805)) (node (lf 12027664488512300269574) (lf 9371954898024021098554) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 140202699612319) (lf 7969687068957837836296) (lf 140202699612319) (lf 140202699612319)) (node (lf 3424567) (lf 6125057707475405668378) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2483134469) (lf 3359091) (lf 909828290939273254) (lf 2483134469)) (node (lf 94569074278532) (lf 102266124582956) (lf 94569074278532) (lf 94569074278532)) (node (lf 6375989323) (lf 9372063002007264231514) (lf 6375989323) (lf 6375989323)) (node (lf 62129454227497) (lf 7453160222693544607756) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1433745) (lf 13690830859) (lf 8560226106682844512324) (lf 1433745)) (node (lf 3154468903) (lf 136351925076026) (lf 3154468903) (lf 3154468903)) (node (lf 121510599237781) (lf 1103490771094913056) (lf 121510599237781) (lf 121510599237781)) (node (lf 2007253) (lf 8560009907512451268628) (lf 2007253) (lf 2007253))) (node (node (lf 963857191810515078) (lf 864776894657396764) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 96114251527134608588390430) (lf 1116994970222805046) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 122610379350219) (lf 134704133947472) (lf 122610379350219) (lf 122610379350219)) (node (lf 3178765) (lf 7969732112650693017622) (lf 3178765) (lf 3178765))) (node (node (lf 4228112411) (lf 13690830888) (lf 4228112411) (lf 4228112411)) (node (lf 15638077639) (lf 9371909865326282195008) (lf 15638077639) (lf 15638077639)) (node (lf 1585320401457315872) (lf 7010501413119470108680) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3342663) (lf 8560027928508030550048) (lf 3342663) (lf 3342663)))) (node (node (node (lf 73735) (lf 3408255) (lf 8560262118987189125158) (lf 73735)) (node (lf 126455515504774) (lf 7822257251347178405932) (lf 126455515504774) (lf 126455515504774)) (node (lf 62128917192721) (lf 9372063008604333998182) (lf 62128917192721) (lf 62128917192721)) (node (lf 129757540335786) (lf 7231844329804901122060) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 2214731785) (lf 15436177510) (lf 2214731785) (lf 2214731785)) (node (lf 91880723694654925561987088) (lf 13691027532) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 119311441748167) (lf 1103486373450989606) (lf 119311441748167) (lf 119311441748167)) (node (lf 17114783959) (lf 8191102047635353419796) (lf 17114783959) (lf 17114783959))) (node (node (lf 1261056276323008520) (lf 119857237147676) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 106115691389089) (lf 981902372551442486) (lf 106115691389089) (lf 106115691389089)) (node (lf 15101304989) (lf 8559919828922833928200) (lf 15101304989) (lf 15101304989)) (node (lf 3490073) (lf 972859988790083606) (lf 3490073) (lf 3490073))) (node (node (lf 6509830175) (lf 126450682740776) (lf 6509830175) (lf 6509830175)) (node (lf 972891882010476680) (lf 8265096220299510841420) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 1013430876934635680) (lf 936823494652854280) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3424597) (lf 936849888300892192) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 286731) (lf 3440993) (lf 855774093315014692) (lf 286731)) (node (lf 8265006124671624773776) (lf 1008918473160097832) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1495239061920104516) (lf 9371981933915436531796) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 61029942616135) (lf 8560226073697495678984) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1663115) (lf 105562176487464) (lf 972881985465417790) (lf 1663115)) (node (lf 12550774955) (lf 8486466138791496826924) (lf 12550774955) (lf 12550774955)) (node (lf 8855446076609906966672) (lf 1103472078054785036) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 62129454063665) (lf 1044936278015803404) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14161191059) (lf 1144016568994218042) (lf 14161191059) (lf 14161191059)) (node (lf 2031801) (lf 123159932829786) (lf 2031801) (lf 2031801)) (node (lf 1777753) (lf 134705073340464) (lf 1777753) (lf 1777753)) (node (lf 2089087) (lf 8560181044298291658772) (lf 2089087) (lf 2089087))) (node (node (lf 2214830107) (lf 7896161312436369653788) (lf 2214830107) (lf 2214830107)) (node (lf 55530505150469) (lf 864793389747929146) (lf 55530505150469) (lf 55530505150469)) (node (lf 123710025195727) (lf 675614714117668872) (lf 123710025195727) (lf 123710025195727)) (node (lf 3522857) (lf 7969930271034297679894) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1335435) (lf 3162479) (lf 8191327236412815376420) (lf 1335435)) (node (lf 8338730055520019054755) (lf 1035951066443415592) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8707854109071898132676) (lf 9150666042126304673878) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1044962122311188646) (lf 7453151215494289850380) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 7526974222789667537028) (lf 954857684640038923) (lf 999913478834339920) (lf 7526974222789667537028)) (node (lf 130303739125901) (lf 16107044918) (lf 130303739125901) (lf 130303739125901)) (node (lf 14698569875) (lf 1103472078725873686) (lf 14698569875) (lf 14698569875)) (node (lf 2023669) (lf 7231817312605183361044) (lf 2023669) (lf 2023669))) (node (node (lf 116558232961156) (lf 1144037459715145824) (lf 116558232961156) (lf 116558232961156)) (node (lf 532525) (lf 136354877866086) (lf 532525) (lf 532525)) (node (lf 16711885015) (lf 1103503967650562116) (lf 16711885015) (lf 16711885015)) (node (lf 3318163) (lf 828750302432985110) (lf 3318163) (lf 3318163))) (node (node (lf 121506572181645) (lf 837764092583575592) (lf 121506572181645) (lf 121506572181645)) (node (lf 98531217821735768159698950) (lf 9371981919621785370682) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8265145767599913156766) (lf 828750301493461000) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3309887) (lf 828753601236353050) (lf 3309887) (lf 3309887)))) (node (node (node (lf 4630814725) (lf 3375481) (lf 1044936279760633894) (lf 4630814725)) (node (lf 56628003282983) (lf 117659287601196) (lf 56628003282983) (lf 56628003282983)) (node (lf 7449862223) (lf 9371981940512506298464) (lf 7449862223) (lf 7449862223)) (node (lf 13282196222757368004648) (lf 8559964867118130970636) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 1302663) (lf 14228217940) (lf 8560262142076933308496) (lf 1302663)) (node (lf 7449468967) (lf 117660629778496) (lf 7449468967) (lf 7449468967)) (node (lf 9002984002601856041108) (lf 134701180649508) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8121147479) (lf 7231862348601457147924) (lf 8121147479) (lf 8121147479))) (node (node (lf 2214780949) (lf 774704901438930972) (lf 2214780949) (lf 2214780949)) (node (lf 140200686117039) (lf 1008911876090232886) (lf 140200686117039) (lf 140200686117039)) (node (lf 122610245001371) (lf 1103509466953613406) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326221) (lf 7231871356900223533078) (lf 3326221) (lf 3326221))) (node (node (lf 6375858207) (lf 15033172008) (lf 6375858207) (lf 6375858207)) (node (lf 15637995657) (lf 8855419045659984740416) (lf 15637995657) (lf 15637995657)) (node (lf 123710025212065) (lf 7969732104954111623176) (lf 123710025212065) (lf 123710025212065)) (node (lf 3293515) (lf 7453232291282698944544) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1122439) (lf 9060024331) (lf 972870983906361386) (lf 1122439)) (node (lf 57727112241189) (lf 7527136367765052981292) (lf 57727112241189) (lf 57727112241189)) (node (lf 12396716473473078771728) (lf 1103464381204840456) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1941677) (lf 7969714092754625363980) (lf 1941677) (lf 1941677))) (node (node (lf 5436088337) (lf 16644104312) (lf 5436088337) (lf 5436088337)) (node (lf 1466419) (lf 139651667968076) (lf 1466419) (lf 1466419)) (node (lf 122610110881943) (lf 1103500667102363686) (lf 122610110881943) (lf 122610110881943)) (node (lf 1693419988264484952) (lf 972858889278455828) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 85231410240267290920763402) (lf 131951865233436) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953567392) (lf 119853479051318) (lf 12953567392) (lf 12953567392)) (node (lf 8265136760400524181660) (lf 6051198663690790535176) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3277083) (lf 891813891356016662) (lf 3277083) (lf 3277083))) (node (node (lf 53328528777233) (lf 864793387331960872) (lf 53328528777233) (lf 53328528777233)) (node (lf 1044953874766004360) (lf 8486466156383682871372) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 6778806307) (lf 855785093397463048) (lf 6778806307) (lf 6778806307)) (node (lf 3359063) (lf 8560145022098342395936) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 548899) (lf 3375461) (lf 1044925280483147812) (lf 548899)) (node (lf 2617548835) (lf 116554944118824) (lf 2617548835) (lf 2617548835)) (node (lf 121510062301387) (lf 8855419057754612645974) (lf 121510062301387) (lf 121510062301387)) (node (lf 108203214782563847118798918) (lf 8560289124092278980616) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 81000833945388945089052676) (lf 123154362794024) (lf 936856486981271620) (lf 81000833945388945089052676)) (node (lf 6862972516324592599178) (lf 9150593961442522431532) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5704933443) (lf 1103496267310956556) (lf 5704933443) (lf 5704933443)) (node (lf 132506990739664) (lf 6124994653782087483412) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 12013756563) (lf 1116998269764829248) (lf 12013756563) (lf 12013756563)) (node (lf 4228341787) (lf 136354072559706) (lf 4228341787) (lf 4228341787)) (node (lf 66526963769431) (lf 134703329247300) (lf 66526963769431) (lf 66526963769431)) (node (lf 1720444884563509310) (lf 8191327227616722354196) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 18143888187405) (lf 963856088875843612) (lf 18143888187405) (lf 18143888187405)) (node (lf 11953940565910645915652) (lf 8043699252721969889338) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 140202833862871) (lf 7674521149379438624776) (lf 140202833862871) (lf 140202833862871)) (node (lf 3391789) (lf 8560289131788860375062) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1597603) (lf 3309935) (lf 828755801064947750) (lf 1597603)) (node (lf 55528357437477) (lf 139646433263656) (lf 55528357437477) (lf 55528357437477)) (node (lf 8707854107422429315212) (lf 8486511200076538052698) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1908841) (lf 8559955859918876213260) (lf 1908841) (lf 1908841))) (node (node (lf 647185) (lf 1138742) (lf 1044953873154637912) (lf 647185)) (node (lf 129753983303820) (lf 112162668904506) (lf 129753983303820) (lf 129753983303820)) (node (lf 48933972254741) (lf 1103500666028621846) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023651) (lf 6051252713483388846100) (lf 2023651) (lf 2023651))) (node (node (lf 3691175955) (lf 1117019160485757030) (lf 3691175955) (lf 3691175955)) (node (lf 1564735) (lf 139654620758136) (lf 1564735) (lf 1564735)) (node (lf 16711950553) (lf 1103500669249847366) (lf 16711950553) (lf 16711950553)) (node (lf 3514795) (lf 8191075027137100775446) (lf 3514795) (lf 3514795))) (node (node (lf 990878240020267148) (lf 1008900880973791272) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15503909063) (lf 8265060184905422045248) (lf 15503909063) (lf 15503909063)) (node (lf 9371950412022486253726) (lf 7674566185375712411656) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3178821) (lf 972878684917268506) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13221568645) (lf 3473785) (lf 7969876236634862157862) (lf 13221568645)) (node (lf 88858040197222780681601030) (lf 126455380754476) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13893198023) (lf 1080990361923141732) (lf 13893198023) (lf 13893198023)) (node (lf 16712016103) (lf 7305604284502109274124) (lf 16712016103) (lf 16712016103))) (node (node (lf 1695903) (lf 14630838362) (lf 1044953868188581976) (lf 1695903)) (node (lf 12819226791) (lf 126456722931776) (lf 12819226791) (lf 12819226791)) (node (lf 52232775721031) (lf 1103490771363348516) (lf 52232775721031) (lf 52232775721031)) (node (lf 8523800631) (lf 8560027921910960783380) (lf 8523800631) (lf 8523800631))) (node (node (lf 5972959255) (lf 8486276978811053899804) (lf 5972959255) (lf 5972959255)) (node (lf 864796144299262110) (lf 1116998268757737526) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 990912328639266970) (lf 5903588682303826657288) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3260687) (lf 8191102048734865047574) (lf 3260687) (lf 3260687))) (node (node (lf 14966595743) (lf 16643981352) (lf 14966595743) (lf 14966595743)) (node (lf 15638143173) (lf 1035933474257403968) (lf 15638143173) (lf 15638143173)) (node (lf 123709890961617) (lf 7305658325498614562824) (lf 123709890961617) (lf 123709890961617)) (node (lf 3178833) (lf 882793492458635296) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1122313) (lf 10470088732) (lf 114361557975088) (lf 1122313)) (node (lf 26940786647049) (lf 9371810775139363586092) (lf 26940786647049) (lf 26940786647049)) (node (lf 15101206735) (lf 1103473177297993736) (lf 15101206735) (lf 15101206735)) (node (lf 69826572574823) (lf 828753600296828940) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 14026940557) (lf 105562176487478) (lf 14026940557) (lf 14026940557)) (node (lf 12550824083) (lf 14227898452) (lf 12550824083) (lf 12550824083)) (node (lf 122609976631495) (lf 134701583302698) (lf 122609976631495) (lf 122609976631495)) (node (lf 136905775456441) (lf 891813891221798932) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 120407194837147) (lf 85768618295324) (lf 120407194837147) (lf 120407194837147)) (node (lf 5033730115) (lf 126450683117622) (lf 5033730115) (lf 5033730115)) (node (lf 69825498701915) (lf 7010429355525432049672) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211553) (lf 999900282413105174) (lf 3211553) (lf 3211553))) (node (node (lf 53330676293649) (lf 981886979388424232) (lf 53330676293649) (lf 53330676293649)) (node (lf 12175256455500754599946) (lf 8265105231896812109908) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15504007363) (lf 936849886690279432) (lf 15504007363) (lf 15504007363)) (node (lf 3539287) (lf 8560262115688654241824) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1204357) (lf 3506533) (lf 972878685588357156) (lf 1204357)) (node (lf 11476967587) (lf 981902372551442472) (lf 11476967587) (lf 11476967587)) (node (lf 112713566560397) (lf 8855446079352376918102) (lf 112713566560397) (lf 112713566560397)) (node (lf 128108608643239) (lf 6051198665889813790732) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 95118293082253) (lf 131950455947304) (lf 972886383511928902) (lf 95118293082253)) (node (lf 3020251173) (lf 12885426230) (lf 3020251173) (lf 3020251173)) (node (lf 14430150867) (lf 1103473178103300116) (lf 14430150867) (lf 14430150867)) (node (lf 132506990739664) (lf 7305586274501646270484) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 5704425491) (lf 981902375571374166) (lf 5704425491) (lf 5704425491)) (node (lf 102816351084699) (lf 131956428636256) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510288981) (lf 134705074077790) (lf 6510288981) (lf 6510288981)) (node (lf 140204243140798) (lf 828747003898052630) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 10477894764999764770828) (lf 8855446047466539712540) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 13758931077) (lf 963872581550260282) (lf 13758931077) (lf 13758931077)) (node (lf 122610245099727) (lf 5903651732698609958920) (lf 122610245099727) (lf 122610245099727)) (node (lf 3244337) (lf 7231844337501482516506) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1409359877) (lf 3441009) (lf 1044926379994775590) (lf 1409359877)) (node (lf 94569074278532) (lf 1117024657037197352) (lf 94569074278532) (lf 94569074278532)) (node (lf 5436465223) (lf 1080983764853358682) (lf 5436465223) (lf 5436465223)) (node (lf 66528037642343) (lf 6272568601973985820684) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 81605370723245044590002182) (lf 12885426183) (lf 127555697754216) (lf 81605370723245044590002182)) (node (lf 3288719403) (lf 123157785346106) (lf 3288719403) (lf 3288719403)) (node (lf 1531272257522401300) (lf 1103473178908606496) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1859763) (lf 7305631310497920057364) (lf 1859763) (lf 1859763))) (node (node (lf 5838921751) (lf 1144050653854679160) (lf 5838921751) (lf 5838921751)) (node (lf 69823216705591) (lf 1008908577555300406) (lf 69823216705591) (lf 69823216705591)) (node (lf 1558297154224275530) (lf 1103496271471706186) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3211529) (lf 738672805482364950) (lf 3211529) (lf 3211529))) (node (node (lf 2214846487) (lf 1144008871808172072) (lf 2214846487) (lf 2214846487)) (node (lf 14564253893) (lf 8486457142587358347328) (lf 14564253893) (lf 14564253893)) (node (lf 53332689952801) (lf 6125057697579801018376) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211591) (lf 7231862355198526914592) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11074183301) (lf 3219847) (lf 7969903258232626429990) (lf 11074183301)) (node (lf 88859811120685952352403462) (lf 837764092583657516) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1712209) (lf 1144046255204073572) (lf 1712209) (lf 1712209)) (node (lf 15235375275) (lf 6051252709085342334988) (lf 15235375275) (lf 15235375275))) (node (node (lf 1140957193) (lf 819211) (lf 1140957193) (lf 1140957193)) (node (lf 62125695672361) (lf 116561923440716) (lf 62125695672361) (lf 62125695672361)) (node (lf 47834326425623) (lf 134701181157412) (lf 47834326425623) (lf 47834326425623)) (node (lf 17114800375) (lf 7305658332095684329492) (lf 17114800375) (lf 17114800375))) (node (node (lf 5972860937) (lf 105563585773596) (lf 5972860937) (lf 5972860937)) (node (lf 1144019321196232862) (lf 1035940071326974006) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 14832853197) (lf 630578717843881992) (lf 14832853197) (lf 14832853197)) (node (lf 3162391) (lf 101165136478230) (lf 3162391) (lf 3162391))) (node (node (lf 12819095703) (lf 116553870131240) (lf 12819095703) (lf 12819095703)) (node (lf 14564335753) (lf 9372026958916594040896) (lf 14564335753) (lf 14564335753)) (node (lf 1013431976714764496) (lf 765686706665242632) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3293521) (lf 1044923081459892256) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1138699) (lf 1116978478555529244) (lf 972881979022753840) (lf 1138699)) (node (lf 10920940892388331929636) (lf 8855355984270085161004) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 14027432081) (lf 1103489669972656136) (lf 14027432081) (lf 14027432081)) (node (lf 13503521126143398363182) (lf 101164465389580) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1204243) (lf 117656804573238) (lf 1204243) (lf 1204243)) (node (lf 11437260579116744491030) (lf 139652204838996) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 135804653068439) (lf 1103509463463952426) (lf 135804653068439) (lf 135804653068439)) (node (lf 1121531563521933496) (lf 1044936278552674324) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 120409073901723) (lf 837755299309240348) (lf 120409073901723) (lf 120409073901723)) (node (lf 14161584323) (lf 1144040757645852726) (lf 14161584323) (lf 14161584323)) (node (lf 69825498701903) (lf 8191020976244990836744) (lf 69825498701903) (lf 69825498701903)) (node (lf 3162407) (lf 8191210135125922136086) (lf 3162407) (lf 3162407))) (node (node (lf 123708011454623) (lf 918839882200645672) (lf 123708011454623) (lf 123708011454623)) (node (lf 14698537163) (lf 9150566961834990714964) (lf 14698537163) (lf 14698537163)) (node (lf 57731139264581) (lf 101164197462024) (lf 57731139264581) (lf 57731139264581)) (node (lf 3211615) (lf 828753601907441700) (lf 3211615) (lf 3211615)))))) (node (node (node (node (node (lf 286725) (lf 3342687) (lf 7010528450110397169700) (lf 286725)) (node (lf 864779649745649808) (lf 1035933474257109032) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 44535388921869) (lf 1035944469373681748) (lf 44535388921869) (lf 44535388921869)) (node (lf 1603336999258325028) (lf 7969885227341442498568) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1155211) (lf 9060139048) (lf 118754638495792) (lf 1155211)) (node (lf 102816082665643) (lf 9150539918246993887276) (lf 102816082665643) (lf 102816082665643)) (node (lf 15101206673) (lf 1103509461182251016) (lf 15101206673) (lf 15101206673)) (node (lf 62129856913489) (lf 909828289194442764) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10134659219) (lf 136348502523958) (lf 10134659219) (lf 10134659219)) (node (lf 1573049) (lf 131955757547606) (lf 1573049) (lf 1573049)) (node (lf 9076770979996205891734) (lf 134703462531120) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2007261) (lf 7969876226739257507860) (lf 2007261) (lf 2007261))) (node (node (lf 1286173) (lf 8855301932278463594524) (lf 1286173) (lf 1286173)) (node (lf 1613893) (lf 7896071256936496496698) (lf 1613893) (lf 1613893)) (node (lf 105785658228184424395685918) (lf 6051207670890045292552) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3326247) (lf 7969885235038023893014) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1335431) (lf 3457383) (lf 7969885242734605287460) (lf 1335431)) (node (lf 15235080355) (lf 119853479051304) (lf 15235080355) (lf 15235080355)) (node (lf 130306155323533) (lf 1144031961552814166) (lf 130306155323533) (lf 130306155323533)) (node (lf 135805189808295) (lf 7010429357724455305228) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 112711552835717) (lf 11543830572) (lf 972888582535184458) (lf 112711552835717)) (node (lf 11068262641749675245580) (lf 15033172022) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14430134467) (lf 1103496267847827476) (lf 14430134467) (lf 14430134467)) (node (lf 811059) (lf 6051225691885624573972) (lf 811059) (lf 811059))) (node (node (lf 85771907383428) (lf 1144034161180262490) (lf 85771907383428) (lf 85771907383428)) (node (lf 532539) (lf 16643981412) (lf 532539) (lf 532539)) (node (lf 136903762043093) (lf 1103500668712976446) (lf 136903762043093) (lf 136903762043093)) (node (lf 3227907) (lf 6051252714582900473878) (lf 3227907) (lf 3227907))) (node (node (lf 121506572230797) (lf 1144000075715608604) (lf 121506572230797) (lf 121506572230797)) (node (lf 12027736546106338197510) (lf 1080966172667314234) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 140202699579599) (lf 6051252706886319079432) (lf 140202699579599) (lf 140202699579599)) (node (lf 3473719) (lf 6272631660065350516762) (lf 3473719) (lf 3473719)))) (node (node (node (lf 4630618117) (lf 3391859) (lf 936849888703545382) (lf 4630618117)) (node (lf 11544076420) (lf 105564659515436) (lf 11544076420) (lf 11544076420)) (node (lf 7449731147) (lf 1080987063388242016) (lf 7449731147) (lf 7449731147)) (node (lf 66527500738601) (lf 7674521151578461880332) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1695889) (lf 13691347020) (lf 7969930297422576746566) (lf 1695889)) (node (lf 4228243499) (lf 139650460008506) (lf 4228243499) (lf 4228243499)) (node (lf 119311307415701) (lf 1103509462792863776) (lf 119311307415701) (lf 119311307415701)) (node (lf 2023543) (lf 6125057704176870785044) (lf 2023543) (lf 2023543))) (node (node (lf 117657878806662) (lf 1008892084880736284) (lf 117657878806662) (lf 117657878806662)) (node (lf 106115691405487) (lf 918839882200645686) (lf 106115691405487) (lf 106115691405487)) (node (lf 122610379350171) (lf 1103503968992739416) (lf 122610379350171) (lf 122610379350171)) (node (lf 3195149) (lf 8560027923010472411158) (lf 3195149) (lf 3195149))) (node (node (lf 6375596059) (lf 14227767336) (lf 6375596059) (lf 6375596059)) (node (lf 14027382921) (lf 8265123235300205346880) (lf 14027382921) (lf 14027382921)) (node (lf 1585320401457250336) (lf 7305649318299359805448) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3162443) (lf 747685502295261216) (lf 3162443) (lf 3162443)))) (node (node (node (lf 188423) (lf 3441023) (lf 972868786359828518) (lf 188423)) (node (lf 1035923583015338118) (lf 837764095402262572) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12396716473473078771788) (lf 9372063014101892137072) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 15168258218) (lf 7305631306099873546252) (lf 15168258218) (lf 15168258218))) (node (node (lf 3288473609) (lf 16107044875) (lf 3288473609) (lf 3288473609)) (node (lf 91882494582086001678942224) (lf 126457528238156) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 119311441748119) (lf 1103489671985922086) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577781975) (lf 8560036929110215540756) (lf 16577781975) (lf 16577781975))) (node (node (lf 1269787) (lf 123155772080156) (lf 1269787) (lf 1269787)) (node (lf 106115624272032) (lf 117654455762998) (lf 106115624272032) (lf 106115624272032)) (node (lf 14832804045) (lf 5534689829625983565832) (lf 14832804045) (lf 14832804045)) (node (lf 3522841) (lf 999881586956959766) (lf 3522841) (lf 3522841))) (node (node (lf 2214830097) (lf 131948911968296) (lf 2214830097) (lf 2214830097)) (node (lf 1044949476048404616) (lf 8486457149184428113996) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 1859683) (lf 972852292208689160) (lf 1859683) (lf 1859683)) (node (lf 3473749) (lf 972878685319921696) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 548875) (lf 3473761) (lf 891802890870849572) (lf 548875)) (node (lf 1008911880453079184) (lf 112156897542184) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1495239061920104460) (lf 9150666041026793046100) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 61029942616103) (lf 8191327221019652587528) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1155085) (lf 116557292929064) (lf 999903583229689918) (lf 1155085)) (node (lf 11745452195) (lf 8855401020266358947884) (lf 11745452195) (lf 11745452195)) (node (lf 1728595) (lf 1103473177566429196) (lf 1728595) (lf 1728595)) (node (lf 1657386792662138960) (lf 7969903243938975268876) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 10403111059) (lf 963875882433953856) (lf 10403111059) (lf 10403111059)) (node (lf 16644571321) (lf 14630551642) (lf 16644571321) (lf 16644571321)) (node (lf 53332287348821) (lf 134705744511024) (lf 53332287348821) (lf 53332287348821)) (node (lf 69826438225983) (lf 7674755343157132083220) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 15944730714125) (lf 8043735265026314502172) (lf 15944730714125) (lf 15944730714125)) (node (lf 55531042021381) (lf 8486367067296275890234) (lf 55531042021381) (lf 55531042021381)) (node (lf 140202833862875) (lf 828744803935240200) (lf 140202833862875) (lf 140202833862875)) (node (lf 3162411) (lf 8560226081394077073430) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597579) (lf 3244399) (lf 8560262117887677497380) (lf 1597579)) (node (lf 1351717) (lf 126450683117608) (lf 1351717) (lf 1351717)) (node (lf 8117504253868195217548) (lf 9372026971011221946454) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9076843046387410583718) (lf 7674512144379207122956) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 7527046280383705464964) (lf 94564711235595) (lf 1044949475108126800) (lf 7527046280383705464964)) (node (lf 130303739076749) (lf 16643981366) (lf 130303739076749) (lf 130303739076749)) (node (lf 8043744303020015894674) (lf 1103473178237517846) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007267) (lf 7305604288900155785236) (lf 2007267) (lf 2007267))) (node (node (lf 954848892909928580) (lf 126452897726564) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 532509) (lf 139653412798566) (lf 532509) (lf 532509)) (node (lf 15101272277) (lf 1103509465208782916) (lf 15101272277) (lf 15101272277)) (node (lf 3350935) (lf 7231844335302459260950) (lf 3350935) (lf 3350935))) (node (node (lf 720662262378037388) (lf 918828887084204072) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 14430036163) (lf 9372062984415078187066) (lf 14430036163) (lf 14430036163)) (node (lf 9371954918371161194654) (lf 7231844327605877866504) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3350935) (lf 7969741122048971030554) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9463472261) (lf 3408249) (lf 101166210727974) (lf 9463472261)) (node (lf 56628540153895) (lf 119858310889516) (lf 56628540153895) (lf 56628540153895)) (node (lf 14027448523) (lf 9150666047623862812768) (lf 14027448523) (lf 14027448523)) (node (lf 13282196226605860044840) (lf 6051225687487578062860) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 1433735) (lf 14362402902) (lf 972891876104011856) (lf 1433735)) (node (lf 7449600047) (lf 119859653066816) (lf 7449600047) (lf 7449600047)) (node (lf 9003002017000365523092) (lf 134702523777060) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8121147447) (lf 7305649324896429572116) (lf 8121147447) (lf 8121147447))) (node (node (lf 1543675913) (lf 7527046286976412385308) (lf 1543675913) (lf 1543675913)) (node (lf 140200686117023) (lf 105559827677238) (lf 140200686117023) (lf 140200686117023)) (node (lf 999920078253867210) (lf 134705744560232) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3162383) (lf 7305658333195195957270) (lf 3162383) (lf 3162383))) (node (node (lf 10805829787) (lf 819240) (lf 10805829787) (lf 10805829787)) (node (lf 14564335813) (lf 8486511185782886891584) (lf 14564335813) (lf 14564335813)) (node (lf 123710025179345) (lf 8560027915313891016712) (lf 123710025179345) (lf 123710025179345)) (node (lf 3342667) (lf 7969741125347505913888) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1237127) (lf 1105931) (lf 104465953177648) (lf 1237127)) (node (lf 26940786663433) (lf 7896071249239915102252) (lf 26940786663433) (lf 26940786663433)) (node (lf 12396716473473078755344) (lf 1103466580228128776) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 16175177933) (lf 828752500785184780) (lf 16175177933) (lf 16175177933))) (node (node (lf 5436219409) (lf 16643981323) (lf 5436219409) (lf 5436219409)) (node (lf 3959873587) (lf 117661971955796) (lf 3959873587) (lf 3959873587)) (node (lf 135804250415303) (lf 1103503965637296166) (lf 135804250415303) (lf 135804250415303)) (node (lf 206716307161192) (lf 1044916484390125588) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 85232590831888008332066826) (lf 136349911810076) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953518240) (lf 1144034160575987766) (lf 12953518240) (lf 12953518240)) (node (lf 1826911) (lf 6124985639985762959368) (lf 1826911) (lf 1826911)) (node (lf 3326235) (lf 909828289865531414) (lf 3326235) (lf 3326235))) (node (node (lf 53330676293661) (lf 918836583665713192) (lf 53330676293661) (lf 53330676293661)) (node (lf 1663051) (lf 9150593979034708475980) (lf 1663051) (lf 1663051)) (node (lf 6913024067) (lf 882806691161735176) (lf 6913024067) (lf 6913024067)) (node (lf 3408215) (lf 7969876233336327274528) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391845) (lf 855785095276511268) (lf 77978150488493595035746308)) (node (lf 2885984291) (lf 1035944469373550632) (lf 2885984291) (lf 2885984291)) (node (lf 114912724082829) (lf 9150566962934502342742) (lf 114912724082829) (lf 114912724082829)) (node (lf 108203214782563847118798886) (lf 5534689831825006821388) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 81000834017446539126980612) (lf 9060515880) (lf 972885284000301124) (lf 81000834017446539126980612)) (node (lf 1417261) (lf 8855473077860397006892) (lf 1417261) (lf 1417261)) (node (lf 5704933395) (lf 1103509461450686476) (lf 5704933395) (lf 5704933395)) (node (lf 16175169768) (lf 675621311187435540) (lf 16175169768) (lf 16175169768))) (node (node (lf 14161240211) (lf 1144019867529101376) (lf 14161240211) (lf 14161240211)) (node (lf 34638576050203) (lf 139652607492186) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510288983) (lf 134703463465030) (lf 6510288983) (lf 6510288983)) (node (lf 140204310257855) (lf 8560262109091584475156) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 2214830101) (lf 8486484144393913319452) (lf 2214830101) (lf 2214830101)) (node (lf 13758931139) (lf 918836585276473402) (lf 13758931139) (lf 13758931139)) (node (lf 123710025162911) (lf 7969669054559328321544) (lf 123710025162911) (lf 123710025162911)) (node (lf 3440941) (lf 1044917584304865302) (lf 3440941) (lf 3440941)))) (node (node (node (lf 7158066364012550996100) (lf 3342703) (lf 101166210220070) (lf 7158066364012550996100)) (node (lf 10773096719422698307588) (lf 1080990361923141672) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 8707854109071898083468) (lf 8855446081551400173658) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129454243941) (lf 666609718046916620) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 385055) (lf 12483354682) (lf 118759604731992) (lf 385055)) (node (lf 1062944631225090188) (lf 116560715481146) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1531272257522516036) (lf 1103509462121775126) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2023635) (lf 6125039689778361270292) (lf 2023635) (lf 2023635))) (node (node (lf 5838659603) (lf 1117019160754192486) (lf 5838659603) (lf 5838659603)) (node (lf 35738356244535) (lf 918836583665713206) (lf 35738356244535) (lf 35738356244535)) (node (lf 1117015867454570708) (lf 1103503967784779846) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3547567) (lf 8560009908611962896406) (lf 3547567) (lf 3547567))) (node (node (lf 990879889489035404) (lf 94564711235624) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 127008023109831) (lf 8486421113790339317824) (lf 127008023109831) (lf 127008023109831)) (node (lf 1843297) (lf 7969714090555602108424) (lf 1843297) (lf 1843297)) (node (lf 3195205) (lf 8191210137324945391642) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10000375941) (lf 3506553) (lf 8560172046994641551398) (lf 10000375941)) (node (lf 88859811084653856798556166) (lf 131952938975276) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14966972619) (lf 1117019159478976612) (lf 14966972619) (lf 14966972619)) (node (lf 16712081641) (lf 7453178237092054122508) (lf 16712081641) (lf 16712081641))) (node (node (lf 1695919) (lf 14630469643) (lf 1695919) (lf 1695919)) (node (lf 35737416622125) (lf 131954281152576) (lf 35737416622125) (lf 35737416622125)) (node (lf 52232775720983) (lf 1103496268921569316) (lf 52232775720983) (lf 52232775720983)) (node (lf 7986798679) (lf 747678905225494548) (lf 7986798679) (lf 7986798679))) (node (node (lf 5972877321) (lf 9150359765465805717532) (lf 5972877321) (lf 5972877321)) (node (lf 1144019871287689390) (lf 954875276826345526) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 999919527894007962) (lf 6051162634893771505672) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3293455) (lf 8560036930209727168534) (lf 3293455) (lf 3293455))) (node (node (lf 10671579287) (lf 17046683688) (lf 10671579287) (lf 10671579287)) (node (lf 14564237449) (lf 1144019866924908608) (lf 14564237449) (lf 14564237449)) (node (lf 123709890961569) (lf 7969741112153366380552) (lf 123709890961569) (lf 123709890961569)) (node (lf 3211601) (lf 891800691847594016) (lf 3211601) (lf 3211601)))) (node (node (node (lf 9740061023700435124228) (lf 10469212171) (lf 118759604551728) (lf 9740061023700435124228)) (node (lf 57727649128485) (lf 7822338316140471222316) (lf 57727649128485) (lf 57727649128485)) (node (lf 16174948559) (lf 134699301601288) (lf 16174948559) (lf 16174948559)) (node (lf 62129856897071) (lf 7969741114352389636108) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10805715081) (lf 112155286749191) (lf 10805715081) (lf 10805715081)) (node (lf 102266595197074) (lf 126458065109076) (lf 102266595197074) (lf 102266595197074)) (node (lf 118211661586583) (lf 1103489672254357546) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905775325369) (lf 936849887495585812) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 102814874558611) (lf 1035913683047727132) (lf 102814874558611) (lf 102814874558611)) (node (lf 5033746499) (lf 131948912345142) (lf 5033746499) (lf 5033746499)) (node (lf 53332690001999) (lf 7231790284410349322248) (lf 53332690001999) (lf 53332690001999)) (node (lf 3277089) (lf 1044936278686892054) (lf 3277089) (lf 3277089))) (node (node (lf 87046201075363972919820304) (lf 102261292744744) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 13893214411) (lf 963886875201421396) (lf 13893214411) (lf 13893214411)) (node (lf 15504007331) (lf 972878683709308936) (lf 15504007331) (lf 15504007331)) (node (lf 3391835) (lf 8560289137286418513952) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1335429) (lf 3539301) (lf 999900283352629284) (lf 1335429)) (node (lf 12013838499) (lf 1008923970718318632) (lf 12013838499) (lf 12013838499)) (node (lf 121509793849485) (lf 9150593984532266614870) (lf 121509793849485) (lf 121509793849485)) (node (lf 135805324288199) (lf 6124985642184786214924) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 112710479126669) (lf 131948911853579) (lf 999907981276201030) (lf 112710479126669)) (node (lf 24741897609229) (lf 13690830902) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698586323) (lf 134700106907668) (lf 14698586323) (lf 14698586323)) (node (lf 974947) (lf 7674521155976508391444) (lf 974947) (lf 974947))) (node (node (lf 5704491029) (lf 1035945571099918422) (lf 5704491029) (lf 5704491029)) (node (lf 104466155454634) (lf 136354475212896) (lf 104466155454634) (lf 104466155454634)) (node (lf 8120901717) (lf 134705745166440) (lf 8120901717) (lf 8120901717)) (node (lf 17114579134) (lf 7010456384819777716246) (lf 17114579134) (lf 17114579134))) (node (node (lf 88521223397525) (lf 9371954881531346681884) (lf 88521223397525) (lf 88521223397525)) (node (lf 14295801989) (lf 9371909862027747311674) (lf 14295801989) (lf 14295801989)) (node (lf 140202699612375) (lf 6051225685288554807304) (lf 140202699612375) (lf 140202699612375)) (node (lf 3309873) (lf 7305631313796454940698) (lf 3309873) (lf 3309873)))) (node (node (node (lf 2483101701) (lf 3457393) (lf 855785095410728998) (lf 2483101701)) (node (lf 11544076450) (lf 1144046255204073512) (lf 11544076450) (lf 11544076450)) (node (lf 6376005711) (lf 1144034160576069722) (lf 6376005711) (lf 6376005711)) (node (lf 62129454243881) (lf 675616913140924428) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1187979) (lf 12886007872) (lf 7969885257028256448574) (lf 1187979)) (node (lf 3288719399) (lf 12483067962) (lf 3288719399) (lf 3288719399)) (node (lf 119311307530437) (lf 134700912214048) (lf 119311307530437) (lf 119311307530437)) (node (lf 1728691) (lf 7674566191972782178324) (lf 1728691) (lf 1728691))) (node (node (lf 47832446984211) (lf 774704900767809564) (lf 47832446984211) (lf 47832446984211)) (node (lf 69823216705567) (lf 102261292744758) (lf 69823216705567) (lf 69823216705567)) (node (lf 1558297154224275482) (lf 1103509465611436106) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3227913) (lf 828752501456273430) (lf 3227913) (lf 3227913))) (node (node (lf 4228128799) (lf 442408) (lf 4228128799) (lf 4228128799)) (node (lf 15637995717) (lf 8855392024062220468288) (lf 15637995717) (lf 15637995717)) (node (lf 53332287299617) (lf 6272631650169745866760) (lf 53332287299617) (lf 53332287299617)) (node (lf 3227975) (lf 7674584212968361459744) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13221666949) (lf 3416479) (lf 7969930279830390702118) (lf 13221666949)) (node (lf 95668720124038) (lf 864785690750533676) (lf 95668720124038) (lf 95668720124038)) (node (lf 62128917192783) (lf 1144050653250650212) (lf 62128917192783) (lf 62128917192783)) (node (lf 15839543498) (lf 6125039685380314759180) (lf 15839543498) (lf 15839543498))) (node (node (lf 2214731789) (lf 1138788) (lf 2214731789) (lf 2214731789)) (node (lf 62126769446957) (lf 117661435084876) (lf 62126769446957) (lf 62126769446957)) (node (lf 52232641372183) (lf 1103475378334548006) (lf 52232641372183) (lf 52232641372183)) (node (lf 16712130791) (lf 7453232284685629177876) (lf 16712130791) (lf 16712130791))) (node (node (lf 5972959241) (lf 112160655638556) (lf 5972959241) (lf 5972959241)) (node (lf 1581121) (lf 1117004865827602486) (lf 1581121) (lf 1581121)) (node (lf 14832853149) (lf 7231754255613330292744) (lf 14832853149) (lf 14832853149)) (node (lf 3227927) (lf 882787994900496406) (lf 3227927) (lf 3227927))) (node (node (lf 14966579351) (lf 117653515976744) (lf 14966579351) (lf 14966579351)) (node (lf 15638077577) (lf 9372062987713613070400) (lf 15638077577) (lf 15638077577)) (node (lf 1013431976714764448) (lf 7969759126551875895304) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3342673) (lf 855785095008075808) (lf 3342673) (lf 3342673)))) (node (node (node (lf 106507) (lf 94567060045864) (lf 999907975236206640) (lf 106507)) (node (lf 10920940888539839889416) (lf 9371864818334892130348) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 132506252353741) (lf 1103490769484300296) (lf 132506252353741) (lf 132506252353741)) (node (lf 13503584177088541343790) (lf 936825693676109836) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 1543675923) (lf 123154362794038) (lf 1543675923) (lf 1543675923)) (node (lf 11437512784544503578662) (lf 119861129461846) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 135804116066455) (lf 134701583810602) (lf 135804116066455) (lf 135804116066455)) (node (lf 1121531563521802424) (lf 101165002768404) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 6862900449933387776138) (lf 8486340029205837201436) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 15235326147) (lf 1117024657037197366) (lf 15235326147) (lf 15235326147)) (node (lf 69825498701855) (lf 8559955857719852957704) (lf 69825498701855) (lf 69825498701855)) (node (lf 3211559) (lf 7453367393773962166294) (lf 3211559) (lf 3211559))) (node (node (lf 106113677893777) (lf 954868679756480552) (lf 106113677893777) (lf 106113677893777)) (node (lf 14698504387) (lf 1008922871475208276) (lf 14698504387) (lf 14698504387)) (node (lf 55531981545509) (lf 7969849198544423469064) (lf 55531981545509) (lf 55531981545509)) (node (lf 3244383) (lf 7010510435711887654948) (lf 3244383) (lf 3244383)))))) (node (node (node (node (node (lf 548869) (lf 3375457) (lf 7969759141945038684196) (lf 548869)) (node (lf 1008894837821505680) (lf 1144019866924613672) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 42336231399437) (lf 1117009263874310228) (lf 42336231399437) (lf 42336231399437)) (node (lf 1603338648727093284) (lf 8191246156226359771144) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 1269899) (lf 3624206347) (lf 891817192172601406) (lf 1269899)) (node (lf 11745468587) (lf 8265105209906579554348) (lf 11745468587) (lf 11745468587)) (node (lf 16174948497) (lf 134699302109192) (lf 16174948497) (lf 16174948497)) (node (lf 62129856913457) (lf 936849886958714892) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10403094675) (lf 139647037456438) (lf 10403094675) (lf 10403094675)) (node (lf 16644571321) (lf 136353804124246) (lf 16644571321) (lf 16644571321)) (node (lf 9076798002144061472918) (lf 134704133701680) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1941725) (lf 7969885233938512265236) (lf 1941725) (lf 1941725))) (node (node (lf 18143888236565) (lf 9371810766343270563868) (lf 18143888236565) (lf 18143888236565)) (node (lf 55531042021443) (lf 8043645209526441345082) (lf 55531042021443) (lf 55531042021443)) (node (lf 105785658223678075989245982) (lf 6124994647185017716744) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3408169) (lf 7674755344256643710998) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1597575) (lf 3309929) (lf 7969930278730879074340) (lf 1597575)) (node (lf 12013887651) (lf 1035947767908483112) (lf 12013887651) (lf 12013887651)) (node (lf 121509793800333) (lf 8855473100950141190230) (lf 121509793800333) (lf 121509793800333)) (node (lf 1108013067185963206) (lf 7231790286609372577804) (lf 1108013067185963206) (lf 1108013067185963206))) (node (node (lf 112711552966797) (lf 11543085067) (lf 1044946176573243466) (lf 112711552966797)) (node (lf 95119232770189) (lf 819254) (lf 95119232770189) (lf 95119232770189)) (node (lf 14430134419) (lf 1103509461987557396) (lf 14430134419) (lf 14430134419)) (node (lf 679987) (lf 6125012668180596998164) (lf 679987) (lf 679987))) (node (node (lf 954848892909928580) (lf 1035951068658057312) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 483373) (lf 17046683748) (lf 483373) (lf 483373)) (node (lf 15101272279) (lf 1103509464806129726) (lf 15101272279) (lf 15101272279)) (node (lf 3252619) (lf 6125039690877872898070) (lf 3252619) (lf 3252619))) (node (node (lf 88521223348365) (lf 9371981903129110954012) (lf 88521223348365) (lf 88521223348365)) (node (lf 12027736550504384708614) (lf 1116994970223149114) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 140202699579551) (lf 6125039683181291503624) (lf 140202699579551) (lf 140202699579551)) (node (lf 3522871) (lf 738675004505620506) (lf 3522871) (lf 3522871)))) (node (node (node (lf 2483200005) (lf 3424627) (lf 972878685722574886) (lf 2483200005)) (node (lf 1368103) (lf 112161729380396) (lf 1368103) (lf 1368103)) (node (lf 6375989319) (lf 1117015860944076896) (lf 6375989319) (lf 6375989319)) (node (lf 66528037642281) (lf 7969669056758351577100) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1302667) (lf 14228185172) (lf 8191327255104513048646) (lf 1302667)) (node (lf 7449468971) (lf 112163071557696) (lf 7449468971) (lf 7449468971)) (node (lf 9003002018649834406084) (lf 1103473179177041956) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8523817079) (lf 738671705970737172) (lf 8523817079) (lf 8523817079))) (node (node (lf 117658348609670) (lf 85768618180636) (lf 117658348609670) (lf 117658348609670)) (node (lf 106115691405471) (lf 963875879145439286) (lf 106115691405471) (lf 106115691405471)) (node (lf 122610245066955) (lf 1103509466550960216) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244301) (lf 747680004737122326) (lf 3244301) (lf 3244301))) (node (node (lf 4228112407) (lf 14362001448) (lf 4228112407) (lf 4228112407)) (node (lf 15638143175) (lf 981890278594658368) (lf 15638143175) (lf 15638143175)) (node (lf 1585320401054597152) (lf 7453223270889304653832) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3195211) (lf 828753601639006240) (lf 3195211) (lf 3195211)))) (node (node (node (lf 319495) (lf 3473791) (lf 8560289140584953397286) (lf 319495)) (node (lf 26940786663461) (lf 8486340038001930223660) (lf 26940786663461) (lf 26940786663461)) (node (lf 12396644407632502292496) (lf 1103458883646619656) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1974509) (lf 7453205258689818394636) (lf 1974509) (lf 1974509))) (node (node (lf 5435957257) (lf 16107266160) (lf 5435957257) (lf 5435957257)) (node (lf 91882494649641645491191824) (lf 131955086458956) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 122610110881991) (lf 1103490771497566246) (lf 122610110881991) (lf 122610110881991)) (node (lf 1144050661371723990) (lf 7969759133148945661972) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 50029725442067) (lf 10469802012) (lf 50029725442067) (lf 50029725442067)) (node (lf 12953567416) (lf 1144031961552699446) (lf 12953567416) (lf 12953567416)) (node (lf 14832803997) (lf 5682263782215928414216) (lf 14832803997) (lf 14832803997)) (node (lf 3162395) (lf 1044917583901753366) (lf 3162395) (lf 3162395))) (node (node (lf 4362346525) (lf 136347495350312) (lf 4362346525) (lf 4362346525)) (node (lf 1044953874094915720) (lf 9150539935839179931724) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 6913040483) (lf 999873890375565320) (lf 6913040483) (lf 6913040483)) (node (lf 3490133) (lf 999900283084193824) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 286739) (lf 3490145) (lf 936838887815643172) (lf 286739)) (node (lf 1008911880453062800) (lf 963886874261880872) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1495237412451287052) (lf 981902373222563926) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 57731273252903) (lf 8560262102494514708488) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 42334217805837) (lf 116557561364520) (lf 104465953570878) (lf 42334217805837)) (node (lf 12550791339) (lf 9150548925446248644652) (lf 12550791339) (lf 12550791339)) (node (lf 5839167571) (lf 134699570036748) (lf 5839167571) (lf 5839167571)) (node (lf 1657386792662138928) (lf 5903633724897170210836) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 12013723795) (lf 981890277923356679) (lf 12013723795) (lf 12013723795)) (node (lf 16644571321) (lf 126458467762266) (lf 16644571321) (lf 16644571321)) (node (lf 66526426882133) (lf 16442572848) (lf 66526426882133) (lf 66526426882133)) (node (lf 1720444884563640414) (lf 7969930269934786052116) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1946378261) (lf 8265096193911231774748) (lf 1946378261) (lf 1946378261)) (node (lf 11953868503918561476612) (lf 9150449853951027707962) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 123710025195679) (lf 7010438362724686807048) (lf 123710025195679) (lf 123710025195679)) (node (lf 3195179) (lf 8191327228716233981974) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1335443) (lf 3260783) (lf 972867686848200740) (lf 1335443)) (node (lf 55528088969251) (lf 131948912345128) (lf 55528088969251) (lf 55528088969251)) (node (lf 8707800064226900869260) (lf 9372062999808240975958) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1108013067185733798) (lf 7969660049559096819724) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 7527046286980976582794) (lf 1105974) (lf 114361558220880) (lf 7527046286980976582794)) (node (lf 95119165653132) (lf 17046683702) (lf 95119165653132) (lf 95119165653132)) (node (lf 1744981) (lf 134700241125398) (lf 1744981) (lf 1744981)) (node (lf 2007251) (lf 7674539170375017906196) (lf 2007251) (lf 2007251))) (node (node (lf 116558702747780) (lf 136348770959460) (lf 116558702747780) (lf 116558702747780)) (node (lf 368669) (lf 136355548954736) (lf 368669) (lf 368669)) (node (lf 136904298930389) (lf 134703328641092) (lf 136904298930389) (lf 136904298930389)) (node (lf 3449251) (lf 7674566193072293806102) (lf 3449251) (lf 3449251))) (node (node (lf 990879889489084564) (lf 954857684640038952) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 14430101703) (lf 7822338327135587500096) (lf 14430101703) (lf 14430101703)) (node (lf 9371954918371161129118) (lf 7305631303900850290696) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3522881) (lf 101165404913690) (lf 3522881) (lf 3522881)))) (node (node (node (lf 10000343173) (lf 3424633) (lf 7969849215037097885734) (lf 10000343173)) (node (lf 56628540137507) (lf 123156845821996) (lf 56628540137507) (lf 56628540137507)) (node (lf 14027448519) (lf 9372026976508780085344) (lf 14027448519) (lf 14027448519)) (node (lf 136905372803303) (lf 6125012663782550487052) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1695879) (lf 14362001419) (lf 8560289163674697580624) (lf 1695879)) (node (lf 11745452199) (lf 123158187999296) (lf 11745452199) (lf 11745452199)) (node (lf 9003002018649834291348) (lf 1103486373316771876) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 8523800679) (lf 7674584206371291693076) (lf 8523800679) (lf 8523800679))) (node (node (lf 5972877333) (lf 7822194192156302082076) (lf 5972877333) (lf 5972877333)) (node (lf 140200551866543) (lf 1035933474257109046) (lf 140200551866543) (lf 140200551866543)) (node (lf 999920078253867162) (lf 5460866824533992112136) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3211535) (lf 7674593214670058078230) (lf 3211535) (lf 3211535))) (node (node (lf 10805829783) (lf 15435874344) (lf 10805829783) (lf 10805829783)) (node (lf 15638077637) (lf 8855446067257749012544) (lf 15638077637) (lf 15638077637)) (node (lf 123710025179297) (lf 747672308155727880) (lf 123710025179297) (lf 123710025179297)) (node (lf 3391821) (lf 8191102054232423186464) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1368199) (lf 9060139019) (lf 107764488110128) (lf 1368199)) (node (lf 57727649128487) (lf 8043645201829859950636) (lf 57727649128487) (lf 57727649128487)) (node (lf 14027448525) (lf 1103469878763061256) (lf 14027448525) (lf 14027448525)) (node (lf 16175177901) (lf 7969732107153134878732) (lf 16175177901) (lf 16175177901))) (node (node (lf 9731940489) (lf 16644137080) (lf 9731940489) (lf 9731940489)) (node (lf 3691405331) (lf 119860995244116) (lf 3691405331) (lf 3691405331)) (node (lf 119311441649815) (lf 1103509463195516966) (lf 119311441649815) (lf 119311441649815)) (node (lf 206716307161176) (lf 855785094202769428) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 85232590957989897410068490) (lf 139648446742556) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1597507) (lf 123152013983798) (lf 1597507) (lf 1597507)) (node (lf 53332690034775) (lf 666607514862911496) (lf 53332690034775) (lf 53332690034775)) (node (lf 3440925) (lf 936849887629803542) (lf 3440925) (lf 3440925))) (node (node (lf 6509830161) (lf 954865381221548072) (lf 6509830161) (lf 6509830161)) (node (lf 99739700883462732043010058) (lf 1144026463994675276) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 6913024035) (lf 891813890416492552) (lf 6913024035) (lf 6913024035)) (node (lf 3424599) (lf 8560226086891635212320) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1106053) (lf 3424613) (lf 891813892295540772) (lf 1106053)) (node (lf 2886000675) (lf 1117009263874179112) (lf 2886000675) (lf 2886000675)) (node (lf 121509793849541) (lf 1008923970986836054) (lf 121509793849541) (lf 121509793849541)) (node (lf 108203214782563847118569510) (lf 5682263784414951669772) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 81000834017453136398098442) (lf 126452897726504) (lf 1044942878038360132) (lf 81000834017453136398098442)) (node (lf 26941055131685) (lf 9372026947921477763116) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107619411) (lf 134699570544652) (lf 6107619411) (lf 6107619411)) (node (lf 16175169744) (lf 828744804740546580) (lf 16175169744) (lf 16175169744))) (node (node (lf 7748434236364146507923) (lf 963886877550231636) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015911276699) (lf 15033204832) (lf 105015911276699) (lf 105015911276699)) (node (lf 8120901719) (lf 134704134553680) (lf 8120901719) (lf 8120901719)) (node (lf 17114775774) (lf 8560289130689348747284) (lf 17114775774) (lf 17114775774))) (node (node (lf 2214830093) (lf 1008892085149630492) (lf 2214830093) (lf 2214830093)) (node (lf 14295802051) (lf 8486421110491804434490) (lf 14295802051) (lf 14295802051)) (node (lf 140202833862863) (lf 8191029983444245594120) (lf 140202833862863) (lf 140202833862863)) (node (lf 3178801) (lf 6051252716781923729434) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1089541) (lf 3375473) (lf 891803990382477350) (lf 1089541)) (node (lf 88255274378863047984037892) (lf 1117019159478976552) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1695823) (lf 9150593986731289870426) (lf 1695823) (lf 1695823)) (node (lf 66527500755045) (lf 6051207673089068548108) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 647199) (lf 12482723851) (lf 1044957171689521246) (lf 647199)) (node (lf 129753983254668) (lf 117660227125306) (lf 129753983254668) (lf 129753983254668)) (node (lf 1531272257522515988) (lf 1103509462390210586) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2023603) (lf 828750302298767380) (lf 2023603) (lf 2023603))) (node (node (lf 3691241495) (lf 1117024658312331376) (lf 3691241495) (lf 3691241495)) (node (lf 69823350956091) (lf 963872580610506806) (lf 69823350956091) (lf 69823350956091)) (node (lf 1794139) (lf 1103509465343000646) (lf 1794139) (lf 1794139)) (node (lf 3383707) (lf 6125057705276382412822) (lf 3383707) (lf 3383707))) (node (node (lf 1302559) (lf 1035922479140667432) (lf 1302559) (lf 1302559)) (node (lf 8486466157489704943750) (lf 8855355995265201438784) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 53332690018385) (lf 8191075019440519381000) (lf 53332690018385) (lf 53332690018385)) (node (lf 3227973) (lf 6125057710773940551712) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11074117765) (lf 3539321) (lf 7969885243834116915238) (lf 11074117765)) (node (lf 88859811120682653817520134) (lf 136350985551916) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14966972615) (lf 1144040757645852772) (lf 14966972615) (lf 14966972615)) (node (lf 136355549880550) (lf 7674539165976971395084) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 7600842271574581133446) (lf 15033491552) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 62126769446959) (lf 136352327729216) (lf 62126769446959) (lf 62126769446959)) (node (lf 65426915254343) (lf 1103500666968145956) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986798647) (lf 828753600833699860) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214764553) (lf 10469425180) (lf 2214764553) (lf 2214764553)) (node (lf 1144019871287689374) (lf 981896874993221686) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 15101305051) (lf 6124949611188743929864) (lf 15101305051) (lf 15101305051)) (node (lf 3326223) (lf 765694403246637078) (lf 3326223) (lf 3326223))) (node (node (lf 12819095707) (lf 102258474139688) (lf 12819095707) (lf 12819095707)) (node (lf 15637979273) (lf 8855473088855513284672) (lf 15637979273) (lf 15637979273)) (node (lf 123709890896033) (lf 8191102041038283653128) (lf 123709890896033) (lf 123709890896033)) (node (lf 3244369) (lf 936836688792387616) (lf 3244369) (lf 3244369)))) (node (node (node (lf 9731907717) (lf 10470121500) (lf 127555697705008) (lf 9731907717)) (node (lf 57727112224777) (lf 8043699245025388494892) (lf 57727112224777) (lf 57727112224777)) (node (lf 15101206733) (lf 134702523547656) (lf 15101206733) (lf 15101206733)) (node (lf 69826438291503) (lf 8560036924712169029644) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14026940553) (lf 112155286749195) (lf 14026940553) (lf 14026940553)) (node (lf 34638307680295) (lf 131955623329876) (lf 34638307680295) (lf 34638307680295)) (node (lf 135804653068487) (lf 1103490771766001706) (lf 135804653068487) (lf 135804653068487)) (node (lf 136904835801273) (lf 972878684514615316) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 120407060603027) (lf 7822257242551085383708) (lf 120407060603027) (lf 120407060603027)) (node (lf 13356277955) (lf 139646433263670) (lf 13356277955) (lf 13356277955)) (node (lf 69825498701911) (lf 7674512142180183867400) (lf 69825498701911) (lf 69825498701911)) (node (lf 3195173) (lf 101165136986134) (lf 3195173) (lf 3195173))) (node (node (lf 106113677910173) (lf 1080966172666970152) (lf 106113677910173) (lf 106113677910173)) (node (lf 13758980291) (lf 8855401042256591503444) (lf 13758980291) (lf 13758980291)) (node (lf 1859779) (lf 999900281473581064) (lf 1859779) (lf 1859779)) (node (lf 3440987) (lf 6272640672762163413028) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1597573) (lf 3359079) (lf 1044936279626416164) (lf 1597573)) (node (lf 15235063971) (lf 117654455762984) (lf 15235063971) (lf 15235063971)) (node (lf 130305886871693) (lf 1035945568885309526) (lf 130305886871693) (lf 130305886871693)) (node (lf 135805324288167) (lf 6272559594774731063308) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 112711552868493) (lf 136348502523944) (lf 1044943977549987910) (lf 112711552868493)) (node (lf 3288703013) (lf 14227767350) (lf 3288703013) (lf 3288703013)) (node (lf 14295916739) (lf 134702523645972) (lf 14295916739) (lf 14295916739)) (node (lf 974931) (lf 7969669061156398088212) (lf 974931) (lf 974931))) (node (node (lf 10182981046450943836164) (lf 1117010364392734806) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 104466155454618) (lf 139653010145376) (lf 104466155454618) (lf 104466155454618)) (node (lf 8120967257) (lf 16443179118) (lf 8120967257) (lf 8120967257)) (node (lf 3162371) (lf 7969687076654419230742) (lf 3162371) (lf 3162371))) (node (node (lf 88521223397517) (lf 1035913683048103964) (lf 88521223397517) (lf 88521223397517)) (node (lf 954875284410613892) (lf 8486484160886587736122) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 122610245099679) (lf 6125012661583527231496) (lf 122610245099679) (lf 122610245099679)) (node (lf 3359031) (lf 7674566195271317061658) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630585349) (lf 3482023) (lf 882806693175001126) (lf 4630585349)) (node (lf 94569074278532) (lf 1144050653250650152) (lf 94569074278532) (lf 94569074278532)) (node (lf 7449747535) (lf 9371981937213971415130) (lf 7449747535) (lf 7449747535)) (node (lf 66527500754985) (lf 828744804203675660) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1187975) (lf 12885426187) (lf 8560262132181328658494) (lf 1187975)) (node (lf 4228259887) (lf 126456320278586) (lf 4228259887) (lf 4228259887)) (node (lf 121510330785989) (lf 134702523744288) (lf 121510330785989) (lf 121510330785989)) (node (lf 1108019663920054450) (lf 7969714097152671875092) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 84023517546408279781031942) (lf 10469310492) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 69823216672815) (lf 1035930175722176566) (lf 69823216672815) (lf 69823216672815)) (node (lf 1558297154224209946) (lf 1103500669920936016) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3293449) (lf 7231862349700968775702) (lf 3293449) (lf 3293449))) (node (node (lf 6375612447) (lf 12482723880) (lf 6375612447) (lf 6375612447)) (node (lf 13356277897) (lf 9371900858127027437632) (lf 13356277897) (lf 13356277897)) (node (lf 1585320401457315920) (lf 738665108900970504) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3260743) (lf 7969732118148251156512) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13221798021) (lf 3359103) (lf 8560226090190170095654) (lf 13221798021)) (node (lf 1035923583015338118) (lf 918828887084285996) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 62128917192781) (lf 9150666050922397696102) (lf 62128917192781) (lf 62128917192781)) (node (lf 15839543466) (lf 720652909414711308) (lf 15839543466) (lf 15839543466))) (node (node (lf 3288473613) (lf 15436144742) (lf 3288473613) (lf 3288473613)) (node (lf 62126769446953) (lf 119860458373196) (lf 62126769446953) (lf 62126769446953)) (node (lf 103367511432038939215151126) (lf 134701314867238) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130775) (lf 7674593213570546450452) (lf 16712130775) (lf 16712130775))) (node (node (lf 1261056276323024916) (lf 116558702215196) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 35738356162593) (lf 1144026463994478646) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101305045) (lf 7453115184498247565320) (lf 15101305045) (lf 15101305045)) (node (lf 3277079) (lf 891795194289455126) (lf 3277079) (lf 3277079))) (node (node (lf 14966841503) (lf 123151745204264) (lf 14966841503) (lf 14966841503)) (node (lf 15638143113) (lf 7896161338824648720460) (lf 15638143113) (lf 15638143113)) (node (lf 1013431976714698912) (lf 101164196954120) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3375445) (lf 882806692772347936) (lf 3375445) (lf 3375445)))) (node (node (node (lf 221195) (lf 1105960) (lf 972891874627551280) (lf 221195)) (node (lf 90067113590792198824411146) (lf 7896161321232462676012) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 123709085556881) (lf 1103496267042521096) (lf 123709085556881) (lf 123709085556881)) (node (lf 110621361578709332299202606) (lf 972854491231944716) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1812111379) (lf 9060515894) (lf 1812111379) (lf 1812111379)) (node (lf 11437512784544503578646) (lf 123159664394326) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9076798002144061571270) (lf 16443179056) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9187586568371679461560) (lf 7969849205141493235732) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 8043492070650799079562) (lf 9150422815860589019164) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 13624729795) (lf 1144046255204073526) (lf 13624729795) (lf 13624729795)) (node (lf 69825364451415) (lf 666607519023661064) (lf 69825364451415) (lf 69825364451415)) (node (lf 3227943) (lf 7674728322658879438870) (lf 3227943) (lf 3227943))) (node (node (lf 123705863938193) (lf 963875879145439272) (lf 123705863938193) (lf 123705863938193)) (node (lf 8043708269824413548682) (lf 8486511196778003169364) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 57731139018789) (lf 7453367386077380771848) (lf 57731139018789) (lf 57731139018789)) (node (lf 3277151) (lf 7305658340891777351716) (lf 3277151) (lf 3277151)))))))
set_option maxRecDepth 524288 in
private def p34840 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13403691988f1f46b43c7523d8ce210aa88cc5d1223148ee0e985cf040d0ede03883b6a473130c09752378cd60aca3d5c8030f551f363d687cc8ecf21643b3478380fa037c150804301211ca600a87290f0548d6018839ea46701bc918c1cf028148be019839e8ea70ecc28240bb8ea602ea916c04d00d64662915c051222548a629385e2a44f114406b4079804a007403c477b8ef60252912c4830bc546068c08140a44701b40a1918180364602910c68908d1487e1ae820ca43b1ee439c519180c6464290dc84510411d3e05d87c70e9d48661ba83f2a34f469c05d52178f761f1e42d87c68e9b018c05d874d10b21ce403a8005048948563868586a4271944316520f838601fc907521188a216ca907c10105f21d72906c47b01ad482e01c8094a32309b417491232321482621c806306ea0e92903c0630749481605d874d10b21f4c23447578eae02ea901c5bb2209480639e87d68e4f018c39351ff8e560ea28fec74d017547ee05d874d10b21ce403a4245848a0952422c85d108a1aa24ebc33713ad47e63e98466a3ef1cf43cd51f586be0ba28f9c5bb08d5469e8d38258a337005405d919b0e451e464018790a3e301b40ee84eb02851ede42487b6a3df086c15947c38f5a1f0a8f6c1a722511dee3bd80baa3d7015c15391e9843608ea8f3c74f0175467618a80bb233a05aa882c0bb08d644143a651e58dd20c2a8f1c1052391478639e8746a3bf125c2b7853ca3bb15bc6244789892212d213fc08104fd09ee8e9827b0f12214a8edc06b009e46028ecc7dd0f5a1d2a394c8030e511e2641f8788a3af030406591aaa2e7124428e91728e671ccc3f351d5a26a170a8e9c6c70dd91fd642e87f4a243170c89a86ee909f214442747558eaa02ea3f8c7f1102221a23f0c85d0fc11e363c6912105c54746100836aa39f1b442bb8712a39b075c1ad51cb8c6e43c28c5c0f12315217e430885f22d11cb6077872c94d30ca453451c980da076c0a051c790b21e328e2c1df01ad470e1ae82e88eff21243bf473d90921cf23aec06501761d7409f51c181f2176410651bf81a60d6a8dec78f235a0b923a2c85b0e8946ee8718812a32b1aa48ca8812a367216c3c751a7a34e1dfa8d2c20106d91ef603391b28ef71d3442c87428e5b021402680a88e571f0c05d872d0ead1c863bd87830e421cac39c87c123491d463a880ba8e4f02ec3a687510e421c9c39c87bd234b469403a51b981760e943a891b790921ef28dac78310061f028d9c21704a90b9e17380baa363024417191af8e8a46b642d8798a357013c03c51a98116113406b475d8eba469e424875085cf1d54173879d8e561e728d2c0070749462e04281a723151d6e42c875aa3470b4c12ec06f04b91dae418876aa32f465c3bd51a190b21dea3b4c85b0ed11ee642c87b8a33f02ec8cec7692337216c3a74181810e06028ccc0ef00f11e0608281408ebf1d7c4188780a32f216439c519590c2210a8c9c72b0f0509163c180bb0e561d5211ec23d003a09120c1c0870305464610b8252830704340c1518f85c6463605d879710b21d328c5c0550151462606080c306b5461e03782d30432097241ec8670d1e1cc6398883ca30b43943755183803e00cc11d518181ea01e28bfc087030545f622b85b2a1cf1b1c87343578ca618a21aac35701a20d523d3c6c30732159426347358e6a1e9a8bdc32912a145e611182250d7d45262b49148a2ef09347a851758d8214c432986f8a2e712dc8b8c7e70dde1cce3998854a2df458439bc73710bd45b60f485c2a2d7027421a51698d8e1c4a39bc73710961bba8b3c0d50b6145463609150a2cb1b1c37751638b86123c40587e3096d458636987128f3f21843cf515f8fc22174404515d892212da8adc55b0e1145662479146a2af04ec17f47e390a21f8a8aac6db0e311d8e3998762a2a7016c11f51518c9e1be28a7c6c10caa1be28a6c2010bc51cbe39787a305fd211e29e86a90fee2144423514b8fbe1fae43087eaa29307f404e81b0a28f1b6428a91458276137a8a1c6ad21e945061688292a27f0e3c00a87b310b21c7a89ec6690ab60fe4215513b8e1e1a3442f8861106d44e637591378b7e44d64278851101544ce369833905f944c624784b4a25f087410d8322a25b0d2418f512b89f213cc08b450786fe141a894c1050249449e092802f0481449617291238ef6448642c87968c330314069820689f7186430e86be8293077427d8148a23f087410f86bea23b1b6c36f85a8a23701c437c86dd0dbe0eda88cc451222d3c267898ea109b23c2288bc1d30b55445607a81cf040d444e07a911180d601e2887c105024d44362b08434841f02fc065820a8413083c06082088e0314cc380510b8ce21c22884c6c10e01441e36086db0df9441642c87d28a0f022c22983fe8a03141c35a8500a207175c38451018b921c2287ec1d3040e172c38445ad81160de487e45a98b5a034c2d450ff83a6174422885aea1fb104422683fea1f71b3428f86eea1f319c487bc6af21eb15a438450f384420a4a878c6ed0c0643be426881590ba2052876c67121d7158438450e988e6121406b50e78dda1c44872c84b21c7218442f50e18d96145c37750df822a05fa86ec6cd0ddd2ef65de832b1505436e24f84a10069099611082cf04c943662b790d7892e14ea86ac24d04f5) (ReplayFast.packedGroup 6 0x7540868142a67f075c18c82d106a54cf618c9140a67706a4930516f867645ba99cc569014e06d299bd3372672274c3218b24a673191c32089cca66f2cbc4e8864516454cd699685770fbe438c387533388be44ea998c24d2079458e2869162a65f179c301532d891e143425b532b8c2a207e40f8812a653205430153278aee473c2e19325901e21a2991c7e310c94c862af84c6a63f128c2a7412f820e05f2094c12f003604a298ec56324d14c6e24e87a6a6330b441ac5317893a131a98ac6670e114c4e079848aa62319ac384530f81e602b2986c5730b854c2e2ac849d09914c263f088150c021a8c25a53078712103a982c49d09994c0e0bc81b2a603126c26552ff8936132297ec28b06454bee3588708a5f308041b452e98ab64ba297bc55d25e54bd640485bea5e705e42a752f18eee1f52977c1f10b8d4bb622d85bea5d707fc0fc80d6a5d30fe42a652e78a5a176a972c28b0cbd4b8e145831c8ff31f443fc440d88be1032970c1e106d54b7e38a831ea5bb477c96dc7f725b3213c37752d7892215028e6c2d10632473296ac0670f8246dc8c9875100160952969c08501e2035a968c01b0475486e2ad85529f6b486c30a4f7b80b202aa790c05b04813c7678e81c11ef53c767908f1d03923ed2790c1c70386072c790528981f24a227bdc1c503863dea967c7450f7539f607380db01ca39f2966c3a52597487403a454988ae073427990df0a9207fc2d552c983a603e4913475b8eb61d0a963c03f01ca09e403a52c58be21972961c56303694b0602680aaa57f043491852bd810e165c2c680d7004605fa2cdc59b0946153295dc6710865437e2a490dea5731a14305867aa56f1b8c38c52b583aa0502959c39f07a6156426451bd81c2011420480948eb305f40c081150a9908e614b82152379047e3ac8779002a08e408f45d38ba61c22958c03d00e949162fc9244a55f1594956c6c30e114aae04281b2a553159c38452a7a45a06b28cec081058a4672952d19704a94a8e248853aa36b46d412b52a188ae0eda94fc43d10214a7603681db01ad4a6e2e8820ca5331b8c2c9871aa52f1d043ee846aa52b07740a052938e6a0bfa948c6690cc54a3e8e4928d80364442945c6670cc14a262e8820aa50f077c1a9416b862a0b143b391c702d6003c14152858cda1c220b5c315038605aa941c34701ad4a06291849b0f4d49fe2de8466a4fb0dc41d1527b8cd60ad293cc67b24ef1eb43c25275820a050a939c013074949c615e860d0d0e19ea11cc387047146d68da83a8a4df17c4316526d8812024a935c565099149a63608708a24b0af43068687224a09523bec2550efa1e143bb87c3100a0e4c1d3850f0c95499e0c2812ca4cb1ffc33e526386ee0eda930c2ad0e11497e88f8242a4bb1cf403a525b80a2444292cc60f24af0dc41d25255889e0eda929c363060949463718716a49f19ac158524d8bce43c2925c4830d3548fe23c869aa37b0aec8de8280a44319a4384521981e61084056478d81020a5c10a878ca42b03e4103437d83521c221bdc37d06f61afa907c057055a10a4056520b838a2042903c6e30b261c5a8fec04f222147d640785bea3e70af413391aaa36304ac2b381b0a357037c02182a1224d469e14a91aca32309648da83a48f1b0aec3c6512780fa46c23bdc07d0ef509160338244a237019c8d3486181da488242ec2bd23211c86034872090b7039c2334859887a47ca428c2bf23e9212604192189087112c90a483f8592483a41ac6c1223520ce02d9126906310ec903482b80fa482a0a4c06d02911c06360870080eb018c03a416b80fe05aa129c06704a5025603e809485030204140416d80fe05b20b7c07f02dd0e9e03483a6874b01a41d2409180fa02421f8c08307e10e8e03483a2875701a41d543a980d20ea212bc06704ad096e033825a84ab019c12a425980ce096209fc065027d0fbe04183ee812701f4049409780fa025a205c45f08150a0e040828287e7020c1f948298d8248fa413c06d2355208e42888228fdf21443f747a390a21e8a3b0c8510ec1205e42888168f9f21743e7479390ba1e4a00ac84900291de642487788eb321243ac481190b247f238fc8590e3d1f1642c882a8f6321643e247af8f621eba3c5c7b10f151d963d88764901f204440747e790221f9a412c83f10491f4641f87d0903320fc40c46a990c21aa240fc861103d1eb63d68834900b1eb441448038f5a20123eec7ad0fb91ffe40188328f6b200c41347a990621ffa3bac8310ee91c8e42d87228eef216c3da472590b61dda354c8430d510cc63d48330802b1c9400a47238e46005238fc71f0029491e0dc9246a2eb1b748ba5141811245021ffc08b07fd02b604280ac84c301bc130425f80de097a131c06f04c50a4e0448292a1e7022487946f98d821be2264c6c3099105060368140828f01b40a340ab810a02aa054c085015102be04280ae828b01b40a2414380da050a267c6c3099d132e36184ca898f1b0c26344cd8d86133237dc6c10df51bfe36086fe8dfb1b0437e50df810e437a0bfc08702fd05f6043817ca2a31b748a8426580de09923c6c78d050149260e7878180da1e02923c07f01fe061c0b552458bee00d2921c6670d3548c60369230a48319c4158523f8a561b7c37c51ad857e03a41af82e2a30301b40e79180a333)) (q (ReplayFast.packedGroup 6 0x9b413490109baf1704038806f00da005c01285011bae365c9378f8f20c250c41348241205549be037806d24de3d4c2e08dd728aa516636e94578ca61be2a2ac51528a723f4493824d112549be2e08dd702aa365e038806d00d638346cb84d91c0d375e2e08dd700da01c4280806f112223ec126891d0dba194c9374dd780da01bc03590611bae05547a954518b82512aa27c91d11f60934448544b819e032c036944b28a20554a278f72a8a3033c06590b1289f1bf49ca944d8db616c2a25c0cf019601ac37e93950db616c46fb54479bea054c6c654438ebe510c6b8806d00d651160a58d8ca88701b43af806b1b551d7e3af815102ae3a5a3afceb7029a3caa09fc25b0ebe04fa6c9cd93029635da6f3c1511fcd36de036806b1b2e512c6db45c18b82033c065852b0a6216c4a2194451bce511c43f4de780da01ac6cb8e131bce09bca18544b829635eaa23d44500da511c1388f929117224c0f8888aa89337dc7b9814d1df1511ea22814d0046005ca18812b04e23c5aa22c06f00da01ac01180171bae3d4c0a6812b1dc5510e37b83d92155427684e8611217147d638991f510d151061338de8a87f15740bc81aea85350a48a34feb85f23faa74ec15102ae3a72a1ac33322a91706a1a86f70a1614c42e0543d9b4e09bc6d4529384e209e47e245c190520c142e088d703c24a4ca1dc34906d54a4e0f088af119a231c45a813b05da1b64247914706d61fcc19992928b8320a42e088c6a2b3236445245c191ae170440587ef115e456446654398aba1c22a1bceed1ade09c476a54358db601bc036806b0df614ac1ec8f6f208a37cca18826d20e550ce038806d00d63dac6f781511fc150c6448813b110950be1368269201150b61369070a857005c0128240a8531fac403514ba296451a8adc67122b5509e00e825ca84b0af412247218e420952a11c55d03695086109941f85960952a0ec0db088614e41b9840707de1f243e6873d0f6e1d2c03a839104660252a0dc12b024a50662b384c6a82f0e9405c8254a82b119c92ed25d0fad009e00f8027005a00cc86d84caa82710e420183ef071e1edc3e454118be21992a07cfdb04da3f42a06c0d3018a0832a05c5f10c4d50261bc83fea80f0b0406f8750a80b45e412e47cb87e219ec3ff87caa80714e40b754018382040409f53ff8a96141a805d00b0cf54ff6101847f0bbd4fee0d892c3020e45fa9fcc967023a2bca9fbc873023a231a46cc8d9046621fa9facecd1da213647484847909a2054300416985da05a442353f38dc21c5a92ac3e724aa0faa9f8c5310f4d4fbe2b185dea7db07449a953eb8d8e1baa9f4c6a3096218129f3c1b1035e015405653e587f210ca9f1c5730a754f8633880a7056548d600d9234a7bf205c41d53b3a7524ecc45453dd8bca43c2952d2a500e922e67ad903505f241b2454c8a911714f6e3f584dea7b3022c04486b30cc94f5e08e93b8a7ab08cc3034fb5849a3ed29e9c52b2729391604580870aba1542720d3d31c8a100c72053d3880a101c7bf53d18dba1bea9e7c529272922a619388a8a79b438c38853c58116021433493c4a797199c9d253c98fce12d29e3c08500520064043812b036510c62b48430a78b11dc21853c38a5a131a9d5c08501124eaa9e0c707056521de042808710ed1d4e3728752a733157c29092fea0171ffc3aa50059d66062470d4ffd8676439a7d2c557040d22ce32386ec90ef158c10081b084774e6406480bd003200ac888825d10ee46c41b188b31172220c7fb823b11523e9411988dc9f4b02247d24ff7803200ac12093b29f4b3e947fb83151ffa370c136900a9fef401479c82f91fed4efe28d915c90ef21dc19488b8a77b4ef40aa82f91dc14ef66b981551dfd4eee36c9156a773123c28884b6a76f1b6409d8511023a137c8a584b6a36302140148019010e46c40d64fa5810a02240438e4d1f4a0a647d353b5893a154a9d9c08501120aba9d8c70703614ebe0428019011200ac9d6c24105694eae33782b2a75300640158240a74f0bfc9cf86eca74b022c0448660a7431b349d0472f8e5e21929d1d39f05fd4e8617f86ef273f1cd442b539d8fce215486e539b8ae614f29ccc029018e05029cbc733096d4e5636f86fc9caf064c0c38e569cd70634735539380b202b29c8c22704521afa9c7c08105761d529c6c21904bd4e2e2d880c10915485e22083750756485c1f953898b9e16c29c3c06704261c7a9c2c44506ea18441d553838c220ea29c0c27920954dfe134821304694df62db8584a6f7075c18c817ca6f31b3c38844198ac21064384423f852a08fa9bbc21b05254dd674580411df5217e42f884aa6e7124429e53718c82181c877d0ef0dd94d7e036935ea5e7128c979536fa6a6035c0438322a6db10142018e26a6c74d8c186536b8d1e4da63988852a6c71b7c0e89362a6cf38bc0aa8e14a6cb199433483fea6c708342949361860a1bf29afc0710a011a8607c80f11c590c0e21d92cb07510bee17d86a106054d762028092a6b714e41f7535980b604aa9abc76b0e92024a900d20108d14d568f08090a6a7022416880d6a6a3141c9a7c6690cbd4d36212930ea6971c8c39d534980be090213fc215053a09fa3c7c2bb05c61e3c13f42818576085414b8280a68f112430583a4a35f46bc17253458d120ba29a1c4ef2683) (ReplayFast.packedGroup 6 0x23b43358669054a229c46d88c30f2a08cc3218817265e181c470838922ea23223c9c88111621b34459884d0f260a9603e80810cd6229c46d8233054952c631c8233265d52be31c8233295b09f499788150f0d52ae017801b048152a610c8260a6cb4d9432f54a78d224da437854a581ca1c829b1c36326c5528e1b883a6a94303cc057472190d61c827d0c6e30946167427f4e6b865e295a72cce591cd63e82a4fc55f099145f6279917ca93b16f423552c184260b24129510f81de4b024a8c04f221d25364a689510712253aa4dc49d0a9d461636391850e1d52661b9840307dd51d6191835a9bc7378c1369474a92f11542a585aea92b04348e454938cd217dc1fb865ca92324fc4a4823312cd3e960d08fa502fd523e31386e5028552360ed8358a9170a2c15854898ce61c4443287a310460bf43528614a657179c99786732655441615f80ed0d164412978c409008a038421d837125e249f43dd91b70eee1f5c1c7851b08cd4bc6204804501c2144428a838f25e2119a08fc049023d300e28885150a2e300aa43c07f00d2134c0e2872b24f952168db83a2a9071b24423c5e7108e1bb2a0fc611283d1de62b481b4846f1d1c3bc8236a9031abc35585088e6f1cdc38754538426514aa3fc5370b5551f62a5817e9cb3064c0c38e58913f09b444f547b86560b92a3cc20127ed51de19682e2a8eb09a480654738326037404954718ace4bfaa37c6e50a1151b615080949ccb214c3784427884e3992309c6730c2551ae339833926f13eb636586ee9ceb085c12247bd9f5a062473a42c385861ef2a31c85f23a51e663928798a8bf19bc384545384ce5092a20c6db0df1382670484071ac13e76126889e90f751046ec462f90f607b4489462b8c5e1acc3154e6588521c22729ce531f3a06347324e538326061c7295451884e1c22a21c6c70e1d4b361fc865ca50b19c40538434a06f0dd41f749278dc6249a6f6c5590e1135466a88d691a9e06246b34d519aa2354c0c68d9a9aa3064c0c38d509233052c2e148ff901e170a47ec0cb017e2246106806090df14c4095486b8026001496645c18db61bea22ec56925090e1e2f3860080c301b40359442804b23f4298802528a221ac2e088fd0dee14ac32a865307a6513c446891928a6118c22e8891125a23fc437890104960924036806b00c236346f68139026a0e341c3919a91ff01b4035813b1b192246036806b28623632435c5c1004a514447e86330a160184073945f0ca6513c446848f28a623fc01f889110d6221444a889700ea451c1c3824f0e721fb438f87e102364cb248cd0371135223648c888c91ff123c25a87e50fbe20643f591471202221447f8269265d517e29588fc826704dc099919aa8a323f401286f728a201bc0368023002e3d240a6812b1dad517639c87b907455146037806b1ba1009647e806f00da008c00b852b0a6204ac43f945d004a517c13c94511ea9517e037806d1e8e01bc0a68ed4804b01bc0358017004a37646e78275048236eaa2ec8fd0a5614c443f945d28be09bc43f826b00d6005c01282411b7d517e036806b28a23662a2ec06d04e209b47b394518046005c095945100de01ac772814d1bb15146a188023002e04ac035802504825144a208dcca8a305341348ed291fb21fca2888fd00de005c012824124de40041399038a8ab09b4808545191fa21fc037806b1baa005c012945ca89b512c6c381531b4d512e037806d02aa057479348fd8b82116c038806b11fa0fa4379944a91fb1be4a3188fd0ca651546eb944ea06f240c12689309fff136479b4de39ffe09cc81b4dd78dbe249a479c8f305be240a496c8ff049a24b2448c8af049a237a445c26704d2379243ed1f705c9170643e80cb017e08346eb944d0b8201ac00b80250482517c4488de328a236d444582671bc95146134887e9bc701b403588939e86372c0a88fbe9123513406580bf041a517c00b8025048201b403580231122378c449812b201e35ac0a78d84a01f09b40ad8ec69127513406780cb017e01ac49385ab093a453c3d3848b201e09b46e448919126514428a89271121378e036806b0046005c13482671bc604aca34cd8b029e35ba6f1d44d019e032c05f806b124e16ac24e914f0f4e122c6f1545f802e008ca2f946780de01b40358dd528cb3d440a88fcc90fb375ca2685c100de01b40358023002e009443e94631baa3d441209001029a3b840958927207209cca1854638046005ca2fd45f124e04aca30c06f00da01aca308d8702b63a4aa30c06f00d605540a78d6ca8bf233428a88d6a8b7055479b487d8b82375ca2686f910fa23f4493865328aa513a493c07100da126c28248fd8ca6514447e851b1233246412688f891fb23f41268926a8a3224c28d888ca89b033c06586df289921f6a288dd70b8201b40358017004a21f46ca945b286251766f282670482372aa2dc06d00d6365406780cb00e2008c00b86df0a0a126c251812b0b5e35e40a58db511b30d8c8aa487d8b8201c40368023002e21f47c588d90dbe141424d812b029a3c3a46cc06d1f1650c4136907e90fb51446eb85c100da21f47b1826d10fd21f606780cb10fa20a4a2686f890fb033c06580bf00e201b40118017004a1bcc32a8241091605340a8945b0a0a4a040958ebf1da2081c46c826921f221f2a2dd43124df))) (q (q (ReplayFast.packedGroup 6 0x50a42df56258dc21c62b11c0d309155886adc90d892334ee448c84deac3f147cb0e556b901255aab0ec45f0c8e0b6ca53561b803a00bc09556198fee1f8c3c4556b8aee55aab0bc5772a3d58562b6833329bd584eb01961180b206cab07c4970ade451ab06d4bb16a94c661919319063d582e19994eeac13214c41286148c5b1b9431647b38e3e1ecc1c856078766556a316c3b30c59577e2b686e32b9d150629d95df0a811f463e887e4ac0b1b348b88788a26f44dc3775603835e06cc07880aca73712449cd56018b3a4bcaa44c6d3291157fe524832b159157f622a85b08043021c01095e0a1a3432c7f985bb21a157eeaeb831cabf31b1cafbc6cd0d922dea97ad1df0ade4bd2afac4552add5616ac28a46abbf0594aef55f38d9a1b2c55055f194960cac56555efabda2c542b78b08abdb15dc2b98afcabd7270419589a8abd3147c28b8afeabcf29541958ad4abcb574c18f95e383a206baaf0c31f06420224aeb4a8f8a2a2a3aaefc56d2abd577604380890641576e05e80c7041a46c2aecc0c50b55575e17882f300694aae04392aaabab1bbc36686cb168d557eaaf95ceaba706bc0d980f10419574606a85aaab9f0d2438d47958936159c3ca55cd8ade4bd486c55cb89361e52ae4c1fd06d512f635a84bd0df1571e9b591d2ab8b126c29284c6ab8719cc31d868cab8305942a055bf8aee16faadec57722d956ee3fb87ef228d54d624d9534ab731fbc3fb55498ae65522adbc339239d54d62929534ab37566c56b55b58afe15cc60e55b3ab02294aad8ca59065e25baad7c1f1224156b6822826d1be556ae33692ae982f15fc60b55a98d760c72735ce6b12d9569e11989d4ab4b1b9435f5521aa4245a29e4c66f0d2d206e9e4881aab47123c60a556daace55b28b5c56922d5553eaa786eaab432b4c1958a52aad755ac2df5599ab322b3aacfc38926115676123862cab370cac52b55998656293aacbcacd2b2b0cac526559394b20cac56c55918caa4422ac7c0f10151563635586ad0c4d562e524832f12bd56260a085088fcf1f9c40d5587865e255aac2c32b158d560e2bb870eab030cbc4b4557f865e259a0bdc17b06a2153cabec6b50e35472e2f386c9239555eea5889d2aaf31b24554557784662712abac7e90eca058aab9c13b0fd21d940af557188f21944349556f8db61c5aab6c9490656256aab5c45b0d25311e3648c46aad3143c28c8c16aacf0cb41978a44aacb015c055556381e602aa3f3c7e7097555862268696a7d34fa425a555f8d6e44b2623c6370dd9308e623850d184555761c49130aab71b94313555987c2014c1f455578aba05e4a7d854ea96752cc38d4c0f8922123c6075555863a075c0bf5553814a0acaaa8c41d0e11553e42687f521b155363728630aa97034c1ac51358b8644d437555498aee303a96cc6c725b1551e0838124aa8b08049fd52f58fea4bd2aa1cabb064a2b3aaa0cab9064a2b32a9fc6d306721c42a9ec031003e04aaa9dc3d30bb554e62b09268aa6f0ca44b155358dbe13fa25cc4b92a671f9c40d55318dc218c296dc6c70a324b6ca8c552f92d20cb4569552d8c76547ca78d4f110c954ae1a4871caa531904347552792da0cb456b5525909a1bb2a91c84d0de154861998165063d547e36786730e1d5476a5e868f04ce1852a8dc32d15993bf677e86891de9546624893e2aa2f15fc60c5515863e0ccca315513a6122132a88c0ed2409543e1968964aa1b04748b9550b803e0902a84c1cd06d53e861d98fa0aa0f146425d5505956a0c94564550381a20832a80d1350de153fe1928ac4a9fb217c37754fb8d5e1c22a7cc655247d53de23b85330bb553d64b5832d15a953ce4b7832d15b13be67778efd0e1a3be2a78c84f23a553be3399378a9db073406b54eb92ca0cb456751858c1e4612a74c84d0dd5539e1968966a9cb0c2c1b454e3878618c432b54e195820ca44b554df8db61c6a105c1cd0415537610d8240a9b711eca6cc39b0869535e55d832912c953564af83291569534e75f8f0f0b763c4aa68c6c70d9a2abaa67cabd0652259aa64d4c9299b0cb41928958a9970c1c68c54c992b60ca4558548790e60cb445e541581ce50523e5c4450f954fee2b193faa83b00f4a0e516f8da645ba959c05f256546760e1919ca24f037c893532b8c6a4caaa41c447290d504e31b9482a75b1c0c9d646138d9e184aa07c37328254a4e949940ea80f01f4a03534581da4d1299ac6d126694e2e228938aa6fb10f49be430381ce0c0a95cc44925714af60ec92bca24b09bc89254c7887e218242ec0e510b93e960e68fa4a91719aca45546d808651b2a01c1c528054f962ad93e4a6ff00f49bf538388924e0a936c0e124d94ede24793b6a713074c9c4523f8cda48fa42cc0eb10b121460748850a98b11141f9484988822122421c1cb10854f0e2af93c2a987088c130549988725262a4bc1d9292d53060ec947ca8e70104a3952858ad24a129e2c561278952fe0e78142a97b18d499754bb86724582979c55d25e54ad608692b4a513074c944482b81b620aa6ebc5251bad437e0ec90dea1e70b3c87954b98c221c82a5bc70725cd52d622f85bea9671adc18e53ef8a5a178a472c20127dd220610c825c854b199c47282a50cd6229c16d88808f2b148c26342a5854a199c47247938d6a1be2152c8810f26) (ReplayFast.packedGroup 6 0x144c037806d10be3d4c466813b115d217e038806f1236237c42f86330c55217e45786e910be0c2c439491b8c224612439c06d05f23dca436c13311ae23ac46680250db615dc478425191ae24942bb85731235093e49d8577123d058e47d8577120d04ce36f88eb02661b7c37188d711e222bc28f90fb0a464d7c2b6916882671b7c36288d700da01ac011801702664d7c2b688eb118e146409596c303c2146489041338dbe23ac274850b0dc61b9436f86c50d6e235c06680cb00de22bc46388f111be1bbc42688550fc21d8c407813302c60d6c45a833b10fe0c2c9984163a5e6234c2b995208267008c00b812b11ae231c43680cb017e01bc10393f710e612dca83916d03d2124c2bd85c702be058c75a803f01ce09441278132adf308b4a5e5369a6d21bb2b7bc14d029636e2b7acdd10c2237ba0b0c0e701d605829a5d34b00e95bce295935ea72f4e5c37556f18cde1a52b77c33306cd54762f3886310ca219c40a88230e625472b76d2e5051656a2972c66b25c94b061098729258153de2b094f6a6571b3c995534585824d12b74c6df2dd15bae333865ea577029c95d568d8aba5a32a36c0df28d94f9633493e4a88b155ca2256a38aba5a8a98bc559262d4ef608294be82670194099500f829a4ef2217c269201d10b6217870708590e4e02383710bfe12cc1c953eb8aae4faab74c5290df15b9e29685dcadcb0d9cb71c34d0696035ab70c34b23a15b7e101836aa7d716342ef485f90be4faab6ec57322c15b6e04d82b6adb33dc46fa814d1ded5b5e042808b08655b5635a86b7022d008606380c906b20082b69c0ef0159166e2ae859aa5870804961459bad56154c2cd81d901ad2d4eaeb8b52ab6b1274250917e96a7159c5a98034aa07030ca814c37839a45fa60ac1b50362041c9ac4bddab6a305461b4b8197022f72b68c1d10359586601a81752bc15466b0c9518ad9f147c5f156c9864a290aa22c589263d2a3e5478a928ebf1d7c6d594451ae141ae3869014a023021c0448322a00f022cb644e7f83be0c7a73cce7920d639fc14e90109cf3401c14b82a11cf1401e7378299200d5b3622885b0ad4705dcb51526d808a49b2b65c1d722fd4b4601792d0ad930de401a56c7864e2962b61d6771d7e35e40a88e9eacef36d46ca81571e6136d60a5814d1b6959ce185836c87070e0c1ff54ffa9fe2b62ad1c0c12ced50be169825e975b57f42a94b81975a0cd45c053a3a1163bfe858870d21692feeb3995a317f537f60b9854e96a704840ba95e496871b1c9d1916493f337f477f49eb96862d4a4f4c9e913f20cd450349d793d6275c4ec4b8f971e3704a178ffaad83044435f56b9ad8642aa90cc05924312e3eb6096b893d70ce419d89ea8e6f1b1c39b4b53971e0cec5a94c158aee3052b62d047203609a46fa56c3a15e1c3484456c184e6099c6e8492b860a4422492c92b124a15bc49050c7a18e183c83056bf9bf241dc136904a9fd33fa46fc81511ee95af62b390db006a04842644431814e10c259bc33706722cda6fecdfd1ef15aee845907506be3f926fec14d1bf95ae681a942f1bbd5ade17a837aad6b017409556b395ae0c945614b4386720cdc5a156b18212042c35f56af8cd649a2b56c1d30b615a86b50903504e2377a95dc56925755aae2ae854cad531bdc84956a7813606c2b52d2eb01ae026c9fd56a38956153aafbc6ed23a657dab50c26f04f23742b4fc1df06b15a7656b8b2f05be274aa78d4f128855a6e33590f4a5070d1494156998cd65a5e2b18708ad2b026c159569388ae0fa2615cc0d0a2230aab48c505252a13faaacc3e92ab24442b47c6370c822ca2b46c1790aa55a2e8ed83e2ad13030c0608358ad0715fcb415687abf21baa50dc48f14355a1609d8f70ad07125c8a25681860a1beab3ec5932cfa4a62b3fc349253148a61008563245159f62b18529279e17740ff9362aaef55dc524470f8da21fc4387567b8f8e1f52b3cc6dd0a66515ab3bc0c50b6559d68ca94bc82e30d440b8831eace7124424b8bf8ace30d3c38c447f88fe11c406b566f8ace132248cc91921c159b62898bf48a7b15fc29e566b8da204eca5d87f18fe2137aa90c4910a7b213442587f521c6548429e4919909a212c42a87e10fd6203c48c516990962154871880f22d2170c199966983c25392a7ec6c729f9599e0b292dc9ccb399430152d9a39e4b6443256658a26146453f53dba7b6212ab30c1792cc24bcab31c1f102763caab30c59f26314b7628992dca5ff148c97f55718cda55c2b2fc4790cda10d28ecd1d908cd5976a998788acb71ec43a14e6590323992b2cc5a50e2d595e31b8645145559561198cccaca71b7432786faab73125cadc853ca79b20743c590d4906f4f3441b565181761ea42c0564f860a1702292c52525fd59363298828ab4f569c52c564b8a1a5572b24c5e71089591e36f852b229d59162b395c48dff14ac37f5643829a3d8a609c5730aee304ab20c6d10da62a82a57c24d295d58fe1268614ab7356e426f520d88aa16aa237c46f241958f601984acac7704ec0b053b58ace05e49da5639ac722b429b0c6db26c158e61958a50ac6f0c149e955bb892e15bcadd91deac6b140c28284570b5d58ce02a812aac6303142d852dd8d964b72b17c56d2add58b632382df294d58ae95b85ab0e3958a60888144ac4f)) (q (ReplayFast.packedGroup 6 0x54478f56b78c361afab34c37508820e926c0c15d02a63602b31c1dd028d4636160918d26891e3e10a82970f1d578601980312d6d463e04082bb052e463aad7c1e10abe56baae9c3d10bc556be1e883d50bc555d60288240aac319ac98e4983933207c44c154a584420b3c12e549b820a475c0a05433910201440619110a7bf23ec131811101a205029d0c6dd0dbe4c4e13180d1028d4b9eae992df839e06ba96cc04f0255493607a820ca44f114c1bf83b6900b1834a108785100a192290dd2d5074a26760068013048920f633994ef0c7a0b7c41e49818aee07c40f48980930f26745e881e9130d26760f881e7133947ee225843f0b7d47962258680a38b01940338300a2d319bc158512187f2486a87ac5570b1a153a870c1050289436e0ed8146a17f1b24926487d81ca21f403a50bd8ade170a399d1310e663eb282cc43908d1090e02f82428dff1b7c37f504f8a264b62803c55f09064b9a7fec55d24d112eeaba84ba952711541ff4a85950a146c5494f9d8a3e14745404f538ce618ec7fe4f338cd249a2784c68d27be18025d0cba106762dba760d6ef21cd3a8686d84c69bcf558432e4481890247126dbc82510cd365e1fe854c9277072c19f8922926753bc8dd94bc924703b421e918e923f017c803491d882a4c4a3e8c50d08161f44898491b80da57840868034922b1844306909e92270af4a52472f8da61cbc8b049118cd243d2486c1cd02f9241603191fa91f745e413048f1876e00cc13048d7888e49f2469c43b09b249f245ac0f700d6077c913489f81120b3c06b489188820dd41d14229852608a432e4873882a528405580572915217e1b884b3071d130e2ac949a80c3018446642ff82a23d0a127d04705f2422a030c061115e04cc46b806f00da145409d8f511ee20c2ca2086531275018645786d90266018446b80cd0196093c012856d0ade1c6c09d88d310be14c446384c306a622d417f87a10fc24cb49fb855d10e649a2261c061019602fcae7820d287e521a127c5350a1622bc36c813300c2033c065813b112223ac870884b0f3e093c17f85ab093a130c1e9889e898723ac46b813b21c2212c3f580610db21e7c17f856d228e1a9c9d0833310aa1d8c26681192cd2057a17fc71b2b9e0ccc45a82ed05fd093e46b80cf019602fc2ac8567098616ac46982070ade093a452c0e500e9227e037806d00d60c2c43f8d8d1e9209c47ba489191ae032c05f820d20b121ce193862f8cd62292274c6f71e6904ce45788d7019e032c2d8813309d22334478850b1f5a212c871862f23ca13a2437c7b7072118be03785770c5e473a436c5f125c9217e011801710dd13a646688d711d623c42bb8024849f01b46db824f1d820544750424f829a055c799420f8da21cbc8e741338266033c06585b111ae01c403688f1049e083c4664251829a3c4a127c86d11ae093c28a824f11ae04cc48f802504a24c2c28d8916849f23c409980cf019616c446688d700e201b4107c5771b2e3e3c0a68f08826723c401180170256033c06585b111ae04cc1288025041e247c274824e8c5f21cc82444e991f6147c42f424f8a3e53f2107c13304a2033c06585b1041e033c06585b11b2e009446b806f0a2a418444f9080841f235c289806d1f1e365c0a888d70a261b44890413391ae033c06585b10046005c24e85590a9e04cc01288cd1b2e23ac289812500da06747c781511fe104ce46b85771199018646b806102661b7c28a88cc8267235c030851f11d501860308133004a23aa0f9c6b70d6a05e496f92f682c710fc0f99204826704cc03084e911ae0334065807100de083c47586db0dba1b7c1ac8163123a248419c824f211642f482786f30c1e42fa127c133019602fc01180170a621bd40958890841f243403088d709a2093c09986e112661ad4183890511ae15bc491856d019a032c038806f00da244c7b5904105f224441a992f70c5e083c7f0491380de01b426e8f9d1e912436099806109d2235c2bb86db120e032c05f806d041a07c409d8f2b0dea3cc2274c8d71226009436d86df122a15dc4864061826622f4030856d11ae1ba409986b509d223c437188cd0ade234ca4392f7064a22d2488c07100da3da426e908689d322bc46b80cd019602fc385833906b2083418481f11fb901866f388d71ea604cca7e80bf01960834374806f0046005c184943300c204ac8b486e509d207c448885231236411a274cfe709d23f928b4c90d067223ea6f3c1331ea61c2c05f80cb041a1ba4067806d00d613442d883091bcd3d4e8b48f530dc623327a9c6c511ae04cc7a9516991ae04cc05f80cb041a45a28c2d08f0c22421a8b4c6e920b30c2403688bd2cc622ba6f3cf731bce37da7a9d5af122924961f6865c90db147c46b485f80de01b483082f91f1d136e0f48e8e826704cc46688d709b6217c43686c50dc2237c457856d124a144c377884b0f3e1c741998349116a381e17682fc89b7217c4578133119a01c4037806d1c0e136c09d8f4c89b7235c099886d10be381c45788cd0a261b14377884b0f3e3d4c35384db06013d4e09988cd0d8a21b446b8513115e1bbc42587eb228d381e45786e11277237c492c24d10fd217e46b8133119a033c065807100de01ac2d888f10aee217c703905910fe09b483e485f91ae04cc46688f10aee033c06585b110da) (q (ReplayFast.packedGroup 6 0x8b4a454945866e0ce459d4943928a07c40f48942928b28040f38944925f50dc4978d7d04da3b9251bc11302f924be802826f1ad91e663cc8dcf125e28dc3cc8dcf125e36fa5cecb9d16ce0cd45e14dcf8f3209d413b826b1b9d28de1378dba882f105c2a196fc91c7126cad248a188be171a441c8a11106228404488dd0c6e3ae447148e79cb228da441c8e70c8e220a49ac9352021401613882791da93fe6045808928213e5e35b86bb0c4d24de01c9126914324dc4504ea5a00a3a9272dce5b1f2e063475949379ff224dc1824ff98c664f6437d4937a766031c0648089010e57741a49475126b1aec6ed492f84e209e413b8ff891432284044892f0c72190c49a8eb9126d394e0c68e5c945f394c5174d599ab25ccc6aa82971ab55cce14c829d1b7d5cc670d85ff1c4d5cbe2d885570aa5376e04580890cc9148624d85210a0936f619c8dea9ab335646de82a11bb55cb6370940a89d33cc42748f2aae5716749285725ae4a2be2b94c5270b12176ab93c3f50cb95c961c48ae8ae435294aa653ad8d6200ac0448019010a40449d688a8aaef152c88b4c9181ce03946834257842609a412b4c8b9a2a2bca50bc9cb162e08cc527485f8d82056442f830b197d217e42f8a170a3a147c0ad815902321b0c3819725245a48ac645972319224fe415b86c32aed34561198a48992348b436082012e420c3c68e8c9107ba0f2c68b92f11a295c8e3618af0991703d46459722ae4b056cb8ec6c1061631da604c3c30bb5285e0ad81590d821b0c50b971d18122be2b91d1112456014c6684c8ba45a48ac6458cd907ba0f2c66a92f119a55c7608c86c10d865c842598af8942f5c7450b57218d825c8c1879720ae470804961922d18dd5c8668e8d1307ae31dab8fc2010bb946568ca8600ae3b1b0428e811d12d95c6e1099719857a095220dc41b073d5c5e2108f7aae2b0ee41e18d2cae271c14361837928120e7c2a5961098131b0428d8b1c97ff147c5ff4c058d820c246894a178d821b0c57c485f942e301436086c310be2fe2602c6c10a3a2c1a50bca170a3a301436089d2980b18cc60286390c8a302435586ad2e2930263608b2a980b1b04592851d142f18cc35686ab0d821b0c50b8c09180e18fc60297130c4d302631986ad0d561b0436186390c8a5c546044a178c661ab435586c10d86284c50b8637142a5c561d98626ae271b0c1d98c0490bf1b0c5fa8645141d0126024885ea31b03b48c6554d87665532b88c66b2e155c3e2b28f32ac7f1b5cb1f570d8cce1a52aafc1d3039a557ab85c5f10cbd5c260ef85aaae0f0fb496252a98d864aa2b54c34906cd4306b5490c0ada74c24a7456058c624e7e8bc91a2a07700cc12e500381ea081a73fc33b0d9a18fc43d939f23a5381e0ec8e7e9b9b1b84314487b849a381a3ccc79910f637323ccc79904da09a48094799a00609cc81d423581ca0aec10a803d052e09cc1718799046956be2dd81f4a9730d7c15f91aaa88708647904ded8d8637b29ccc573288544e6365856f22711fc624786d1239e15dc28687f09d43159c750404d809a5b4a9c8c057261d4dee02e9128a6d31464b02519180ba131a7cdc6cd11653aee335828b06420c7435d81132982198a75cc5f12dd53ab620a8055261d3aae083810b0a9d13362b384cc9cef18d433986cf2275393e0c981871c9d2e3630782c923212d3e5ec8b8d06762d3a728c4492971362606d80749b03360480f907704ce412a6c0cd8104ea09ac81a4d81a01209bc7fd4c5fadc61c6a62cc565099d315629786f898a7314c0c681871cc5314e72881931f3528be5178e28945b28b470e4a379c5e3ac40c48ebe946b3aac0c48eb8945f3aec0c48eac945b3a9c0c48eb4846f090c11b8a31147618d451b477384662c9213fd3690d21090e121827f145e18ec5164419954e08cc520427f8c6e190451a42438c7e19143238c52846f08dc62c863d18a908de31c864318bd010e02182a1046e51b20cbc26d1ced04be0f0835d0abe16d4361808d01ba56bc0cb9399098a178c2ee9391025e06c4384841904860bfcb8287832e121d2413982750eea07d40dd970a848719ac121821f04361992097d5af273213149c8819706ba16d43b98295025e20cc17f412f81ba010c04887430e92471c3ba81f5036e02d40de81b903763604083812f062209fc6c4815d1eb20c647bc4d899b1e4dec6c45447a88e05740a88f708ee74e440f0855f273213142f181972b5e0d742da97050ee65c1c17f970904e609d4b85c3cf1b315c1e9cc805d2e0d1dce06e95af273213149c8805d032e0d742da81bb03ea1dcc3a2878305fe5c1e9688124ae0b5c140ae81511ec55c16b838d8a85ff5c140ae82feae1303743c191ab0e9202d43ba81f4ae0f054c6f257059b96054c6c25703805e0492b80c03901215bfe88f8f20a55b157c95653ef820205b2146c28d0cbd4e462af9399098a07842ee810525290a4e9c88292a73356bc0f0855f27de056429685e30bba4e64b614419883211542a59408adcf075c18c8758a7df07842af96e727dd5bf622a9408adcf56bc0f096fd0abe5b9c0a885cd2732057474f56fd83c25bfc2e693992df95bfe2af96e6adfb35e4b7dc1531ac94e669cc855f0b9a077426484a102853c5e78b84dd1e1547de29b817ea2834e448a04da3a3ee0b8a6c0cd811b46) (ReplayFast.packedGroup 6 0x387471a877d1c415dfe1e28e2c8efb1df471491b31c661a1c137922b077e201670d973110095df6b9892228efb46cc719826f2ef638bcba58e2d07a2389c1b8860f057a03d4888922b006e386cb9882130ef95dee8d98e3307b638b41e4974d1c5146ce1e591b31c515d8e169942722254e3e1e48e2ea247183471a413f8c12003c71682cf1c3e388471a806505724e3cbaf87ff236e04fc33f86871c661884805c3a91c5104fe06a80d10e161c3471885b10ba21734bb18e18801f0b3c70f80811c4238d403282b901da10fc344900a8013071c03282f900121d443ae877f001e096a004c009001604fa416c68901da0ae416982d11c3a387c95997451c360b0c891882caef3134430483b31c5201a48ff55118d125442bbbce3508920ecc714577582a23852b60c143021e5b028cbd19700e95dce0a88e18aee30544bb7c1411c294afe0e481c5037e385470b92bf1c315db627c8e30a40710f49015769a1d25da4bb5c43f1c595da616085b521d238b4344927908d55cbeb9785b2aecf3864bb2c3c92ec7054c7175761837a0afc408575f81020b143a8575d83ba050abadce2104e603b4160868904ca0b9414b8e1e8af315e42355759807a5d3ababc1431c295d5610c97551c35488e70f8e1b1c420abc14b9222aeab088470f822d1c420abc14b83cb077e38ccb98922384ea26d28d9ce351c4203d488880f507ae389c911844900d6014470d97551c3a0f7c71783dd24fa38b43dd91b70d1203b48d987d708d211ac78685b71c62074c22a889f0502387abaac267175618443e0919328415d4e1b88e26a4471344ba98e15039e488aba9c4d92ea30f7c717574f81ce01d2ba6ce351f833f04710574b8c660e8422d850b07c2014c889520981da1a2c235486187be38ca416c29704ce0b923c8d2b31c3a086407687c50fa620b48db844908d615e430482608af31124418920907521e44715857910c238c2ba4c8811c3539d60408e74ae8f0f74719868705961124308974524e220b433d574584de099c1368e331c36353c959974187ba38b2959c2cb0c22112407686891f8238cc8e18d4f07be48ac7178e19293a49e6ba087daa4e3184422491b70efe0e94009941ea38703b4165826d1ca1449607481bf24ed22d645a8e1f24f20b0a45ac45703be01ac9a980f51c3206ec95946798162183413782c30f0a1eb4343860d04de220c15e92710cf210fc225870b1c5a38c40ef9125000a085c70f82d1116a353c03a873f0f3a470c1ac51258d0e183413782bd224a09543bf879b06560ba293bc6870c1a09bc15e9743001649daba1c2bd00ce402aba0c7ff0cf5569630680032b49579605b8e2d1f8238a4ba097432bca3892ba1c1cb038638c42a58e16ae831a1c283840108d249c43ff87daabcb38b47e08e29036e579470b81c1038a385471884f9028d57962a58e310392525470a547b9c5a182415e80030e9a4a9621f8e348007000c00592a4a68b020c21c874ca567385427c934090c310ec9a2882d0f8a46dc3e983a510c20dc420092b31c4d4d161608689087619ea95cc70b0b614aceb7e854b1c2e07049598e14a4ef19ec93b8254a5670b0421d92059d1e388a3c8c3751c560dc47138007001a0dbc7e08e3305821a24076843b00d21d5c3aa92050fba1eb43c884010cf619f430486111c3a4ae471896fd0a8e4acc70d828104ca387a95cc0ed0d1211ac16085b70e1a38bc71283d505a6353c9c6890504e6386a7e0c2c101da10ec0348fc128f64d1413c826f04ea353c70e8e1b2456461c70c8e25037a57949a3800d0eae1eb495c55e585821f043ff92b8a8f751ec13c826f04ea353c70e8e1b2456461c70c835f1c4951ee7e082c10d1203b4a3d4fc185821e5c3e292b89d1f06dc7478e19246200c4087810d028e385c71084d1038a070c7188e2522560d8c9b18e290186031435096891c6a0d4c344870b0b26167410495e50ad20ffc715889124ca1f02747c1b9256a385a6d5d111003605025eac6871c412eae308837108920eaa5c5c5bd0b6e3f0211cc27504712dee28e851f17f92dde193832b15612d3e5a78bab066a2dea5a6cb7717aa0cd45d44b3f967e2d3419d8b8a967f0ce419b8b3c89db2d3c19c8337167d138e27684e30d7d13de27984f722f12e067f28dab02aa3caa4f5c9eb17012e2686e8b7696972d2c19d8b889c6f05540ad815d1d1d0a7671b829d052e38f271bce3705323cea542cf9d150949764a4811d149137f62ae8dfc885715a42154f03a6da3c0a786d25d1e1a101c716525d8812100c7154cab81ce497482c4c9999ae32ac669973719315cfe1b89346a93b10eca4e573d8b2e1c5ab9dc1a702595ce66a68d370c2233bab9bc4d910bd5cd602f839e825b0154096441b80b21b0c20d573388064164b91c7d52d7f1f1c1f8441b86f2106a82cc40320b148be361801d245d569616582710e99532e36094caa87b1b041878c9ea86f217c949c6c10d864a4c286851315f14a4e36092932e45287e2878a1ea7b34f64306860f1a714f66678860b19cd4a4e2878b1c9d031b041878c769ce31b041838d1c9ac70c8c0eb831c832f065c6b18d5b04de355a6b1c27104f239c20cbce81032e358a802d6a12d7d3fae949943d1b71396608e896e9b9f0f6c3cc4bc397863edc1388da49b7f3cd47f58fd0978709dc1358da69677))))) (q (q (q (ReplayFast.packedGroup 6 0x3224312c5f10d7d188e31186250d7d4d8e71a84490c1201fc9028726a6a30ae4017825d2f1d4d16017825ca407018c21e911b00f238bc9b3815d292a388c70c8e1706c601fc0a384d126c65a24710870b26fa1ea405d82c11c693a3e05a8e8e90c301e40a144e380c616dc285843d223601e440887d310b621849b384010a0e14dc0ee965085970b2c64484f71c62088c11284e31c5e16dc71a8221077a0f2c7138d4f24064d44251917909fa4d9a901c43f08b638ac786886106e65c8a165c033076e489c7158e350596387411082250cc90b2e04184571c6210dc88d821100ce0b2c9b68e330d0a4d146a788011c3206fc90153458c1a0b2c13882550f0a1f743d69344a6db0f1c1e583bd1c5e353c713936d0b6e0dccb91885aa4b310fc1668750a3ff09b44524b8d89d6598a430d11b08b638ac786843908cd07960f28e1d0efb5d1471041e586e2112430483a5236e01a42858e2101ca09cc1608e1b26ce461c71294a51d1e5d7c70f41dd89a2051a05cc2c11c4101e605c8e2d00f210f471881dd2ea6353a0eec8611c524e3c05c8e2d00f210f471881dd1c2a074c0a98e1880f31df470c80791a9e079471281db171a38520f2c0791a9e1df470c88611c522e3470a83c903ba07947184b8d90c25d9471440798efa386403c807f1c2e0754bba4079817238b488d8b8d00f238740db91ff1c6609c4bb1874ca3ff218471483c72ab546d61de8e268efb02e4716911b171a01e470e81b70efa07340e88d4f1c2e389403f82c90e9a448e1368e20a237039c075911a971b218471480791c3a2e346a783cb224638ca5c6d55b10c238a403c8e1d036e0f1c71995a51c69218671a9483017238b421d88611c2a075470b807f036e01e470e8067039e386407581db1c4a0b243a891b703ba38c48ff8e2f09a64e0c71a4861817238b421d80791c3a019c0db8b8d1c5e46d470c80eb10c2137471881df03b2389470b82c900fe1d448db81511a9e47fe1ef83d51c6649647134861817238b48da8e1901d610ec03c8e1d00ce06dcbc58e2503ae385c03f886123fe01e4bc7ce1d2f1b0b2c71a4861a36a38640a88d4f171a38bc03c88611c395e2e05c8e2d236a386421d80eb02a2353c5c68e2f00f23874164800910c3183c43051b5817238b421d80791c3a1df40e681d303a2353c70b8e311c4a039c26e883e971b02e4716843b00f2387426c81531c321df40e681d11a9e385c71280e7107d02e671091b51c662e346a788011c3201e470e81b704de0af407483db078a0f447178e291c4e183c1b8921b0172111c3c28e310f8607741d384d91c2946d65c683dd1a9d2e365c68e3307b2556a5c6c0791c3a5e3cbc580e31c32073c70a81d31c620744712978d05f209c430784dd171a004c8da578baf1e01e470e8271036e5e2c714860f24365d8e16497631c49569613882cb2b495e462f88628af1f5d4c71884472f1b38a4bc5c3c12ab502e605c80791c3a183c22382591c6207740ef8e1505f23892ba9c1dd03a65d4abb1c1d103b65d4ebba8e18ae9703a4072911b9c3220046a74079a23601e46a7511ba23638d2b98c62104bd520e88d8d4ea20b10f4482407981a2097406080788f7f076438d41e581820344aad8d4f222200740f2824584ba38720f2ce2f2ab6353c4008e1902a638540ea8e1700fe06b4060911100a2386c02981b70592084ca418e332e6209ac3df824503ca251a3dfd55b1a9e38bc4008e1902a638540ea8e170592520c719806700fe16e40db860f1c520f1471691051c41161626988d70b0a1ea43df548382ba353c1eb8e2707960f747148e2d01d6520a88dd11b2ab738bc9b3815d039e386288dd11b2ec6386288dd11b1c66034464481511c2a556c70e82632e96097430f84e522f1556eaad911b1c66054470a83c71c52038c0db806303b6389416681d51c2e01fc3a891b72f160f4cba983a4af171844bc55763aab6446c71981cf039a074c0e88e151c2e38c471297631c3a5e1441f84dd2f170f1c714511baf1638640e7911b26cd5e2e0ae911b1c5d556e22597891c6207749b3511baf1218cc068911b1c3a5d8c70a825d04c65d2c11284ef2ab55e26224843f1c525e1e1e08e2ca237183413882cb036e446c70a81cf1c32038cad2511b859606dc0a88e19039a074470b8e2500fe0be4bc2911aaec7054470c813126ce0194bb1978581ca3882bb1c1d11c4a0b340e98e310e1a112c0e68e1700fe06dc06887570f5a5e1471997872ec619fabc3ce210d120f64716578583a2389416681d31c621c34225978517aa19fabc2c0d12ec549ee132927aa84b52940408e1e8cf301c444180d726a60b4c70f8e1d1c42020410b912301ca19e4a125345859609c421b8457089e114c33f8e311c5a38ac07393450afa11aabc1c0e712095e0615d8e20aeff076c0a1577ba94a387abb1c60904c55d2e12e802f02890fc621c837307e1488e1e58e32a3670dd41d24801a36638cc4008e292ef638bcba58e2d07a248acb98877d294a488a400d1b31c6620049158e1b04ea3882400d181236638cc3be806b01ea200471881d308ae38d47108687113e387c9158e1b055e0f1414b86991371200670a877d2ec6389471a870d038e5dec71784d52f022004bbf57818ffe1df471a844b2ec6389438682cd236638cc71086870cf95dfe9be977e8efb) (ReplayFast.packedGroup 6 0x1ae408b41dd83ba02cc70a8137047d13ee1e2976a83bb02cc70a806526a203ec0ee843708ae114c2278e311c5638b471a81c90106446c3ab875d0fba135471783bb078e389c719868520b10fce13691ff000a094a0eec0b31c2a01e41f98e25047e02c405b81c9037638c470c8e211002353c0ee8e1d04da152427d8e2d0d4238d41e186791c65152605984fd89ce4d9a27dce2126a200c403c83b70c12096471a87850d121f743d6846b0cfe16d495c41dd85a6077211fc0b31c2a4d4411f43f3816638549a881c7047f08fc6a7936707760f041e38e271c5a38cc952803f223638843458279120a1a6444e423f90025d9a0f5d7731a9d0776014802300f2035c0598e15005e32240e481bb038238c470c8e170a92044c311825e822300bc13040b39c6a3884088810f005e32240ee8e1d016638a431182608167077470e974b0166353c017810f022207ac0868e1726a200bc9b1826083d7322413c8e3304c2187cb5b40b38166030c94641dd83ba09b4ba2826f1a9e488c71441ddae960fcc059810d1c2e01fc9a881eb1c62112c0ee8d4f047e38a427d860d244513ee11f8e2910023864033974b0eaa1e7473a8e1f05a238944288687244508feba5861128a6386c95997471c5907761f98067021a385c03f93510ea246dc3aa919300f208fc7148611283e004c0ee83aa847f0fcc0868e1700fe4d4448295a5007e46d471941ebae964d4400d802f03d610fc2248e2d1c520ee41e283c31c4e353c7198687258e201439f82178f3a08fc17241eb80ce5d2c1f980b3021a385c03f8111021e4d4401887550f3a464c0f58e25042e353c4008e1910a21a1c34497411c65085e1f98067021a385c03f93510ea202cc06a8031042e49c4714421789f20edc304874c83d70354061807905a2387c10b8dab283e353c0f58e2887e702cc06a80c3021a385c088810f26a200c405880b7038a06e40e18e311c32389440082d31c6a353c7108e1d04da07ac7288e2883d701e4644867909f238cc27d83b68167043470b8111021e00c4011802900f232249a28e1d07e6035c06c8e35016638ac2aa8e2903d6386407c8e2109fa071471884f9076e579427d8e3289fb00a4011807907e6035c0f58e190d4238d47108689087e03649a28e1d021a385c03f84fd2e8507ae2aa8e291c6a00a4011807907e6035c06c9345021a385c0dc84fd03d6112c21f938f1c6238b471085f109f20f0cbb48dcd08de121c9c541eb821a385c0dc84fd1c6a00a4011807907e6035c06c93451c3a019c03f93510eaa1ffc0f5868089fb155471480b31c5638d49a28e1d021a385c03f810f26a2182430692271c6613bc89583bd07860f2c7178e311c4e38b42718d4e83d7043470b81b900fe4d44014802300f20fcc06b80d9268a387403387570fba155471480b31c5638d408781eb0c12183433992271c6644ac1e18e3110b238b20f5d3451c3a019c0868e1700fe4d44014802300f20fcc06b80d90eaa1ffc2aa8e29016638ac71a81eb0222043c0188c891cea387c32d867b0d7e2f5427e8e330c3a0eda2aace3503d600a4011807907e6035c06c93451c3a043470b93510c2211242aa40b39c6a07ac014802300f20fcc06b80d9268a38740868e1726a211140598e290c2215562aa8e190372486a2aac0d9100239446a740b381660fcc088810f006232242aa83b70dc218922aac0b30e1638d42228029004601e41f980d701b24d1470e8067021a385c03f810f26a213448958e31038a14e405d87a90b0d02ce71a84450052008c03c83f301ae03640598e25268a3874033810d1c2e01fc087935101f6160c714855522560d6c7188311038a467ca0145559c6a11141f68029004601e41f980d701b202cc71293451c3a043470b811126a203ec2aa972f1c61160e71a93451c3a18440f58029004601e41f980d701b24d1470e810d1c2e4d44220921b0372386440087211a9d1556033807f038a02ec3b5835b0622500a0f5d3451c3a07ac71985551c520f2c8918d4e8aab4d1470e877d1c690fce1f993451c3a0434088911b1c5a38d42278451089a38a42aa877d0b065e146a745839c2e446c716844d1c5611447188539089e38d42c183dd0c55160e70e911b1c5a113c7148611144d0fce21b9351240a10dc9a28e1d00ce043470b807f26a21d543a89193236e38d41f984531c5218442c180130efa507a2c1c43707490fce0868e17268a38740598e251c5638d421b807f26a2019c3ab87cd0ea246dc1f985391c62115c714861123650fce21b83f306ea0dcc7148e2708ae113c7188e2d077e0eec9018d4e83d709bc71040b3821a385c0e193451c3a4d4407d8023005201e471a884301b2446c06b8e2d089e11447148e310c221c34059882f23c902ce88d8e2d08a238c42268e2b0a7202cc3b587a902da160c0c285b503d6186470c48439c6a043470b81c3268a3874033807f26a24db49c780bb0ea21ea48db948309a2210c9c18e28908713440868e170386008c014807909f213bc7188e2f0e1a210c9be85370a7238b4715846f0a0d520e0868e1700fe4d440e193451c3a019c9c787570f9a1d543ff96631c62520c308860d1c5238cc91383c31c560ef471685392932389aa41c70d26a247929c7c10f021a112c22484451c6238a4715912b244d4db603c936d0dca051a9b6c111021e)) (q (ReplayFast.packedGroup 6 0x204ba580b91a9e018c03c91c70f621f1440897610cfa072c0e18e190e160cf47188e170ba216bc14194970a6e004ca628e2a82d70ae471a82cf1c3e0b4c71280b91a9e5d2c224844508965e247148e2b1c620f0c1dc8e331c4e4b1c39c873f0f3a21441748e1906ba1744944818502d6385c9ff94970a9211e4a209777046d0a0601e827300ea1ce48e382808aab02e46a782731c3608e610c9348822f01bc71080b91a9e01e411c8e2d235238ac2aa8e29022e09ccba44555847238b40378079089e035c44183c31c65045e11c8e2d00de388405c8d4f00f21554718845101ae38d408b8e1b1ff24e322aac44101063884ba580b91a9e38d416092bf0e4e2414304803d271a386a12cc5551c4508e6037807904b238cc44180d7047238ccba683b11c51096671080b91a9e0964714843b0b0e182471a82c10d1215e410b82731c361e4433d4217ae9602e46a7974f006e001c01e88311c361f0410c82168af31a2421d80b91a9e5d2c39c87410f721f742bc45879c4202e46a7938d1c3600f4139974f0e7e1e74bad8e3485cb0aec17242598c4209622c1ce2505f25dba2aace8f0392385227bc03f1955138ebb88e18875716dc94b974e86ff0ef471383c71c5e02e46a792bf09c5095e12b8377807a465a1afc053222102e605c8e3486875db470a42c7806a0ddc1bf835f1c4d02e61a18e33110601ac00480b90c1a182c70e8e29078a38b488d843f0d0a0b1c70d8051043200d41b7837706fe389cb998e2a858f0d0c71980b90c12182c71483c51c5a1a1421f911b0c1a38741328e1f058e200470c83c91c5e16f423587db0f3a388413a82e5852e0b9205cc3ab1c5a02e471484f71c3a5d1c71044f789ee099470f83431c6652a471082af1c3609d414b89b689ef02e47148449068638cc1d58e2d07a2389c1b883a5236e01a444188011c3201ac00480790c5613dc0288219006a17cca478e15294a461c0dd8e211c3e3894ba5975e89ef0d0c05c862b294a13da27dc2c10ea113de1a18e33075638b41e8977c875702e471483431f8238ca1afd0591c5502e61a18e330172388413782751c3a50cc70d40b99c4202e470e9755100238648d18e25037a0d7c1e28e2d087e0d0c71986871c5a1a6444e8899231902e605c8e3108960d0c71988011c32449471040b9868638cc05c88011c320eac05b81bd0372389470b8bd511690eae1a18e331c425d2c27d92768687200470c81151c2a054cba842cb8012218212dc43b24ad08e6710868b2e96097c10c82211c3608e470f425985965cc2105c4571912388410583b709ee098211fd11b05a60b3c7128e1f1c6a071c04092588417446c1b7837706fe389c71584391c6a1a24b9941dd801247249b34177801201e40a0936682df116c136974b28f504fe160974b29523874ba28e50822f00f4160974b1ca201d470e873900de471c03c82c10502394470f889f1c39045600480790281044633582b6816711143dc889109a201a40418e21001201e4ba58811038e5d5a004c1dd1c5200242248e34801338d471081dd1c52044470e8611022a38c400483ab027e02cc70a9351004600a4ba2825b0376386440092c91a9e470c7164009827e044470e81dd1c5202cc70a9351022e05bc71a8611001238941688e211c3e5d1441682c31c5a1e143e19385175638ac2d68e26822f38d408b8e17022a38c42a58e2b0a6e04fc0888e1d03ba38a43089216827f05bc0ee8e290166385426c8e2f09a2044470e81151c62045c70b8023005204fc0dd81c71c3238944008d4f1c6a05dc9648e2d238638820bbc5cf018603549c49117069605dc105413f8166385409d84d11c6a04fc0888e1d03ba38a40598e1500ca4d44308823f03ba38a40888e1d0c22045471881171c2e008c01480790102020c4708e1f1c5611542a580d72b46196ca98413f8222387408a8e31022e385c0ee8e2900f2035409f80810106387c715854b1c6a16cc32d86112a62238209fce21022238740598e1500ca4d443a8877f1c6a077471493510c225d1412c4111822a38c40ee8e2901663854032935100f24d1406a82cf05a6387c7128e210102071cba587570f9a155409f8e190222134426c85ab0b9e38ba088c1110c1202cc70a8065268a3884ba59351059e387c04082d31c4a071c3a891b703ba402a09fd3450222045471882cf1c3e02049a88e212e9602cc70a806505a638940e387570f9a15543aa87ab01aa01e41af83432ef204fa1a1c1c709a216cc385813b0685155608b8e1703ba38a429b854b109238aa2a4c4552aed0eae011802900f2036488d80d708a238b208ac02f075638748d18e2507563874710974b016638540e481dd1c5213742b681171c2e0454017826104ba51bc09f43ab9c4238d4ba580b31c2a07240ee8e2909ba4d44308974504b74b544ce83aa822f38d408b816fae96388208bc1dd1c52112408b8e1d0c2202cc70a81c100fe01949a887550eae464c3e1816f1c425d14a0f801302760eaa0b7c1dd1c5211240598e1503824d4403f80650eae1f0c3aa9193022e3874308816e847f1d543ab91930f8605be939825a822f044401791a31c4a045c719861b03ba38a471a8449016638540e0807f00ca4d4407d8031005e3884ba5825d294a479c06a8e1f0ed20c540b7853726c9045e05981dd02ca18ccb6a8f970c4e) (q (ReplayFast.packedGroup 6 0x194c9e84c519fde1bdc7f1420f86760bb41074c41a1be141261ac1f10a36170a619c6732a3a547a60ec2ed2775300e29784c897ff4f6c3754bf9a6d61bb25f9c56322992f561d986e5093613fa5d5c11d272d2e062b1971e96db179cb1f4b698a2e5a125b1c7650fe52d1e1c4955d2a6618025a1c21f1e4129a651380d70b46317a513c5a10e2d166e2cd83fb01ae167e2cf8dfc933b08cc5914665a58a199433590f291ff120c29a46138bce547c6db8612906f20dc34642598ce609623e0c565098d0a763e0829d1c7522d628281052d21227e33994ef1b6e185244ed4a51133098c169831c910715dc8a34869852208aa430cfc71e9205446e8485d845a472a42cc51b149121461768844909320ec411963e908710ec23448318bca197a312c0690c4920be2898fac905b08f4120866f23dd2016275934090030cbc53447cd9c0210146ff47c59c823df23e0c08d053a3ce41508f568f5b0b4c94347ab92d2047457a40af81e202ba3c7c5070f2e0f8a18ac3150f1d1e5e22683fe8f23110c9ad4785ae9e10eca2e477d836201540d7476980b6015c0d94763a59622423aec66f1bd905fe083817e8e9b0154ab14749820e07340bf472b81e21c9e02a80aa8e432cdc5a346a1955e2c7c58495bb16291a665ee8c508d03163c6fe467f8cd24b3233ec64121cd19e633c867d1b5209a47e2467d84e6099c6d346799f7236941368fb68c4b5cfc224872a81bb011406e818926ae05b2311c6d12b061c3c99a8869029623fa30ec66b05160ad22f9c45f0d1916b658689c9149a52c45874587869245522c1c3890c0115563668b690aaa1b2c366920716c515e6378815f0ec621522aac6c70d9a2db22a4c671056d1516018801f024914f608e896489fb2bdc08e896a89f72bbc271c11d12c50fce60183f30a3a147c5f944538a3a2ffa222c06500d23a6a1f9cc0307e63072218c47722190fce601851b17f10fbe7b78ef5029a37ca1bfc56f18590d0e608857718650cf661a8c1318810b2e0ec920c858f07648bf4283adb20a0c74b815b1b190a0e0aa814f1ae1096631a85e71e11094ea238b80848b0e6462c423f892e14f210bc6512de1082e19d82ed0276145c5a141eb8a1e55720f2c6ab0e1107761938aba82ef4bdcb468e072bf905be0ef85b082d719ac1458662826f0fe494841178ce210c208ac1290ebd032607484fa81733c6c0c48e3e816f064ca5c4079887a0384202853902da1db43b587cd0e920fbc0038092801f075cb68400b81d64a7a004c6692589000e0048e1d00065e04bbd4009af1a000e001800900164a94350400b817204540f58e148013002408a8e150172353c0a88e2324a63862004ce210006036405c8d4f00c6045470a8e25038e00243a8877f10221ce40058e1d05f20fca005c0b91a9e002c01e8e1b0432000c061825c8017045470a8e25038e02e46a780630006036400488110e72030c440800f1c35002671281151c2a000c06180bf00120204041800b1c3e38ac05b8e1b0436247c71380c900f21ce48d081171102387208bc2f904a5032600180c30172353c136824480f3000c05c8d4f001201e409f86a109c502de08a8e151c4a02e46a78273284a387417c8886801f02e46a782730006036403a4003819238a405b8003001e115c12c8e30801f000c09b8e2d019238a4038800f1c3a388405c8d4f00f205ac70a81c7039206ec7128e311c324d4c70f8e350d12045c9b3885d0b9e487a0b5c2cb0006032471480b91a9e05ac70a81c909fa38c20b5c16b1c4a032471480b91a9e13bc0ee416b8006032471481c703960d0a001c1371c5a02dc0648e2900e238840078e1d057a02e46a7826d2e96002403c816f1c3e000c713803f027e241439c808300164684715825308a64d4c2c14003816e38840078e1d057a02e46a7826d2e96018c0b587511c6a05dc304800282ef0324714800f1c3a0ef4470860d1c6505be05b8e21001e387415e80b91a9e5d2c03180810ea205ae05c8d4f1c42003c70e826d026e38b439e813f1c4e032471483bb02ed04fe01f974e826f032471480b91a9e0f040bb40b78172353c08a9367019238a405b8e31087a5e1a05bc0c91c52139cbc380b91a9e02dc0648e291c42003c70e84391c5605bc9134117801201e409b976e819338d405c8d4f1c42003c70e82bd04da5d2c72840b38a8a05fa007c1171c6a38840598e2d0d1210fc1678e1f01020b4c71282b9019201bcba580b91a9e002403c82811c36086409f816b1c520794718820b0c120ecc0a18e15038e003a0f2c0b91a9e018c00481cb220a204401b87d3058d05ae0b58609295105ae3448579042d04fe05c8d4f1c42045c15c82cf1c3e02cc716808104f238cc0b58e290aaa04fa0b5c62106fe082c718413f9c4e02e46a78e212e96045c1678e1f0502386c0598e2d06e252a405c8d4f00c6002403c8609106205048db823f1c2902ce08b82cf1c3e38d4710974b0172353c1408e1b016609e47198e2307860f641e78e291c5e389c0f2813e81670b3c70f808105a6389471a82b92e9602e46a7816b0d0e38cc1e183cf1c52389c2248371007e01d448287390396070c0de87b9016638c470b8e19074638ac2e884d10a9105ae15c8e35059e387c1698e2501aa5d2c05c8d4f001201e40b582830f2e21441748e1906ba470491993668507) (ReplayFast.packedGroup 6 0x1564982490bac863baa480cd8704ce361247ec15b02aa3a52479c6792e0a05740a982ff04ce361a475c2691e8d0a766ac8e7902aa0a72463cc550a5e1ad4a4f48bd97863f0c6dc82691fa102fe18280be9173468439c91fe915f14dc1ff462f8a6e05b2290c13b1e610b8632b8798849f144c6a74133814e1522066c519273a541a05fc8bd0046005c05f84af025623f4457806d00d6005c01184af02560a0c293875f0baa233409d8cb10e120cac31740bf918e033405f806d0266249c4578b69119904ce291852d00c1033617088ea817f0b84475806d00d6231c05f82530a4614b409940bf819a032c05f806f00da083429688af06b214841278f708a43033406588af06b202fc102806d00d608342968283033a22f4038806f0a2e23cc29086b7263222e40aa8deb05f23742479c06d00d624846de833902aa3da245cc06d064a3da419c890a910b1314b5a47018dba1bf2170c2e1220e1bfe295853300c10b8606686ff0caa194c45e80cb00de01b41ac88b90e0222f437f86530caa0334065835911720b8448088850ce623cc83c42e1917a1bfc3298655019a032c1ac88b906720b8245cc06f120624e4498889b06724cc2380c90711460b7c45c42e180e201bc035906d211e421c6f5903d05be0b5c1708e508dff1c0437f85c102654b56037806b171d4b3e2f39608a59b164c9af45ef8be254c22f6c5ed0bdd43267c884dd21914b2e1398dd4a57f179c31a8600a57307f4b5352b385220c8a952c05d2c214a7e33592fb25f94a6eabf8a5085271afc18d829294b70fb486c497194b60cbc4b8529785da2a92944cb8d21b6537a93bc567099d49ceb7192b695035994543850f15013a9628c8a489c9b39347525271a4e206340c48ebca4e3000c0c38e68a4b31a1434590849cb7021ca764e4d9cb6064c0c38e4ca35f57bc8d78b0aa4af1c142ed4e7ba4ae3a1c0768e7aa4af037c0709072a19f03d41b64ff59fea16f486751b98e2e0d6a72ac07d010639522a3c54708aa0e0a54bca9705b22f6a1d4c44907512d9e3658b66a0fb14b47c3c55f099d3dae1b88f6a9edb136426a907c9ed701a422491b89e37134c7b54e43895612a401a4e3fa16a1a2483a47c59c821f1472184091f0d02e6338843080f33cac78d8f6d1c7e3dcc05c81b900f1494e38c85b2a447143c28c8a1ca43f41c426c8f5aa43701040c6935ca42f10fc344846aa41b04148eb8142a417178c0e985daa3eb4894241968a90e755b44ad94cd25ca55b44ad94cd051619ac2f891f529ea19848e188730d2d480e02b8240a17f18dc85f51f592d2256c8fa89672406549cab694cd217f2cec85f520392b653344b491f524061aec2fb86ad0bca24fc16f920b0d1e20ec411963f12ad482eab6828b1ac60c7497e866b290e19cc33094f32bea0d3cab7936f0e12150ca6083ff2956027c30e5203a406256a902d2e52ad9480eab692e5299947d631a896692db0ca44b6448989121a5a8f3cc45184215dc62d51df8cd617e4144865ea3ab05547e651c780ea247401d8002a3870a2c91b51c19b124b3c8de51b580fe482a8d9c657078e441a18bc1d7062e28da8d7cb1f0afe2bfa60bcc171891467e32a970ca1cb0d2418e50dda1ba4394a9f4fefa33e3fbc2db90d0a33f16e486850cd8466296283fc053073d298e251850292ff2c242878afa92ab0ca41978a62900320044bf832712a9319621f951098c74334343907e98bb318c632863518b9465e1aa95d72631464e0d681b50aba5b2a8c6c08105761d428b6c85915011f9e1c487e70b0545361fc8008a257128409251258d9e15cc389512388be1a4288dc6510d29441628c915ca1e71b2431f86eca06f406c83a8267208d3a660709036907f10e441f4d739ae6055474c4e599cb22bea18ac0e5062942f60e181c11ef140de2029036a0b3047455a503788721dea807c96d023a2be2805c6730be53f0676196f71e693136844906d0d12423a606c51d2d9d2d36626851b181907b658b896703da2b42162c2c9058a40ca59fcb3f16993df634a8f5787ba1a5a79cc329156d3c26087977e9d370cec8e74e9786764582747cab7065225825b3c6cd0d8e2d9a621cbdd188519962f886648c2718d43094e7581d65272471c6c311c538ee0e9929a90e703cc4394de78cce379a71ac26d27013736220903687e3100c1f84c038abe300a6c4c43b24f917d62f88dcc851b17d4146491d8072362246bc44d123900b626988d6804300b40104e338cde0ada718c56127f91cae0d3872a8e9306743a44e2f8dc65962716c6672589060e0ea81829c5703ccb8b43578dba0d5a714c073201d389e36896829c4b5804b304db5829e36d2010c0190041168e333869682f7168c0bd40998132536a711c23d0482086c9e04e2181e23dea165c54b0595387e092812900ba4c5a70ec5610bc5068e14c97008167076408381a30165386e06f91af012138662af852f0bb5385e16982629c2b0e2428c96d29c03147ca80916c9bff16fc29d845b07da10aa6fed5130de136de2f3964b0c6a54cc2c14dab8aee47d23d9c66f255117be2f385ef0f6515e609d85789b5307f41b6487b8dae21ea6c6c6710636554caeb420f8276083a6a7d1d51f5920b6337882d056d32ae3398836991304c4284418ba3be062c85e4919891e1b2c28c891887d70fac93183e898b3)))) (q (q (ReplayFast.packedGroup 6 0x4a6661e856f184938c694c85931c624baa90ccbf324324b0aa62ca55065e25aa49ec329064e24f2a60c1052eb952e606895d0a93b165c06b5495a5421c5aa47d6b1024d522602b805b0369300628e851f1801521e8ed85e3090a47f2a41c10b2d694f6e06180d50915488e91193da8b1f163c2ef45af83be16ba5f4c5190a1e2fa29c1d341270551ee06180aaa8f3079c4c1546f8ade312aa33c5170a3a2fd2a30c325157951761cb92cc97a7155c384463f97a618fc501544f98624a6a51cc01b015928ce51c8a32986318dc32289ce982f305c6184a33946618fc62b544d8c8a18fc5904a398c6e191451c544b83ee15740b993e68b3f128c2cf543188a618dc5bd422984521982a15c9bf064e26a2a12c0c12c61507e8db975e93570cbc4d554038d86127435f53ff8aee02fa9fec475090e035a902c5f124094fde2a687050d7d4fb63f0964a97fb59b45fe53db941e144c508507b859a0b0483d53d19ede05446f953cd8562480c15953c1803602848c95191a32213229dac6c70ae644da9cec7070d294e5e28e851715d94d160ef80d6a1d343a49a280d6923315dc48c458b8b160fec2a6538f824200d29c6c56725fd4e161968ad0a70704144735381a09e264a622cc450c8e28a271fce3f21512eae28e8baaa6fb598c7b84a638b12298a9b7c3fd0cb94c7e2ae931e8e5f04ec2bf872e920f15a4483536da79a52c2255c667256e1c6438e86b70d6612ac18f536b8d864d9e2b393149a9f144c6a753638e0e0ada755ceab1c3d424611693dc9e4b073c0a34e85818a034c10245a58b4a035a741c2ff1d063efc0aa8f249d070bfc6d24e099f163e042018f889abf4d8c6af840508063a0a6afd09108123a12011c0231c12100c2048d5ea6c73a1c851840721254d7e45492ea80db01b40d9535d8b2e16649adc34b25914d5e2b3929f82f24a7a973d2b525cd4d4e0eb95e2a4e738bc939535186921c629a2c2030bc5396e2c6952a802f005c72d5335802e5b928cbc017232d166e00b859a94d3005c5344d8d802e3632939c01724e546a600b91a8923f005c48f4c5f802e317a750c0171d414c7600b95faa5d7005cb7152d3802e58625a9c01716a54a0e00b9282a59b005cb5e447f802e11fa964c0172d4911be00b846ea577005caeb528b802e4fb2937c01726a5491600b936ea2b3005c9695121802e4baa87bc0172591035e00b80d6a1d3005c8744035802e00d2721c28b1c853c5e972828b0d761acc945832305961c5a721c0cf0e2d379e2b193149baf1bfc9724d4f8ade353a6d7c58d25d1365e2ce956e9abb1634294888d0e3a1ad4b75933f21e931562f386d52ce930de78b8ea28eb31d642a848cd8c8223325e1c67124d1206e1c49309101258bca5a469f8712385434e869f10361802498d59f29d124b628e88cc8903005cb4d93ab27c21ab4355866d0e32379c143869709021c5a483c0a7257606cc1f695c0920715a479940cfa516033cb7548f9802e36a4b7248df805e58f2466d59f2a45228e14595a902d5226e3618179276a50e432c8320912f225c18c9120912f19a41fc8660826f156c1fc81372dce154244ac0171c86365c01a488d8d6614a243fc6ff0d7d1f3617981248dff005c92245298b1a1c5a255c2cb0cb9033e2fb8a928197156c91040bf8a2644da038c55b07f219a4974855121ee12ac0be406f8b1a1772036cc37036901ae39581a7024a04a408587a680c30c640c0402589ba4702011c7cd1ab9005e43f801718aa0094b3c88de802f005c0308c55004a14a49af856d2dd218cc9668609049a241cb2386cf120630cc496401780c2005c05f8c550046375c09580250a5201b40358bc328c251e4b3b4061817e0094037806d00d6008c00b80cb024a080437f944d0dfe009405f80170046032c092820111360184038806b02a6055426c8dae80c3009400b8023017e3154065812504024c7403080cf285601b403582ff1e491bfe43f8061004a315405f80170046032c092820128ce4c74a15806b24de372c067c66b22b1032e012888d0abe0184267930b18aa1bfc44a86f3017e033c06583cf1c32178c1b19252911b22540308c55004a008c00b812b112e518444d85110ca6223244dc02518aa59e4a274897802e02fc011812b00c20094a15806d00d65b0c10093f71d3e24c4a18489580c2315401286f90dba225444688f91199225662a8061017e1be436e86b528820094a15806f00d6008c00b855f293e04941008b810bc615b422d84830f32225c451889b1cee225247cc061017e0094a15806f00da01ac0118017095e144409596c304021e649fb94311d3d1bfe03088f90049018637f8c54804b3154012856d2de60182998c371071d15e628b8578a60b0c2c8d24c5598aa21fa84dd09b208e184485a52fba96a4b562b68716a273100c29d508f8a2644e27a3d02b1c1a09a48304ec784da3d52728c26718e537de6fb85bb1be536f6126863d29113566335865e98ab50ac18592d4926301bc035893118aa35b41338d6e98ab09a41398ed492731b0c2af9310926301bc0358ec51ad609b476349179daa35bc1348ec691f302fc00b806d00d60a0c011893104a522364468917127223e25e1c06f28c23b8249cc0bf00de01b4011801702763d44a30893100de01b4035813b2896361a498c2010249249e28891309243) (ReplayFast.packedGroup 6 0x1994aa649718d9a0bb49d3494b92e20c9c4a54b9f849a2e7a2a1c6e10cd6150c96249918dc219ac96293f30e3211541a685aa8a87150c384498b9322262c24b898c876317c41d884550cca54c250dc4911435308e86d8147039e0daa603cc23180d2646248848f13214a1e24b9648966f4ff49e44a878a3e145c5434a2984c2529411296ea941728a45058a112cae24c21f0c3e107ce113459b51dd98360daa74ec4770f2d167e37283b30b3d36beb8893f32c4a0a1c8ee43ebad260faa629cdaf0e3128d66298a350005364e74e8d92a42b1accb7551dd8b320d4a3dfd2950f7d45ee1ce8920a21b197c33085f707fd1efe8e4871a83af06040eb87bea1d71c9c3a680c518c13f06229941316f536be943871697eb3fcc04486ff26de00d22a1c5430e2d2d2e1eb84c68c2b179c30a49458a76435c2488bf48f5b1b849f987ad0e3122365ba863b16e504de2c6888d1b5e04dcabe47378cd243aa2bdd1fb0af61cda19ac335128a2d2a655c5f12c0d12e61c484b90b0530ae02e805519551a0634080d686b30c746b1835897ef2fdc6154f15a56a06ba781cf03242a35f2726c565244131761e785e297bb056c6f543f787ee0cec19c8b8287ef2cd419b8b44872b0e5433483f708ee10aa5d1c1790aba12a41fe8552973b0354aa54b85903e180a5b8d40d27112cde07b848a866b2e8c5e8833516e11c863908b9c8b4f50542d347218e420cec59b8b8486870d0c5ee4c5798ae3172655c4770cd244323e5c6890f9531861db83e298af318431d864118ad30f68ee8c3c982f305c19e4c43a7b60f8a61fc6cf195530be1fb9290975b2eb42a74c298f2e141c1f0480190a65a1c4004c17982e0d0c31a954925310d0e1a18c3f0ade30a260bcbdd0c6a305a5eec34318951a665ee8699188615bc61745098a060f1c28442f99ede422417c90449c1f3c548bd8e0e9aa339346a84f0d912609a4a324f039f82055c0a88ea29e033c347818f00a8ab09b474948e38be2238a6b5cd6b04ce35b2965d19306d509461288f8ea42b5bdc6cc4e4d9c9a09a45165103a08e05547a450a1af06241406d8e868c1b440c306860f2141440e820860b2099432e856909708123a2a841cf8d1f0610247254ff38cbe198404586fe9fd73fcc70781511f21372e8d1836a91173fac44594551b953fae81c92cb2001318e815908104e63832485cc6304da242a631cee1029a3d42627d1032429306e06180d1040d065e22885dc825f3fac09781969827318c86990830d12432a1bfc4dd21410cf61bf833c941f436cb31871a93b7276c09d8a0e867b306c627857f06790dfe609837f067946fe06a91beac1303e42455601a142413430790baa64315dc619520b9eee3dbc3448f5a909321242f951f58abe14ccb74849b25fe1b7cae283bd116945f608e86350bce1f9a803c55f099e4c84241900723ea482c8be4e8d8806102474643ab887a0eaaafeca9f154a1a7c54e55fb867653ba037c55700dd465e2878930920f45743c48119120d0ad6044808505692f8e969919700692f7e5f1851317bd554eaa98aed0a262bc2af7c3231ac605faaf2c56f1bfd079e0f38984abc70b645464a6d85b629b2aebc657216557461268ad2a32f05d49a99196ab8309b48364a6184662982addcaf112622b82ad2c9c104662912428c49110a15056192832b14c1169e5358327170516962d385a4a5bf051c9a090e125bd266e01f9414930b26140f8899a8b1f155c2c7535f86924d7a34fc5190d3d486e070921aa42f03b490b4c338d9e30ca0d1c0db034549fe075927ea90703acad244c18982520a030c1d700c14c0e2ae93029c7703e471d4e5580fe3952960c06725814d2e031934a8757039c1d54c6585823192a8ec6432a39166e251859a9867190c61955af807e1d8aad4c0e92ec1002e0df800a8b0b111c2c2425784d2095a93fc43b24fd56960df95aeab3b1154b89491babba246a489c26d12254c76aee931c92ab0cb40f88964929f25544bb8327129d252e194894aa4b30dec922c05d073d448689081aea2f705347c849ab8a16178c1f9494186a20d3c922493d927a26ac4a04c63a4b2318a532c6e9260927de4fb86451749241e1c2890692f745ec4bd832f14c945ee193917aab13457498692472735560e56a957f864a2b02abccf2516d15186a308ad0a93f0e84ace544b8182512a630cc5b0c6e3182250c14521c21284a4f5563984218dc6134bd58a462f525fbc5170a3a2fdaa74d4e92ac62522abbc9cb0a3227127cecf9d065e257c28c8964aad32a9428c8a9eaac70c9c4ac555b96ea18dc5bc55538a32143c57f49e596ea19144f255178dd24cda9c2c45123713f8636586cd16c93f7e2af95109e574e144b34e618a464c02012cfe71fc639847ef8fe1004a3caa729d549182d393e2d39250969f1b343648b7289db13b45a74a2d945a393c7298f9897fb55a45fe4a678d9a55e21a1c3430ae6545a502c327157918fe31f86370c8a28124a9d55312a60ca45335553865e0c9c4be553f927e0cbc4d455338ace5442a91d6c71589544e54c83271481544637283b30a46126c45a92feaa0315b42cfc59f09465a8cac444a580621294b4854ed957a0c9c528435b818603040fe835b06d52dde5bb96c91489163e0fd858ea9d30cbc1948a42a9b70cbc49f54cd8ce24aba97cc30b25f1)) (q (ReplayFast.packedGroup 6 0x214c32cd4d10dd916260cc88250dd24c142c491d3109a2054374929b04664f541c285f10616407ca7486e90616157c3618709262a14b483e93c329424c5c35a86bd2bde0cbca52865912ba538c6af45898a5a1ba41858fdf0942162480d89358a2e292a2c4c58908312096532882492631ba4b394825a3a6213440a86c70b5a29442328b672b1656f449845ada3a6213440a929b27aa0cbcac5838912b91196a48894d0c0d0666374819908ca08dc33392a9289d11960cc84650b5a1b0c4ea91d3139a54fc42985670e6220944e789c31396472c14f9123262a2742412d36b126916b674584650332474c42988250d861ba41858a0b0b5a26bc119901f262a195a4d7ca5314822db4339931514a916b68e9884d102a159c2ac89af23a6213440a89490b5a25ec5274a0b8d86282c58b8a5115c6587c98a8b229d172c9c86691cb1659282e2b3929a935f52c4ac0446588ca275423281990dd20c2c59390cd203e26bc32b850b14153a264b7808f15d5282e1b38e17171e588c1eb900688cb1194375c6e9260a54fa232c4650a16474c42681990abe1ba4185930529424a6c3758815046652c4b1e8e6c93674c5c803446583321194374830b135e08cc37549af8a5a406a375c6e903320c2c2af86c3262a2954760867314a516265b48a4a88cb1ba4982929a83330664a2689cd0c6e273a0ccc1992bf211948778b7b0dd61624abb46eba65e114a2c4ca1704663a92232c1992bf21bac42987310b12282ca1589d508ca27444e7900b138524d64dc89b70ce626ca232c6e9126a199c23286e786160d9a34dc1792aae50e42b686b12a29163e70b836a8b131ba418583671c2e40dc6c083df171d11961a3834528290666374830b234a1ba4185812908ca513c374830b033257e4ade869b0a4e1b9c2c78527135e16246c049af87be2e3c400c26305a60d9a34dc1290dd20c2c80d84591ded163ea6d89ae8b131a5413087032bb10666374830b234a1ba418581290332119632b82371df6407c22cd25d065e52420ccc6e90b124e5c3748557033211642e7967288b31a6c2ab86e90b120c2c241858f028e3f040cc8683025216d42ef8789040602bc4008e8901aa10dc1fd826308b2425c77d90cb215a3dd480f93751d16429c82580fd08ca01f41b993870fa511661e3845890031ba440044598f123a241fd84589d134a0c1b3419982521ba418594a120363a240cc8ef6908f34743844789810e022c2a84589a88a0c2c95a91a50aae162409485270bb614041e282828d371a6c1c2884720fe1e24afc959d244643bc5bd93d5150141fe1c2869b108e486437486e7246a512c2ae814306160fccb5a85351a32584c0bc95e120fe0a0aa18c33b28c54866afc9683289e1bac42696852535211e374869b2bf20c2c42391a5272e4862423c6e90d360c2cafc8fc1234a211a7e0c4831bf318cc9214847a72e5a1a34dc69b0dd208dc1c295f9108e1bb442688151bf25a2cace4df98d361ba442382370cae48d41c295f906165ad47e0901f21660f546fc92190aba584c0bc942b04e641da90cc6e9061608dcb43419983325242423c3850a4e211c90c953d2489211e37482372bf2549234dc6670d360e14b4988470f1328cca188788908f57e4423959cad2748d4b5a852724325a4c319924aad271ba418595f92b7a5a1ab45cb7b070e114aa92d29b2a4a5a1640a83870c0e52441978a528f13459442687e118621e22aced5f90dd6213440a87e10f120e1c9848af48f132c343c48af28d37199cb4283852bf2567434d9431108f2dec42384528d371ba418594e9287234641e683d30d35567691a96b5070a5674b41968aab3b128ca1c92f32b3a5a32b45c6e9061657e4a279687a46a5ad41c286eb109a2054b4583d32d0e3beab45cef72d0f4fe41c387aaad0b120c2ab9728ad0757e4a1890ef2d061464ac55683942e181c94d4197832e178ab3bc5470cb928e651c9544a7cf08042b193e69da73b4c77682731af931761e98c5c96a70a445a9553b879e54eab3ad6db0b360a1c1584a038b1a280ab36ca47064e2acab32c33b2db907760ee8a4eacc324fc19489beacb329341978962acaf561c52044ab869212aab24c32f12c9590e80d8df504e641d2b1fd3170b6558f64b4808f15c958c67008964ab7b1474ac54e01865e293a5b3c32f148d2a260ec80d694c30994445497f8a3a24c24bdc5731c01254e2ab854e929f1454ade494b87122a2249ec6670ca2492a400c97b1002253c4a5893d14c2254a400cb67146625fc400894f127a254c40c8931296229f2530d413239639fc1c48a60ac472e3c6c083df07ae4c5a315ceb91c5a5294283862aac3319143208a3cac230304b114bff8d962ffa237c46f0869576646f9178aba717c4aa64a8fa45a0f742164a87950e2a3aa08d3f30a8e5042abec3d70869552e91682b2aa930304aec54a1815e52842f1546580a6444cae94de188a21c726e9cde31ba6099c6f05415a7fa1a5a9d3c6330bea090a90ac3f501ad26ce4d689b90be626ca721c28b242a390a9b7c28f01ad1da63b49602a5f752947a8529990124bea501c8e5090a11cc9af91d094031b849f9871907625c224fec87b06664ada428c5e710a126be4da89ad135e465c4d849fb940627ec500869f13f93ed61a5962497db0bb47da4be797da146c5f346658be2) (q (ReplayFast.packedGroup 6 0x38b6a5297109b57199c88d4da98c665c326c6c95f0d3e25724bfcc0d0a3e25fa655c50f143130be525832f12c1309e1a4962496db0ca45cd4a8b95ea16246fe4a67960a45145554a218a5a157c1b181df0bc6317423995cb2c7d21a631c8b6c8bf317e44344a018ca232aa4c4c6c31c9917de2fb8c2e91f3158c890489586ba51e2035c05500d51e263c488948da31b446d548a98ada3fba27dc18509f51bae0438d8c81bb06e406e428181ca0a0232fc5591d564c2a170c6eb149d066618588f8811b0664170808d0cbe25ec3748ff70cd65b6c15b92eb1312115432e86ad1151262633586e90e2e1aac454c37d2ce51c5635a96aa8cbf1c5432f819905c2023437486e706960d249828989061622a45018a0091531ba44544a038be21994aa6903b1525262637481990cbe1b9c1a493f3061622a6a158e170cae360238ac19905c20234374897b06960d24454830b13121c546d48a68931325ec0cc972b21b61ba418582e1011a197c501855d27e61c5c32b8e170d6a407c82590bb1eea42dc2a68a17244e427c48a84dd17d6309c510961f151525ee37486e68cbf066437493cb0cce1036373834d06965052170c6e90c665c3411b93a70dc217c4a5287192822197c381939e811b25ec0cc8ea51cda06644bd89891c5a3b048ef91a3011a57ccae98a66811b19ac37486ed109a1f3c34d94d729c20ac415b808d221e1034b8382e09d8319ac374871905620adc370910f05c128165028ae69d4b24fc1948e8b9c2a26fa744ca990652255a716c19912f639b47169207127257cc376884d0fc2535474781eb0d3539b64bd8e15033138b65bd81989c2b0d24644c28b1d7652ca5bdc6e912ce0ca44628abc931306644bd91691c662decb30819912f619bc71993ab221e45a46448b7b279203cc93994d71d1e144c4c44c8989064f225bdc349050a0dacaaf91591bc24f225b3ca4f14964b745264a87949e291c34f8a4892f725eca744a438906168a4bdc6e90332231618596a88d03144ca5a458b90ee158c2c586808ebb0c2c68c431387122bea0ccc75d06262c9c57589d50c8a066433592a9125a2bea3aec31312de0ca4562948b033119661948ac48b5b0cec8b789710ada3222207ce070b610c4e0cc86e9062618cc32c4313948606642d6875d081e299457088c50cd6474c42687f529162b6c559891915ba59d456f939b0ae60c4ca31440f833219ac521897b0b5a1d74954840e94cb1b0c530c56726210b8613282e0881f474c426881510a61cc45028a650cd61f843e782b1056e023420783ed14c24b14132440f881a103c1c48af094cb179cae1858308be2bc2530ca0514c21a7c206970715e929865788b1903d617c4aa68afe948706642d68a650eb925ee0cc85ad0eba45a4a45866f2db625ea4c4c6970d2a19441ec8a6092ff25fc578497b8dd21b9c8df928b2ce51d764c4875d12f625741948a0ba9162aca4bdc66b23a6214c398884d0f9e522ca7094d708be570c15b808d081a0fb49628abf065225a2412d6dd06665bb23aec82513121d74a45866b29ae25ec4b186970a3e116c9da497ba9160ca44bd8ab8940b2c6c34f8af6935f535434f94d6931324e4412d48b0d3619ac8e9884d102a53541c485830bca209404682b6904b474c42687cf124a103a34dc95d06522aca2d6c1990b5a18cc3748659ade24cda2d6cae30cb2474c42590e310a61cc40cc8aa7162e20942d6869b1646117cae18b2110da54cc55e8e9b1601209632c8b170332474c42a880f10a61cc45bd85ad0d362c8c22f94b5276a570c2b68577161a2c842cf8b008d372a9c8e9884b21c61ba48b486e706664734a3196dd239e15b4586931f160119660cc86e9260a16b64b3832929162af22c4cae504f70e2457a4199833218ccb869516833309ec2c481990b5a54fc4e189cb28564daca9989d1138e209422f908f139116b62c4827b0d8616b452c8b1f0cb2214c575832f0e6225bc4a68567262a2cc22d6c1990b1209ec2d686c723a6212c3f5869b046643c4351898915c20cbc4ae8883953a54cc4418adc93131b1c2d691d3046643c4351884b0fd6214c3988989129a26bc2b3936b155654444418b04935f531432886671bda18aa4c4caa52c9254ccaf48aff0416389c55d882516151a6e52381990b1209ec8e9884b21c6293c34d94e92a2654cc5258e9b14851a6e0cc858904f6474c5278855101e1ba434d936b2a662a1c41295ed296a2952412c567093a512c0bc8bac8d37293c8e98855101e1a6c375c94912f6293234dc5592a2225244a78a4a8b5b27345938ae323a6214c3988a5125362c5c4a6936b164509ee2c4827b139a270c4e5869f138909ee2c4827b164e119657d8aeb0d3e2c7a13dc58903321b1c3758465104a08cc87885e50b5a2b8456d966d0d362b9c16d827b048e553448c8adc8b5b1b1c8e9884d064e11944298731102a16b45788ab50d362bdc4a6c2db22451a6e32886670d3618aa412d1d3109a20543638a49148e16b670a8389142e181a232d1d3109a205436385ad2b1611947008e1516cd1bae3758b7b14a22b8c5028b1715e658745918e2d0cce0fb434d92db16191bae2d68a508b131bac41285890dd225341859305219a157c52c852d29423a24736494d8b122c9a412ca650b122c9c52c882515f60e241978988904b2c9c86686071032) (ReplayFast.packedGroup 6 0x1b9425183b30b5a0cc22bdc55d0cd622840f0948923be2fd22a0c6e9260a032a23ec51f0a3a2e6223ad5690d9a25fa037c20110ee2e048e8806f28764d7208fc11f25a51036577892d15bd0fc69f38a3922fd0d6e374835b011a0bbc9d4866f08190d6e06582ef0dd20234373835b29564eac33793c923be11d412093cd2506028402d928b25950d6e337835b05165a521a8d1df04810d3e34d8bf085df08f4046418f8cd25c9a0c5d1bf25164d3a0bdce2d2a9904deb8594a50be9032e0bd80cb240a30c4065813d026e55b4a64886d013e2174a97409f8cd20a2c30e80a5013e17dc04292bb263a25041fa8660826f04f4065813702f653ccab694f5051617dc0c5867d0666063a0c5d56d0ce621b4a974137827a19a409b818b279605ec6448351069e50520c5c13701962334397818a832b0a2c2fb818fa5c61bac190418ba9a21bb442590e3299253cca75857b159a209454d417b8196532209bc0cb2ad9047e148931c819704f4065811f0c6648fcb4785f125ca1904a70411f81961904a6280cb027a11e46fc40cb831e047c0ca8e15032a04dc09e94d71d12535428c86cd0de237f44268855070a1fd440780cb05de2644747817b03160ca455c42ef827a19c417782318be208c2177c5190de2213474486cd05de0ca4a868ab885df25644b1885112d108c6b8583b3294a54c2065c67107f2032c9f293af0d561ab404f8663050e29a20cac195027a25bca688afb04620bf4a868b14826f04f433885610e121ab4972813d278a065411882ef026e3a24a6a86cd0dda2134747848f175604ec4ac817b12e20cccb1242ef9c5e38c2118c65912dd047e08f818f931204f20bdc95912ae258c4b4896105da4a1a08fc62b032a04f408f894914b2292452785190de237f442694e9070a1f843fa817b149a44140c793732bbe2d9a08fc62b1f3a065423e862b29d256c409e86690de2213442988150fc21fd4398832f2c625314ac5887512ae21c498486cd070a05ec4b18491220a15041f692c52b66179c8e594b1108a08c414f82ef0d22047c3e483f082f70d24aee855b02f654ac89e93e50196168407986ab2ce2035a315d4e9027a0654ad8856124421aac3588349225a59c4ae796df257911f60ca94e9119a12acad842e18f6247e211fc47d0cda1a5a0cac13d0cd2474c42590e3109a1fd4363823f0e5e0654170862b065220c445193990ae61c4c19996ed29c219cc55f85f1112e125c2488ab725025352451c6c729ae522c84892e49063474c42590e316222ae497286bb0be24b8cb058b0e8c570b840ca872f047e04f433491d31096438c42687f50d8e228c4b193990ae61c4c19996ed29c23a24339833b0c5617c444b8497092225e49408830914708fc4b242e1832a04f423c93c8832b1cbc11f813d032a5314451832f05c1228eb2c91d31096438c4b293990ce6228c2f889689147474cb2c89650cd221343fa8897092e1244ac59281185d225e49293e2832b1cbcb2c823f23a62154407884d0fc21b1c09e95ab2b1655c42488f9d096e0654a4893dd112d065670081952619225ea7483112922472c4d7472f931a04f217ec3f902d6228c35c8896847f04f433491d310961e7c3638561131a488495786af0d561ab44c788cd08ee08fc97294e111c63d4c19d82ed0652258c4b4946312e21cbc17e856d02623a3c12385092f2108feac5965929d21ac411f9521185e15b4293925691c71b1c4ac905929aa45cc55c48cd827a19a4957856124421ba4471823d2a7e0c2cb2a88cc931f04f42b092210d5a3a24972965692ef44144bb939a931b032c356867e92ef061c98648e388fa4f22466d25d061604a464f48738ffe4792418c98f131a59944bb469b98961a7c605462b933225d44ca966512f9118629689b2827b04f4315813d153a1b344ae8e4d045a0cbc523866b21e2118434d462b8c8a270a09ec13d0af70d74439438b8cce492a09ec13d1c9a1ba431993372de208f209ec38b027a3934116883087170e2c09e8e4d045a0ca419788e30c561b0c11e857b119a280e7da93f30a8621b45018990919b472c70a8abe8af7534452c8ac50af643c2315ce4d045a472c543862b042e281446695690d9a4dc41c48bfe919b233443694d491c7393411691cb11c61bb442688150c0e0e247528bffa9aa1624436958a91c71b34af994d12cfe2a62418d1cb15a6559c43694c88c572c6434f8af487171b1c09e8e4d045a474c19491cb21e2213419785e5102a181c1c283890c5620c41c58bff135e238c11e8d8d08be21b49ff8f389b1b179497294d697ff29549728ac08717199c6f6838b135f2afc97295b2906326bc972958a8c573934752958b29aa15ee3358461851620c209ec461027a25bc4ad89570d9a3934116857b0d86472c3768969109a1b8440a87190c0e0d241c28eab29d2238c2a189908af7257c6c6919712ca481c4b0413d827a1186322893e827b04f4726438b8ca218aa09ec22d23a6213440a860707120e2c1c28855101e1b1c87885eb0bd21a8c8e5895710ea21c44b4895f1d56259447189610a26413c2bb913717fe15ec1a0833f08c204f48cd48e391c6398410e8f209d570e244af8ea5927208f22fcc2f10bf127d632389f490e70cb4439475b8d96465a04ac0950eb65002736c67310d13936046956d291653226d7c86d1b5d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x383c0a7815b1b311e264ef813b14391de63c984ca87070e0c32e472f9ba64032389c2df2bc51bae70b91548d37276409d89fe8d23093409d8e928d1b3af46d9814d1e5d19f603180691bdd19962b186c12ac2488405646619dfa3ba232cc3df169518ae82084472091181e27e8e590ce61eaa2fbd2711f3e49c472b8eae8bd7151401345e9ac120f8a2d6c55b178515ee2bd930c8b1315b489d457ba2be45722a0c6cf113d1336360969a8147028c942447b929e4c94b0b44758aee16fc992951e88a715b4b5191ae8863199c9564117a50a045c1c283ed2a3110ae2b68500881b4cb48af894e8733295411989d0859318d4997867312664cac40988150592438c41c951f0d1a1a3c2be892283f3148c1cc81f887eb159c09192a509990e66091839d09990e56091917a871b5b34216430992da2b0a148ca57064e2b0a147d1bb257d0a365c5902885132fa45ef41ff818a11ec63040b985120da2052c0a5073602e20fcd45d1d4105c63d3912b048901b603684790b4601b6065817100da04cc7fb8669255a029c2b48c1503f211d2036c45302e211dc03640a3814e15a499c8541036101b60b8806d272e142c0658569240e19a4051839503fe176a051c569014653620ffc17100da4e5c2ca8015278a032c148828e80db005406581ff00da532cb4d406d819607fc09980a702e215a414685cf131243e4a55935925d201b2146c0a70ad214b460a41ff82e219a406581ff0a5a0c241cc8245034e10c20ffc6e9002a0c340b880cb051a11dc1c681ff07ea08dcaeb43f5a15241d420086090be200249a790b51c7e0fd4945907b087e49e4a63438d851a0c263748015061a05c433480cb0ad2545c8598477061248b4abe4309847a3f946fa964313820544b5d838d1ee10a360b880150dd2032c184828d047a545c1868569081a3474910440d8b9e0c342da86690802195c1e983df0be210c49a7837d294a2e3c206430988ee05c2146d5170dd2005418681710cd2032c2b4884707a60a340518430851b0c240b880cb002a0e549e286e9061a19a42b483d307be10c41b2842b07ea15ec14793f3023e16245f19353051a035a2c4c23d0dd200541869633005e468c5c795ea8af72e349108e81197e05446584291a5760a440ba9318881b345c68d8d1d087a0f4c1ef8c05133631da184c17108ee032c00a86e9061219a42b485df0e122e3465f8cb102a231dc12183df1a390a4637f829082e31ba499b801501961ba40b8857b081a4a04af4457b814e0c242c483f927ca15ec08b4589826652ac05386690ad24aa49ac806da38601b22bdc3cd079e42ca0b8c17108a71b0c48880ca82e30054065817108a62dda0b8c0150dd210343788855101e21343fa83090cd2032c14795992bfe4c241c29597092237fc2b981712b25114e334856929f6114a147c01516ed05c633489110d621ab468e8d19202205c41e98365051d11f61c493e92a0d0da62ae96a30f110d9623d916a831f18c41e38628802b0054319818f2de2545c00a418f85de005431986e9247e4cda0c5c66925520d94b5481fd031e19a48a1818b06cd063e334818e86cb19a41b4914306c902663618910802b02644c480148133026406580150ad21ba449881fd278e0c2c23e818fa286063c99a4541820e5ad223ec66900290e368f18f1486cb0d241a68365013a063c9af43658ad20e343bc4099819600541b2847d0131147632b8d1c88fb15a49e381f708eb19c4053856927c204cc144828704820e6c23744658d5a5a6a1b2c0cb002a02643748541081a4ce405385690362041cb5a92b525b20c2c9428fe907b2511c7f241dd81ee45aa04cc0cb002a15a433481dd01324f1c23281fd03ee0a3a04cc0150cd2032c2b484651bb60262148d493269e0a4401a409983ba1ba400a8669019615a41858365051e02748a480990ef205d40954365868e0d920eec0150cd2032c2b4893103ba1196356870888a70fe4b46440d8a3a147c578428f8cd24d3c32e828f242907760f086e90a82005433f840d0de2215440784532a4607749868a4c88a71bc442a880f064e2aec562930d1571103623e832715090e360d881072d6a4f948bf435b8dd2539200ac0cb05de2994177808d045a0cc400a854106b6142cab4955323961b3422990f11f4238bc2f283ff02d619921adc0150de2213440a808d045a150417780cb06b64cbc33594a505120a9c545824114064fccae992c500b61c1416581b286b7181c997866b2e16162200ac0150a16023411682ef01965344376884d102a181c1c2835b0ace24e4263849b2bd10d6e046822d29a21bb442688150c0e43c42f291cb002a142c17780cb0b1211d433583310ac608045f9969929121abc120821b051a5a54331858b1d390cc6019950a802b02341ad854105de005411686f1109a205430383851cca1a9435191cb10961faca5580cb06622bac570888315c90cc606585670de2534442a880f10961fac3cf95cb06620e345988a670aee2c121c6d4b50af646ba198cb1f154a2bfc1058e2727762aec5858333113500562a0808d045a399435286f129a2212c3cf84652bfa56ec8e2808d045a0d6c50282ef0de2213440a866b1cca179435187f5112e472c30385892bfa17ac2f48855101e1f8414a94ab01960d740c2840d0af6230c56d8919096e0e3408d8add002a) (ReplayFast.packedGroup 6 0x3d47398fc70b7a012481f8409000e06140c981891dae3eac545817f208614dc21c82e12931001e0778e7314da4114024903f0812001c820824f208e03d47e385bd206a0364936874b0fba11b434583cb2095012600383bf2081001e0778e7300fa03d47e39035049e411c0068a6d208a036405e8ce1009240fc02980070802101482183790a8e5bf450285371f5606240dc81f502da03ec080887f02923d220fac43b00d216f43b6876b0ece1f7405d87711cea0b5c0fa400794da411421d80f51f8e03bc739824f208e0034060927f0fae1f548db87c70e8a51cc76b864d000e0e8c26884d9150d19360778e7301ea3f1ca398ed701b203040498b67030a062429b82a382fe3eaa024c0f51f8e03bc7398a6d208a0364204804524fe1f5c3ea91b70f6e1d1446993310092024c7a484af1dae06144a8424f94da411406c864d208229a4739824f206a0a8c81f840907be412c34588430fae46dc306825a85470f54127ca691ce629b4822864d208210ec0068dd1180a40d412787db14462f7c1168fc7206a29b4822843b0fb618cc01c80d906e20a8c48e8a3b0e8e1d2c8db87b70fba362412d8391298e11a436a8615103e52f251dc0c5018640d42e7803914da411406c882b01260a5414c82db030a40cc421820926ee1f5cb5491b7271213446c442a38e761d14151882a944740d47fd8b4b23c251b2127ca69206a37447398a6d208a102481f824f0e7a0f4c5f1424f880200345348e7314da41142029043081240fc1bc8a051f5603143269041180a3f1c81a843b00d215b43eb8bc108be302c9c485a307a640142e08a23049e28ea605c4eb1e920704a03904c980b078443e4b6781b20304a3980931b9a2d9a534c00d01de03c443ecfc714d23742326c00d14da41141dd84e7207e0f1c825887d1ce603bc6e89005206a4b1c345873f09ee1ed482192270c12192432685ff00da04f47fd809b047921f681a83bb207e29b48228409078e0f246e887db087e41323edca6d208a03648258be30d164802006c00d0afb030406180c514da411482485bb1f8e456473980f51ba200e481a85b7208e15f422f8409207e413416087db10fa0f4c71a47dba08a102481f9035052a0a8414c8ffb2066017c8f4457d8182030c0628a6d208a16ec7e391591ce601f407a8dd100c640d421e904d05821a2463294c70afa49943ed4bdf87a640fa006d04917be41040068bf51ce52ffe442903e97eb413481a807d00d229b4822843d01b2030416092170fa620448da81c91f563d240868140801b2f7c820800d20912d2e6e88b8f2eb23fea006d03514da41145a580f11f8e03bc0348a6d208a10f406c87d70fa646dc5fa800b236a00344308fab074613449a04bdf97be2fd681a8be9858241325f1ce3512392f7e82488031ce603bc0789035178237440318fc714da411421e80d90fa646d40ae88611f564d0c8234bc194da41145a5d2172099200e5369045209210f406c807d16963d2403281c910221d5c3e9880308ce10042048405207e410c28385370b0213545ccc3bb208d2d2e5369045209210f406c8b4b1f8e03d46e8903500c62e648da92b51f552eae0ad8ed6973300e4536904501b21ce43e9807508ce38d420483bd207d2d2e03e8a6d208a412421e8b4b09a22e64005806311d637425ccca6d208a03643e98467081240fc1dd9047077e05746e84b4ba09206fc03e8a6d208a10f406c8b99102259443e9853708ce10042028b4a9733018c6e883c91717411c0ac949b1dad2d9e76b8a8b20852d2e2839042951706140c48fab020e51f2543d2751e9129b607b80f90182299a534c86102ae13aca608ed694cf3f1c6e8886102ae1e0476b435386a649ba51ccca70e11287616d823326d902e633582b7249e028405c4a11a4de494a2bdc1e90af50dfe85c837f1eed129e27f8501094e48c2397c72f111528162a58a9294070dcc20387912cb6024a4ffc45126891b2636492cf188d27e600e970293d314dc2d449df83fa035a3b9c9d30ee6295a2bdc51b0af527666aa8d5b04ce355a4ebcaa5153e188c55049b3a0ae13547a6499b8d7e447c089891e933303c4ab2499580d2020c2208750931f1d2c3ee8747236e096c42186090d06195a4c2c1b50362041c96c4983ab4a2b4244ac983112a07a45e6497f8a5623aa0f3c98503d2079c5e7497989de05124b8c6b50f4d244e308891291e723cc7298c2492db054c0aa8db8929f144caa7428f851e547a4a4d2fd0d7605aa311c50d0aee123c311485b90b659eca4c4941a7220ab48804353818603041a94897909a1fd444b485b8872100c42d492391be447a3b4d2610ed123ce7298c3c91d705140a3801b01824442471d0811eda3d942698f5e8e5f1cbc47188eb04ce374c26c8d8691d7371426c8d8491c7378c139826d1ffd23360e881d329bd10be0ad842f02aa3a4a451d6c31c6e228c6da81591b05228e71b96fb1ad121c64388f5f1ec238f49788f5c913f40ac840826720c121c60a988709107144428a8a108e5f1cbc26c8f3b11d6362a438cfd71cbe3f4c9788fd490bb23cc445485193ae27a2423cee71bba05347ac48318e2626c44ff82dd14451c4e3898a6d17811f263e489f8904b40c4709826920cd1f266b9815b029e363a3c9c92f0f261f240a7815b1b1609bc6c347c9921637541378de48f27)) (q (ReplayFast.packedGroup 6 0x7d2008d0351ba2018c2048045070a01f40038fc7236e1cf448e8be3258e2e3c13980111dae016c00980412082010c9de84f509de506a021c3c72205010676b80071f8e0dc421d83a5266236241c886d5095e13442f38127277a4ca40ce8f4910423eac0e08c650c29004e76b806301f604140838f4922063eac0e08c65078e41041b8843b074a36241c886d50bda2e1430a4011800e3f1c0ad814d208e3d2400883c7208100466c484d1295652fa005ce730812011400880511ff6002c82585ff206a3604a3680430e8e004c437400b87be0f2c82392f12081001e00080071ba2002c7a4814b23fa3b5a008c0012221002e0038dd10002002c82583df0081002e00580071ba2012400883db208901260038b8b1ba101068238159104e3b5a008d34109a24d0c1ea8805208240fc824862b1b1216ec8db87d7241240d2005c0071ba200040058ed702b2411c94683d5207e3eac76b818723e241241ed83c9208a18ac07585bb02fe48b4739400b800e37440008826800f0784039815702ba218476b9047020a25e4005807303c20574823887d02ae3b5c430801103b6031c82481bf020a038c4428145207e18ac820810519c2134427284f1000e39cc02a887e8023010403981e102ba411c43e81571dae21840828143002239cc291963280233eac3159041209206fc0718189007204140a184d100fe018c0008885207e49f450187bb236e0044821404180e6078495a886080231d143a8926d057246a4822400b801639cc03981e102ba411c43e9049037e055c76b8861020a038c8f190e112f21344820862b17fe001e81e807d00c6001c93e400b8d761adc03981e102ba411c43e9049037e055c76b8861020a038c0318ce100aa299c0ed81d51f5643844bc800b0a46523a005c62b2082134403f903d00aa02140c2800b044e00d41b780070745002e8209033233a5d7c0089484800f46dc3a882cd209900060608007000239cc0778a668003052482480071f8e29b482285bb087a036403e810108ce1f543e987d90e8a1dd4020948301260004005903505aa025a020c0411dae001c7e38049018206140c482a2820329b48228409020240fa020ca6d208a052482480071f8e16ec21e80d90082064c0bf903f020247640494101809229b482280c508021014a049042800f040476b80c1018603148ac8e7301ea37440a49049000e05340ad8f49208e0504820857d17e9040602481492092001c3a48fab038a0404089821d0481044e06080c3018a4564739807d01ea374401c903514da41140a49049087a2e3c5f490a0820340d406080c3018a456473980f51ba229b4822805b00ba2e3c7fd903f123a0a84040d1e1237901260a480070d7a29b48228537009202047d5854f0e0e156c0808e73031206347e38ed701ea40d4089805b00ba2e3c7fd82b7207e0a8420489ac8227001c29b804901023eac0808e73031a3b5c08481490986499a080c149000e14dc04084c31f5601240c280f11f8e061c76b81090259020606080811ce603bc0788a66810340d40038049030a044c060817d063640cc0408317207a0b140a4904903960a640808dd101ea3f1c0c982931dad040653690450292412421e80070d761adc35e80d919c201cc03180392f063a643bd8b8f208610244cd903e809304040244141821e13bca5f4101829215f2024c16d1ce605248248049016a200c5fa90408093036453690450292412421e816d1ce601247e380f51ba240d40a0817f207e001c2c084d1049e3d24784903d057e04020a0c0390ffa1fec3d4873d0e8a1f6448e809105b611aa024c16d1ce629b48228149209210f400380d9018207842dd81411e9205fc81f886102a60122127c1492092137426a8b99208105fe20491d924d905b600380c102da0506087814082db03c40778860829305fc127816d1f8e001c06080ef1ce605240c481931f563b5c51b8293809e1f32127c17f030a05260a4903f14da411407790351ce61024936874b0fba07d6a63904c829307d46e8804902da3f1c0a480070d761adc0608ce102a65b047a441f580e605fe0b68149000e1aec35b80c119c25b04430416d8292001c35d86b7018a030467080f51ba205b481f96c11e92440c0a693890b9e3b5c262853507a617020b6c16d1f56030406180c522b239cc5369045081201f407a8dd100c640d40a480070d761adc67096c11e920704632904c82db030406180c522b239cc5369045081240d407a8dd1029205fc415874303ea1ec42e79549059614dc0b641f5a56a440a0bfc0070d761adc35e80c319c20a5414c817e82db52648214149829203d47e3816d2082139c27c904702a63d220b6c16d207e03bc739804514da411420484d11b121eec3e387450c990526003814909a205b481f8a6d208a37440dc90411b121eec3a2803f06e21e1400386b70d7a031406080c30a0a21848ac8e73171e102451d41b989ce13e4881417f852640ca0b6c16d208e13ac7a483d5000e37440a68ed7021222120b6c50b02da37440ae910302b63f1c9248ed682db142c00386b70d7a05b41df850482db001c35b86bd021e13e4b484149821e4a52080cdd1007201f400380d9120a2e3c10e934880930f548234007800e374412790472206056c76b80c10f0100366708708800f093c823800d14da411406c80c101de) (ReplayFast.packedGroup 6 0x560a0d1c13d164505fe2af817f002a2c8a0bfcad50d860cac9888a54813302640bf41878a5a30ac122417f8aca1b0c88594c482fb15b4a7b416d849a00020a4c51b103505062989734825b1244483412781420aca089cdfb04da41e2081d6f51bf50406335865c81d7157494f40e7a3aa369a071c23d2bce02d407180e7061e4022073c2dd05b62702071c0b52bce08f4af5830f20120b7c52240b5abce260c05a82df2bd502d6af59639016a038c0588527142e08cc453959b2c72579c99b80b50a161bc442987312a52215c3d78855101e529c4c184630a460c3c68a907703e230d46fe8657078e0d840e5860920e20b347b540b5abce566c99b95eb016a09fc3668418816b566c99b95e72c72038caf582330162039c50b92072b4e571c33995a1142e260cb1c95e7266e02d4acd40e7ac7257ac11980e32b36579c058845f148e4a0468a8519061e41d2071d59b01c6566c99b95e72c721b2c13f8bf9087e1bb442684d1061e41dc32b83df07a60f1c3048ddf20de41c433e803d0bfa0dc41d287bb0f861d04ba78233045e229c391813509323d6c422934102063eba071c30f0a2e41d205ac9a905be0c1c03680cb148e24b4524852d2a6624d483a40b1938e08cc52540af9b3a3e8c1368fa6812f285c1198858812722a47fa90d080b3000448a960080933c647ca814f21a5010eb5f87ba801b4aec191400b83a6081a003c42d247a1cb2000c0071f8e00046e88043001641141e6903f078241041b883d92096003473980011ba201245f1903480931ce43dc934720990006005904507b6002c82280071f8e00042e89049208e0f4481f83dd078a412c820802d0f761ddc8ed922b1dae0e4c7fd4001800e3f1c00091db1dad004e09481250216131a000d047001641141e8903f000e3f1c0008119029e12cc7a481cf222a49dc00985690aba06847d58049208646a41ee939d27b50126823800d1ce6101c5f08c0d0a722f9c824911d0df9004e08c80071f8e411c0a78f49222a003495a81b2801b002c8228013084a001c7e3804903520032009c00b208a001c7e38049034e3b5c0098dd102b6411c1e09041079a40fc1b883d9209605347a48b8d0c56067c7d5803b00fe03fc81a900501ca4d2c306886a802701640038fc70092069c005904507a201341ed83dd24ee411c82590352de2004c343904c80b3001c7e38049034e3b5c00590450bb2411c0ad80588093002c82280071f8e00049168dd10092081c2ec90472206056c0718ed6809348b46e8806300164114715903f000e3f1c0db81cd03a607440e78fab209240f47a4807f029a3b5c39590350802105407282bf20860dcc221874f0f21002e005804900b348b46e840498092024c00580071f8e000402c82070baa158482387271755016604980071f8e07440738367041101260498049208210ec00580071f8e000467080970b6a039c1028101015e374405880590002024c0038fc7012e039c10280af016202d41ae8ce10016040414a9261206a2e3c6d18b4a81cf002c91680071f8e073c7a480931ba2440c0a68ed70a5a04a2057c0970b6a024c02490410876002c0038fc719c207ec0808dd101ce03ac02cd18b015e563c76b8401003601640a68467207e3d243eb8371028646dc26883a281d73384005809302023744073835d0092410421d806924c21c240758ffa8203443c885872c812f002c91680071f8e00040498207039e3d240058ce11ba2053476b872b2216462a049c049208210ec034800b000e3f1c0008ce1034e067c0d48ed71f56024c6e8814d02b63d2482381cf012e08340898101207e0dc40d481cf0076051c26884f109ca1e145c7805724c2497a089c1c5171a4122080c35d1ba2039c67087090002483c2148ffb272603ae1559035171e463c81940978016001c7e381a71dae024c6e8815b208e039c0cf8fab03520124820843b00d2000467085cf20921c240e28097207e01649078429015a2d2c81a82ab0e7a463481940978016001c7e3819f1f56069c76b80931ba2056c82385cf209207142da803b009203fc03f9041012e03ac821853910b503ae0038fc7001606a467087090126069c0cf841f0ed22e3a04bc37101ce10ec03a890526961d0443587dd08d619d48264093a45a002a024c00b245a002c22d80071f8e33846e8804901263b5c395918b0ce2025c071c05523d9025e8819551231601540d3872b247248f2049c0071f8e37440a68f49039e056c82384ef028d012600580071f8e33840248ed702b62e62024c4270e550106a6f871b0dc614d2005c0071f8e0004005903f06be37440208043a08e056c76b92492205010602081851ce60004005903f06be374401c903500863fec5c7878323c25d3a021c041030a39cc000800b207e0d7c6e88039206a038402f83d317c61cec3a281a3012240cc14a91e88083002c81f903500821a2c82583d300020d7c0218dd080830004005903f06be3744020904b07a6010e823910302b64dec76b40418002002c81f835f0c6640d4005903f1ce601f422d80071f8e00046e896a100725d3c020874124760eec3ee862b241216d410381b703a2428415f903c8083374422d80071f8e411c88183e902b60eac76b904903724ef2009cc0122122d32008cc011699002e739903500261edc00590351ce60044009c4090fae))) (q (q (ReplayFast.packedGroup 6 0x19543a493950a1a271c12691090c662c143398b010bce30cc2a082d50ada12cc77f450d8e924e540ca850d0aee04ec9be90b08e9356443a786fd0232442431986c50d6a1c04883939515522aac3398749180649ac9858195153a46bc999474983aa1d223a7d107155d1d263809109220e4e544ab8aaf1552469432a8aab0ce6275a3a3d22d00a220b2396cd951c1a137470246d18a2a1b4219bc33716811c8e2b392ff035e4d0483e852d17e60f4445146a98e461904354955a8e471c8c446813b183d1c8e31b863b111a1aa609d95628c1f36547a883bf0c1e3e12351c6c10e6d193e32794691bc9193e47e890a885f1a74217864f029e240234ec9171ad609cc1368ec48d1f3a9c6b3826d1d5119f60578da104ce367a33ac7c502aa008a327c42f28d1193622f85d48c570784770814b02ae3d446ea92b5254d185624d88b48c2721c47ec8f6302963baa073c0e71e4d18360ae81531b2117f67f68dad02aa3cb22fdcfbf1b4a056c75945ed8bda17ec7e282751fa117ee13582671fb517b67dc8fb704de3f0a201ce631cd2100c73345e58fc24c2489889928bb34fc44ae45bd88861454a5a880b109e43ec40390e308be17542478497161e2bd459585590b7a2cb474b86d1157e0cccb57889b2b6516f658785bd2a5e5684569832526ae2afa2decb0f0d8615642de931114a5175628a96268b7b0c9c2c38abe8b1b15dc596458b9cfa03b406f8d608b1344448c494410615004e00984ce8b0727142c0c11d127d15f612c852f08b615b470c452f8a5e157c1478e770c260e1422d83a1099e521c1f1457b892e15fc73b951f10c620543fa9139257d151e19289ee8a7b04742bd45378d96253a294d4a924f513d61eb8a8e88d7034c23544f1821e0512277c1c127dd13ae04c8b2e89cf02245a944e180e63c32262c6b92ced11beb6b846e898718f4424446b81aa4e12163c5e707124652113cb8117e6598c8d2856304020f74451812108d61af424e84c3058e06c48e880f3044e2882261cb8117e611441008e07287616ca235c5630402317426344638a36160c1c4965c888711b4231819582d62c6c32a846b02d65bc458d416b88da11ac0ca8b1902d61b0422185430985110e0ca8b1902d6027c3d28b1f154a1b4c2218abb252e0cecb26915715fd110e235819510da2c620cacb17032a11b423596af013e1e9455284430db6272c2338abb098a0ccc43d44c5962e065455291550885119e14595cf0692470c75d81a50641110e04f886708d619ac58f86732bf64de455d833305164b8c17893cc832b119c236409f88da027c231416b88c611b204fc443013e240c0ca8b190be211ac48189652d5e0ca455d816b083a470a0cacb1f08d6535c0ca8333162e2cec499409f962e11ac2368aa50db6110cb878af10b5a2c2c248890312ca20642618b190bce52f4116809f15761b5c96a8168898759344c84443962e2b8423588190cd6110c55284c50c06160c1168af125522594a4584c2884b1e8421244c58bca1a7435186a50bce2c6432986dd2c9a45d457f8af10a2204ecacf87a10fda0c04a4f84e0883f0b5420f44c386522aea24cc14d1f1904b63f087f5025911c6567846b2a1e550c05391c288db11ac2368b1910da550a236c46d139618e458b446d8c122b3c2368b1f08e22c74afb884b21c62a94a5d856d09320c9455d449988d619ac14596ed25ca2c5c5ce86b9019601b497b910c88e311b458f847116362b3c552946b10ca208c58b8e6d139511c62368acf08d611c43d9950e88e31954b238aff08d619bc58f8acf15e2123c28884711ffa46bcb358aa488e32b3c4aa820915e204a429e8ec288db2c5c235954308da42fc58e446d962e179c9b086c1159e11ac285852b0a622bfc5788b4715c25a6ca87446b939611ac58d846d163218f45278aa5143a2c5a235c46b233e2c72236c46d08d6316458e446d88d62c7436e9457149e272c2358b1d080a2c6c16d86f7162e285c11e8643202511ae37484632b31119e00a8b1c88c72c7400a8b1683f3126c0fc44438c86272a21cca97147910a616d82dd140d109e7b38de9029a3bb2212d43510f5107e95f88151072204c871867329de0964a8f946b12761a3a202c64f2e190fc612683ab900200021c9c0db26aa471a0e2c1c51aba163438e81c50a521ad435990f5267e35642c681c52ade038a0e2ce5b0726071410094e8838b071424293ea838b07141c9935f06d507161c9858d1cb6155c06a80c501a60eac9f5844d08e237840e287588757034c2c68e5b0aae08041fd87588727155c98886ab0a510e46b10960e870f296c32e413d80da4dac09e431b88ae1c5a18bd10706c6537a170cbf31702116c2c442d590d2207c1c342c5a0d6407215cd5c11bd50a8e20c89bc8533569c59342938ee6407a142cc69286e3202127c6a90bf612d2117cb5f08be2dfa113c55f0d861c24975859708e652da0fac4a11c8d075608e8a9e838b46e41f886b50b1501360268984837f3d141398f6683732aac12689d083470a141a283208133545c591809915ee24b40368ae682ff124444b40998132068c591856701321b0c0bf808d036f4c4411e417f82fe2c6c56a81b7160a07c428f95170de2215440785c30ada1e545ea838528262ca20dbcad502fe2c6c2898fad10aa203c0f88d4f0b862c442b6849d25ee) (ReplayFast.packedGroup 6 0x1b5c29288130c0212c442284248a4b1e7c4fe4417905218ccb238043070a105c3d581d527f2179c30082d51026181c3cf92b713fa0d2482c8958882f1b7c41483bd079e0f5c02196470afa0464360849b25021494a9a85050e0e105c95a88fb0bf6222c0ad87011c4219f415b89d9031a5242380c1590cf117ee021888b0232056c6e28dc91b8e367444887bb0e8a486c6aa81591c4217ea2bec1190c6608b4a5494ab04fa126c2be930084fb04643d581d509fa4fe412694bd2656207472c878b0f7e09f4367c15b121507560ea89568c1b02a492080aa8bfb1b7c36090fd094d171e30982671d663b440a98e908b2b1854094450d9db235b47708edf1dba3b8c0aa85b71d26216c95a85391d4d0e666ea8159029e369c7928d8680870e648a880431606591c1cc450782aa056c748442f885e222a215c5f10a0e19721ccc0430d9e240cb2686df0df2129457a8b2116522b941c483990a36110c2b182011702130c62e94870b2a1e0430685fc87330e2436f86f9094a593428686332b3e2024380842b0b8e0e6422145c788be4b842e3470187ae0f745f990c108be0652367c04328b22c0a35cc0b116011a962c787988c2f54f492292548b8b0ccc6de45a59dbe000c76d91c11db11606198973524a91316916925b056d05ae2439242808705acb238042885705f41b1888b29564d6417fd1c91145010e0b586df0df218cc36082ff2cfa065425280430a3610ac54f8af3119628748b6969b24a249cc8aa866b23be07f41a484c52db60904b7f93c0808705ac36f86f905fe12944818d970085129636f8580808705ac36f86f90c12143417f967d032a18cc2e285a5153a2b6c5718adf049a12442f3804320ba12943449038894b1b5c5f693511565010e12683c3079e129482b90530f2e0dc482d8441008622422d2c6df0df218cc17f967d032a17142d28b0d10362bba2d2c2ff2cfa065436f86f90c664a643f0881508be18242868617153e2bcc465824d143a52f482e8a49045a4f6c33596db0b4a494230bc19508be05249df8aa711ba0464126862b20ba3f349ed90f7062d17165738af716222c8c2f384628af71ae432e4313a45a0c0615b80511c450bfe304850d05fe0c4c180857b06d60ccc38743998dbe1be4ab08bf3047a0f7444543139206182428686df0df206e41899561164608f41cc900086272b9c36f819506261c022bec3bd2d210c4e0dc86330dbe2c8c2f387e72b3e0e2423181191012414c588862b0b860ef4a80430185fe240c304850d0dbe1be43198673155e2bac126857d032a117c82e83cf2c8a414c1898b2685ff1b7c37c863305fe0c043398aaf0afa065428d858115f515f6ab08b27143a296217fc6090a1a1b7c37c81b90856110c100956117022fcc2618b23047a16541ee83990f020bfc7db442b8dbe146c380430192061b7c37c86330d9e10ac26181950a360c04a388ada8987158c1008bf3035e0f7495a88a28857240c36786090a1a1b7c37c842b0ac60804ab08b81290e08f42ca878110b910ae31986df032a146c1808adb0afa5912180c24d0dae117c26185f30d4a20ec42087a31046203c18086170262054c1d0842b0b891b3e36f86f90c662abc36782e1032a146c2c08a9e8e1f419484281b9049a099c5578933154d1c0657b8581ac8a126cb37857d877a18522bdd065210a099c136902f24563842286c6df0d82099413082630066089406a88fb051f128c9b2416b82d60a3cb868b048757418c7aa814f02aa054c7728dd923b636fa147c16b28822c2437c86b715420934304863d0ce636f4199833b156e0c74132906882d72c043198655160a2a8450e8a4b0d825a6c56e816b0ce62c24037866b032a4aa40a48aec82d7195458285e70c662a8446882d509860e240b5822715d905f6884865502fa2a9c0be89bd0a1a05f48838aaf075619cc37e86c52a3a5bbc388417d87561c049ca817d07e2271a0bec50d0ed20eac2f3828f221218cc37e86b50e02441c09d83f113aa19cc2bd89c5091e144425c862313961c3c0be89c28af71e9c4e1857b13924c5c1c285810afa05aa3b4c50d07561bf48839395139a2c04593816d027619cc9d08f768a1b0eac380850d15551d6624784b88e9352ac9ac450d87e227421d5c3ab234a14343808af512d20cbc49c8a5287571c043a48ae50756441c596850d15ea2aa437e86b30eb206542bb86c10ace16f498a8b288e931c042868af512e21bf2286c701272a2c0c9ca87010dfa1ad41479107165a2aa42868969155212bc094813b276e144474f856d0aee15fc9a0844312a62c3a286c48f051e46940ca857722964cb2147c701220e1d24147850d165a56445948769234a06542bb85bd12062b923b4c28f0e021eac147870102321bf435a966f0d661d664b48329135d1d3e24b85d48a1b0a3c1d5c701272a2c0a147c3ab0a1a4e541478aec8a830934995428fa21219541d586fd02321ad4883939518064c2c265838516122c1458091af051d0eae3a486fd02321ad438091090a82300c93584cb070a2004000824d075619544e884430b0319cc31985772c2e0a3c43387310be628322a0c50d0e921c044008001049a2712286c50d0757441c3a489d5049a1c041d5450d8e921bf428685410b02144409d816d27423dc22c0d1a50b01150628691a5272a04744b0450da212)) (q (ReplayFast.packedGroup 6 0x10c01180171542093403394ab028a52a4419850080cf08b40398aa1049a02a4580406180462c0a00bc0231606010c00b89f904c2008c0338095154209340888b01016202cca2d9000802f05f4021802300ce005c04a806106c62c0c550896115ba2c041268639014a047457680af016202cc283814d1e8502be29482b7085e0eac38383d7099d02964b08003011e292c29482ff1dca0f5c1ee83cb0b4901860118b030086008c0338017012a228c0398aa112c22b7458080b3049a38cc2948b0500c22bb408e917d014a3ad2030c023008625840338aa1049a02544518073016614a4516930b055e01841b540a98c7252b2052c1531d2502569a090e1028a3c94475802f04c235444b040178046010c0578833047a52ac3388145002e228c02894dd2a95005e0be8023015e52ac0a2823d0b5a19c40218833048a0cc41168067015248ac15994f9043609043c9839b014a18cc37981ff0c32306c103827d222e005c466868f083a02541a18d7a81b304a4027817081672a845818a4b295e2c02057c0670a92008c0218c2e8153099413094a904c614a400e802f01860514888829d1495019e021806704ca0984a548263003a030c3064067a45a008c0218067106608f4a55833100ae09040a2821d043e02a44cc88a2815305f401181450d8209142d684ad0f26025e37986be80cf48b4011804300ce025c054824500aa05c2054c043025210ba04bd22d0d8205140a3801b0062030406980a9076e19c45e1945108460f8a033c023184648b402180671c422172033d22d0046010c217854521d5008e02186df1052105c04b928101e218544fc883307960984011872b00cd008e0be86df1052025c24d8043082e03c430a83bd2b8a02cc3839281262e15141d783ff13f209841e183cb10661b0401183632492222c15b850921fa036433a80af148e08cc57140af815e039c6c28dc71b9236ec41f8dc281cf055479b826d1e7502ce95a80b30a11019e02a912910b9008e04b928110521b7c021841701e218541de93170a8a0ebc1ff89f904c20f0c1e5883323ea019c073802302ce05747de8fbb0812100a0b3d0271d1a408a073c043012e47d494086df082e03c430a882907960ef41e189f904c24c5c2a283af07fe019c419849b0cf2059c07385d882cf35540ae8e6e81cf06246ce815d1f51019e24d84af0302110c2ec81e901ce39546d68da71b3636cc6a98db1008a019c109940f06e6059c89f40e784d2068c7e48e5d1f323f2c073941d09f23f3a0d1c15d0f7906060118269030205747e48e5d080e3f2a0c0d0531d1a4172078c49b10521b7c98083bd07ae0aa4b484097882e20a40218129012e068c95a82d5245a0f5c1ee83cb030220a416a83cb07ba0f5c91681a3256a025c0218129082e03c20c0c18100050b560d18417008604a404b82d4837306e459442d586d60aa48e441a3812e010c09488a3012e010c094841710521b7c91683d707ba0f2c001852501e2060611e85910af903c600182950a5216942d78969049a255a04bc1a3008604a420b88290dbe0bd40c083ad079648ac88984a70a0a00740e984a304c20b542c980f10252591c04b43ad8086068ca7480430346105c09482a9121a0bd40c082ff29520cc434783ad012a5cd427985019dc23a4c0aa8d6c89e704a41268a9d153e2a9c327838904da35d204ac003052a10045e18e23006e10746b68d6f1aca093406f8094883b193c485815528a90eb609482ff0d82015c8f5899924c21074120821f25210e0e327850d04da019c6bf8c651aed0bfe34e826504c2098c2949241003a51ea17ad23123020aa20c0c17d06c604a4414818103a6233428083cb075a0e0a0c0c18129d10b568018c1b04c61a720c0c6df0302141425180f18dbe129c36093110cd6172c2fe8c4f200615ac07883e307360a3e71182b683031b040be86df105204a40c0836307960ef41e183af05520a3ca54823d0d1e0b5412082f500ae13cc35f92370cb610b478092b717e22e5c17f8b5a89e705f4094800306c613cca6f819107050eb61948abe870725d44d3897d05ff0cec3e442d58dbe1b0410d821f223e128c988866b246e198c20e8382851f0ebc1d686df0d821a74132826122f2089414742a9805e52ac130869c830306044868525094652ac1e588fb0d39068e0be8043082e0b540d183632dd9068e16a81a310520f2cb76842502521a74a5582fe8347161c36f86c10a4a068cb7683470552522a2d7ca2f146a47042fb42d582fa109409488290dbe08f416a83630d3a48b41eb83dd0796000c2d785250b2116be11e857da92215f22c8ca2f11ce28d497885f685ab08f421281291052577416a831f063a4ad4a84836b0d3a0f2c80180f50a0216449b742d5847a04a421288290dbe0b52154d4ab23925a4428086bd0946437c897947526920904154805107c6114488085ae8a4b4ad4292457d9da23b3c76592f11d991496620850085ab1af4179969107961a7204bc09705aa0934ac342d5847a3b144ce82db1da9025e11e863314aa292452c8a4114a219cc619824d05aa15b47708ec50712025ca7b8a46884b0994a618898882f20a431996470dbe010c08c857d082e4c043d581d509fa4fe450e925d29164fe4b2384fd03aa20a43198425023a5352212c95f12b2109472c84b1867636f2212c2ed0bce) (q (ReplayFast.packedGroup 6 0x3c4c7c7814b1fe1064600b84430a2a00142688c1b062e48ac88991af284e227a0b8c01708861454074800509a2064412281708323436c0a2814729be00bc96880d1235e09747a340e9802e13442d68191088614545e185690aca04a40748193033e05c486d8f2529be534c8d78ff102ae38320b8c129002e110c28a84d111460c5c8d7825102e1067e5e186710625064e5e185690aca04a40c885ad0ce2005c26886c12cc6552487e84c5114503a65e185690aca04a40c885ad002e134420980e92cc6446488e88a309ea1be2074c45b0252005c26880e928821b6c507831707ba228a074c1290886145426891af1e26075407485d4832319c4a9c41879e4a598c2ee4181ac5213c435f41719af236540b4c13b03a9059e002801706d61cbc18d92ea81ff598c45140f1a94a0ac2074c4d1092e13ec4c540b18a22145457840ad88ae4a843298834811f04a491691db1309019e91691db23ae56d40d84027827613846ca4005802e001405680270a2a019c0b881871395019e0568017004e45d428a8005139a06544e780670cbe07142b689d5086214bc4e84067815a005c0138515032a157c26884a122ea273c4e685e7137a04ec4e18005127e019c4e48497016205a44df80e90b0e52844d489d5011e14bc72489d12b461954230848306be0faa074c0ad002e009c28a8939032902c62b6857f2ade2752013c02701e202b40748017023202c44de89390276272422181e92c1e2d8c0af402781ce005c0be80ad261602c44de813b1392125c07894cd1386134407f83631ef21b640029175139a273c2f38027070a0e74710882d0a5227447a8863505ee4652013d30b1f0e1de401386190caa0ffcb048e0881ff3a7c79888a303d2064c91681f5032903c6002953e81d302b43608559262102c6002893e815b001449f80ad002e220c0028583025213444de8443027607a474f8f251d7d02b600285830252005c26880ad138a26f449f813b276e3a7c2b68145028e3c9405840e7802e134461140b1a706177400d80c10ac202aa056c0170a222712002c017000a14440568883111e158c1008b8117e6065c91284852cf215b422d89d1142a02c407381b103b243a45098e772dc22862073c0550cc902c600b84d10ac64b7c10092c3245a228a056c017000a14542b380ad099249dc25e84c3032902b600b80050ace14540569487032902b68ba89cf002e001428a80ad04020652056c017000a14540ca91b1015a005c268856725be001491289d1044e02bc31a89cc815f36640ae8f34815b005c00291750ace1454268813b02aa054c3c4888913c2278c1008bf3244a121439189d1044e47f431a8db8814b18ac7e640678daa1b644f14005920600144e140618caa4952002c6c1000a4d9c0528005015a240c0308067003e005c2688c2322a219540b580af25b2185a057c8a3245a0d7c72394231f02101c6148f88814b0014056801709a2308c03386c126ce04ac4518655014902b600b84d11206454403391b1005e006c01892cd246a195492a80a582d64442002c01709a2308c030818506ba02c47b180af000a3d0c059922d1b2a02b415582351eb100161ae806100ce3cc47b180e9000a0a540c2918724b63d446ca80ad057a0ab40524005852a3d8c0c280c30136391c0598f4311023d4415e912705c6001402280390f363e046ca877f07ae09543078f908167391c7b1822d23e64bec15740af80c23d8c4e8818506ba08f40578f43016603cc72391ab23e60aec7a894a51eb102ce03089d1015e116c11e8f4301620ccc03391b11206005c05993db142e27fc368956f053102ce030823d1e86019c7988f6301d20d742b18b81032e077c937878d1eb102c6033836a815f08f47a18bf31f16117c50b40ad80ce228c03089030d824aa493494392a7a49140d58f811c8e101c3c78f8880c3018400b4095827604c415188931f7e47f40a5804280cf05f4481801709a21b041ae83631e4a07dc0fe820100ce018414a81851ef23d8c15f80951e8648ac6ca933b014b24dc7234095857e06148d58e47245a069c0cf837d0556365478f8315108d019e2688f25030a08f40308f431ef23d8c50b82bf2356391c91681a7033e02b46ca80431e3e00dc072807f01fe42f44828075086e15d439c8f8f0ece18bc2d54061827626f2021c23d1d3e3b4409d82a2802f005c4e380238dbe005c030914f0dbe1be401189c30086065404a89bd0c66274422f964d139e019c4ea92990c6612944e6959f1389025628d84a51389019e3698673187e44ec19d856d0ae626fc97989c88087008c4de86df0df218ccb3e964713a2275436982e10ce6010a030c0171206008a021d64d139d008e0be89bd0dbe1be4319893f004659344e789cd0bce010c09489c50b0601844e186a3032a07a428d8d791d7e0d8c30c8c1b04c638a474f92b5039e3ac48ac8191000501863f384b90a36124422189c914c64ad4a224043ac8e27444e6964d139e24fc8fa9281032a270c22f804326020e1412c89d506523a2ca9f4043927e20cc19489bf291654fa011c17d0dbe1be41ee83d7245a24fc4de964d0796273c4e685250b2a1b5c2f393010b06000c2c883632302129c282856d091a1af4251831f139205a44df4017a8b201840218023002e2a84126806729560514a548833012a1b3c1cc409580c2) (ReplayFast.packedGroup 6 0x1acc36e81e52cde464404b922d06be476c1cb80bd2b924ec42c792cd0b120c641154097802e1344002800b0026014c37c86dd097a59bc2b39441012e1a940ce81f7175a5b340cf409780a6001400b84d107d205a43cc40538026159c0d9401380a6025c91680511c4620cc00984c907ae12f204bc05302fa1b0404b805f025e1bcc11e8241043a087c35f84bf2621059e10e821b2aaa44ba097c053002e134437c86dd295220cca55814501cf1e4c0024097802e1344003800b00a617aca2c9255106652ac32a8145114618641db85e880a7014c09780970cbe005c2688167099658a40734167825e025c32f801709a24384073c00b002e134422191af0a2a3e3c09d895703d23fc40c8819e80a7014c0be80e702ce061c379945900161b0447d82630982306c451418780161be436e8e1723ba098a0b4c1710dba188437c416781ce014c00280170f32024e1de872e80a704bc04b865f0016001400b84d111d60efc1e883d700a60d7ca2c816b2226030c131816702d2024c60b827511c505a6005819482cf00142f680970016005c06c81950b720a32097c0972add036644f8f4309ba409204bc00b002e134404b85590b5204bc0c980d8825f002c04b8559002e1344aa4925b0d821c1c87e801709a2598c41988a281b31b040be80970e0e005c268800b0ab2552487e94b90b524474b31943b06d608ec975816708aa13141144097802e13440058097093a52e42d486b50df204bc440825d01b227e4267412f802e13440058097093a16a435a86f92a92127c36081b7002e13440569663000a036439791fd099d036600b84d12cc600141eb83bd03261cba04bc01709a2598c0058005232213242a2812513f25abc96884c909a2516405682610e5e47f432c94412849025686f91912a8e1322005c007000a005c26896790016158c2af8129012e48b4475809528821bac31983cb07ba0f5c06c93f916421a4455340d9825202a406c8ae515ea14441c48f0481b3179c3488a9d0eb22a7a054c1d50f56093409d8f511e9a3d2c71c92f11e9d0256005801709a2025c475922d0abe158c2ab8007012a15b42e495a306be444400f8a93025202a478081690f8902a64ae8adb276e2a7204ac00b0e0e02a400b84d1012e23ac916855f0ac604a4b3c800501b20f2c15b8094809303fc9fc87ab0c0e18e402440ff986e09ac77084d31365036637c86b300161c1c04b8557000e03642429111003e1e5c32e40d98df21acc0058707012e155c00385e10406444c1af801f18521972054c09700161c1c189823c812f002c003801709a2025c05480d92add02a604b801709a21b6c50796790dd6002c2af8563025d025e005855f0ac604a400b84d1012e03fc04b80a92cf2001400b84d10bc20dac86d8e170e5e0f0c3cc40978152002c2ab855f0ac659e400b84d102fa1b0410185d7030e0984a618171044a237c04b9558830f005c2688f25025f04a42178004815305f4005855f0ac6155cb3c8007000a005c26880d901520d8c10185d70b0252a411681290d821bcc32a8923066252ac9d49735006a05143c780571f4a3c7472a812f27f207543d58e590a8213f2097cf01070502a6054836a81b3157c2e483312e6a02b41f140a98016157c2b18129002e134486d88a28017005c268818701b2002c05494ab025e4d64451412f81b2177400b84d10bc6065c0be80a9275212141b592eb03be4844b3c94a90d82001c4a0800b000a4c5c510812e83471cbc00240a98016068c06c801709a2061cb3c80050b1e1cba005c1a301b217742b685e3090a005c26881872cf200143608073245a521c92d83dd118e4b0c98880a90832002ca4841a381b2178c00b84d1030e06ac1e283b90062007c1c0941b114503660d180d883675abc11e41abacf2005c26881aa8347080400b84d1030e59e400294870a8a27e441982610e5e1e640568c0881b3005c26881872cf203640b881a3035702b41db84730bb5068e002801f0662444c217417184c6035447840d98d824c4406c40e99d2a099c74940a9a7ea07543d593f9049a02a206cc1fb0402005c26881872cf2001c00294a1047a025400b84d1030e59e40028f8701b25194375842e812b08f404a93f503aa1eac9fc813b049a02a40ad8f4281b3005c26881872cf200147c388c726165194a9d85b3085e03541314095883204ec0d1800300863a5428882a11491002e9db8c8a800f1a8c360800b000e244406c4007801648b400b84d102e2598c221851501d200140d581b1000e03040ec925b2222239c00e945912ae09844b4809522ed001e0b8800b035648b400b84d1000e51041eb84f508aa4f942d540078b525b34a1285b10ab60d7c22a80068363074c80141ab801648b40b8801709a215a40d981b5039a0b2c07a84f506be51041c6400b802e13440b896630d82002c45192210e0e15a42ad954921f9002e00b844309a205c407480050d8206acaa489110015064ea2c86ea801708f426896630016064a0d5c6c112224c6c09441a3a4ba08cc9fc417182e2156c79941718d8224440b8419f802e110c28a800509a20c5c8d78c6282e3005c221851501d20014268817121c227e48a980d90326306c12e888a832714547419491083207a42904171802e110c28a84d102e248b44758191032646bc2b786db2b9e258c0eb88e68327))))) (q (q (q (ReplayFast.packedGroup 6 0x448c45082c123f6078c0f7829f0eaa472c43940ad802a02a614a956c814b147c2214097994a32743448ca8812b11dc70e40679dd23d6c0a68dde80a70cb443a402b9b261a32014c023073a004c0298095002a299401492ff024a042408392fd061100a60148a650026014c04a801500460e741cb855900ce00ac01a81670611019e0098053012a0054532948b061100ae0178023073a0902014ca6500460e74015802900cd025633592a90a46025c2ac930b0cbe387c04a810925fa533a04bc0a500a624e4011839d072e148c24d809705164b9498e86bb0d660d1c19192b52c69025e0118013073a4a0404b83511c990296029866b0d861b8c954870908ce533a04bc9a306522e9a049d1ef056d014e49c801300460e741cb8523093601dcb37812123be014a03bd52701963caa009c523002658da011ce610046016c1a84023ab961c1c3ca92811cc2148c26882b7221e1c9c39580c10f02094c03b80230616094a03bd6370619019e09292ff0e0e018612082b480a700d4aed812480933fac4b680ae808b4ff42d1404383ee0daa005c00b0086007486791108087002c8d18366804f327c384401783520db2005c30b000b516400240078432480a002c0130016001400b84d10d82009c91680b100861b6c375800702524b648fe91db2d62023c08595c928762d0c2ae8111032a55248a0889f1cf215bc5264007802e1344013804328820f2c1ee83d70dd6002c00980b111d648b40038005009202a40018e9f1e1e3b847828f07088a01f409c813b026a0384204804508760dc45ad82490496466a024c17d004e010c005801709a2012446c86db245a508caa4911122aa4d4400d91928093005c2688027008651041e583dd07ae1bac36d800b002602c4475922d000a573ca6f831723260294309826729560362021c061002e002c00980b109a2009c475922d000e001403391fd22220d7c92d801d003e098402180ad271601240d880a90b8e3b82024c0170016004c01380b100ce134402181950b5215b492d91fd245a01cca11930303c204442e1880b2a261d84b1d4043804e019c888801d04c2005c002800b002602c492d835f23fa018426888eb000e227c021804900a60f2c91386f918261ad4b55833c80a7005c00280070016009c26888eb002602c4030806706be444400e826124b6227c8fe804300920614916835d01b206542bb8299016604ec26e822f2189012626883c507ba1be41f086b52d56014c8644043913e13444758043078a0f7402480d88087227c26888eb245a010c44f80d901523c1c26e80e880871344475922d0796489c37c8c130d6a010c19e4067802e002c0138013245a134406180c501ee01dc07a942504c6019c0498097002e002c00980b109a2009c475922d000e00141989735076e02a4a698194812f388c0da4093a9564b62033c0c304c6002c00b84d1284a001401380130162227c033812908a64b62033c0c304c6005c005801301621344a128005113e018401380f501ee23ac9168067077e0f5c06c8c1301fe0cf4a1184fc80cf030c13180170016004c05884d1284a001444f8061004e03d407b80c511d648b403383cb244e0edc6098381067a508c021c54d09fa1c1c180804280cf005c00580130162001444f84d1004e23ac91680d90c26099c0ca8fcd0b764172030c667004e0184319944102d6444400e8261002e002c00980b1245a019c71984d111d647f402180050d821a4c1e280930c724fe4a1c85a911e6431a049c0272222007413080170016004c058922d00ce38cc26888eb23fa010c03086332882001436087ab287216a41a1889e80c3005c00580130162134401388eb00c204ec32a8f9080c3009c033865500c1019e3a3823c80c3005c00580130162009c91680051c661064816402782fa018437980270026002c0038005002e1b040498195016202f40338b23154e2c8404b8ae2817b2a7c57a8adb012e2bda033c017000e002c013819500ce2a745548db71555019e00b80070016009c0308633032a019c5948ae5029216342de4067802e04ec00580130162001c013800500c218cc0ca84d10bce2d1c57380bd10264afc3018385045a019c44540bd849a438c3cf961705f650d457540978276093422f8f8b27be4172049c00b032a005c26880070016009cb0881470026024ca559359012e58244514097802e14542288093002652ac9ac801709a2001c00580272c22051c9ed826300c20f0c396890b0009024e00b84d1000e002c0139611028e4f6c13180610786068a030c0270026002c0038005002e134403085810f3101860b4826327b60fa2029c33d0c7a0d0a013c013000e005c2688027246a19540a296b500c200cc0294061800e004c013801709a2195491a96b5028a0e7c00e805384c2039a013c01709a2009c009865524aa0f9ca9e816901cd009e0a2803100c1004e0098093002e134493b812302fa009c889805300164c5c1b191550b52067a033c1691886098a013d4590026024c93b812323623a84a0c8053002e13442b392df001600142c796af0bf2019c0138e828127025c0be809307ae1bcc029801709a2002ca2c94c30b1e1bac1308263044a0354a0196ad033d024e04b83d700a6004c00b84d10ace4b7c0498004804f106450b8515004d025e02980130ace05f437c84bd0d6e) (ReplayFast.packedGroup 6 0x8601088bf00a601ec47640b38902390a03dc02100f622fc058c32b114d02b620a930e80f702b48e1807b015b22fc04fc325116d01ee04f80a100f602a697e82f31bad027e0d296ae8043008447680478a660012010c021008e23b446a8005010614ac46783911161011e47680050d82011c1529439032a14ac43a807f00fa07a408e819b0ede1f8c99688ce808f23241528dec80430654494400d813e0034054806d002a2b1c00a80b1159100360548517002a027c02395d50886212c3f580cb0152027c00a8021015a00340598a5d2c1e29ba059c0cb002a003442687f5109602a404f80a501662d22052d2dd014a4362059c0cb002a00343f580a9013e583c56640ad819600545328b768153011c04f80151595027e02380ad154202b400a80cb013e02a40068443154607c46a740ad8886032c00a809f0152011c0368021015a02cc56e882f10961e7c3f580bd05160332059c0ad008e01b456e80a9019605940568015013e003403692dd15bd02b636680150196027c054800d008e02cc417884b0f3e036414580ad017a05940738f170131039e417884b21c656dc35040d9816620bc42587eb002a032c04f80a900420336006960f149902f6190832306660bac9dd400dabb60032059c6cd013e011c00a8021016604f4546864108be09fc38989b081671b34065809f0ace1b0c02380ad28be2c12056c64108be1bb442a880f0a3e4bba054c04701520c9455b40a9864a2a64065809f008e0054054864126d655fa054cabb105e212c3f585670dd20c3496f81f10276583c5b48f750af20f4c08c89211571027e023806d013e191405482891412032c0368021148e18dc056828b01d602cc7d6884d0fc2123c42586cb049e0bac1918adf2cce110a059c86d17c902b6192806d0c8a27b2054c6410c8a18dc31980a9015a02c42a340ad81520c944f840a981520e2405680cb01d602c41c4886d13ba30449b48c1881631b2c0f5850f22e102b60108a810e6626c2054c021142a21b4b868a82813f011c192806d0196005422180b1013e2acc56e80eb15be4b7429b80a582ca0fb44a4409fabe61bb442590e300da032c00a869f15da541454f80eb2b6e2bec4368e4301b1011e00a8021014a02a404f80ad017a011c05980cd149221b4a8240cd8d3e110a059c0a50152027c05680bd008e280405940bda8260e2457d8af1002a311c42590e301962a7c19c96dd2bfe2bbc0759504808f02b404f80a9014a09ec036804714660d3a023c443008e2d8434f864513c5011e47095f915ea1a7c28c80cd0c8a459486e884d109620543f0879f08fa12d402386a7092a124c89991c52842084c39440ad8196008401487952a660e14a098a52813f00540658021013e00a43ca9533070a504c538409f8152029400a809f17a22efc34f86370c822f645008bda813f027c00a8ac8813f02a400a83892826027c04c8a0115a5027e320869f23a6027c42940a9802a029403680cb004202a45dc8bb314d62d140148baf0a32459442590e3015a2e0c1fb8e972dba15b45d8859f176a18dc73f89fa815b19ac0758bb10ae605fc35d9520815301b401080a90052291a054c443014a01b401080a915d60054065806d015a02f45f28b550c6e0ce4a31857317c203ac1928b90817b01b4065851922ca213442588550fea438c40780bd16b623d447b80e716ae15cc9cc939b276a4c34892952d0cee070c0b140e781d60c9459a40e1a3be02e205ec51922ca212c87180cb00da0ce4b6e832515be03ac55940b98aba02e4a448368815b29f452f8a7506721464a7e856d0ae629dc25192f70b4d02a603680152b0a280422180a500da032c57580b30cd617c48e9884b21c602a42b9817f2c1902a61928a9d067245842b6859f10da2e4a052c443002a01b405680a9015e00a437480a5017a036600a968f0d3e2bd456491cb045a0c94a458ab4817b005403680a90dd202945638ae5239608b41928a0a815f38bcb9592b71c9e44347218352815301b40108a470dd2005405280a900da032c0108a791522504c1c283890f2a2bc2056c015004219acacc806d0dd20054052866b148e02a6ad080cb002a18dca09869f070a1e54aff40a58462280433580e2804301b401080a5065e25bc056936b015100361ca8ba302f2139c00640a9815e008405286e918ae02a4afb40af8886008405680a526d602a441780af0a3e1bc2057d36b0ace1904a888c2c81530084052961910a61cc42218021014a2bac598912305ba005456c4021802a0cac01083271561008605480ad014a008405780bd006607e205ec0af014a008405680bd0246048495d84e7023e1bfc5ce8e2526c902f6056938d015d02ce322864113a102be0578641015a4dac04c40af8dd20c3405280ad004202bc8d785a9216e110c2b386c72bd24b7c89b90b11ee644d422d83df02a237da057c49d174605e40bb83f5257502b60528015052a564c00a80ad08860a54af889192bfd02b60578015052a02b4320806d01635664aff869f2b0902be500801500da0cac0578637239608cc4fd40af979a2eec5da863f0d3d02b600a829513a21914036832b177a2f3c34f8bb6814b1ba405286330c825c3427540a5815a110c05286f110aa203c4298731002a1c2c14a86e9065622fc45d806d2b0a1a7c56486c30ace4c5427585f3296a)) (q (ReplayFast.packedGroup 6 0x15b42b781e103da02540708a508317045c00680a3031600645868ad1064a2af40f994e683171b6c36286ef109a1fd458b818b0cce13aa0c5c6e30d660e1c5804125822e00643348125001a028c37186c503161bbc42688550fc21fd44078c0f096a0e140cc8b012bca3caa0ccc117001a2c320c5c117001a2c5a092c6b30cfd045e05186db15f2045c2758125164a19bc36d89d30dc22cac3718b070bce18e45a38ae908f21a5a092c6e30db62c1c4e986e1165604945748b250bce18e45a341258db6295c3708b2b13a6062c22187f70cda1b8c36d8b070d66068208bc6db0dc22cac57c86e3160e110c359811714ae049457481990fee19a40d0c67f0cba296c589419993a62cac0c5c81729622c92092cdb71649045e36d86e11656110c57c86e3160e2ab40808b2515860bb42478db718aa2ba411681330611040635992e481471b8c36d83f280e324bc0a68ec7084d019e03386e10e320d8c62c80670dc21c641b18349003201c40fe830880e31b8438c83491ff24fcc1d8933480cf019c03883671c2e006459581a30001026e11e829280e30c2c033c6db26a2019a037c4991c15019e002850b0d8207848aa956f27661bac1a583630ada173c87b85c10b4646cc1ef83d327a62e34298806f2bea168430c806713a2482c4ed87891436170c40489cf0fc2040c0a684b680cf2e3c000823d29564cec9ac8d5f00ce56b415e826d1be237ec6f7810306ea1f2a037c00522aa4eccab7834b21ee168c1b185c10a622e341ef91b30dd6233406b81fd02520184000806f04da019a037c1291ae2040c3d54061825227442c18660803306cc00c81f7069a0d6a00cc01903661ba4030856924424eb4185818a80c30bbc00cc1b300e201bc335897b0696006435586b303ca5a6c32e87972352007c04d8e232db500660d9866b00de25ec1a4846b0dd2477c0cc801900c101be4bd829500de00540d986e906ba24c40fe83630cd63fdc95492eb24e62ff421b80a31e4a14d40d481a120ea3dc47d98e3f216a39ec03281c105820492051d3110d561ab438b845502010276a55808c80df06cc03886e910ee080404e81ab00de23942cb943b26b60daa037c6e9036602740d5806f040221dc03885cd2876028c08b871b08d6317a08bc1b3013a01bc37481ab00e20804a1d93fb0142029c2b186ab022e02320d5c34d25f102760d9887700e20bbc0d581b506960d2423f954511ca0274a4e41b58dd24be40d941ab869a010a038c0150356533c2ae80710b4206d40db866b275e07949758718836f263417741b5931a06d433582ee836b01c44c6855d0b3a0714a1c86ad0cba0b2c95c82ee80e306ac0d981b5018201c40d981b505de02e60fe866b0136024c05c41b5836a3914975871c836b0fec38a8a26836700545bd41ab869225ea0d2d48d1235064e0c989c083472ab412689d2833f3dec15b419b83361f7a096c0ed087a04b20cdc6d902761e7c3f593bb2c2a137a0cbc56f0ba9064eae88a9a83232a841268b02830f034406a834b2c55008601082c882ff00847b5417d804218920bbc0212b51032601080c882d70084bc1416980424b020b3c0211209058e0109452827b008438f413980421d5a05dc021017504d60108810825f00843a8412d80421d52092c02105cd048e21c842914e60b7c4dd41178ba649849a6410b8cd63564232910c821352a407840e9973a05ba073c70b012903660028304812b025458880bd962a025405e919f162502f60749541017a03640368c3a81b31ba4ab88a2900da0c1c06c40bd817a565a06ccb6b187205b451240bd9c862c42051c0c3018a4b2204acb15017a2c4c4e4864701fe2b3416f809515be028c221855504fe039c22d8adf1626158c903830f01b22bf429685e32af22a8a051cacd08be58b4acb85190a262bbc0148afc812b03fc58989c90c8e025405186f1105e146457e928115dd028e56689c903e2215c3d78acd05be028a04acb13139203fc56682df0aaa22cc42b87af012a0784051c361064a565c19996ed1571025607f84712a36258c23b8683012a14b405180e281ff2c4c074c01516190366577892d161902f605e8b0d01d22b34002852b01fe14cc0ca8aa315fa04ec57786db141e2724321814915be036455c8f6705b62934266953681ff2a8c4e486530dee033458740d9800a14ac36d8a0f0d820c4448880d90252138c75140e993921b6c1ae96811546194c58786eb049a0c1400040e7865a258a06cc0050ca61bdc37596a900022ce45cf89f2819b1bac0b640bd8a62001456695970d820cb4530896281631394b1440a590be328a04fc09f20f21a2c857409f8d0a1a1c839408388a22a2203fc3492dd901f6010841e80f704b408b880925d9014e1b182088043020c03e802100f6014c42686cd0dda18ec4708641013e21b4456407b80f6221a03ec07b110e01ec4e8802100a621343668da90dd901ee0108053109a01ec7cd88b080f701ec04c802080f70084029884d21e636ac470405380fe027c03d87f5017a0d74010893908da014c01480eb119e029446a407b80fa01fc3fa88c300f60bf404fc09f017901f603e88da81070cac05e407d8f9e01f43fa80bd064a242403d80bd06560cb445580eb10f101fe05880bc80fb020c03e930680f701fc041807a817b22fc010801511b501ee46492d711a9) (q (ReplayFast.packedGroup 6 0x3ecbbf8cae81571b0413980e505760a5c03a873f0f3a0b8c1ae80b48093343466c827301ca00f4024408980ba01ac016802707860ee46868cd9009609cc072804980ea1ce439d91a10e8a5c6c677820305a6336468687030442012407c80f3198a0adc64a933d0f06062465b404981124a74945804880bb01ac01680270e0a1c0c304805d07860ee4b8a8d0d19b2012c13980e500ea1cec3bb80c9244e0edc69e801f06de043451c84b3071e10042038c9501e602ac987935324de0ac2086c6c32a790326013805d0772012c03583c319b2343413980e500ea1cfc3ce873b0e8a182401687050e06134442f8a39021a015406481f8821b336468686c10e060adc64a80e30ee60bbc200946c819334340728273019233bc15e8e7106ba0b8c05482951d5a3252064c6af285e00bca0d405d80d6009c38287030192343466c83e71a6e09cc072803d021a134442f8763147234f402e81e2821b03241f38609005a06dc23b922f285e07ea064c609039d02de226865c80d7321435686ab0d82538c0138c710d821c0c035847718ee529415881d7060d01ae01686c1190a195c64086af036e0a148f18752805b00b405b83c107b25632034cd052e36339a016c027036a081c05b86090d561abc10e802d190a31e463e83cf00d231ec1b88719190e11241d291b700d6320c27f81cb0e1a06dc2da858480d731d4357806b019231bc2e881b7050a49243a9406b88a21c143618703037a071c0e18c6f18d631b407c90ff0ba204342a5848b050a5cec219402d840e02dc30486c1007a00b46828d2304e6039415f80750e721cfc8d0879d2e36339c69c828103fe33dc69a8089059e43dc1b58cc3234e02d2016c0b7040e00b41e7958c805b00f403180b7040e0874304802d1a42340c15f827301ca01d439c87b900d634ac6978449075205dc94985d1198101ae0e58166805b18241b8802d1a0208941348cdf1a1e057465e817f024a01ac64e943710be17442698d0a82ff0b340bf81c702b632bc64e81052465089601e8609043e1ce43dc83a50892343a10fc07502ba049465e815b00d63272016c371007a182422d86ab0d821b0c13980e513a201d439c87b9005a0e941d3844909ae44ec38c8cab147d08763048d471902342469983cf007a09cc0728d2900ea0dc439c87b9074a11246a442138426505a103c0b7004e0f0c6428d472e2a0ecc0db8cd9007a3434072827300ea1cec3a287050e0611dc103821d02b628e210ec21d0ba24ef46a584d51969081e382870310be28e4103872b043b0574662420799b234343618703056e3254150946d129629fa101c28119f5059e2238166816f02dc01386c10cae32146868cd91a4e352c6a680e504e600f415f81ff8396112c0b3412581ca036c64740b78d5a1c0c09284510ada009c05b804b039e34b46428d0d19b2349c0728273057e07fc07c85d10916100403a87390e761cf43dc87b10e8a1ddca368c9511ae34f41b9838f0406142c1e08d37132a56bcb348dcd038e070c36a95b884071c143818d47096601ac51c41ff839e3434642802719b209cc0728d27016e012c3608cc506d601d439f879d235a0a5407141fd889235320e7c6c10cad012e0e78c7b009631c205bc3b9079e009c6428d0d19b2349c69b80e504e600f405b90f70ba24f6c03a840108421cec64a874528d902de642803d1a1a09cc15f87050d861c0c66281bd03fa110469e841b06f2104464a9245016e28e20fecc851a1a03940b341fba7b25ce20fcc6ad0e0619720fac27104de31d20f9c70303df0864a5281eba79a08f2013c6c10616009a0f2c35d0609078e361837908220e7a013c6ad0d561b0463b81e31a3a195c1e183d91a3218c438287032886056c01341e38d824cda0ebc2ef0ee5073e01f803d19a1073667d829b19b107165fe8c06836f1b0436183f2836b1b040d9c30b199906ae3608699001a23ca0d0c7c302710666237808c831727ac0068b3e82eb1b0411b41258112022c33141178d820c2a080c287246d01ee28d807a81bf0474206407b8ae601ea067c2c5204102a606f82a105c501b603680e081470bc4959406d814601b405480190dd2038a054d1c3010b021405080a902ea375a036c06d001a0064a3040a38032028c38c87170202314c16885a3022e11e40674117803201b4006866701461a5431987190202314c1688eb9169e1bb442a880f0e2e168c22d856d2e562ff42df8442820302cc00c806d001a58e2059c0eb016501b605180e1020201b408b8563262200646d786e9061a147208bc563262200646d786e9240e0c3450786a9196101b69038101024a045c0c58641003201b40d0418b8032579a08bc0192c710406051973d038a481c333823f0e2e44342cc84891421038606580191e55028e35580a30316006407081012d325322070c18b0032028c07081170dc21b8c0cc81a1ac7256143ad95f0833318cc1c582428317038408b80a3038a1b8437186db0d8a2cac5fd818b00ce0664319970d046d06665748b25155a0b1c176943b1585062e36d8ad7064a2b0c080959a824b0064aff41178db62be457980a30032032c2b186ab262257fa070c0a30d561cda051c1170146003457940a3822e003400c80a30dc21b8c362870b024a062c34186ef10a62154398880f0486110c5808ad115c6448ca5a88a105ba) (ReplayFast.packedGroup 6 0xf403180690e2e06dc6a28d091a66352422580e5058201ac65984dd0392068493e406b8e0a1abc9a0854f035501a635786ab007e13fc3618007004e120c360806907e634a41e78d4680d3001c38186330d29017e3818694807f001c381802707861a5201ec027000e1aac357803f00be3204281803c80bf009c00386c10d8623fc01f80270782520201fc027000e1c0c01f8c8100970f6434a403f98ea001c36086c30e0600f4268885f18d20414b19935918ce0adc63882a109062a1201ec6c10d86120c1f9402d99c609b46804027800e1c0c34b4007800e009c0168609007e012c01e8c7519e6337c64882c323421ce436192b100ea332c01b803b295604ac64e403d809600fc0168007004e00f402f8c910e0608f49e68211003a0a54a5589d10c121b0c034835d00d601d401d812b012d01ae39c873f23421e74b8c82e305763372034c6c10e0608f49e68211003a52ac30480690e724684b8c830f000101a63618075007604aca1e405f809627440138088809700fc0168007004e01ac034971d2956182436086c300c6324413c826d19d233bc0008cdd0e920c3c64d815b02ae05346758cbb195a0f4c1e3836323e233946738ce319da10ec12d81cb283d00fe00380270d8200fc11e821b23d60a54120805f00b6012c0408d0718ea337c6478d03193a32440fa91bd081234344c78d0502b60f1c6844081809600fc10d824100b6017c11e829523d6001c01386c10b16020413c826d19d232346728c9b19de46f4204874b131e1f74673815b298e0f1c6a44081804e00fc8f5821b0482017c11e829518fe319c63d91bd08121d2c3ee94c7190d012e01f91eb004e086c120805f00b600dc11e8295000e2744025858b011202046748c93057a01d41c9873f0f3a51da040c6891a5e04fc39d8745237a325a025cd0718ea323c6818081027d00fe025803d1996001c66f8c75004e3244035803f052a4ac439d872526fd00f6003806b13a2009c01e808998fe1a24643403d800e01ac4e88027007a33a43448cf0807b00b4003806b13a2022401e860911725c6a044c02719aa1a2466d406b80d60224638826d198d02261398e5080d731d4665826919bd00fe01686090d8200fc3198007004e27440358c751996337c648825725621dcc366873917f24684a10406b8c6618243448cdb01da1b04361877300da0a6487394f1057e10f40e5816318e600f40b5403f800e009c63f8ce91a0e3354648826d007d012e01680070d5a1aac314403f86ee5c6a016c007004e1b0432b8237190a34346a08cef04da27443448d4c800f009c3608703048e001c32b823704ca32146868d41005a00fc66c82b104e61dcc4dc89b7136a1a24364403f8e0608640f5402d852a08f40e6400780d2009c360803f005a001c034802700961b04071835d047a182435686ab0c4e0f4c03580890d12336c6a48273007a1dcc0548d390a1e0c0a054c6c31389022636089d104e606ca035cd431a6233541608273007a032439c873f0f721e74b3480a91a76106c649404b805a001c11e8069004e02240258609016a34e46978cdb04b64874064402d80d200b40138621190a35046a6868913a209cc0f98cd8800f01a401386c1000e00fe63f80ab190d001e0348027000e34c469c868913a209cc0f98cd2800f0a540348609004e01ac04480b71a5e00fc12d87bb0f861d143a091bd0192325c0038cda816f01a405ac6c101571a2427540898d820c2c68b406b8e0608e40784069822e33fa024c1c7025d00b608b8cff004e00b4343868b1a8500b6016827913a100b60138c7f0d161c0c4e8827503de31c2013c027005a18cc035806907ce012463a8c8118e2022413a80aa809301ac016863300d20f9c01380491a12332c68182770bfe02ae36086c3046e28c450983b3143d0126055802700d2012c072802d04f201d439f87b500d618cc1f386c3009218241d989d10d0e336c69785ff28ce192a055c02700d2012c072802d04f201d439f87b50f3a1ce48d0806b19ae34a42ff80ab016e02d4172826519f102de3048649016b1a1c6a440ab804e01ac66b802d0d8233ac11b86092e3501a601683b900d1022663885ff18f501ae1e0802d00d318cc02ec6ad0d561b043138236809305d4016c02700920f041e683d9009634b46428d0d19b234dc06487390f7200b426881fd24f900b602483d9190a009c1e6804b1a1a336406487390f7200b436086c300ba173429a405d87820f6469b83cd1a5a0dc46a58447074a0e8c26e8cb503b6182435586b103f61c5c16992b504ca51d2024c6ad0e0602dc01386c10092351c66b83c3043a195a024c06b005a009c02e808900920f3c02580ab00d203cc05a873901f2332c8ff8cc681f3032466f8269043d02d63dc91a1016a0434139971b0502337205acccb198e332413682c280d303e439c87b9234202d4034810d9a0a337c681837104d2084a034c2732e3601a46728371074a112467840ab804e00b4035805d011201241e7804b015608848d140f982ba32f40648cb881e703e494540ab85a60f3c38182b101561ce40da815d0e0a1b0438180c9197a07448ac87730332038a064c273114902ae38182b1079e1ee405a80ab19ea33dc1b883a5089233f205accd319a20dc41d2844919b502ae3dc8063042a02ac6828d0306e2528c09e84d109b2)))) (q (q (ReplayFast.packedGroup 6 0x19044fa40bd8112038a05bc11d27ae1444ab940b5824e0d42056d43f004d0216042861c815714ac00240a98096009a02fc61b0c3e017a053c0052ad901865c78060814b0014a644007800e060204bc00717a5025600385428127001c92c408f800e50e2044c00726290206003960480fb001cb4d4075800e5a5a035c00708b901a6003940480c7001c1bd405f800e1afa02ec0071221012e003915a8093156c013404597d604ec5ad403da2ca2e22013c03d0092591c022852b000a2f2c5e38095121e009c5a486d300960a5402e80a700be2f24339863500fa0e14942845b106e0cec8e18b8680bf012c013805d014e00f402486530be204cc31681011101017601e80490a560014022964717962f1c02e8bc51762117c04a804b00522b241c482592c9a2f2202ec027007e012e01e80490a560014acb4049807a012c29980050091012e0038b0d012a1c2c01e802700920014285853115fa06548d78aef2c822a8c09d848f09be24443f693ed15bd01265668045961a2a8caca8045162227240738b15067220f41928b0f10da2ae2022c9c92b2a19bc01380450c12042431c824d007a039c58a833906ba01241aa8b9d0516042a024c65520a10116587803d03ca594a01fc0072d3100f65868007162600f40138de7001900f6586803d000e2c4c33580272d2e003201ec0ff01c500eeb2593231d3500b600390ec804f258c1968acd004e2c4c0738b15000a14c4299852b15de110c06f8afc804f258c1968b0d002a2b32008d70b0be25c82005c0cb133e251c32389a1127a28049c08996800f009c28580070e0a1b0436187030d5e002c04780110d2e00ec01684d10ea6217c11b8a38805b1c0c003922d0e0a00b4361808f002210d434b80270d8226ac5fb83f301ea025c26280e305de0804807403b8e061c1400386c3011e004434b922d0016009c28586ad0d561b0435783cb0cae14143188bf72866025c64c82b710be145c3b940118016009c00387050d821c0c1ee83c50d2a563411b8d37196a5cdc51c400b800e1ab400883cb0d561b0438183dd0d2e195c3189433004e142c91682b70016038a008c027000e1c1436086c30e061a54047801101ee0f1492d84c52b1a038c11b8a3919b24a3c22c91d1286d004638280070d86023c3818695004e1b0401d82371a9a34346a08d1d14721a2418784fd002248a45fb403b800e1ab4b0388ea805b009c28580070e0a1b04361870307ae0efc1e886952b1a08dc6a68d0d1a821a24a328010804f1c0c01386951eae001a013c027000e1b041ef875c804f009c01e80070e0600ecaba802d047900ee00383d507b600fc01d8d4c807f001c1e4805c8077001c6868d410d12466466c8d2d1a8234343828703086a0adc64a8409054229ea013c0070e063df40138d491a12001c360803f07ba00ea01fc027007b1b046a382371a9234246a38687000e1ab435586292866335c13a89d0804f009c00386c10e0600f401f86952b1a0f6c02285b50b9e08dc6a68cb51a1a350469b8cc500ca06ec160921701da10ec3ee8138808b00fc01e958d000e009c381869507b60f5436086c30a6a134402280f503a608340ba8d4d196a34346a08d371a5a347403282c101da10ec6c48363236e01246934045ab1a1c0c34a86c1046e353465a8d0d1a8234dc6968cc5058210fc03280ed1b1206ec0d0403f87be001a01ec3c9000d009e003802707b600f400380270d561abc65985031a8a0f146a38d491a66563401f403d800e0f74013c007004e00f41ef87030d2e001c36083c91a6e563411b403d804e1c0c34b86ab0e2e1c1435686b10d5e35246848cb30a06176c6a28d3f1a660b042258065039204b434487ff067a4fdc91386090cf5009e1d09481007a56340138d49196635146a3803f89ba182c58140278742520436086c30a6a001c1d083d5007a563438186970e0a1b0436185df01ea00fc91591db046e009c2628a3908b2336201fcd1f1962346c68b8d1d1a2633fc16081c901da05f201ec00707be1c0c34b86c11a92342401dc0ab1a7d00b610d954a804f001c360922d25860c3a003c6c1061631dc67f86ab004e00fc357804b000e1c0c34b83d90a0a00b4268806b00ea347c0408000805b00f4360805f007a34040358ce3057a31e4072802d000e1a0c361835d05d21e6c39e91ff256200ec6678749194100f601e92b7004d00f60038703007a120c34b403d8d62011418f86c10dce018a013c6ab007a1c640348026807b00f40038027090e114435681df24de5baa022c03d000e07e40448045007a07e42a58087000e1c0c0138487090611e40418797292e061c00f80af0159011601e81f90a96115400387050e06029402282b701260cc4a5583ff123e597a052c03d03f2001c044ca430595011601e81f9000e01145219496808b00f40fc854b0d5600fc35780890a0a060c0ec8087000e59c40224089807a07e436086c30a4e525c0368a570d86149c0fc83ed007a15b40b2854b000e525c38580bd0a7e1fdc40b86c100da00fc35686ab00d6484c595957b16490206224891280eb00fc69991e3014901ae00386ad0e06446c13296ea80d3001c241803d08a21ac436086c3081e5ab40b7836b00c606dc47f8d2480c71b040c5405f860e3442025c05f000d00f601380070e06012c35786ab007e13fc01380070906) (ReplayFast.packedGroup 6 0x1234005808b0105005605e801500da190c4a6407782ca4bd403a401980ba0044035800900960fcc05f844301ce025c05a91310fca1f8440c880900ee010c333808d2ad6006431993d480ef110c2758db708be03fc61395bf011900461858011140203fc21281010001004601080772a6600840358011047a03e480d84430a36025a008c021002201de11b86570135004603b8707002101de1b386e5004217c41a2836d01124aac03b823d01f20ed4a058ec901020f7c6e080b1029a3cf2044c5f1033a028c12e954c80d7158c0448021260a038a025c02100d5002e03a800b07ea159c03a804b01464e3cb01407783ee277a025c04b00ee020a064c02101c102e6b4f832081330264851402780ea00fc01340b39d0e41cc150901881433dbc0a58fe2813342ac29c8fb0812b14c40024087810e278c5bc864316e5021e043863d0c722dd2043c9d10c6a2782042c1d328fd009e2a880268107154c013407b87f2009a03bc3fd004d01d60bc8026809712a4013403f8aba009a01dc559004d00d62ab8026805b021c0414023812a264200bc02309d6008400b4023801202340118027004203b401f84430ae600b405a845f1cee03fc3359707016a110c22f8027006a00a404b80e725461fe420540358886009c05f85152b9900b60108023004e0234076802d0886262403d80968047008c02580b48047002404680cb0802008c010809d01da03dc2ae803f08865c448ef866b050e4b141fe83fb00ea166c06b80bf03ee05cc3be81af006a0264090803b012d01d601f855d2572525c05c4023816a002404680ff004203b401f844308be39dc12c8577070a039c01180be80af117c05a4021804213ac02b96ec8043008403b807f0132023400c886d01fe1714b76402180ea009c14a80c9001202141ae803f00fe522c221886d011a08b42b980ff18660082042c0a10d061e1c436808501fe08dc04c822d01ca435400c40a1902a002443680852df203fa03ad48b00ea4b9414586bb21ca03ac03b4075a5ca08b400486bb0be24b8c07f833312660232021d70d0caa005c02180b300ea0d740704075a33e01d40504043808655b403ac075148612aa021d70d0caa010a057d22d07aa0f6c2164075a33e005e07b801701e5015e02b801726d601da02bc28b22d201d402b8017020a19bc0578f16820b01d414580570666023475c80ff001208b400b85e701ce110c3028077102603ac8719125004d01d603e804280af19bc03a804380ee005e0848089008638cc18580168087015c143810b054e041402d8109001e010a085d3ab166d042602b828b01d9041602b82a71059015e91b924f00ae0d42004c0091649040600481a28137002404d40ff80122caa07cc0090ee503de00496b281e7002414840f1801239aa076c0090611039e004972481cb0024b4e40e18012566a065c00911dd032600488e8817f002458340bd80122d7205ac00915d102860048ad6813b0024561409980122ab204bc00915f102360048b3280db00245be406b8012295a00cc00913a5005600489e6801b5a8c013400b893a009a004c00b00da19ac035800d274a002402e808d013a477c1a893cd0142016c14392cb03ee2cda004c00901310036006806b28c10026005806d007e006400480150c8e57dc4298731001a025c59380b50886402c59040b5801a2b8a04bc00b00fa01b6035800d29d9006600c806b16ee002c532806c80d7002c03580b500ba03b2035c0b50016025c03582ee812f025c05ac28b0cd6002c05a948a812f0034b1c400b801a002c0708b268017025c726800b0cd6002400a800d16422a9ca558e7f157a470c14580571fe5025e0058009002a00344c4806d012e2c845538b2705fa39fc55e40978016009c0068967131201b4579802d164e032c221403d807a2a5416f8a70807b0b6416d8bd6801300f400480150dd2025c04680e3060e3ae432894a51b01025e004823c807b0174004800b801a4a6a004c86d017a0034078800b131200b437481c5007a025c42687f5229a009c4a283ed0011025e00680f1001600b48a688f2801703c400682170cd600540058097017a3f8405f91e71166212c3cf800d164e19ac04b800d019215dc5d08b6f183a2aea064c00d160102fe0068fe1002a02fc07280e701921bb442a880f01e603dc19d8b590d022d9207bc00d172a1a045cd40f3974a0cec5ba40c9802a191c4f2833b0191039e006904f28c6191c61040e5801a31145d09462817f003462d8bef184a312422f80be817b17c40bd400b8be238b4aa6802701e2003410b866b002a3f840058c5b1752309445984970652269401f80e6801700347f08027042e19ac2f880f301ee03942bf800b01921bb442687f50179002e304833b0652002ca3140f7804e03cc006821701e2005401f88f301ee30845cd8647286103de01f802701e600347f082170cd617c424b820b01922aec44b86ec81e700347f082170cd617c400a8b3d16ea2d9445984970652225c4b9803f16dd03c633585f1003201b4370813710da26243d685ef031e0ef498b842a81db1ba417780e281cf21343fa800d004e23ccb83853a81cb00345b68992819714648b28855101e21343fa87e112ed00564e6800d8196005401f800c817b249486b4015802a02f2047c08f004d02f6006956d0ac61ba405e40c993ee)) (q (ReplayFast.packedGroup 6 0x20c507800300ce011c002806d00560f049ed972d04c608f46e7402b8012005c002800300ce020c36d8a0f0086002c0298aab027601ac023844300ba00ac91683d5009a39041c8803e80570024002806701061b6c507806d0055002e0048083002e1b6c5078067008e110c002845f001601b631983df07b201ea005c009002e011c221805300c608f40218003000a002c1ed83c127b65cb41318799139a36dc4e7400b8012005c023844308be014c36d806300da08f40418a0f000a00ac91683c92e5a1bac040813b21063dfc7a08f4f0712002a040c00900862a9c04381488057002403686db0106283c033805d07ca00aca9e8081292a372c2fa406d8012020c36d8a0f0006019c02e800507aa0f3491a88850055018e00b802780ba018c57940178012014c023844300ba0014285806d002e292457d8af70aee52d44068731138a25343218af2802f0024029848f002e011c0368443000a142c037845f00e20e24aae87d10fc20fb440494b50ada15dc2b780272a4501c65938aa70aee1752037c00900a6123c0238443000a142c5988b23155615dc8a5955c802f01b404480078012014c2478047088601bc003896f002e25aa037c00900a6011c221805d153e001c4ab406da33e0022035c009008e110c02e812909fa136c4b5406980121954b7840638012017402980470886020c00280430db6019c0458a0f15ee2a7c37b845f138a04ec3218f8d07b63c0c6cc8749037d014e004808300c6014c2028b0280a7002402e808315da000c56e80631602271c0238443000a142c2f386390fce118c333811d00a5018e02e808315da000c56e806307122c02031c009008e110c041800315ba2c1422f805d15da0014285806b138e018c1ed83cd2c22051c58086432612380c7c1880902a22282031c00901060014023844300062b7422f806b00d2271c62c86dd00ba01c41ea83bb1f2e018c91a8093160205040a2864300de01b2038c00901060014023844300062b7422f806b138e430c3218b0080d7002428583d307b24302034c00901062c0c4e3863d008e110c0018add08be0014550819100d210943758ab709622c22034d05f079a4152029c08f12c1000e0048903000600240238443010601745808af312ce07a405b8aa68083002402186eb03720002001c00929f2000a003c1e901be02dc55740038012020c02e80470886000c5828af712d607a405b8aaa8007002402e8129008e110c04180050a16001c02080530c8601a40f4811d1d6e3bec1978c1b0c320f1c1e983d91de63bc477a806b149647045e180030092456429e88cd161101ae08e81e927ae1fa48b1876509ba057a034c00918b2011c221808312c225a4990896f0dd605b44ab4053927e0024023844303d2020c4e380b71379010600480470886020c02089c7127e26f40f480b68083002400286f7008e110c02e81290802020c285864300d625844ab848f027601042b68b8d228e3a8c3f687ef0236179440585c303c23c0c91680af1c960fb4165839101ba3c8a020c009010625844ab813b000a1bdc02e8129008e110c02081e100a63e4c78185bb07b63e32029c0090106258400286f70dea011c2218145028e4a24b14897f295603444b780690aee2092020c009000a1bdc37a8083008205140a3962912fe3c94a5580d100d222f2020c009010625844ab813b000a1bdc02384430a1601742748f9300a615dc020896e80d7002432180050dee017409480470a1607a408e80711d8601cc91688eb07920f6c0d8832f0976000c7858f11186e4702003c05d138a190c004805d01062bb44af808d153e04ec4e280050dea1bdc023844303d204a4285800715f6283c75184e90c322334029804100d651fc0544007801201740418aed12be023454f813b138a001437b86f5008e110c0f4850b0aee4c9c0448c3329aa0ccc57a85f11d76001c7c9408d801201740418aed008e110c62c8af5011611ec57d408b8012017462c8af5153e03344e2408980ba562a041c0ab0011020602e961a80f7002462893d10dee382c0a88f8c80ef22bc04c4071801216d402e8129000a1bdc3218d7d00da07a476180ab18363c94440807080db002400286f71da501ae02e84fd24ba0b6c11e84592025017604a800880b7000484d909d09aa3c6a02bcc33066e2d4202ac4d91605012e6f5901504e641b201dc009000a24ac00485670abe15940088707000a082401d86fd0d6a012c00983d704a605140a394ab0182067a025c0090ace029a01dc0d90011004e26387c10996506402a80130e9a1c1c1474013898e00eca0c805500ae0904009804a804b00240028209220e00944a181ed130e079c44a96b9274624cc61985b70669015e00487c12832132c008945900b61c9c88780c500ad016e9b184c680af0f8c2a283b680ab46441ce84cb00b601549b1404b814a0022010c0d122cd005e2bb864c801300240108016805301ec334857b0105008601080672ce50086010831101ed0086010809d118a0382010c02101390066581857f28dd00567438fb1031a3bd2009c02f05e244bc10d8d6323ed0046014801300130024079400b84d62732004c0f1019201ac2218011017e017400c800b0ade4dac004805d00324dac02b84ea80170084065800a801314542b380210012012c2df880d0e6201dc00a85d50e9e) (q (ReplayFast.packedGroup 6 0x1ec0148003006608f406782a3011a285c19c85b721190046001823d00f600a42db8a17202e0124804400380f6000c00880d3028d0046008807b00064d0400980a5005a00cc0439663028a4384018810f076e0c7c00b93a31df202bc5ee401780020ae403a8092802301ec86d80038026021c00180a9010a019c040825324de018c141819d002e0c8a001c013005a01ec001802500220edc018801f02560a0a012c00300260314069802500ca094a012c457089e17842ed8563012d000e052802d2dda000a00bc6b7006d000e004800100f600cc0438017014e024c057805b049a15b40018094802f01ec7b49185210e01548454013a45a044403b805122220f5c01b86b500260144120821b29560cc40048ff707ba0f2c116802d052a01ec04380c30182031407780f5010a005c0a18e23182a178c2d88024814b00b48ef8260810307440ed8252806700b40438b2d010e27540408009014a0b4c06a80b9010e41b483a8261044600cc132807b063a0edc989921f014d02e6130808723be02ea052c263010e2754040c001049a2aba03ac0010226040c308942c80c30084169908c8093134c0644029805200b60388036805300240438061216200840148e3f13d2026c0528081051601d405c4029810e509401089e9271600b4024802880c3018458180870b1a110a048c9d50aee28aa030c56d00c2426c0488e172745024604380370d6e227404840618ada42d403090b3010e05c406c80a9089e38fc9d189d102da2dfa06cc3bd212a489c8528087076e0f0c1e58331001e37d4b6284f70ce62752030c63300ed015e4e880af189900ee131800b00c1004601d8011076e498c24f84c68007000c02b40d78006256a05cc003017100f6001803c819b000c0d240cb8006064a004d591001103260018830817f000c07440bdaca6002205dc003024502de001964f001102d60018894816725fc00440af80062142055c6eb001102a60018b9c814f000c39040a58006560a051c00316ed02860019638813b000c0f6409b8006579a04cd2890011025e0018e84812b000c59f4093800613b2048c00329fd023e0018942811b000c4c1408b80062602044c0031c75021e8838008810b000cb444083aade0022040c00329e901fe2e0800880f74e5400440798a66002203bd109001101ce36f800880e31b74004406f8a620022036c655001101ae0018aca80d3000c564406780060d52032c0030419018e001820480bb000c104405380062b4a026c0031381011e0018ad8808b194c004403f80062a6a01cc6fb001100de37e8008806b000c558402b80062dc2013c52b0011008e01a85da802b000caf5400f801e009c6f9400f801e3f8c00a90a902a605647b7949b1de900560048023245a003c1ea853107be14ac2e0801501423bd402792d92a7a04a48888107276203141b2942500ee003200ac009000614ac011922d001e3f8c9069341035a005422181f112b5003e004800301ea48b48ed9181245644441af8ef51ede406400e80372126053c07e90a90a660f7c1e482092a064934856909904ba003c1b8800121120be41358168804f000c0048073007e3f8c01182092a0606140228e87004e00e4341965304c60004839802b1d0e41cc15e8e1b052a08f40594027800601cc01f8fe300460114743950320e600ac0134045800608240d481a725ce0fba01fc00900e605740ab93d121523bd429590e0804f00240138f6f1e4a492477a815b0a5642a2013c0030012082401c80db00e604c40aa83ef215206747d8852b004d00ae03995ad04e6220480c4027800641cc0e08209030a503403287890d36274416b82dd01221d0c3b3813509de15c404290aa804700242998009279e42a40118ef521c23dbc0a981551be6476c7f1402382b2056c0a78fe31be646047b7401780064aec1ac400b80060c12003cc590011001645780591abe011403c40038012000c003800518b22b9454e83f11385001600480070006011c221805d15b6014c0058aeb01be25743118577091e230404180050a161bdc54e813b041e17548a387f1156610fc3f687f30fde0cfc1a087e10fea1d944058161026a02ec3e9876b08d2562401f93b90b86491c342807525be3c8a005c06706d60024029800300ba001c56d848f153a011c221800b228e1fcc39a833306923074559400b8012002c0298003000e020c54e813b00862b9c36d8a0f00ce011c22180050a1616ec274868b1e51002e0048003000e1b6c0238443153a014c02e8adb091e4b542ea4007802e0024005866b00a6011c22180230d06117c013848f0056001c5578197011d00ae0048053004e123c02384430046117c002850b0aee52d440487e12c9601c2013c009008e110c011845f0016014c02e80050a162bec23a8af52e2217c4a5283568047002c02e802300d22bda011c00b00d201ba00bc00b008601fc01180270056005c1c48b2280570024023844308be008c029848f2c5e1752011c009008e020c00580230086110c02e8a9f01022aaa00bc0090086014c02e80050a162bdc560848f124e0bb40cd400b8012014c02384430106001400b80430db6019c5078063091e002c555813b005601341c283d30776249cb9687df0dd606e43f58f270b76451a026c9d114aa08f4591899d07123cfa015c009002e1b6c021800b13a2) (ReplayFast.packedGroup 5 0x16000c0008027028a3c948708b8d00de01e400280bd0086001c0048019001a1eac05a8eb68013001c0018001004e0514018801b028e031c79290db171a01e400280bd008642347f38093023e02d2003c005000600040138147028a00c401780bd01a2097c06983b700da0162002c003004e000400180b1028e0514068802f021e001c002805f04bd001600180010132051c06880d3028a00c486d8007003600bc0638f2521c24d0400280cd001206bc47c85692c2201141e3801700ad00260008145028e001c0688005000601bc02283d9295600ea003c001028a043c018802f028e034c0688f2521b6438400180992682001401c807104be0edc18f8059012637ac77781571fb9001600080b30005000600380110006009c221800100d600fc0268053004605b41078425006900060088009003a110c00089bd0006142c0f885c3100e438ca5d80148003000c0378005001e000457a400f800601bc54f40058006009c0078b031542000600880050006009c009824d003e0004055802104c5003e008801d0886003c24794291869003e0088009000a00742218003004e30d440487e1124e4ee41958385023229043af9449011200ac00792850082117c54e401d8022110c2b68003004e0014004801d003e00564ea8043016e27441ec800f08be005403e89c2803f007c011c0cb008e02ac000401f803e020c596816d064a1094562401f81062aba00ec57700d62c0c4e38aa10027093419c80130001001600183df00460074130805100220024002801f00060f6c03f80391b0201cc4e883c9004a27a405f802b015a313402c8092804b36044e8801100fe016404f8b03012242da011c01f00060f6c00780112222009c1ef83c90186030406280b704c616c402c8b0316520dfc04f868920ed001600183db001e48b41ea80090022013c8ed802700de0f7c1e4911125b2586ca9e80b7018a509407d8107001a09849d881dd0009007e00183db07be490a004c00300de0022009ce172952012a004c0070022000c02e81290026002475b80b5013a18e477d83df02290026001801300ba009c3d581d50886093400080ab1c2e098c72c80091fba022c0304013825201742c1808f1d6d004603c8002801339640ea833901ae04740344003800601dc11e800907ba00b400a80a3084a2e3a004c02d000600cc004801100460094009801e804b000c11e807b0d720324804402380060052009c56d0afe008a008c00f0026000c0048011002a000c00fc09b000608f40508003006630cc01e90090466294a009c00300f605c400983b7230600546c083cb171d004e22b80870152)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34840 : (runProg 6 (evenMask 217) (s34840,get4 s34840 0) p34840).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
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
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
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
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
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
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h26 h28 h30 h64 h76 h84 h88 h90 h91 h100 h114 h117 h119 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s34840 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3755,Z7497,(R u1 Z3 1)⟩,⟨Z800,(R Z5120 u84 84),Z800,Z800⟩,⟨Z1924,Z5771,Z1924,Z1924⟩,⟨(R (R Z2581 u54 54) u58 58),Z6858,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4127 u26 26) u84 84) u90 90),(R Z7727 u88 88),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1046 u53 53),Z5270,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z2072,Z6014,Z2072,Z2072⟩,⟨(R Z2851 u53 53),(R Z6990 u88 88),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4350 u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1365 u28 28),(R (R (R Z5384 u26 26) u90 90) u114 114),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2237,(R Z6498 u88 88),Z2237,Z2237⟩,⟨(R Z3123 u128 128),Z7146,(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨Z649,Z4982,Z649,Z649⟩,⟨(R u65 Z1700 65),(R Z5508 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2423,Z6748,Z2423,Z2423⟩,⟨Z3503,Z7268,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3786,(R (R Z7530 u28 28) u119 119),(R u65 Z24 65)⟩,⟨(R u65 Z849 65),(R Z5160 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1963,(R Z5804 u114 114),Z1963,Z1963⟩,⟨Z2649,(R Z6890 u88 88),Z2649,Z2649⟩⟩,⟨⟨Z290,(R Z4184 u84 84),(R (R Z7753 u28 28) u119 119),Z290⟩,⟨Z1088,(R (R (R Z5318 u26 26) u90 90) u91 91),Z1088,Z1088⟩,⟨(R u121 Z2119 121),Z6134,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2941 57),Z7050,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z473,Z4618,Z473,Z473⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R (R Z5403 u26 26) u90 90) u114 114),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2269,Z6570,Z2269,Z2269⟩,⟨Z3318,Z7185,Z3318,Z3318⟩⟩,⟨⟨Z682,(R Z5044 u114 114),Z682,Z682⟩,⟨Z1765,(R Z5566 u114 114),Z1765,Z1765⟩,⟨Z2441,(R Z6768 u88 88),Z2441,Z2441⟩,⟨Z3574,Z7303,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3831,(R Z7590 u28 28),(R u1 Z40 1)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z5193 u26 26) u90 90) u91 91),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R u7 Z1990 7),Z5836,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2677,Z6909,Z2677,Z2677⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4269 u26 26) u90 90),Z7808,(R u71 Z320 71)⟩,⟨(R u7 Z1139 7),(R (R Z5337 u26 26) u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2171,Z6318,Z2171,Z2171⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7079,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z4907 u84 84),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1572,(R Z5428 u91 91),Z1572,Z1572⟩,⟨(R (R Z2320 u46 46) u61 61),Z6682,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3359,Z7210,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5075 u26 26) u84 84) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1849 100),Z5622,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R Z2476 u46 46),(R Z6796 u28 28),(R Z2476 u46 46),(R Z2476 u46 46)⟩,⟨Z3649,Z7408,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z88,Z3881,Z7627,Z88⟩,⟨(R (R Z967 u84 84) u91 91),Z5224,(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z2045,Z5867,Z2045,Z2045⟩,⟨(R (R (R u117 Z2769 117) u119 119) u125 125),(R Z6936 u28 28),(R (R (R u117 Z2769 117) u119 119) u125 125),(R (R (R u117 Z2769 117) u119 119) u125 125)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4295 u26 26) u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1202,(R (R Z5366 u26 26) u90 90),Z1202,Z1202⟩,⟨Z2213,(R Z6410 u28 28),Z2213,Z2213⟩,⟨(R u121 Z3055 121),Z7103,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),(R (R Z4943 u26 26) u90 90),(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5468 u91 91),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u126 Z2388 126),Z6726,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3434,(R Z7243 u88 88),Z3434,Z3434⟩⟩,⟨⟨Z758,(R (R (R Z5096 u84 84) u91 91) u114 114),Z758,Z758⟩,⟨(R u100 Z1865 100),Z5709,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R Z2505 u128 128),(R Z6832 u88 88),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3708,(R Z7446 u28 28),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3759,(R (R Z7512 u28 28) u88 88),(R u1 Z12 1)⟩,⟨(R Z807 u76 76),(R Z5139 u84 84),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1937,Z5781,Z1937,Z1937⟩,⟨Z2613,Z6869,Z2613,Z2613⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4132 u84 84) u91 91),(R Z7736 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u117 Z1056 117),(R Z5279 u114 114),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2076,Z6030,Z2076,Z2076⟩,⟨Z2888,(R Z6997 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R u65 Z421 65),Z4383,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R Z5389 u26 26) u90 90),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨Z2241,(R Z6518 u88 88),Z2241,Z2241⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z7155,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨Z654,Z5011,Z654,Z654⟩,⟨Z1729,Z5514,Z1729,Z1729⟩,⟨Z2428,Z6752,Z2428,Z2428⟩,⟨Z3512,Z7279,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3800,Z7558,(R u65 Z28 65)⟩,⟨(R u65 Z856 65),(R (R Z5172 u84 84) u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1969,Z5810,Z1969,Z1969⟩,⟨(R Z2661 u119 119),Z6894,(R Z2661 u119 119),(R Z2661 u119 119)⟩⟩,⟨⟨Z294,(R (R Z4192 u26 26) u90 90),(R Z7759 u28 28),Z294⟩,⟨Z1109,(R (R (R Z5322 u26 26) u90 90) u91 91),Z1109,Z1109⟩,⟨(R u121 Z2126 121),(R Z6166 u119 119),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7057 u88 88),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4667,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R (R Z5409 u26 26) u90 90),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2274,Z6614,Z2274,Z2274⟩,⟨Z3325,(R Z7191 u88 88),Z3325,Z3325⟩⟩,⟨⟨Z693,(R (R (R Z5057 u26 26) u84 84) u90 90),Z693,Z693⟩,⟨(R Z1790 u36 36),(R Z5576 u114 114),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2448,(R Z6782 u88 88),Z2448,Z2448⟩,⟨Z3601,Z7316,Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3854,(R Z7594 u28 28),(R u1 Z44 1)⟩,⟨Z921,(R (R Z5198 u26 26) u90 90),Z921,Z921⟩,⟨(R u7 Z1996 7),(R Z5842 u114 114),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2689 u36 36),Z6914,(R Z2689 u36 36),(R Z2689 u36 36)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4275 u26 26) u90 90),Z7828,(R u71 Z325 71)⟩,⟨(R u7 Z1146 7),(R (R Z5342 u26 26) u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2185,Z6354,Z2185,Z2185⟩,⟨(R u57 Z3020 57),(R Z7085 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z545 u91 91),(R (R Z4921 u26 26) u90 90),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1583,(R Z5435 u91 91),Z1583,Z1583⟩,⟨Z2334,(R Z6698 u119 119),Z2334,Z2334⟩,⟨Z3376,(R Z7217 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5080 u26 26) u84 84) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1853 100),Z5627,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2482,Z6801,Z2482,Z2482⟩,⟨Z3665,Z7415,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3885,(R Z7632 u119 119),(R u7 (R u1 Z101 1) 7)⟩,⟨Z973,Z5233,Z973,Z973⟩,⟨(R Z2053 u36 36),Z5958,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u126 (R u117 Z2806 117) 126),Z6941,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4305 u26 26) u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1207,(R (R Z5371 u26 26) u90 90),Z1207,Z1207⟩,⟨Z2221,Z6430,Z2221,Z2221⟩,⟨Z3071,(R (R Z7118 u28 28) u88 88),Z3071,Z3071⟩⟩,⟨⟨Z609,(R (R Z4947 u26 26) u90 90),Z609,Z609⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5481 u91 91),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u126 Z2394 126),Z6733,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3443,(R Z7248 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u12 Z771 12),(R (R Z5101 u84 84) u91 91),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u100 Z1869 100),Z5718,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R u57 Z2515 57),(R Z6837 u88 88),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3715,(R Z7451 u28 28),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3763,(R Z7518 u88 88),(R u1 Z16 1)⟩,⟨Z811,(R Z5150 u84 84),Z811,Z811⟩,⟨Z1951,Z5791,Z1951,Z1951⟩,⟨Z2632,(R Z6880 u119 119),Z2632,Z2632⟩⟩,⟨⟨Z268,(R Z4154 u84 84),(R Z7742 u28 28),Z268⟩,⟨(R u117 Z1067 117),Z5293,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u57 Z2089 57),(R Z6062 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z2904 u54 54) u64 64),Z7039,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4450,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1447,(R (R Z5394 u26 26) u90 90),Z1447,Z1447⟩,⟨(R u12 Z2246 12),(R Z6534 u28 28),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7165,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u30 Z660 30),Z5021,(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R Z1735 u36 36),Z5532,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2432,Z6756,Z2432,Z2432⟩,⟨Z3524,Z7288,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3823,Z7564,(R u65 Z32 65)⟩,⟨Z871,(R (R Z5181 u84 84) u114 114),Z871,Z871⟩,⟨Z1974,(R Z5817 u114 114),Z1974,Z1974⟩,⟨(R Z2665 u119 119),Z6898,(R Z2665 u119 119),(R Z2665 u119 119)⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4255 u26 26) u90 90) u91 91),(R Z7763 u28 28),(R u7 Z304 7)⟩,⟨(R (R Z1124 u88 88) u94 94),(R (R Z5327 u26 26) u90 90),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨Z2145,(R Z6194 u28 28),Z2145,Z2145⟩,⟨(R u121 Z2953 121),Z7064,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z493,Z4698,Z493,Z493⟩,⟨(R u30 (R Z1521 u26 26) 30),(R (R Z5416 u26 26) u90 90),(R u30 (R Z1521 u26 26) 30),(R u30 (R Z1521 u26 26) 30)⟩,⟨(R u100 Z2282 100),Z6634,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3335,Z7198,Z3335,Z3335⟩⟩,⟨⟨(R Z702 u94 94),(R Z5064 u84 84),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u100 Z1797 100),Z5600,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2452,Z6787,Z2452,Z2452⟩,⟨Z3620,(R Z7357 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3861,Z7603,(R u65 Z64 65)⟩,⟨Z935,(R (R (R Z5202 u26 26) u90 90) u114 114),Z935,Z935⟩,⟨(R u71 Z2012 71),Z5852,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u100 Z2698 100),Z6924,(R u100 Z2698 100),(R u100 Z2698 100)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4280 u26 26) u90 90),Z7849,(R u71 Z330 71)⟩,⟨(R u71 Z1169 71),(R (R (R Z5346 u26 26) u90 90) u114 114),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2189,Z6370,Z2189,Z2189⟩,⟨(R u57 Z3030 57),Z7091,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u12 Z551 12),(R Z4931 u114 114),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1595,(R Z5440 u91 91),Z1595,Z1595⟩,⟨(R Z2345 u125 125),Z6715,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3385,Z7223,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5085 u26 26) u84 84) u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u100 Z1857 100),Z5637,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2489,(R Z6808 u28 28),Z2489,Z2489⟩,⟨Z3675,Z7421,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4057 u26 26) u90 90),(R (R Z7690 u28 28) u88 88),(R u71 (R u65 Z127 65) 71)⟩,⟨Z980,Z5242,Z980,Z980⟩,⟨Z2058,Z5974,Z2058,Z2058⟩,⟨(R u126 Z2818 126),(R Z6960 u88 88),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4310 u26 26) u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1279 121),(R (R Z5375 u26 26) u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2225,(R Z6446 u119 119),Z2225,Z2225⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z7129 u28 28),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z628,(R Z4952 u91 91),Z628,Z628⟩,⟨(R u1 Z1663 1),(R Z5493 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2403,(R Z6738 u28 28),Z2403,Z2403⟩,⟨Z3469,(R Z7253 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u12 Z777 12),(R Z5106 u84 84),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R Z1894 u53 53),Z5746,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6842 u28 28),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3722,Z7483,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3780,(R Z7526 u28 28),(R u65 Z20 65)⟩,⟨(R u65 Z840 65),(R Z5156 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1956,Z5797,Z1956,Z1956⟩,⟨Z2642,Z6886,Z2642,Z2642⟩⟩,⟨⟨Z286,(R Z4177 u84 84),(R Z7749 u28 28),Z286⟩,⟨Z1079,(R (R (R Z5313 u26 26) u90 90) u91 91),Z1079,Z1079⟩,⟨(R u57 Z2099 57),Z6114,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R (R Z2929 u88 88) u119 119) u128 128),Z7044,(R (R (R Z2929 u88 88) u119 119) u128 128),(R (R (R Z2929 u88 88) u119 119) u128 128)⟩⟩,⟨⟨Z440,Z4570,Z440,Z440⟩,⟨Z1487,(R (R Z5398 u26 26) u90 90),Z1487,Z1487⟩,⟨Z2254,(R Z6554 u28 28),Z2254,Z2254⟩,⟨(R (R (R Z3259 u119 119) u125 125) u128 128),(R Z7172 u119 119),(R (R (R Z3259 u119 119) u125 125) u128 128),(R (R (R Z3259 u119 119) u125 125) u128 128)⟩⟩,⟨⟨(R u30 Z669 30),Z5037,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u100 Z1749 100),Z5544,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2437,Z6762,Z2437,Z2437⟩,⟨Z3546,Z7294,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3827,(R Z7584 u88 88),(R u1 Z36 1)⟩,⟨(R Z888 u26 26),(R Z5186 u84 84),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u7 Z1981 7),(R Z5823 u114 114),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2670,Z6904,Z2670,Z2670⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4260 u26 26) u90 90),(R (R Z7767 u28 28) u119 119),(R u7 Z316 7)⟩,⟨Z1129,(R (R Z5332 u26 26) u90 90),Z1129,Z1129⟩,⟨(R (R Z2161 u46 46) u58 58),Z6294,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z2961 121),Z7074,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u12 Z500 12),Z4726,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1560,(R Z5423 u91 91),Z1560,Z1560⟩,⟨Z2310,(R Z6650 u119 119),Z2310,Z2310⟩,⟨Z3351,Z7203,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z707 7),(R Z5070 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u100 Z1845 100),Z5607,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2461,Z6791,Z2461,Z2461⟩,⟨Z3642,(R Z7400 u88 88),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3866,Z7615,(R u65 Z68 65)⟩,⟨Z942,(R (R Z5207 u26 26) u90 90),Z942,Z942⟩,⟨(R Z2024 u119 119),(R Z5860 u114 114),(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R u117 Z2755 117),Z6928,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨Z334,(R (R (R Z4290 u26 26) u90 90) u114 114),Z334,Z334⟩,⟨Z1193,(R (R Z5351 u26 26) u90 90),Z1193,Z1193⟩,⟨Z2198,Z6394,Z2198,Z2198⟩,⟨(R u57 Z3034 57),Z7099,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u12 Z559 12),(R (R Z4938 u26 26) u90 90),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R Z1604 u91 91),(R (R Z5458 u91 91) u114 114),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R u126 Z2380 126),Z6719,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3415,Z7234,Z3415,Z3415⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5089 u84 84) u91 91),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1861 100),Z5646,(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨Z2498,Z6816,Z2498,Z2498⟩,⟨Z3692,(R Z7440 u88 88),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4083,(R (R (R Z7696 u28 28) u88 88) u119 119),(R (R Z188 u76 76) u84 84)⟩,⟨Z989,Z5261,Z989,Z989⟩,⟨(R u100 Z2068 100),Z5994,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R Z2847 u53 53),Z6978,(R Z2847 u53 53),(R Z2847 u53 53)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4330 u91 91),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1358,(R (R Z5380 u26 26) u90 90),Z1358,Z1358⟩,⟨Z2233,Z6478,Z2233,Z2233⟩,⟨(R Z3118 u128 128),(R Z7134 u28 28),(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨Z635,Z4970,Z635,Z635⟩,⟨(R u65 Z1692 65),(R Z5500 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2408,Z6744,Z2408,Z2408⟩,⟨Z3491,Z7261,Z3491,Z3491⟩⟩,⟨⟨Z788,(R Z5114 u84 84),Z788,Z788⟩,⟨(R u117 Z1905 117),Z5759,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6846 u28 28),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3738,(R Z7490 u88 88),Z3738,Z3738⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3756,Z7499,(R u1 Z4 1)⟩,⟨Z804,(R (R Z5121 u84 84) u114 114),Z804,Z804⟩,⟨Z1925,Z5772,Z1925,Z1925⟩,⟨(R (R Z2582 u54 54) u58 58),Z6861,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4128 u26 26) u84 84) u90 90),(R Z7728 u88 88),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1049 u53 53),Z5274,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u100 Z2073 100),Z6018,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2878,(R Z6993 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u1 Z404 1),(R Z4358 u91 91),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1366 u28 28),(R (R Z5385 u26 26) u90 90),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2238,(R Z6502 u88 88),Z2238,Z2238⟩,⟨(R u126 Z3204 126),Z7147,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z651,Z4986,Z651,Z651⟩,⟨(R u65 Z1703 65),Z5510,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2425,Z6749,Z2425,Z2425⟩,⟨Z3505,Z7270,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3787,Z7542,(R u65 Z25 65)⟩,⟨(R u65 Z851 65),(R Z5162 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1965,(R Z5805 u114 114),Z1965,Z1965⟩,⟨Z2655,(R Z6891 u28 28),Z2655,Z2655⟩⟩,⟨⟨Z291,(R Z4186 u84 84),(R Z7754 u28 28),Z291⟩,⟨(R u30 Z1090 30),(R (R (R Z5319 u26 26) u90 90) u91 91),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u121 Z2121 121),Z6142,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2945 57),Z7051,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z484,Z4642,Z484,Z484⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R (R Z5405 u26 26) u90 90) u114 114),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u100 Z2270 100),Z6574,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3319,Z7186,Z3319,Z3319⟩⟩,⟨⟨Z685,(R Z5045 u114 114),Z685,Z685⟩,⟨(R Z1787 u36 36),Z5571,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2443,Z6775,Z2443,Z2443⟩,⟨Z3575,Z7307,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3833,(R Z7591 u28 28),(R u1 Z41 1)⟩,⟨(R (R Z915 u90 90) u114 114),(R (R Z5194 u26 26) u90 90),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R u7 Z1992 7),Z5837,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2679,Z6911,Z2679,Z2679⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4271 u26 26) u90 90),Z7810,(R u71 Z321 71)⟩,⟨(R u7 Z1141 7),(R (R Z5338 u26 26) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2175,Z6322,Z2175,Z2175⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7080,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z541 u76 76),(R Z4908 u84 84),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1578,(R Z5429 u91 91),Z1578,Z1578⟩,⟨Z2323,(R Z6686 u119 119),Z2323,Z2323⟩,⟨Z3372,Z7211,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5077 u26 26) u84 84) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1850 100),Z5624,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6797,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3651,Z7409,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3882,Z7628,(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z968 u84 84) u91 91),Z5225,(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z2050,Z5868,Z2050,Z2050⟩,⟨(R (R u117 Z2770 117) u125 125),Z6938,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4296 u26 26) u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1203,(R (R (R Z5367 u26 26) u90 90) u114 114),Z1203,Z1203⟩,⟨Z2217,Z6414,Z2217,Z2217⟩,⟨(R u121 Z3056 121),Z7104,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R (R Z4944 u26 26) u90 90),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨Z1638,(R Z5473 u91 91),Z1638,Z1638⟩,⟨(R u126 Z2390 126),Z6729,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3437,(R Z7244 u88 88),Z3437,Z3437⟩⟩,⟨⟨(R u12 Z765 12),(R (R Z5097 u84 84) u91 91),(R u12 Z765 12),(R u12 Z765 12)⟩,⟨(R u100 Z1866 100),Z5710,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R Z2506 u128 128),(R Z6834 u88 88),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3710,(R Z7448 u28 28),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3760,(R Z7513 u88 88),(R u1 Z13 1)⟩,⟨Z808,(R Z5141 u84 84),Z808,Z808⟩,⟨(R (R Z1945 u46 46) u54 54),Z5782,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2619,Z6876,Z2619,Z2619⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4138 u84 84),(R Z7737 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u117 Z1058 117),Z5280,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2080,Z6046,Z2080,Z2080⟩,⟨Z2897,(R Z6999 u28 28),Z2897,Z2897⟩⟩,⟨⟨(R u65 Z422 65),Z4418,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R Z5390 u26 26) u90 90),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2242,(R Z6522 u88 88),Z2242,Z2242⟩,⟨Z3211,Z7156,Z3211,Z3211⟩⟩,⟨⟨(R u30 Z655 30),Z5012,(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1731,(R Z5515 u114 114),Z1731,Z1731⟩,⟨Z2429,(R Z6753 u88 88),Z2429,Z2429⟩,⟨Z3515,Z7283,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3818,Z7561,(R u65 Z29 65)⟩,⟨Z859,(R Z5173 u84 84),Z859,Z859⟩,⟨Z1971,Z5814,Z1971,Z1971⟩,⟨(R Z2662 u119 119),Z6895,(R Z2662 u119 119),(R Z2662 u119 119)⟩⟩,⟨⟨Z295,Z4215,(R Z7760 u28 28),Z295⟩,⟨Z1112,(R (R (R Z5324 u26 26) u90 90) u91 91),Z1112,Z1112⟩,⟨(R u121 Z2128 121),Z6178,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2949 121),Z7060,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4670,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R (R Z5410 u26 26) u90 90),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u100 Z2276 100),Z6618,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3326,(R Z7192 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z696,(R Z5059 u84 84),Z696,Z696⟩,⟨Z1791,Z5580,Z1791,Z1791⟩,⟨Z2449,(R Z6783 u28 28),Z2449,Z2449⟩,⟨Z3611,(R Z7322 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3858,(R Z7595 u28 28),(R u1 Z45 1)⟩,⟨Z924,(R (R Z5199 u26 26) u90 90),Z924,Z924⟩,⟨(R u7 Z1997 7),Z5846,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2690 u36 36),Z6915,(R Z2690 u36 36),(R Z2690 u36 36)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4276 u26 26) u90 90),Z7844,(R u71 Z327 71)⟩,⟨(R u7 Z1148 7),(R (R Z5343 u26 26) u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2186,(R Z6358 u88 88),Z2186,Z2186⟩,⟨(R u57 Z3021 57),Z7087,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u12 Z547 12),(R Z4922 u91 91),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1588,(R Z5436 u91 91),Z1588,Z1588⟩,⟨Z2336,Z6702,Z2336,Z2336⟩,⟨Z3380,Z7219,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5081 u26 26) u84 84) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1854 100),Z5629,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2484,Z6802,Z2484,Z2484⟩,⟨Z3668,Z7417,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3903 u84 84),(R Z7639 u88 88),(R u71 (R u65 Z115 65) 71)⟩,⟨Z974,Z5236,Z974,Z974⟩,⟨(R Z2055 u36 36),Z5962,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z6942,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4306 u26 26) u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1235,(R (R Z5372 u26 26) u90 90),Z1235,Z1235⟩,⟨Z2222,Z6434,Z2222,Z2222⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z7124 u88 88),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z620,(R (R Z4949 u26 26) u90 90),Z620,Z620⟩,⟨(R (R (R Z1656 u88 88) u94 94) u128 128),(R (R Z5482 u91 91) u114 114),(R (R (R Z1656 u88 88) u94 94) u128 128),(R (R (R Z1656 u88 88) u94 94) u128 128)⟩,⟨Z2396,Z6734,Z2396,Z2396⟩,⟨Z3446,(R Z7250 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z773,(R Z5102 u84 84),Z773,Z773⟩,⟨(R u100 Z1870 100),Z5720,(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R u57 Z2516 57),(R Z6839 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3716,Z7459,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3775,(R Z7520 u88 88),(R u1 Z17 1)⟩,⟨(R u1 Z814 1),(R (R Z5151 u84 84) u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1952,Z5793,Z1952,Z1952⟩,⟨Z2634,Z6881,Z2634,Z2634⟩⟩,⟨⟨Z269,(R Z4162 u84 84),(R Z7743 u28 28),Z269⟩,⟨Z1070,Z5296,Z1070,Z1070⟩,⟨(R u57 Z2091 57),Z6082,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R Z2925 u119 119) u128 128),Z7040,(R (R Z2925 u119 119) u128 128),(R (R Z2925 u119 119) u128 128)⟩⟩,⟨⟨(R u65 Z430 65),Z4462,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u30 Z1450 30),(R (R Z5395 u26 26) u90 90),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2248,(R Z6538 u28 28),Z2248,Z2248⟩,⟨(R (R Z3234 u61 61) u64 64),Z7167,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z663,(R Z5023 u114 114),Z663,Z663⟩,⟨(R Z1736 u36 36),Z5534,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2433,Z6759,Z2433,Z2433⟩,⟨Z3528,Z7290,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3824,(R Z7568 u28 28),(R u65 Z33 65)⟩,⟨Z877,(R (R Z5182 u84 84) u114 114),Z877,Z877⟩,⟨Z1975,Z5818,Z1975,Z1975⟩,⟨Z2666,Z6899,Z2666,Z2666⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4256 u26 26) u90 90) u91 91),(R Z7764 u28 28),(R u7 Z306 7)⟩,⟨(R (R Z1126 u88 88) u94 94),(R (R Z5329 u26 26) u90 90),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2151,Z6218,Z2151,Z2151⟩,⟨(R u121 Z2955 121),Z7068,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u12 Z496 12),Z4702,(R u12 Z496 12),(R u12 Z496 12)⟩,⟨Z1553,(R (R Z5417 u26 26) u90 90),Z1553,Z1553⟩,⟨(R u100 Z2285 100),Z6638,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3337,Z7199,Z3337,Z3337⟩⟩,⟨⟨(R Z703 u94 94),(R Z5066 u84 84),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u100 Z1799 100),Z5601,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2453,Z6788,Z2453,Z2453⟩,⟨Z3632,(R Z7358 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3862,Z7608,(R u65 Z65 65)⟩,⟨Z938,(R (R Z5203 u26 26) u90 90),Z938,Z938⟩,⟨(R u71 Z2016 71),(R Z5854 u114 114),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u100 Z2700 100),Z6925,(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4282 u26 26) u90 90),(R Z7851 u119 119),(R u71 Z331 71)⟩,⟨(R u71 Z1172 71),(R (R Z5347 u26 26) u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2194,Z6374,Z2194,Z2194⟩,⟨(R u57 Z3031 57),Z7093,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u12 Z553 12),Z4932,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R Z1600 u91 91),(R Z5441 u91 91),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R Z2346 u125 125),Z6716,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3386,Z7224,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5086 u26 26) u84 84) u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u100 Z1858 100),(R Z5638 u114 114),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2491,Z6811,Z2491,Z2491⟩,⟨Z3689,(R Z7436 u88 88),Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4058 u26 26) u90 90),(R (R Z7692 u28 28) u88 88),Z141⟩,⟨Z982,Z5246,Z982,Z982⟩,⟨(R u100 Z2061 100),Z5978,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z2830,(R Z6961 u28 28),Z2830,Z2830⟩⟩,⟨⟨(R u71 Z364 71),(R Z4318 u91 91),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1280 121),(R (R (R Z5376 u26 26) u90 90) u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2226,(R Z6450 u88 88),Z2226,Z2226⟩,⟨Z3106,(R Z7130 u28 28),Z3106,Z3106⟩⟩,⟨⟨Z629,(R (R Z4960 u91 91) u114 114),Z629,Z629⟩,⟨(R u1 Z1666 1),(R (R Z5494 u91 91) u114 114),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2404,Z6739,Z2404,Z2404⟩,⟨Z3470,(R Z7254 u28 28),Z3470,Z3470⟩⟩,⟨⟨Z778,(R Z5107 u84 84),Z778,Z778⟩,⟨(R Z1897 u53 53),Z5754,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u121 Z2547 121),(R Z6843 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3724,Z7484,Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3782,(R Z7527 u28 28),(R u65 Z21 65)⟩,⟨(R u65 Z843 65),(R Z5157 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1957,Z5799,Z1957,Z1957⟩,⟨Z2643,Z6887,Z2643,Z2643⟩⟩,⟨⟨Z287,(R Z4178 u84 84),(R Z7750 u28 28),Z287⟩,⟨(R u30 Z1081 30),(R (R (R Z5314 u26 26) u90 90) u91 91),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u121 Z2112 121),Z6118,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z2930 u88 88) u128 128),Z7046,(R (R Z2930 u88 88) u128 128),(R (R Z2930 u88 88) u128 128)⟩⟩,⟨⟨(R u12 Z444 12),Z4590,(R u12 Z444 12),(R u12 Z444 12)⟩,⟨Z1490,(R (R Z5400 u26 26) u90 90),Z1490,Z1490⟩,⟨(R u12 Z2255 12),(R Z6558 u28 28),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7178 u28 28),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R Z674 u46 46),Z5039,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u100 Z1751 100),(R Z5553 u114 114),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2438,Z6764,Z2438,Z2438⟩,⟨Z3547,Z7299,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3828,(R Z7586 u88 88),(R u1 Z37 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5190 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1984 7),(R Z5825 u114 114),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2671,Z6905,Z2671,Z2671⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4261 u26 26) u90 90),(R (R Z7768 u28 28) u119 119),(R u7 Z317 7)⟩,⟨(R u7 Z1132 7),(R (R Z5333 u26 26) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6298,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z2962 121),Z7075,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u12 Z503 12),Z4730,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1566,(R Z5424 u91 91),Z1566,Z1566⟩,⟨(R (R Z2316 u46 46) u61 61),Z6654,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3352,(R Z7204 u88 88),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z710 7),(R Z5072 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1846 100),Z5612,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2463,Z6793,Z2463,Z2463⟩,⟨Z3644,Z7403,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3868,Z7619,(R u65 Z69 65)⟩,⟨Z943,(R Z5208 u91 91),Z943,Z943⟩,⟨Z2030,(R Z5861 u114 114),Z2030,Z2030⟩,⟨(R u117 Z2764 117),Z6932,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4291 u26 26) u90 90) u114 114),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1195,(R (R Z5363 u26 26) u90 90),Z1195,Z1195⟩,⟨Z2204,(R Z6398 u119 119),Z2204,Z2204⟩,⟨(R u121 Z3045 121),Z7100,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u12 Z561 12),(R (R Z4939 u26 26) u90 90),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R Z1605 u91 91),(R Z5459 u91 91),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R u126 Z2382 126),(R Z6720 u88 88),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3422,(R (R Z7238 u28 28) u88 88),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5092 u84 84) u91 91),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1862 100),Z5651,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R Z2501 u128 128),(R Z6818 u88 88),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3694,(R Z7442 u88 88),Z3694,Z3694⟩⟩⟩,⟨⟨⟨Z194,Z4114,(R Z7701 u88 88),Z194⟩,⟨(R Z992 u28 28),Z5265,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u100 Z2069 100),Z5998,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R Z2848 u53 53),(R (R Z6982 u28 28) u88 88),(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨Z387,(R Z4334 u91 91),Z387,Z387⟩,⟨(R Z1362 u28 28),(R (R Z5381 u26 26) u90 90),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2234,Z6486,Z2234,Z2234⟩,⟨(R Z3119 u128 128),(R Z7135 u28 28),(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨Z641,(R Z4973 u114 114),Z641,Z641⟩,⟨(R u65 Z1694 65),(R Z5502 u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2409,Z6745,Z2409,Z2409⟩,⟨Z3498,Z7262,Z3498,Z3498⟩⟩,⟨⟨Z794,(R Z5116 u84 84),Z794,Z794⟩,⟨(R u117 Z1911 117),Z5766,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2563,(R (R Z6847 u28 28) u119 119),Z2563,Z2563⟩,⟨Z3752,(R Z7491 u28 28),Z3752,Z3752⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3757,Z7503,(R u1 Z6 1)⟩,⟨(R Z805 u76 76),(R Z5122 u84 84),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1928,(R Z5774 u114 114),Z1928,Z1928⟩,⟨(R (R Z2585 u54 54) u58 58),Z6865,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4130 u84 84) u91 91),(R (R Z7729 u88 88) u119 119),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1051,Z5275,Z1051,Z1051⟩,⟨(R u100 Z2074 100),Z6022,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z2884,(R Z6995 u28 28),Z2884,Z2884⟩⟩,⟨⟨(R u65 Z415 65),(R Z4362 u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R Z5387 u26 26) u90 90),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2239,(R Z6506 u88 88),Z2239,Z2239⟩,⟨(R u126 Z3205 126),Z7148,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z652,Z4988,Z652,Z652⟩,⟨Z1712,Z5512,Z1712,Z1712⟩,⟨Z2426,Z6750,Z2426,Z2426⟩,⟨Z3506,Z7274,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3789,Z7548,(R u65 Z26 65)⟩,⟨(R u65 Z853 65),(R (R Z5166 u84 84) u114 114),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1966,(R Z5806 u114 114),Z1966,Z1966⟩,⟨Z2659,Z6892,Z2659,Z2659⟩⟩,⟨⟨Z292,(R (R Z4190 u26 26) u90 90),(R Z7755 u28 28),Z292⟩,⟨(R Z1099 u54 54),(R (R (R Z5320 u26 26) u90 90) u91 91),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u121 Z2123 121),Z6150,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2946 57),Z7054,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4646,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R (R (R Z5406 u26 26) u90 90) u114 114),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2271,Z6586,Z2271,Z2271⟩,⟨Z3321,Z7188,Z3321,Z3321⟩⟩,⟨⟨Z687,(R Z5046 u114 114),Z687,Z687⟩,⟨(R Z1788 u36 36),(R Z5574 u114 114),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2444,Z6779,Z2444,Z2444⟩,⟨Z3577,Z7308,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3835,(R Z7592 u28 28),(R u1 Z42 1)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R Z5195 u26 26) u90 90),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R u7 Z1993 7),(R Z5840 u114 114),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2681,Z6912,Z2681,Z2681⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4272 u26 26) u90 90),Z7823,(R u71 Z322 71)⟩,⟨(R u7 Z1143 7),(R (R Z5339 u26 26) u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2177,Z6342,Z2177,Z2177⟩,⟨Z3018,Z7082,Z3018,Z3018⟩⟩,⟨⟨(R (R Z543 u76 76) u91 91),(R Z4914 u84 84),(R (R Z543 u76 76) u91 91),(R (R Z543 u76 76) u91 91)⟩,⟨Z1581,(R Z5432 u91 91),Z1581,Z1581⟩,⟨Z2325,Z6690,Z2325,Z2325⟩,⟨Z3373,Z7213,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5078 u26 26) u84 84) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1851 100),Z5625,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6799,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3661,(R Z7412 u88 88),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3883,(R Z7629 u119 119),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z969 u91 91),(R Z5229 u114 114),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z2051 u36 36),Z5872,(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨(R (R (R u117 Z2771 117) u119 119) u125 125),Z6939,(R (R (R u117 Z2771 117) u119 119) u125 125),(R (R (R u117 Z2771 117) u119 119) u125 125)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4303 u26 26) u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1205,(R (R Z5368 u26 26) u90 90),Z1205,Z1205⟩,⟨Z2219,Z6418,Z2219,Z2219⟩,⟨(R u121 Z3058 121),Z7105,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z599,(R (R Z4945 u26 26) u90 90),Z599,Z599⟩,⟨(R (R Z1653 u88 88) u94 94),(R (R Z5475 u91 91) u114 114),(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R u126 Z2391 126),Z6731,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3439,(R Z7245 u88 88),Z3439,Z3439⟩⟩,⟨⟨(R u12 Z769 12),(R (R Z5099 u84 84) u91 91),(R u12 Z769 12),(R u12 Z769 12)⟩,⟨(R u100 Z1867 100),Z5712,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2507,(R Z6835 u88 88),Z2507,Z2507⟩,⟨Z3712,(R Z7449 u28 28),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3761,(R Z7515 u88 88),(R u1 Z14 1)⟩,⟨(R Z809 u76 76),(R (R Z5142 u84 84) u114 114),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5786,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2620,Z6878,Z2620,Z2620⟩⟩,⟨⟨Z247,(R Z4150 u84 84),(R Z7738 u28 28),Z247⟩,⟨(R u117 Z1062 117),Z5282,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2083,Z6050,Z2083,Z2083⟩,⟨(R (R Z2899 u54 54) u64 64),Z7023,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),Z4434,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z5391 u26 26) u90 90) u114 114),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨Z2243,(R Z6526 u88 88),Z2243,Z2243⟩,⟨Z3231,Z7158,Z3231,Z3231⟩⟩,⟨⟨Z657,Z5013,Z657,Z657⟩,⟨Z1732,Z5516,Z1732,Z1732⟩,⟨Z2430,(R Z6754 u28 28),Z2430,Z2430⟩,⟨Z3517,Z7285,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3821,Z7562,(R u65 Z30 65)⟩,⟨Z864,(R (R Z5178 u84 84) u114 114),Z864,Z864⟩,⟨Z1972,Z5815,Z1972,Z1972⟩,⟨Z2663,Z6896,Z2663,Z2663⟩⟩,⟨⟨Z296,(R Z4231 u114 114),(R Z7761 u28 28),Z296⟩,⟨Z1121,(R (R (R Z5325 u26 26) u90 90) u91 91),Z1121,Z1121⟩,⟨Z2131,Z6182,Z2131,Z2131⟩,⟨(R u121 Z2951 121),Z7061,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4674 u114 114),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R (R Z5411 u26 26) u90 90),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u100 Z2279 100),Z6622,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3328,Z7194,Z3328,Z3328⟩⟩,⟨⟨(R Z699 u94 94),(R Z5062 u84 84),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u100 Z1793 100),Z5586,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2450,Z6785,Z2450,Z2450⟩,⟨Z3613,Z7328,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3859,(R (R Z7596 u28 28) u119 119),(R u65 Z62 65)⟩,⟨Z926,(R (R Z5200 u26 26) u90 90),Z926,Z926⟩,⟨(R u71 Z2007 71),Z5850,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2691 u36 36),Z6918,(R Z2691 u36 36),(R Z2691 u36 36)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4278 u26 26) u90 90),(R Z7845 u119 119),(R u71 Z328 71)⟩,⟨(R u7 Z1149 7),(R (R Z5344 u26 26) u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2187,(R Z6362 u28 28),Z2187,Z2187⟩,⟨(R u57 Z3022 57),Z7088,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u12 Z548 12),Z4926,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1589,(R (R Z5437 u91 91) u114 114),Z1589,Z1589⟩,⟨(R Z2342 u125 125),(R Z6710 u119 119),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3382,Z7220,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R (R Z5082 u26 26) u84 84) u90 90) u114 114),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u100 Z1855 100),Z5633,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2485,Z6804,Z2485,Z2485⟩,⟨Z3670,Z7419,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z3911 u26 26) u90 90),(R (R Z7688 u28 28) u88 88),(R u71 (R u65 Z125 65) 71)⟩,⟨Z976,Z5238,Z976,Z976⟩,⟨(R Z2056 u36 36),Z5966,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u126 Z2812 126),(R Z6949 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4307 u26 26) u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1248 57),(R (R Z5373 u26 26) u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2223,Z6438,Z2223,Z2223⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7126 u88 88),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z621,(R (R Z4950 u26 26) u90 90),Z621,Z621⟩,⟨(R (R (R Z1658 u88 88) u94 94) u128 128),(R Z5487 u91 91),(R (R (R Z1658 u88 88) u94 94) u128 128),(R (R (R Z1658 u88 88) u94 94) u128 128)⟩,⟨Z2401,Z6735,Z2401,Z2401⟩,⟨Z3449,(R Z7251 u28 28),Z3449,Z3449⟩⟩,⟨⟨Z774,(R Z5104 u84 84),Z774,Z774⟩,⟨Z1871,Z5736,Z1871,Z1871⟩,⟨(R u57 Z2521 57),(R Z6840 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3718,Z7464,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3776,(R Z7522 u28 28),(R u1 Z18 1)⟩,⟨(R u1 Z817 1),(R Z5152 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1954,Z5794,Z1954,Z1954⟩,⟨Z2635,Z6884,Z2635,Z2635⟩⟩,⟨⟨Z270,(R (R Z4166 u84 84) u114 114),(R Z7744 u28 28),Z270⟩,⟨Z1076,Z5304,Z1076,Z1076⟩,⟨(R u57 Z2093 57),Z6094,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R (R Z2926 u88 88) u119 119) u128 128),(R Z7042 u88 88),(R (R (R Z2926 u88 88) u119 119) u128 128),(R (R (R Z2926 u88 88) u119 119) u128 128)⟩⟩,⟨⟨(R u65 Z431 65),Z4466,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1461,(R (R Z5396 u26 26) u90 90),Z1461,Z1461⟩,⟨(R u12 Z2249 12),(R Z6542 u28 28),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3256,Z7168,Z3256,Z3256⟩⟩,⟨⟨(R u30 Z664 30),Z5031,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u100 Z1739 100),(R Z5536 u114 114),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2434,Z6760,Z2434,Z2434⟩,⟨Z3530,(R Z7292 u119 119),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3825,(R (R Z7578 u28 28) u88 88),(R u65 Z34 65)⟩,⟨(R Z885 u26 26),(R Z5184 u84 84),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1976,Z5820,Z1976,Z1976⟩,⟨Z2667,(R Z6900 u119 119),Z2667,Z2667⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4258 u26 26) u90 90),(R (R Z7765 u28 28) u119 119),(R u7 Z314 7)⟩,⟨(R Z1127 u94 94),(R (R Z5330 u26 26) u90 90),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6226,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z2956 121),Z7069,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u12 Z497 12),Z4704,(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1554,(R Z5420 u91 91),Z1554,Z1554⟩,⟨(R Z2291 u76 76),Z6642,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3339,Z7200,Z3339,Z3339⟩⟩,⟨⟨(R Z704 u94 94),(R (R Z5067 u84 84) u114 114),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1808,Z5603,Z1808,Z1808⟩,⟨Z2454,Z6789,Z2454,Z2454⟩,⟨Z3633,Z7367,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3863,Z7610,(R u65 Z66 65)⟩,⟨Z940,(R (R Z5205 u26 26) u90 90),Z940,Z940⟩,⟨(R u71 Z2018 71),(R Z5855 u114 114),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u100 Z2709 100),Z6926,(R u100 Z2709 100),(R u100 Z2709 100)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4283 u26 26) u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1184,(R (R Z5349 u26 26) u90 90),Z1184,Z1184⟩,⟨Z2196,Z6382,Z2196,Z2196⟩,⟨(R u57 Z3032 57),(R Z7096 u88 88),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u12 Z555 12),Z4935,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R Z1601 u91 91),(R Z5454 u91 91),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨(R Z2347 u125 125),Z6717,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3388,Z7225,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5087 u26 26) u84 84) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1859 100),(R Z5642 u114 114),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2493,Z6814,Z2493,Z2493⟩,⟨Z3690,(R Z7437 u88 88),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4059 u26 26) u90 90),(R (R Z7693 u28 28) u88 88),(R Z164 u36 36)⟩,⟨Z983,Z5258,Z983,Z983⟩,⟨(R u100 Z2062 100),(R Z5986 u88 88),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z2832,Z6967,Z2832,Z2832⟩⟩,⟨⟨(R u71 Z365 71),(R Z4325 u91 91),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5377 u26 26) u90 90),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2230,Z6462,Z2230,Z2230⟩,⟨Z3107,(R Z7132 u28 28),Z3107,Z3107⟩⟩,⟨⟨Z631,(R Z4961 u91 91),Z631,Z631⟩,⟨(R u1 Z1672 1),(R (R Z5496 u91 91) u114 114),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2406,Z6740,Z2406,Z2406⟩,⟨Z3472,(R Z7255 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z782,(R (R Z5109 u84 84) u114 114),Z782,Z782⟩,⟨(R u117 Z1900 117),(R Z5755 u114 114),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u121 Z2548 121),(R Z6844 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3735,Z7486,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3783,(R Z7528 u28 28),(R u65 Z22 65)⟩,⟨(R u65 Z845 65),(R Z5158 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1959,Z5800,Z1959,Z1959⟩,⟨Z2647,Z6888,Z2647,Z2647⟩⟩,⟨⟨Z288,(R Z4179 u84 84),(R Z7751 u28 28),Z288⟩,⟨Z1082,(R (R (R Z5316 u26 26) u90 90) u91 91),Z1082,Z1082⟩,⟨(R u121 Z2115 121),(R Z6126 u88 88),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2939 57),Z7048,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u12 Z453 12),Z4602,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5401 u26 26) u90 90),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u12 Z2258 12),(R Z6562 u28 28),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨(R (R (R Z3261 u119 119) u125 125) u128 128),Z7179,(R (R (R Z3261 u119 119) u125 125) u128 128),(R (R (R Z3261 u119 119) u125 125) u128 128)⟩⟩,⟨⟨Z679,Z5041,Z679,Z679⟩,⟨(R u100 Z1753 100),Z5558,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2439,Z6765,Z2439,Z2439⟩,⟨Z3550,Z7300,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3829,(R Z7588 u28 28),(R u1 Z38 1)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R Z5191 u84 84),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R u7 Z1986 7),(R Z5827 u114 114),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2673,(R Z6906 u88 88),Z2673,Z2673⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4262 u26 26) u90 90),Z7778,(R u71 Z318 71)⟩,⟨(R u7 Z1135 7),(R (R (R Z5334 u26 26) u90 90) u114 114),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2164,(R Z6306 u88 88),Z2164,Z2164⟩,⟨(R u121 Z2963 121),Z7077,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z509,(R Z4904 u84 84),Z509,Z509⟩,⟨Z1569,(R (R Z5425 u91 91) u114 114),Z1569,Z1569⟩,⟨(R (R Z2318 u46 46) u61 61),Z6666,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3353,(R Z7205 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R (R Z5073 u26 26) u84 84) u90 90) u91 91),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1847 100),Z5614,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2472,Z6794,Z2472,Z2472⟩,⟨Z3645,Z7406,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3875,Z7623,(R u65 Z70 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z5209 u91 91),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z2038,(R Z5862 u114 114),Z2038,Z2038⟩,⟨(R (R (R u117 Z2766 117) u119 119) u125 125),Z6933,(R (R (R u117 Z2766 117) u119 119) u125 125),(R (R (R u117 Z2766 117) u119 119) u125 125)⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4292 u26 26) u90 90) u114 114),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1197,(R (R Z5364 u26 26) u90 90),Z1197,Z1197⟩,⟨Z2207,Z6402,Z2207,Z2207⟩,⟨(R u121 Z3046 121),Z7101,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u12 Z564 12),(R (R Z4941 u26 26) u90 90),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1606,(R Z5462 u91 91),Z1606,Z1606⟩,⟨(R u126 Z2384 126),Z6723,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3425,(R Z7240 u88 88),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5093 u84 84) u91 91),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1863 100),Z5652,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R Z2503 u128 128),Z6825,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3696,(R Z7444 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4122 u84 84),(R Z7715 u88 88),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z994 u28 28),Z5267,(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z2070,Z6002,Z2070,Z2070⟩,⟨(R Z2849 u53 53),(R Z6987 u88 88),(R Z2849 u53 53),(R Z2849 u53 53)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4342 u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1363 u28 28),(R (R Z5382 u26 26) u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2235,(R Z6490 u119 119),Z2235,Z2235⟩,⟨(R Z3120 u128 128),(R (R Z7136 u28 28) u119 119),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z646,Z4974,Z646,Z646⟩,⟨(R u65 Z1695 65),(R Z5506 u91 91),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2411,Z6746,Z2411,Z2411⟩,⟨Z3500,Z7266,Z3500,Z3500⟩⟩,⟨⟨Z798,(R Z5117 u84 84),Z798,Z798⟩,⟨(R u117 Z1914 117),(R Z5768 u114 114),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2570,Z6852,Z2570,Z2570⟩,⟨Z3753,Z7492,Z3753,Z3753⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3758,Z7508,(R u1 Z7 1)⟩,⟨(R Z806 u76 76),(R Z5126 u84 84),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1931,(R Z5777 u114 114),Z1931,Z1931⟩,⟨(R (R Z2586 u54 54) u58 58),Z6866,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4131 u84 84) u91 91),(R Z7734 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u117 Z1053 117),Z5278,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u100 Z2075 100),(R Z6026 u119 119),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨Z2885,(R Z6996 u28 28),Z2885,Z2885⟩⟩,⟨⟨(R u65 Z418 65),(R Z4366 u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R Z5388 u26 26) u90 90),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2240,(R Z6514 u88 88),Z2240,Z2240⟩,⟨(R u126 Z3207 126),Z7154,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z653,Z4990,Z653,Z653⟩,⟨Z1720,Z5513,Z1720,Z1720⟩,⟨Z2427,Z6751,Z2427,Z2427⟩,⟨Z3509,Z7278,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3799,Z7557,(R u65 Z27 65)⟩,⟨(R u65 Z854 65),(R Z5167 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1968,Z5808,Z1968,Z1968⟩,⟨(R Z2660 u119 119),Z6893,(R Z2660 u119 119),(R Z2660 u119 119)⟩⟩,⟨⟨Z293,(R (R Z4191 u26 26) u90 90),(R Z7757 u28 28),Z293⟩,⟨Z1108,(R (R (R (R Z5321 u26 26) u90 90) u91 91) u114 114),Z1108,Z1108⟩,⟨(R u121 Z2125 121),Z6162,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2947 57),Z7055,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z488 u76 76),Z4654,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R (R (R Z5407 u26 26) u90 90) u114 114),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u100 Z2273 100),Z6594,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3322,Z7189,Z3322,Z3322⟩⟩,⟨⟨Z689,Z5050,Z689,Z689⟩,⟨(R Z1789 u36 36),(R Z5575 u114 114),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2446,Z6780,Z2446,Z2446⟩,⟨Z3579,(R Z7309 u88 88),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3837,(R Z7593 u28 28),(R u1 Z43 1)⟩,⟨Z917,(R (R Z5197 u26 26) u90 90),Z917,Z917⟩,⟨(R u7 Z1995 7),(R Z5841 u114 114),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2684,Z6913,Z2684,Z2684⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4274 u26 26) u90 90),Z7827,(R u71 Z324 71)⟩,⟨(R u7 Z1145 7),(R (R Z5341 u26 26) u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2183,Z6350,Z2183,Z2183⟩,⟨(R u57 Z3019 57),(R Z7084 u88 88),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R (R Z544 u76 76) u91 91),(R (R Z4915 u84 84) u114 114),(R (R Z544 u76 76) u91 91),(R (R Z544 u76 76) u91 91)⟩,⟨Z1582,(R Z5434 u91 91),Z1582,Z1582⟩,⟨Z2332,Z6694,Z2332,Z2332⟩,⟨Z3375,(R Z7216 u88 88),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5079 u26 26) u84 84) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1852 100),(R Z5626 u114 114),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6800,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3663,(R Z7413 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3884,Z7630,(R u7 (R u1 Z100 1) 7)⟩,⟨Z971,Z5230,Z971,Z971⟩,⟨(R Z2052 u36 36),Z5954,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u126 (R u117 Z2800 117) 126),Z6940,(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4304 u26 26) u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1206,(R (R Z5370 u26 26) u90 90),Z1206,Z1206⟩,⟨Z2220,Z6422,Z2220,Z2220⟩,⟨(R Z3069 u91 91),Z7114,(R Z3069 u91 91),(R Z3069 u91 91)⟩⟩,⟨⟨Z606,(R (R (R Z4946 u26 26) u90 90) u114 114),Z606,Z606⟩,⟨(R (R (R Z1654 u88 88) u94 94) u128 128),(R Z5480 u91 91),(R (R (R Z1654 u88 88) u94 94) u128 128),(R (R (R Z1654 u88 88) u94 94) u128 128)⟩,⟨(R u126 Z2393 126),Z6732,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3441,(R Z7246 u88 88),Z3441,Z3441⟩⟩,⟨⟨(R u12 Z770 12),(R (R Z5100 u84 84) u91 91),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u100 Z1868 100),Z5715,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u57 Z2509 57),(R Z6836 u88 88),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3713,(R Z7450 u28 28),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3762,(R Z7517 u88 88),(R u1 Z15 1)⟩,⟨(R Z810 u76 76),(R Z5148 u84 84),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5790 u114 114),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2623,Z6879,Z2623,Z2623⟩⟩,⟨⟨Z267,(R Z4152 u84 84),(R (R Z7740 u28 28) u119 119),Z267⟩,⟨(R u117 Z1064 117),Z5283,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u57 Z2086 57),(R Z6058 u88 88),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z2900 u54 54) u64 64),Z7038,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4437,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5392 u26 26) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2245,(R (R Z6530 u88 88) u119 119),Z2245,Z2245⟩,⟨(R (R Z3232 u61 61) u64 64),Z7163,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u30 Z658 30),Z5014,(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R Z1734 u36 36),Z5519,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2431,Z6755,Z2431,Z2431⟩,⟨Z3519,Z7287,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3822,(R Z7563 u119 119),(R u65 Z31 65)⟩,⟨Z868,(R (R Z5180 u84 84) u114 114),Z868,Z868⟩,⟨Z1973,Z5816,Z1973,Z1973⟩,⟨(R Z2664 u119 119),Z6897,(R Z2664 u119 119),(R Z2664 u119 119)⟩⟩,⟨⟨Z297,(R (R (R Z4254 u26 26) u90 90) u91 91),(R (R Z7762 u28 28) u119 119),Z297⟩,⟨(R (R Z1123 u88 88) u94 94),(R (R (R Z5326 u26 26) u90 90) u91 91),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨Z2136,(R Z6190 u88 88),Z2136,Z2136⟩,⟨(R u121 Z2952 121),Z7063,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4688 u114 114),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R Z5415 u26 26) u90 90),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2280,(R Z6626 u119 119),Z2280,Z2280⟩,⟨Z3333,Z7197,Z3333,Z3333⟩⟩,⟨⟨(R Z701 u94 94),(R Z5063 u84 84),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u100 Z1796 100),Z5598,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2451,Z6786,Z2451,Z2451⟩,⟨Z3619,(R (R Z7343 u28 28) u88 88),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3860,Z7601,(R u65 Z63 65)⟩,⟨Z932,(R (R Z5201 u26 26) u90 90),Z932,Z932⟩,⟨(R u71 Z2010 71),Z5851,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2697,Z6919,Z2697,Z2697⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4279 u26 26) u90 90),Z7846,(R u71 Z329 71)⟩,⟨(R u71 Z1167 71),(R (R Z5345 u26 26) u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2188,Z6366,Z2188,Z2188⟩,⟨(R u57 Z3029 57),Z7090,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u12 Z550 12),Z4927,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1594,(R Z5438 u91 91),Z1594,Z1594⟩,⟨(R Z2344 u125 125),Z6713,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3384,Z7222,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5083 u26 26) u84 84) u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u100 Z1856 100),Z5635,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2487,(R Z6807 u88 88),Z2487,Z2487⟩,⟨Z3672,Z7420,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3915 u91 91),(R (R Z7689 u28 28) u88 88),(R u71 (R u65 Z126 65) 71)⟩,⟨Z977,Z5239,Z977,Z977⟩,⟨(R u100 Z2057 100),Z5970,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u126 Z2813 126),Z6955,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4308 u26 26) u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1251 57),(R (R Z5374 u26 26) u90 90),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2224,Z6442,Z2224,Z2224⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7128 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z625,(R (R Z4951 u26 26) u90 90),Z625,Z625⟩,⟨Z1659,(R (R Z5488 u91 91) u114 114),Z1659,Z1659⟩,⟨Z2402,(R Z6737 u88 88),Z2402,Z2402⟩,⟨Z3454,(R Z7252 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R u12 Z776 12),(R Z5105 u84 84),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z1893,(R Z5742 u114 114),Z1893,Z1893⟩,⟨(R u57 Z2522 57),(R Z6841 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3719,Z7481,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3778,(R Z7524 u28 28),(R u65 Z19 65)⟩,⟨(R u1 Z823 1),(R Z5155 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1955,(R Z5796 u114 114),Z1955,Z1955⟩,⟨Z2638,Z6885,Z2638,Z2638⟩⟩,⟨⟨Z271,(R Z4170 u84 84),(R Z7746 u28 28),Z271⟩,⟨Z1077,Z5311,Z1077,Z1077⟩,⟨(R u57 Z2095 57),(R Z6098 u119 119),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R Z2928 u88 88) u119 119) u128 128),(R Z7043 u28 28),(R (R (R Z2928 u88 88) u119 119) u128 128),(R (R (R Z2928 u88 88) u119 119) u128 128)⟩⟩,⟨⟨Z436,Z4554,Z436,Z436⟩,⟨Z1485,(R (R (R Z5397 u26 26) u90 90) u114 114),Z1485,Z1485⟩,⟨(R u12 Z2252 12),(R Z6550 u28 28),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R (R (R Z3258 u119 119) u125 125) u128 128),Z7170,(R (R (R Z3258 u119 119) u125 125) u128 128),(R (R (R Z3258 u119 119) u125 125) u128 128)⟩⟩,⟨⟨(R u30 Z666 30),(R Z5036 u114 114),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u100 Z1740 100),Z5537,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2435,Z6761,Z2435,Z2435⟩,⟨Z3545,Z7293,Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z35,Z3826,(R Z7581 u88 88),Z35⟩,⟨Z887,(R Z5185 u84 84),Z887,Z887⟩,⟨Z1977,Z5821,Z1977,Z1977⟩,⟨Z2668,Z6903,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4259 u26 26) u90 90),(R Z7766 u28 28),(R u7 Z315 7)⟩,⟨(R (R Z1128 u88 88) u94 94),(R (R Z5331 u26 26) u90 90),(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6286,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z2957 121),(R Z7072 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u12 Z499 12),Z4724,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1557,(R Z5422 u91 91),Z1557,Z1557⟩,⟨Z2295,Z6646,Z2295,Z2295⟩,⟨Z3341,Z7202,Z3341,Z3341⟩⟩,⟨⟨Z705,(R Z5068 u84 84),Z705,Z705⟩,⟨Z1817,Z5605,Z1817,Z1817⟩,⟨Z2459,Z6790,Z2459,Z2459⟩,⟨Z3635,Z7398,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3864,Z7614,(R u65 Z67 65)⟩,⟨Z941,(R (R Z5206 u26 26) u90 90),Z941,Z941⟩,⟨(R u71 Z2021 71),(R Z5856 u114 114),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z2714 u84 84) u114 114),Z6927,(R (R Z2714 u84 84) u114 114),(R (R Z2714 u84 84) u114 114)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4286 u26 26) u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1191,(R (R Z5350 u26 26) u90 90),Z1191,Z1191⟩,⟨Z2197,Z6386,Z2197,Z2197⟩,⟨(R u57 Z3033 57),(R Z7097 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u12 Z557 12),(R (R (R Z4937 u26 26) u90 90) u91 91),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R Z1602 u91 91),(R Z5456 u91 91),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R u126 Z2377 126),Z6718,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3390,(R Z7227 u88 88),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5088 u84 84) u91 91),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1860 100),Z5644,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2495,Z6815,Z2495,Z2495⟩,⟨Z3691,(R Z7439 u88 88),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u100 Z180 100),(R (R Z4060 u26 26) u90 90),(R (R Z7695 u28 28) u88 88),(R u100 Z180 100)⟩,⟨Z986,Z5260,Z986,Z986⟩,⟨(R u100 Z2067 100),(R Z5990 u28 28),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2843,Z6969,Z2843,Z2843⟩⟩,⟨⟨(R u71 Z367 71),(R Z4327 u91 91),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1352,(R (R Z5379 u26 26) u90 90),Z1352,Z1352⟩,⟨Z2232,Z6466,Z2232,Z2232⟩,⟨Z3117,(R Z7133 u28 28),Z3117,Z3117⟩⟩,⟨⟨Z632,Z4969,Z632,Z632⟩,⟨(R u65 Z1689 65),(R (R Z5498 u91 91) u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2407,Z6743,Z2407,Z2407⟩,⟨Z3489,(R (R Z7256 u28 28) u119 119),Z3489,Z3489⟩⟩,⟨⟨Z787,(R Z5112 u84 84),Z787,Z787⟩,⟨(R u117 Z1903 117),Z5758,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6845 u28 28),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3737,Z7489,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3784,(R Z7529 u28 28),(R u65 Z23 65)⟩,⟨(R u65 Z847 65),(R (R Z5159 u84 84) u114 114),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1960,(R Z5802 u114 114),Z1960,Z1960⟩,⟨Z2648,Z6889,Z2648,Z2648⟩⟩,⟨⟨Z289,(R Z4182 u84 84),(R Z7752 u28 28),Z289⟩,⟨(R u30 Z1087 30),(R (R (R Z5317 u26 26) u90 90) u91 91),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u121 Z2117 121),(R Z6130 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2940 57),Z7049,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z465 u26 26),Z4614,(R Z465 u26 26),(R Z465 u26 26)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5402 u26 26) u90 90),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u12 Z2261 12),(R (R Z6566 u28 28) u119 119),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3317,Z7184,Z3317,Z3317⟩⟩,⟨⟨Z680,(R Z5042 u114 114),Z680,Z680⟩,⟨(R Z1763 u114 114),Z5561,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2440,Z6766,Z2440,Z2440⟩,⟨Z3572,Z7302,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3830,(R Z7589 u28 28),(R u1 Z39 1)⟩,⟨(R (R Z913 u84 84) u114 114),(R Z5192 u84 84),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R u7 Z1987 7),Z5831,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2675,(R Z6907 u28 28),Z2675,Z2675⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4263 u26 26) u90 90),Z7792,(R u71 Z319 71)⟩,⟨(R u7 Z1137 7),(R (R Z5335 u26 26) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2167,(R Z6310 u28 28),Z2167,Z2167⟩,⟨(R (R u121 Z2964 121) u125 125),Z7078,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z519,(R (R (R Z4905 u26 26) u84 84) u90 90),Z519,Z519⟩,⟨Z1571,(R Z5426 u91 91),Z1571,Z1571⟩,⟨(R (R Z2319 u46 46) u61 61),Z6674,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3357,Z7207,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5074 u26 26) u84 84) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u100 Z1848 100),Z5616,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6795 u88 88),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3647,Z7407,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3880,Z7625,(R u65 Z71 65)⟩,⟨(R Z966 u84 84),(R Z5211 u91 91),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2044,Z5866,Z2044,Z2044⟩,⟨(R (R (R u117 Z2767 117) u119 119) u125 125),(R Z6935 u88 88),(R (R (R u117 Z2767 117) u119 119) u125 125),(R (R (R u117 Z2767 117) u119 119) u125 125)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4294 u26 26) u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1200,(R (R Z5365 u26 26) u90 90),Z1200,Z1200⟩,⟨Z2212,(R Z6406 u88 88),Z2212,Z2212⟩,⟨(R u121 Z3047 121),Z7102,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R (R Z4942 u26 26) u90 90),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨Z1614,(R Z5463 u91 91),Z1614,Z1614⟩,⟨(R u126 Z2386 126),Z6725,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3427,(R Z7241 u88 88),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5095 u84 84) u91 91),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1864 100),Z5708,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R Z2504 u128 128),(R (R Z6829 u28 28) u88 88),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3707,(R Z7445 u28 28),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4126 u26 26) u84 84) u90 90),(R Z7723 u88 88),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1044,Z5268,Z1044,Z1044⟩,⟨Z2071,Z6010,Z2071,Z2071⟩,⟨Z2850,(R Z6988 u88 88),Z2850,Z2850⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4346 u91 91) u114 114),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1364 u28 28),(R (R Z5383 u26 26) u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2236,(R (R Z6494 u28 28) u88 88),Z2236,Z2236⟩,⟨Z3121,Z7141,Z3121,Z3121⟩⟩,⟨⟨Z647,Z4977,Z647,Z647⟩,⟨(R u65 Z1698 65),(R Z5507 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2413,(R Z6747 u119 119),Z2413,Z2413⟩,⟨Z3501,Z7267,Z3501,Z3501⟩⟩,⟨⟨Z799,(R Z5118 u84 84),Z799,Z799⟩,⟨Z1919,Z5769,Z1919,Z1919⟩,⟨Z2576,Z6857,Z2576,Z2576⟩,⟨Z3754,Z7494,Z3754,Z3754⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34840 ok34840)
