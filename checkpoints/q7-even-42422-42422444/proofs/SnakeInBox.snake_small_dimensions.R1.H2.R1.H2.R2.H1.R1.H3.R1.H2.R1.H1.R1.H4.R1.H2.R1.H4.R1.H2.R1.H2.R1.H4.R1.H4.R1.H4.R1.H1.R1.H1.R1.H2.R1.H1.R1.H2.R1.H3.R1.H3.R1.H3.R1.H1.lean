import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1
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
private def s41399 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408231) (lf 14899675230) (lf 90117)) (node (lf 88521290514576) (lf 100059182333976) (lf 88521290514576) (lf 88521290514576)) (node (lf 972888033719779464) (lf 9150539918246993887276) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 135805189808295) (lf 7453376393276635529224) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 109960357789828) (lf 119852807421963) (lf 109960357789828) (lf 109960357789828)) (node (lf 26941055131661) (lf 126450683002904) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027448519) (lf 1035937872303685696) (lf 14027448519) (lf 14027448519)) (node (lf 140753462198480) (lf 7674521155976508391444) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 14026940553) (lf 981879285827190828) (lf 14026940553) (lf 14026940553)) (node (lf 105015777091735) (lf 8043699236229295472668) (lf 105015777091735) (lf 105015777091735)) (node (lf 48934106603593) (lf 981896874993303628) (lf 48934106603593) (lf 48934106603593)) (node (lf 210014640652350) (lf 114359276273686) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 120407194820755) (lf 1035940071326973963) (lf 120407194820755) (lf 120407194820755)) (node (lf 117111478853827) (lf 112155958018088) (lf 117111478853827) (lf 117111478853827)) (node (lf 6376087639) (lf 999917872384557144) (lf 6376087639) (lf 6376087639)) (node (lf 3359031) (lf 7969930278730879074340) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597575) (lf 3375481) (lf 8191327254005001420868) (lf 1597575)) (node (lf 55528088969251) (lf 94563771711512) (lf 55528088969251) (lf 55528088969251)) (node (lf 8043708269824413548682) (lf 900819985864589366) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 130307900137643) (lf 5903651734897633214476) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 81000833945388945089052676) (lf 85766202163211) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1062946280693907620) (lf 900805692213231644) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14027448525) (lf 119852807929920) (lf 14027448525) (lf 14027448525)) (node (lf 13651122103079349665842) (lf 12349243412) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 14161240211) (lf 981884780365135883) (lf 14161240211) (lf 14161240211)) (node (lf 12752076954) (lf 8412697168098940895260) (lf 12752076954) (lf 12752076954)) (node (lf 5973286937) (lf 1026937269984608340) (lf 5973286937) (lf 5973286937)) (node (lf 3326217) (lf 7674584212968361459744) (lf 3326217) (lf 3326217))) (node (node (lf 85837127663780156267462668) (lf 1117009265149542484) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 7822338331541218279556) (lf 1026940568519524392) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6376005665) (lf 6493929528659879837704) (lf 6376005665) (lf 6376005665)) (node (lf 3260743) (lf 7674737338654227218470) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4630814725) (lf 3359103) (lf 118761215164496) (lf 4630814725)) (node (lf 56628540153895) (lf 109955995140120) (lf 56628540153895) (lf 56628540153895)) (node (lf 100344827939109294114947084) (lf 9150485880549023481910) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13429720636300764741676) (lf 90169349013516) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 81605370723245044590002182) (lf 1116978477548142603) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11745452199) (lf 8412490002516081475612) (lf 11745452199) (lf 11745452199)) (node (lf 14295916691) (lf 8043699260418551283784) (lf 14295916691) (lf 14295916691)) (node (lf 7986798679) (lf 8191075027137100775446) (lf 7986798679) (lf 7986798679))) (node (node (lf 47832446984211) (lf 5771886603) (lf 47832446984211) (lf 47832446984211)) (node (lf 35738356260897) (lf 981879282806915112) (lf 35738356260897) (lf 35738356260897)) (node (lf 12765561280206010400794) (lf 1053962166686400598) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3277079) (lf 972878685319921696) (lf 3277079) (lf 3277079))) (node (node (lf 1302559) (lf 1053962166686400523) (lf 1302559) (lf 1302559)) (node (lf 127007083520195) (lf 8486322023603420708908) (lf 127007083520195) (lf 127007083520195)) (node (lf 15772459235) (lf 7674566185375712411656) (lf 15772459235) (lf 15772459235)) (node (lf 3211601) (lf 891813893100847152) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1122439) (lf 9060024344) (lf 1122439) (lf 1122439)) (node (lf 26940786647049) (lf 1117002666804314136) (lf 26940786647049) (lf 26940786647049)) (node (lf 8707854109071898132676) (lf 1053942375477067830) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449927727) (lf 7305793435686459179020) (lf 7449927727) (lf 7449927727))) (node (node (lf 1140957193) (lf 125353386082344) (lf 1140957193) (lf 1140957193)) (node (lf 3691405331) (lf 85767678853148) (lf 3691405331) (lf 3691405331)) (node (lf 121510599237781) (lf 8412697192288196706376) (lf 121510599237781) (lf 121510599237781)) (node (lf 140754200477880) (lf 855785094336987158) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 18143619751945) (lf 1026930675263766600) (lf 18143619751945) (lf 18143619751945)) (node (lf 14161600707) (lf 116553870213160) (lf 14161600707) (lf 14161600707)) (node (lf 6241869901) (lf 9150639028225121796196) (lf 6241869901) (lf 6241869901)) (node (lf 3244321) (lf 114359947362336) (lf 3244321) (lf 3244321))) (node (node (lf 14966579355) (lf 1117021358502264843) (lf 14966579355) (lf 14966579355)) (node (lf 48933166948361) (lf 8412616112101741101100) (lf 48933166948361) (lf 48933166948361)) (node (lf 130307497435301) (lf 7969786148149640167432) (lf 130307497435301) (lf 130307497435301)) (node (lf 3490139) (lf 891817192172601406) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 548875) (lf 3391851) (lf 7969930293024530235454) (lf 548875)) (node (lf 10805821584) (lf 116553870016536) (lf 10805821584) (lf 10805821584)) (node (lf 58829979623499) (lf 1053936877918928940) (lf 58829979623499) (lf 58829979623499)) (node (lf 1108012517094375590) (lf 111059801817096) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 106507) (lf 126450682494987) (lf 106507) (lf 106507)) (node (lf 90673421238059478307651620) (lf 1035947767908483096) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14966972619) (lf 112155958018112) (lf 14966972619) (lf 14966972619)) (node (lf 140753461969072) (lf 7969687075554907602964) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 7674638256168252833928) (lf 1035922479140667403) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 135802102669463) (lf 9150503880653881835548) (lf 135802102669463) (lf 135802102669463)) (node (lf 8120901719) (lf 1117004865827684428) (lf 8120901719) (lf 8120901719)) (node (lf 3187075) (lf 130851950936086) (lf 3187075) (lf 3187075))) (node (node (lf 1286173) (lf 1117004866834595916) (lf 1286173) (lf 1286173)) (node (lf 125908377182403) (lf 1053954470104891432) (lf 125908377182403) (lf 125908377182403)) (node (lf 778271) (lf 5534689829625983565832) (lf 778271) (lf 778271)) (node (lf 3375425) (lf 122056797306916) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1335443) (lf 3473785) (lf 7969903275824812474438) (lf 1335443)) (node (lf 11611185315) (lf 1053936877918584856) (lf 11611185315) (lf 11611185315)) (node (lf 8634058124478159274122) (lf 981884780365217846) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1071986469458690250) (lf 7453178237092054122508) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 95118293082253) (lf 918820095219302428) (lf 95118293082253) (lf 95118293082253)) (node (lf 1433647) (lf 981870486713860124) (lf 1433647) (lf 1433647)) (node (lf 14027432081) (lf 136347495612480) (lf 14027432081) (lf 14027432081)) (node (lf 16510632146) (lf 7969885233938512265236) (lf 16510632146) (lf 16510632146))) (node (node (lf 46730922074117) (lf 1116992772475125814) (lf 46730922074117) (lf 46730922074117)) (node (lf 4362575901) (lf 8486529180390187106332) (lf 4362575901) (lf 4362575901)) (node (lf 136354006204616) (lf 8412697198885266473044) (lf 136354006204616) (lf 136354006204616)) (node (lf 3326221) (lf 828753601639006240) (lf 3326221) (lf 3326221))) (node (node (lf 121506840682651) (lf 126450683002891) (lf 121506840682651) (lf 121506840682651)) (node (lf 8412670172896167501956) (lf 1035953265466703912) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1585318752055656480) (lf 7674521149379438624776) (lf 1585318752055656480) (lf 1585318752055656480)) (node (lf 3457353) (lf 8191291208715307974694) (lf 3457353) (lf 3457353)))) (node (node (node (lf 13221568645) (lf 3473791) (lf 130856782774366) (lf 13221568645)) (node (lf 88859811120682653817520134) (lf 119852807749656) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 121510062301387) (lf 8412634131997808754742) (lf 121510062301387) (lf 121510062301387)) (node (lf 15906726061) (lf 828755799320117260) (lf 15906726061) (lf 15906726061))) (node (node (lf 1433745) (lf 4295294987) (lf 1433745) (lf 1433745)) (node (lf 16040452263) (lf 819740898383806492) (lf 16040452263) (lf 16040452263)) (node (lf 1744981) (lf 9150503904843137646664) (lf 1744981) (lf 1744981)) (node (lf 16712130743) (lf 7674584207470803320854) (lf 16712130743) (lf 16712130743))) (node (node (lf 100615985488019) (lf 125351036977163) (lf 100615985488019) (lf 100615985488019)) (node (lf 1441187619047702560) (lf 100059853537320) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 122610245066955) (lf 1117018059967332438) (lf 122610245066955) (lf 122610245066955)) (node (lf 3490073) (lf 7969849211738563002400) (lf 3490073) (lf 3490073))) (node (node (lf 6375612447) (lf 1117012562409111563) (lf 6375612447) (lf 6375612447)) (node (lf 1035937878814244998) (lf 918828887084367916) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15504007363) (lf 7305649318299359805448) (lf 15504007363) (lf 15504007363)) (node (lf 3424597) (lf 12349472816) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1122313) (lf 100064618266648) (lf 1122313) (lf 1122313)) (node (lf 1333091880732491784) (lf 1026932871938015256) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 8707854107422429315212) (lf 8634058111277509328950) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040943791) (lf 108861046964236) (lf 16040943791) (lf 16040943791))) (node (node (lf 2214731785) (lf 136348770959400) (lf 2214731785) (lf 2214731785)) (node (lf 12349374612) (lf 1053928081825726492) (lf 12349374612) (lf 12349374612)) (node (lf 990910679573217428) (lf 8486529204579442917448) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 958573) (lf 12349259798) (lf 958573) (lf 958573))) (node (node (lf 10330573015638421454868) (lf 1035937872303685643) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 8338874188302428700867) (lf 126450682822696) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 761885) (lf 792710508083281932) (lf 761885) (lf 761885)) (node (lf 3424553) (lf 122056528871456) (lf 3424553) (lf 3424553))) (node (node (lf 1318945) (lf 819740897712504856) (lf 1318945) (lf 1318945)) (node (lf 114912455614661) (lf 7822338316140471222316) (lf 114912455614661) (lf 114912455614661)) (node (lf 1062975421309026468) (lf 891813890416492552) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3408225) (lf 891820490707484740) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539307) (lf 118760007204926) (lf 77978150488493595035746308)) (node (lf 11208532131) (lf 126450682626072) (lf 11208532131) (lf 11208532131)) (node (lf 99740291233317385788735498) (lf 8634058105779951190060) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 61030211084363) (lf 8191327221019652587528) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 1155211) (lf 136348770959384) (lf 1155211) (lf 1155211)) (node (lf 97318390292645) (lf 1053967664244621336) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040845519) (lf 1053954470104891456) (lf 16040845519) (lf 16040845519)) (node (lf 958547) (lf 8191075026037589147668) (lf 958547) (lf 958547))) (node (node (lf 1812127763) (lf 1116987273641295883) (lf 1812127763) (lf 1812127763)) (node (lf 1107989974287310998) (lf 8486457122796149047324) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 66526426882073) (lf 9150566957436944203852) (lf 66526426882073) (lf 66526426882073)) (node (lf 3318163) (lf 87971265249306) (lf 3318163) (lf 3318163))) (node (node (lf 15944730714125) (lf 981901276059746388) (lf 15944730714125) (lf 15944730714125)) (node (lf 125908377215173) (lf 1026937269984591912) (lf 125908377215173) (lf 125908377215173)) (node (lf 122610177917086) (lf 7305577260705321746440) (lf 122610177917086) (lf 122610177917086)) (node (lf 3506497) (lf 7969786164642314584102) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1089541) (lf 3219847) (lf 8191327255104513048646) (lf 1089541)) (node (lf 15369347237) (lf 918834384642424856) (lf 15369347237) (lf 15369347237)) (node (lf 51132458688581) (lf 1116992771199598646) (lf 51132458688581) (lf 51132458688581)) (node (lf 1071985919098699946) (lf 7010483400919983849484) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 112710479093893) (lf 85770967367708) (lf 112710479093893) (lf 112710479093893)) (node (lf 3154468903) (lf 1116978477548240924) (lf 3154468903) (lf 3154468903)) (node (lf 5839167571) (lf 1117012562409111616) (lf 5839167571) (lf 5839167571)) (node (lf 2023543) (lf 114359142055956) (lf 2023543) (lf 2023543))) (node (node (lf 14295408787) (lf 112159246352448) (lf 14295408787) (lf 14295408787)) (node (lf 4362592303) (lf 9150620974244193681436) (lf 4362592303) (lf 4362592303)) (node (lf 16644776136) (lf 8486529211176512684116) (lf 16644776136) (lf 16644776136)) (node (lf 3260687) (lf 91270202834976) (lf 3260687) (lf 3260687))) (node (node (lf 88521223348365) (lf 136348502523990) (lf 88521223348365) (lf 88521223348365)) (node (lf 47834058006599) (lf 1117021358502264872) (lf 47834058006599) (lf 47834058006599)) (node (lf 1859683) (lf 84671522357256) (lf 1859683) (lf 1859683)) (node (lf 3293515) (lf 122056931524646) (lf 3293515) (lf 3293515)))) (node (node (node (lf 11074183301) (lf 85770966892555) (lf 11074183301) (lf 11074183301)) (node (lf 819750800901554310) (lf 136347495432216) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 130305886871749) (lf 954863182332723254) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906676941) (lf 8781415867995595816972) (lf 15906676941) (lf 15906676941))) (node (node (lf 1695883) (lf 112159246352424) (lf 1695883) (lf 1695883)) (node (lf 35737416605737) (lf 8043600157037493141532) (lf 35737416605737) (lf 35737416605737)) (node (lf 102762974726246480931749908) (lf 8486457146985404858440) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1693419988264583256) (lf 828753600967917590) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 100066162565254) (lf 136347495432199) (lf 100066162565254) (lf 100066162565254)) (node (lf 4765294659) (lf 100061329932328) (lf 4765294659) (lf 4765294659)) (node (lf 999920078253867210) (lf 8486529214475047567450) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3277083) (lf 107762877497376) (lf 3277083) (lf 3277083))) (node (node (lf 6375596055) (lf 1117018059967332363) (lf 6375596055) (lf 6375596055)) (node (lf 44535120453701) (lf 1026915279751872556) (lf 44535120453701) (lf 44535120453701)) (node (lf 8634112179769926238370) (lf 828753600028393480) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3359063) (lf 7969885249331675054128) (lf 3359063) (lf 3359063)))) (node (node (node (lf 40134926016521) (lf 4295163915) (lf 40134926016521) (lf 40134926016521)) (node (lf 11611234467) (lf 116554004594712) (lf 11611234467) (lf 11611234467)) (node (lf 6376005711) (lf 9150611981338590085174) (lf 6376005711) (lf 6376005711)) (node (lf 1076488969238724782) (lf 111060070252556) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 5436088337) (lf 900814492534374444) (lf 5436088337) (lf 5436088337)) (node (lf 34638307680279) (lf 900805693153017884) (lf 34638307680279) (lf 34638307680279)) (node (lf 52232775721031) (lf 9150620998433449492552) (lf 52232775721031) (lf 52232775721031)) (node (lf 761917) (lf 7969876227838769135638) (lf 761917) (lf 761917))) (node (node (lf 85232590831888008332066826) (lf 954875280248963148) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 55530505183301) (lf 954873077803057192) (lf 55530505183301) (lf 55530505183301)) (node (lf 14832853205) (lf 882793495747133472) (lf 14832853205) (lf 14832853205)) (node (lf 3391789) (lf 7305703376888051138596) (lf 3391789) (lf 3391789))) (node (node (lf 35736342732825) (lf 954848888546885656) (lf 35736342732825) (lf 35736342732825)) (node (lf 119310502125705) (lf 8486421102795223040044) (lf 119310502125705) (lf 119310502125705)) (node (lf 13208400242012121219110) (lf 12349145096) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3539297) (lf 972886383511928902) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1335429) (lf 3342703) (lf 108864805060676) (lf 1335429)) (node (lf 15235080355) (lf 94562295316504) (lf 15235080355) (lf 15235080355)) (node (lf 129206375243971) (lf 9150611975841031946284) (lf 129206375243971) (lf 129206375243971)) (node (lf 13355938164705535279146) (lf 7969660049559096819724) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 1155085) (lf 774704900767711243) (lf 1155085) (lf 1155085)) (node (lf 130303739125925) (lf 1117021358502264856) (lf 130303739125925) (lf 130303739125925)) (node (lf 5436448841) (lf 1026937269984591936) (lf 5436448841) (lf 5436448841)) (node (lf 974899) (lf 93468420816916) (lf 974899) (lf 974899))) (node (node (lf 10403094675) (lf 900819990092513334) (lf 10403094675) (lf 10403094675)) (node (lf 16644513974) (lf 1026906483659030556) (lf 16644513974) (lf 16644513974)) (node (lf 66526426865737) (lf 8634112166567665778764) (lf 66526426865737) (lf 66526426865737)) (node (lf 3178761) (lf 114359544709146) (lf 3178761) (lf 3178761))) (node (node (lf 51129505521677) (lf 1053958870097805396) (lf 51129505521677) (lf 51129505521677)) (node (lf 117111747289221) (lf 125351037157416) (lf 117111747289221) (lf 117111747289221)) (node (lf 6376104025) (lf 81372987424776) (lf 6376104025) (lf 6376104025)) (node (lf 3227973) (lf 972878685722574886) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4630585349) (lf 3441021) (lf 8191291228506517274698) (lf 4630585349)) (node (lf 1368103) (lf 1026920777309929496) (lf 1368103) (lf 1368103)) (node (lf 59928820162573) (lf 8043681236124437119030) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315742765) (lf 7969714092754625363980) (lf 7315742765) (lf 7315742765))) (node (node (lf 7526974222789667537028) (lf 1026906483658555403) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11879702699) (lf 7527046286976412385308) (lf 11879702699) (lf 11879702699)) (node (lf 5839151123) (lf 1053968763756265536) (lf 5839151123) (lf 5839151123)) (node (lf 8121147447) (lf 828750302432985110) (lf 8121147447) (lf 8121147447))) (node (node (lf 14295408773) (lf 116557292929088) (lf 14295408773) (lf 14295408773)) (node (lf 12819292335) (lf 900814488306286632) (lf 12819292335) (lf 12819292335)) (node (lf 52232909840411) (lf 9150621005030519259220) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227925) (lf 96767761055776) (lf 3227925) (lf 3227925))) (node (node (lf 990879889489084564) (lf 1026940568519524363) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 98531217785703672605851654) (lf 7822239236948668891180) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6913024067) (lf 828750301493461000) (lf 6913024067) (lf 6913024067)) (node (lf 3457357) (lf 108863060230186) (lf 3457357) (lf 3457357)))) (node (node (node (lf 73735) (lf 85763786211335) (lf 73735) (lf 73735)) (node (lf 8486322024707295297670) (lf 981894675969933336) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 130306155323589) (lf 9150539923744552026166) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449960551) (lf 999900281742016524) (lf 7449960551) (lf 7449960551))) (node (node (lf 1433759) (lf 116553870016523) (lf 1433759) (lf 1433759)) (node (lf 11879702701) (lf 9150404801462079504412) (lf 11879702701) (lf 11879702701)) (node (lf 119311307530389) (lf 1026930672914841672) (lf 119311307530389) (lf 119311307530389)) (node (lf 141303956299961) (lf 91269531746326) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 48929945346069) (lf 109960223178824) (lf 48929945346069) (lf 48929945346069)) (node (lf 13624713411) (lf 1053942375476805672) (lf 13624713411) (lf 13624713411)) (node (lf 999919527894007962) (lf 9150621008329054142554) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3473693) (lf 7969903254934091546656) (lf 3473693) (lf 3473693))) (node (node (lf 12819112095) (lf 1117019160485757030) (lf 12819112095) (lf 12819112095)) (node (lf 44535120453641) (lf 7527172396562072010796) (lf 44535120453641) (lf 44535120453641)) (node (lf 13134604253569890156580) (lf 91268592222216) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3359067) (lf 114361021104176) (lf 3359067) (lf 3359067)))) (node (node (node (lf 79791760605864921497911300) (lf 112159514787864) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 15772016811) (lf 1053958868151468056) (lf 15772016811) (lf 15772016811)) (node (lf 7449731147) (lf 954873077803057216) (lf 7449731147) (lf 7449731147)) (node (lf 17248936113) (lf 8781650055176219508748) (lf 17248936113) (lf 17248936113))) (node (node (lf 11879456909) (lf 918828891312324652) (lf 11879456909) (lf 11879456909)) (node (lf 11437512784544503578646) (lf 8633977032190565351452) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 103367511432038939215151174) (lf 8412670172889455689804) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1941725) (lf 7969885235038023893014) (lf 1941725) (lf 1941725))) (node (node (lf 10537361555) (lf 981896878281670732) (lf 10537361555) (lf 10537361555)) (node (lf 55531042021381) (lf 1035937872303685672) (lf 55531042021381) (lf 55531042021381)) (node (lf 14832803997) (lf 11141029926) (lf 14832803997) (lf 14832803997)) (node (lf 3522861) (lf 7674737337554715590692) (lf 3522861) (lf 3522861))) (node (node (lf 2214797329) (lf 1035913683047514136) (lf 2214797329) (lf 2214797329)) (node (lf 119311039013001) (lf 8043735273822407524396) (lf 119311039013001) (lf 119311039013001)) (node (lf 131407143526567) (lf 7305793433487435923464) (lf 131407143526567) (lf 131407143526567)) (node (lf 3457381) (lf 972891881070067792) (lf 3457381) (lf 3457381)))))) (node (node (node (node (node (lf 155653) (lf 3424615) (lf 15973417070) (lf 155653)) (node (lf 88521290514576) (lf 4295295000) (lf 88521290514576) (lf 88521290514576)) (node (lf 972891882211819656) (lf 981879282807259180) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1108016365720846534) (lf 7674737322161552801800) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 109960827576454) (lf 125351036649479) (lf 109960827576454) (lf 109960827576454)) (node (lf 33538124898341) (lf 128649974693912) (lf 33538124898341) (lf 33538124898341)) (node (lf 14966989007) (lf 1053952271081603136) (lf 14966989007) (lf 14966989007)) (node (lf 140753462198448) (lf 7969669061156398088212) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 11879587985) (lf 981879282806915083) (lf 11879587985) (lf 11879587985)) (node (lf 135802505339063) (lf 8412634117704157593628) (lf 135802505339063) (lf 135802505339063)) (node (lf 66526426882133) (lf 1026932871938097228) (lf 66526426882133) (lf 66526426882133)) (node (lf 210014640521278) (lf 8191327228716233981974) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 14698143899) (lf 1053954470104891399) (lf 14698143899) (lf 14698143899)) (node (lf 125907571876035) (lf 981896874993221672) (lf 125907571876035) (lf 125907571876035)) (node (lf 778331) (lf 5534653800828964536328) (lf 778331) (lf 778331)) (node (lf 3424567) (lf 114360215797796) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1204363) (lf 3408249) (lf 118760409858116) (lf 1204363)) (node (lf 24741763391493) (lf 981879282806915096) (lf 24741763391493) (lf 24741763391493)) (node (lf 8634004080183119200394) (lf 918834384642506806) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 131407411962027) (lf 6272586616372495335436) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 81000834017446539126980612) (lf 900805696441352220) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1062946280693907596) (lf 918820090991149084) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14027448521) (lf 125351037157440) (lf 14027448521) (lf 14027448521)) (node (lf 2023651) (lf 104463537258516) (lf 2023651) (lf 2023651))) (node (node (lf 945840594210685075) (lf 1026920777309929483) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 1392794) (lf 8486484144393913319452) (lf 1392794) (lf 1392794)) (node (lf 8120901657) (lf 1035944469373567060) (lf 8120901657) (lf 8120901657)) (node (lf 3178765) (lf 7969732118148251156512) (lf 3178765) (lf 3178765))) (node (node (lf 85837127663781805736230924) (lf 119855827861590) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8412634141899923931268) (lf 1035947767908483112) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6241853473) (lf 828744803935240200) (lf 6241853473) (lf 6241853473)) (node (lf 3293511) (lf 7969885243834116915238) (lf 3293511) (lf 3293511)))) (node (node (node (lf 9463472261) (lf 3383707) (lf 122059750096976) (lf 9463472261)) (node (lf 30239724199971) (lf 112155286831128) (lf 30239724199971) (lf 30239724199971)) (node (lf 100344827939107644646129676) (lf 7822338321638029361206) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1941739) (lf 7010510422517748121612) (lf 1941739) (lf 1941739))) (node (node (lf 1187979) (lf 100064618266664) (lf 1187979) (lf 1187979)) (node (lf 12819226795) (lf 8486276978811053899804) (lf 12819226795) (lf 12819226795)) (node (lf 14698569923) (lf 8412634141893413404744) (lf 14698569923) (lf 14698569923)) (node (lf 7986798647) (lf 87970996813846) (lf 7986798647) (lf 7986798647))) (node (node (lf 84022336846697872777953286) (lf 9328836672) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 35738356162593) (lf 1026915279751708712) (lf 35738356162593) (lf 35738356162593)) (node (lf 12765570287405265141786) (lf 1117012562409111638) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3293463) (lf 999900283084193824) (lf 3293463) (lf 3293463))) (node (node (lf 2214846491) (lf 1053962168901124186) (lf 2214846491) (lf 2214846491)) (node (lf 127007486189767) (lf 8633895976193365557292) (lf 127007486189767) (lf 127007486189767)) (node (lf 15369789635) (lf 7969714090555602108424) (lf 15369789635) (lf 15369789635)) (node (lf 3342673) (lf 936849889374634032) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1237127) (lf 2684551179) (lf 1237127) (lf 1237127)) (node (lf 1333091880732508196) (lf 954875276826345496) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 8117504253868195217548) (lf 1116992771199778870) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13503516619794991923246) (lf 7969876222341210996748) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 2214731789) (lf 126450682626059) (lf 2214731789) (lf 2214731789)) (node (lf 12416491669) (lf 981870486714056732) (lf 12416491669) (lf 12416491669)) (node (lf 119311307415701) (lf 8486484168583169130568) (lf 119311307415701) (lf 119311307415701)) (node (lf 1153058410315055288) (lf 891813891356016662) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 48930482233365) (lf 1026930672914726923) (lf 48930482233365) (lf 48930482233365)) (node (lf 15235342531) (lf 5771886632) (lf 15235342531) (lf 15235342531)) (node (lf 6241869853) (lf 9150639029324633423974) (lf 6241869853) (lf 6241869853)) (node (lf 3309861) (lf 8191327234213792120864) (lf 3309861) (lf 3309861))) (node (node (lf 12819095703) (lf 1117021359777448042) (lf 12819095703) (lf 12819095703)) (node (lf 48933703852041) (lf 8486403088396713525292) (lf 48933703852041) (lf 48933703852041)) (node (lf 129757741859012) (lf 96766150443016) (lf 129757741859012) (lf 129757741859012)) (node (lf 3539291) (lf 972881985465417790) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 286739) (lf 3441003) (lf 8191291221909447508030) (lf 286739)) (node (lf 10805805200) (lf 5771690008) (lf 10805805200) (lf 10805805200)) (node (lf 58829979639883) (lf 1116987273641639980) (lf 58829979639883) (lf 58829979639883)) (node (lf 1108016365720617126) (lf 7969930263337716285448) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 221195) (lf 128652189450264) (lf 221195) (lf 221195)) (node (lf 90673421238059478307651596) (lf 1053962166686400536) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 16040714443) (lf 981896874993221696) (lf 16040714443) (lf 16040714443)) (node (lf 140753327751344) (lf 828750302298767380) (lf 140753327751344) (lf 140753327751344))) (node (node (lf 1204243) (lf 1053936877918584843) (lf 1204243) (lf 1204243)) (node (lf 135802505322647) (lf 954848888681562140) (lf 135802505322647) (lf 135802505322647)) (node (lf 5973401625) (lf 8412697194487219961932) (lf 5973401625) (lf 5973401625)) (node (lf 3195139) (lf 7305631313796454940698) (lf 3195139) (lf 3195139))) (node (node (lf 18143888236565) (lf 1117004865827602443) (lf 18143888236565) (lf 18143888236565)) (node (lf 117111747322053) (lf 1117004865827602472) (lf 117111747322053) (lf 117111747322053)) (node (lf 6376087639) (lf 5903624711100845686792) (lf 6376087639) (lf 6376087639)) (node (lf 3408193) (lf 130852890460196) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1597587) (lf 3506553) (lf 111063962566726) (lf 1597587)) (node (lf 125905692565667) (lf 1116987273641295896) (lf 125905692565667) (lf 125905692565667)) (node (lf 1679437) (lf 1026920777310011446) (lf 1679437) (lf 1679437)) (node (lf 1071986469458690218) (lf 7969687071156861091852) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 112710479126669) (lf 954848891969896476) (lf 112710479126669) (lf 112710479126669)) (node (lf 3288719399) (lf 1026906483658653724) (lf 3288719399) (lf 3288719399)) (node (lf 14027399313) (lf 1026940568519524416) (lf 14027399313) (lf 14027399313)) (node (lf 991349) (lf 108861583835156) (lf 991349) (lf 991349))) (node (node (lf 10182728842672787832836) (lf 109960223064128) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 4094009373) (lf 8634103132980131954716) (lf 4094009373) (lf 4094009373)) (node (lf 14564360392) (lf 8486484175180238897236) (lf 14564360392) (lf 14564360392)) (node (lf 3162383) (lf 7674593220167616217120) (lf 3162383) (lf 3162383))) (node (node (lf 86322065875085) (lf 126453166162006) (lf 86322065875085) (lf 86322065875085)) (node (lf 1630279) (lf 1053967664244621352) (lf 1630279) (lf 1630279)) (node (lf 1585318752055590944) (lf 7969669054559328321544) (lf 1585318752055590944) (lf 1585318752055590944)) (node (lf 3490121) (lf 114360350015526) (lf 3490121) (lf 3490121)))) (node (node (node (lf 10000375941) (lf 3506559) (lf 10000375941) (lf 10000375941)) (node (lf 88859811120685952352403462) (lf 125351036977176) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 130306155323595) (lf 8486421108292781178934) (lf 130306155323595) (lf 130306155323595)) (node (lf 1941733) (lf 7010528436916257636364) (lf 1941733) (lf 1941733))) (node (node (lf 1695889) (lf 109960223064104) (lf 1695889) (lf 1695889)) (node (lf 16040583343) (lf 7379517370382741323804) (lf 16040583343) (lf 16040583343)) (node (lf 102762974726248130400632900) (lf 954873077937373256) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577781943) (lf 7969732112650693017622) (lf 16577781943) (lf 16577781943))) (node (node (lf 819742003734659206) (lf 126450682822667) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11806208975238779502624) (lf 900819985864507432) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 122610245066907) (lf 1053968763756265558) (lf 122610245066907) (lf 122610245066907)) (node (lf 3522841) (lf 8191210140623480274976) (lf 3522841) (lf 3522841))) (node (node (lf 2080595991) (lf 1117012563684425818) (lf 2080595991) (lf 2080595991)) (node (lf 1035941177416278150) (lf 954857684640202796) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 15504007331) (lf 7674584199774221926408) (lf 15504007331) (lf 15504007331)) (node (lf 3473749) (lf 104465416306736) (lf 3473749) (lf 3473749)))) (node (node (node (lf 40134925950981) (lf 100059182202891) (lf 40134925950981) (lf 40134925950981)) (node (lf 1400875) (lf 1035940071326973976) (lf 1400875) (lf 1400875)) (node (lf 8707854109071898083468) (lf 9150566945342316298294) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040911055) (lf 7674755338759085572108) (lf 16040911055) (lf 16040911055))) (node (node (lf 3288473609) (lf 819749693805658119) (lf 3288473609) (lf 3288473609)) (node (lf 1343636) (lf 1116978477548437532) (lf 1343636) (lf 1343636)) (node (lf 972894631594852500) (lf 8634103157169387765832) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 958525) (lf 7969849206241004863510) (lf 958525) (lf 958525))) (node (node (lf 10330573015638421438472) (lf 1053952273028038728) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 1613893) (lf 128649974513704) (lf 1613893) (lf 1613893)) (node (lf 6241820749) (lf 999876090942701580) (lf 6241820749) (lf 6241820749)) (node (lf 3457321) (lf 7305658340891777351716) (lf 3457321) (lf 3457321))) (node (node (lf 2214846493) (lf 85766202163224) (lf 2214846493) (lf 2214846493)) (node (lf 119310502125765) (lf 918828887755554860) (lf 119310502125765) (lf 119310502125765)) (node (lf 129757741613220) (lf 936849886690279432) (lf 129757741613220) (lf 129757741613220)) (node (lf 3440993) (lf 972885284000301124) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1106053) (lf 3342701) (lf 122058542137406) (lf 1106053)) (node (lf 11476967587) (lf 128649974317080) (lf 11476967587) (lf 11476967587)) (node (lf 120410416455883) (lf 9150566939844758159404) (lf 120410416455883) (lf 120410416455883)) (node (lf 61030076604459) (lf 118756383326216) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1269899) (lf 85764591550471) (lf 1269899) (lf 1269899)) (node (lf 97318390292621) (lf 1117018059967332376) (lf 97318390292621) (lf 97318390292621)) (node (lf 8781650092566125297862) (lf 1117004865827602496) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 958515) (lf 87970862596116) (lf 958515) (lf 958515))) (node (node (lf 3422740499) (lf 1116987274916986924) (lf 3422740499) (lf 3422740499)) (node (lf 1107986675685179542) (lf 8634031075386093895708) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 5973385289) (lf 8486529206778466173004) (lf 5973385289) (lf 5973385289)) (node (lf 3449251) (lf 909828290133966874) (lf 3449251) (lf 3449251))) (node (node (lf 33537051025429) (lf 981901273039798283) (lf 33537051025429) (lf 33537051025429)) (node (lf 117111478853765) (lf 1053958868151468072) (lf 117111478853765) (lf 117111478853765)) (node (lf 14967062686) (lf 7674512142180183867400) (lf 14967062686) (lf 14967062686)) (node (lf 3522881) (lf 96768163708966) (lf 3522881) (lf 3522881)))) (node (node (node (lf 872488965) (lf 3375485) (lf 118760544075846) (lf 872488965)) (node (lf 125905692565637) (lf 954863182198259736) (lf 125905692565637) (lf 125905692565637)) (node (lf 42336231399437) (lf 7527172402059630149686) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941613) (lf 7231844329804901122060) (lf 1941613) (lf 1941613))) (node (node (lf 112711552835717) (lf 85767678558219) (lf 112711552835717) (lf 112711552835717)) (node (lf 4228243495) (lf 6715389547731715719196) (lf 4228243495) (lf 4228243495)) (node (lf 6107603027) (lf 1035953265466703936) (lf 6107603027) (lf 6107603027)) (node (lf 991351) (lf 118757188632596) (lf 991351) (lf 991351))) (node (node (lf 10537312389) (lf 112155286831115) (lf 10537312389) (lf 10537312389)) (node (lf 4362592287) (lf 9150638988642703196188) (lf 4362592287) (lf 4362592287)) (node (lf 136354006204616) (lf 8634103163766457532500) (lf 136354006204616) (lf 136354006204616)) (node (lf 3293455) (lf 828759099197227040) (lf 3293455) (lf 3293455))) (node (node (lf 121506840682645) (lf 136347495612427) (lf 121506840682645) (lf 121506840682645)) (node (lf 56630687899719) (lf 819749694476828716) (lf 56630687899719) (lf 56630687899719)) (node (lf 6913040483) (lf 6051252706886319079432) (lf 6913040483) (lf 6913040483)) (node (lf 3375437) (lf 130853024677926) (lf 3375437) (lf 3375437)))) (node (node (node (lf 13221666949) (lf 9060220939) (lf 13221666949) (lf 13221666949)) (node (lf 1035923583015338118) (lf 918844280247222296) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 112713566560397) (lf 8043735279319965663286) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906676909) (lf 7453277316283856453644) (lf 15906676909) (lf 15906676909))) (node (node (lf 1302663) (lf 112155286634507) (lf 1302663) (lf 1302663)) (node (lf 35737416572945) (lf 8412535038512355262492) (lf 35737416572945) (lf 35737416572945)) (node (lf 102762974726248130400518164) (lf 8634031099575349706824) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 206716307161204) (lf 7674593214670058078230) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 819742003734659206) (lf 136348502523968) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 5033730115) (lf 981884780365135912) (lf 5033730115) (lf 5033730115)) (node (lf 999920078253867162) (lf 8634103167064992415834) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3375389) (lf 7674737335355692335136) (lf 3375389) (lf 3375389))) (node (node (lf 6375858207) (lf 1117018061242564708) (lf 6375858207) (lf 6375858207)) (node (lf 48933166964805) (lf 1035922479140831276) (lf 48933166964805) (lf 48933166964805)) (node (lf 1876069) (lf 7305658325498614562824) (lf 1876069) (lf 1876069)) (node (lf 3408215) (lf 108863462883376) (lf 3408215) (lf 3408215)))) (node (node (node (lf 40134926082057) (lf 109960223064088) (lf 40134926082057) (lf 40134926082057)) (node (lf 129204227498147) (lf 981901273039798296) (lf 129204227498147) (lf 129204227498147)) (node (lf 7449747535) (lf 9150620988537844842550) (lf 7449747535) (lf 7449747535)) (node (lf 16040960209) (lf 8781559983183671934988) (lf 16040960209) (lf 16040960209))) (node (node (lf 5436219409) (lf 900814492802809900) (lf 5436219409) (lf 5436219409)) (node (lf 34638307581975) (lf 8043681221830785957916) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232775720983) (lf 9150639012831959007304) (lf 52232775720983) (lf 52232775720983)) (node (lf 1711431637323710524) (lf 8191237156723686408214) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 87421711769747) (lf 954875276826345483) (lf 87421711769747) (lf 87421711769747)) (node (lf 55531042054213) (lf 109956934729768) (lf 55531042054213) (lf 55531042054213)) (node (lf 14832853197) (lf 909815093511405600) (lf 14832853197) (lf 14832853197)) (node (lf 3440941) (lf 7969786163542802956324) (lf 3440941) (lf 3440941))) (node (node (lf 2214830105) (lf 85767678558232) (lf 2214830105) (lf 2214830105)) (node (lf 119311039013061) (lf 8633995055385167888428) (lf 119311039013061) (lf 119311039013061)) (node (lf 13208400238163494748198) (lf 7969849198544423469064) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3375461) (lf 13289062470) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 7969903274725300846660) (lf 1597573)) (node (lf 15235113123) (lf 900814488306286616) (lf 15235113123) (lf 15235113123)) (node (lf 129207314784459) (lf 8634112148975479734316) (lf 129207314784459) (lf 129207314784459)) (node (lf 13355929156955920744490) (lf 81373255860236) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 42333143932933) (lf 819740903148535836) (lf 42333143932933) (lf 42333143932933)) (node (lf 130303739125901) (lf 774704900767809564) (lf 130303739125901) (lf 130303739125901)) (node (lf 5436448785) (lf 1035944469373550656) (lf 5436448785) (lf 5436448785)) (node (lf 811091) (lf 96766955749396) (lf 811091) (lf 811091))) (node (node (lf 14161191059) (lf 954863185621057590) (lf 14161191059) (lf 14161191059)) (node (lf 12819194011) (lf 1035913683047989276) (lf 12819194011) (lf 12819194011)) (node (lf 48933972287513) (lf 9150621000632472748108) (lf 48933972287513) (lf 48933972287513)) (node (lf 3227913) (lf 122056126218266) (lf 3227913) (lf 3227913))) (node (node (lf 85837127537679366701088780) (lf 1053958868151468043) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 125907840311429) (lf 126450683002920) (lf 125907840311429) (lf 125907840311429)) (node (lf 6376103969) (lf 5903633718300100444168) (lf 6376103969) (lf 6376103969)) (node (lf 3162439) (lf 12349390886) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1409392645) (lf 3473789) (lf 8191327257303536304202) (lf 1409392645)) (node (lf 30239321546787) (lf 1035927976698888216) (lf 30239321546787) (lf 30239321546787)) (node (lf 51132458639373) (lf 8412616117599299239990) (lf 51132458639373) (lf 51132458639373)) (node (lf 7315693645) (lf 8191075021639542636556) (lf 7315693645) (lf 7315693645))) (node (node (lf 7527046280383705464964) (lf 1035913685262712860) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879702695) (lf 7822194192156302082076) (lf 11879702695) (lf 11879702695)) (node (lf 6107586579) (lf 1117019159478976576) (lf 6107586579) (lf 6107586579)) (node (lf 974951) (lf 7010483406417541988374) (lf 974951) (lf 974951))) (node (node (lf 954848892909928580) (lf 116553870213131) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12819292319) (lf 918828887084204072) (lf 12819292319) (lf 12819292319)) (node (lf 12765570287955625001034) (lf 9150639019429028773972) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3162391) (lf 855785095008075808) (lf 3162391) (lf 3162391))) (node (node (lf 990879889489084556) (lf 1035947767908483083) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 98531217821735768226848774) (lf 819749695953223724) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 6913024035) (lf 7010483398720960593928) (lf 6913024035) (lf 6913024035)) (node (lf 3490125) (lf 111062083518506) (lf 3490125) (lf 3490125)))) (node (node (node (lf 188423) (lf 85770966892568) (lf 188423) (lf 188423)) (node (lf 26940786663461) (lf 1026930672914726936) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912724033677) (lf 981884780365398070) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449960527) (lf 12349177868) (lf 7449960527) (lf 7449960527))) (node (node (lf 1695903) (lf 116557561364520) (lf 1695903) (lf 1695903)) (node (lf 11879686289) (lf 900805692213428252) (lf 11879686289) (lf 11879686289)) (node (lf 121510330785941) (lf 1035937872303800392) (lf 121510330785941) (lf 121510330785941)) (node (lf 136905775325369) (lf 828759098526138390) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 18143619768329) (lf 109960491614280) (lf 18143619768329) (lf 18143619768329)) (node (lf 14161584323) (lf 1116992771199516712) (lf 14161584323) (lf 14161584323)) (node (lf 1810525) (lf 9150639022727563657306) (lf 1810525) (lf 1810525)) (node (lf 3490077) (lf 8191264183819008819232) (lf 3490077) (lf 3490077))) (node (node (lf 14966595743) (lf 1117019159478976523) (lf 14966595743) (lf 14966595743)) (node (lf 48933166964745) (lf 7822320301741961707564) (lf 48933166964745) (lf 48933166964745)) (node (lf 107598678076771388835266596) (lf 7305676339897124077576) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3391835) (lf 118759067680816) (lf 3391835) (lf 3391835)))) (node (node (node (lf 79174032212100) (lf 116557292929048) (lf 79174032212100) (lf 79174032212100)) (node (lf 15771984035) (lf 1117009263874179096) (lf 15771984035) (lf 15771984035)) (node (lf 6375989319) (lf 109956934729792) (lf 6375989319) (lf 6375989319)) (node (lf 16040730801) (lf 5903633724897170210836) (lf 16040730801) (lf 16040730801))) (node (node (lf 14026940557) (lf 954857684640038923) (lf 14026940557) (lf 14026940557)) (node (lf 11437512780695877238806) (lf 9150485866255372320796) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 103367511432038939215151126) (lf 8486457149184428113996) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17181802716) (lf 108861718052886) (lf 17181802716) (lf 17181802716))) (node (node (lf 120407060603027) (lf 1026932871938015243) (lf 120407060603027) (lf 120407060603027)) (node (lf 97926090784102505085681668) (lf 1053952271081603112) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 14832738461) (lf 13154295876) (lf 14832738461) (lf 14832738461)) (node (lf 3178801) (lf 7969885242734605287460) (lf 3178801) (lf 3178801))) (node (node (lf 4362346521) (lf 1053928081825431576) (lf 4362346521) (lf 4362346521)) (node (lf 972891882211819716) (lf 8412670155297269645356) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 127008828350631) (lf 7674728314962298044424) (lf 127008828350631) (lf 127008828350631)) (node (lf 3506533) (lf 999913478834339920) (lf 3506533) (lf 3506533)))))) (node (node (node (node (node (lf 286725) (lf 3457383) (lf 108864402407486) (lf 286725)) (node (lf 10805821596) (lf 109955994943512) (lf 10805821596) (lf 10805821596)) (node (lf 972891882211803272) (lf 1026915279752052780) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1108016365720846502) (lf 7969885227341442498568) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 109960827576452) (lf 125353386082328) (lf 109960827576452) (lf 109960827576452)) (node (lf 26941055082509) (lf 136347495612440) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040730831) (lf 1117002666804314176) (lf 16040730831) (lf 16040730831)) (node (lf 130857723101360) (lf 8191029990041315360788) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 14027071633) (lf 1026915279751708683) (lf 14027071633) (lf 14027071633)) (node (lf 101717107859607) (lf 8486421093999130017820) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106603545) (lf 1035940071327055948) (lf 48934106603545) (lf 48934106603545)) (node (lf 210014103650366) (lf 118757322850326) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 14698111123) (lf 1053954470104891403) (lf 14698111123) (lf 14698111123)) (node (lf 117111747289283) (lf 1026932871938015272) (lf 117111747289283) (lf 117111747289283)) (node (lf 778327) (lf 7305541231908302716936) (lf 778327) (lf 778327)) (node (lf 3277119) (lf 8191327236412815376420) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1335435) (lf 3424633) (lf 122058944790596) (lf 1335435)) (node (lf 55528357437477) (lf 1026915279751708696) (lf 55528357437477) (lf 55528357437477)) (node (lf 8634058124478226456714) (lf 954863182198341686) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 131407411765419) (lf 828747003226963980) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 95117487743109) (lf 900805692213133323) (lf 95117487743109) (lf 95117487743109)) (node (lf 1062944631225090188) (lf 954848888546983964) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14027432137) (lf 126450683002944) (lf 14027432137) (lf 14027432137)) (node (lf 2023635) (lf 7969876226739257507860) (lf 2023635) (lf 2023635))) (node (node (lf 1220629) (lf 1035927978913873974) (lf 1220629) (lf 1220629)) (node (lf 12752076954) (lf 8634058096983858167836) (lf 12752076954) (lf 12752076954)) (node (lf 66526426767385) (lf 1053958868151484500) (lf 66526426767385) (lf 66526426767385)) (node (lf 3195149) (lf 90170691190816) (lf 3195149) (lf 3195149))) (node (node (lf 88521223397525) (lf 125351037157387) (lf 88521223397525) (lf 88521223397525)) (node (lf 8412670170696942895236) (lf 1053962166686400552) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 5973352481) (lf 7010438362724686807048) (lf 5973352481) (lf 5973352481)) (node (lf 3342663) (lf 108862791794726) (lf 3342663) (lf 3342663)))) (node (node (node (lf 10000343173) (lf 3408255) (lf 122060286967896) (lf 10000343173)) (node (lf 88858040197222780681601030) (lf 116553870213144) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 100344827939109294114897932) (lf 918834385313693750) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15906726117) (lf 8191102043237306908684) (lf 15906726117) (lf 15906726117))) (node (node (lf 1187975) (lf 100059182333963) (lf 1187975) (lf 1187975)) (node (lf 16040452267) (lf 8633850931400998748188) (lf 16040452267) (lf 16040452267)) (node (lf 14698569875) (lf 8486421118188385828936) (lf 14698569875) (lf 14698569875)) (node (lf 7986667575) (lf 6125057705276382412822) (lf 7986667575) (lf 7986667575))) (node (node (lf 84023517438318590189256710) (lf 119855827861568) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 35738221944865) (lf 1053936877918584872) (lf 35738221944865) (lf 35738221944865)) (node (lf 122610379350171) (lf 1035953265466703958) (lf 122610379350171) (lf 122610379350171)) (node (lf 3326231) (lf 12349341728) (lf 3326231) (lf 3326231))) (node (node (lf 2214846487) (lf 1117012562409111559) (lf 2214846487) (lf 2214846487)) (node (lf 927851487757353094) (lf 9150404810258172526636) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 15369789603) (lf 8191075019440519381000) (lf 15369789603) (lf 15369789603)) (node (lf 3375445) (lf 972878686393663536) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1368199) (lf 9328459800) (lf 1368199) (lf 1368199)) (node (lf 1333088032240467976) (lf 112155958018072) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 8707800064226900869260) (lf 8412697182392592056374) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040943847) (lf 7969885229540465754124) (lf 16040943847) (lf 16040943847))) (node (node (lf 3288473613) (lf 136348502523944) (lf 3288473613) (lf 3288473613)) (node (lf 1507492) (lf 1026906483658850332) (lf 1507492) (lf 1507492)) (node (lf 121510330671253) (lf 8634058121173113978952) (lf 121510330671253) (lf 121510330671253)) (node (lf 136905708208312) (lf 972878684648833046) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 48929945329673) (lf 1026930675532202056) (lf 48929945329673) (lf 48929945329673)) (node (lf 14161633475) (lf 119852807749672) (lf 14161633475) (lf 14161633475)) (node (lf 761941) (lf 720650715021967368) (lf 761941) (lf 761941)) (node (lf 3162407) (lf 118757993938976) (lf 3162407) (lf 3162407))) (node (node (lf 14966579351) (lf 85764591550488) (lf 14966579351) (lf 14966579351)) (node (lf 12101460473106039095364) (lf 8633977040986658373676) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 129757741858980) (lf 855785093397463048) (lf 129757741858980) (lf 129757741858980)) (node (lf 3318163) (lf 999903583229689918) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548883) (lf 3457387) (lf 114361960628286) (lf 548883)) (node (lf 2617548835) (lf 119852807553048) (lf 2617548835) (lf 2617548835)) (node (lf 99739700883462732043010058) (lf 8412697176895033917484) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 9076870067985174806694) (lf 8191291192222633558024) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 352267) (lf 136348502523928) (lf 352267) (lf 352267)) (node (lf 90673421238057828838834188) (lf 1117012562409111576) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14966972615) (lf 1026932871938015296) (lf 14966972615) (lf 14966972615)) (node (lf 974965) (lf 7674566191972782178324) (lf 974965) (lf 974965))) (node (node (lf 1543675923) (lf 1053936880133685292) (lf 1543675923) (lf 1543675923)) (node (lf 855785096552431766) (lf 8043735265026314502172) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 66526426882121) (lf 8486484170782192386124) (lf 66526426882121) (lf 66526426882121)) (node (lf 3227907) (lf 7453205266386399789082) (lf 3227907) (lf 3227907))) (node (node (lf 18143888236557) (lf 1117004867103031372) (lf 18143888236557) (lf 18143888236557)) (node (lf 125907840344261) (lf 116554004594728) (lf 125907840344261) (lf 125907840344261)) (node (lf 6376087631) (lf 828743704423596040) (lf 6376087631) (lf 6376087631)) (node (lf 3440961) (lf 828759099599880230) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1597603) (lf 3539321) (lf 7969930297422576746566) (lf 1597603)) (node (lf 15369281699) (lf 100059853537304) (lf 15369281699) (lf 15369281699)) (node (lf 44535388921925) (lf 1035927976698970166) (lf 44535388921925) (lf 44535388921925)) (node (lf 1071986469458493610) (lf 6272613637970259607564) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 112711552868493) (lf 954848888546885643) (lf 112711552868493) (lf 112711552868493)) (node (lf 4228259887) (lf 1035913683047612444) (lf 4228259887) (lf 4228259887)) (node (lf 941365585509941392) (lf 1035947767908483136) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 958565) (lf 111060607123476) (lf 958565) (lf 958565))) (node (node (lf 10537312403) (lf 109955995140107) (lf 10537312403) (lf 10537312403)) (node (lf 1564735) (lf 9150611967044938924060) (lf 1564735) (lf 1564735)) (node (lf 16644776148) (lf 8634058127770183745620) (lf 16644776148) (lf 16644776148)) (node (lf 3211535) (lf 7969741125347505913888) (lf 3211535) (lf 3211535))) (node (node (lf 121506572230805) (lf 128651921014870) (lf 121506572230805) (lf 121506572230805)) (node (lf 47833655337027) (lf 1117018059967332392) (lf 47833655337027) (lf 47833655337027)) (node (lf 1585318751787155488) (lf 8191029983444245594120) (lf 1585318751787155488) (lf 1585318751787155488)) (node (lf 3195211) (lf 8191327237512327004198) (lf 3195211) (lf 3195211)))) (node (node (node (lf 11074117765) (lf 3539327) (lf 11074117765) (lf 11074117765)) (node (lf 127005875298467) (lf 126450682822680) (lf 127005875298467) (lf 127005875298467)) (node (lf 114912724082829) (lf 8633995060882726027318) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941709) (lf 7453250294686092181516) (lf 1941709) (lf 1941709))) (node (node (lf 1302667) (lf 109960491499560) (lf 1302667) (lf 1302667)) (node (lf 1450033) (lf 7527091322972686172188) (lf 1450033) (lf 1450033)) (node (lf 102762974726248130400632852) (lf 8043735289215570313288) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136356019617974) (lf 90170020102166) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 86871553228934) (lf 128649974513675) (lf 86871553228934) (lf 86871553228934)) (node (lf 1441187619047604256) (lf 918834384642424872) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 122610245001371) (lf 1117019159478976598) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162395) (lf 104464342564896) (lf 3162395) (lf 3162395))) (node (node (lf 4228112411) (lf 1035953265466703883) (lf 4228112411) (lf 4228112411)) (node (lf 1035941177349128326) (lf 94563771875372) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15772442819) (lf 7969732104954111623176) (lf 15772442819) (lf 15772442819)) (node (lf 3490133) (lf 107763951239216) (lf 3490133) (lf 3490133)))) (node (node (node (lf 22541666230281) (lf 100064886702104) (lf 22541666230281) (lf 22541666230281)) (node (lf 90068884478223274941366282) (lf 1053954470104891416) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436465227) (lf 8486529194683838267446) (lf 5436465227) (lf 5436465227)) (node (lf 16040911023) (lf 7969903243938975268876) (lf 16040911023) (lf 16040911023))) (node (node (lf 5435957257) (lf 819749699509993516) (lf 5435957257) (lf 5435957257)) (node (lf 12349374612) (lf 7527172387765978988572) (lf 12349374612) (lf 12349374612)) (node (lf 990909030104334484) (lf 9150611991234194735176) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 893021) (lf 104463671476246) (lf 893021) (lf 893021))) (node (node (lf 1269787) (lf 1117002667811340360) (lf 1269787) (lf 1269787)) (node (lf 46734143692867) (lf 136347495432232) (lf 46734143692867) (lf 46734143692867)) (node (lf 6241820701) (lf 720660610626617370) (lf 6241820701) (lf 6241820701)) (node (lf 3522857) (lf 7969741127546529169444) (lf 3522857) (lf 3522857))) (node (node (lf 2214846489) (lf 900805692213133336) (lf 2214846489) (lf 2214846489)) (node (lf 110514274869385) (lf 8043699245025388494892) (lf 110514274869385) (lf 110514274869385)) (node (lf 1892455) (lf 972878683709308936) (lf 1892455) (lf 1892455)) (node (lf 3490145) (lf 13154844740) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1138821) (lf 3285391) (lf 7674737355146901635140) (lf 1138821)) (node (lf 15235063971) (lf 136347495235608) (lf 15235063971) (lf 15235063971)) (node (lf 129206509478091) (lf 8486529189186280128556) (lf 129206509478091) (lf 129206509478091)) (node (lf 13355938164705535475786) (lf 122054918258696) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 1400971) (lf 85770966990876) (lf 1400971) (lf 1400971)) (node (lf 130304007577771) (lf 1053968763756265496) (lf 130304007577771) (lf 130304007577771)) (node (lf 1712209) (lf 116554004594752) (lf 1712209) (lf 1712209)) (node (lf 974947) (lf 91269397528596) (lf 974947) (lf 974947))) (node (node (lf 5570224147) (lf 100064618348598) (lf 5570224147) (lf 5570224147)) (node (lf 1107989974220062870) (lf 9150539909450900865052) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 8120901717) (lf 8634103159368411021388) (lf 8120901717) (lf 8120901717)) (node (lf 3514795) (lf 12349292570) (lf 3514795) (lf 3514795))) (node (node (lf 18143888187405) (lf 1026937269984591883) (lf 18143888187405) (lf 18143888187405)) (node (lf 125907571875973) (lf 1117009263874179112) (lf 125907571875973) (lf 125907571875973)) (node (lf 122610177917086) (lf 7969660047360073564168) (lf 122610177917086) (lf 122610177917086)) (node (lf 3547567) (lf 855785095410728998) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409359877) (lf 3391869) (lf 122059079008326) (lf 1409359877)) (node (lf 15369281669) (lf 100061329932312) (lf 15369281669) (lf 15369281669)) (node (lf 59928820162629) (lf 7822320307239519846454) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315742821) (lf 7305631306099873546252) (lf 7315742821) (lf 7315742821))) (node (node (lf 112711552966797) (lf 981870486713761799) (lf 112711552966797) (lf 112711552966797)) (node (lf 7449468967) (lf 774704902110019612) (lf 7449468967) (lf 7449468967)) (node (lf 5704933395) (lf 1053967664244621376) (lf 5704933395) (lf 5704933395)) (node (lf 8121147495) (lf 122055723565076) (lf 8121147495) (lf 8121147495))) (node (node (lf 117108525670533) (lf 112159514787904) (lf 117108525670533) (lf 117108525670533)) (node (lf 4228309039) (lf 819749693805658152) (lf 4228309039) (lf 4228309039)) (node (lf 1794139) (lf 9150611997831264501844) (lf 1794139) (lf 1794139)) (node (lf 3326223) (lf 7674638256163890004000) (lf 3326223) (lf 3326223))) (node (node (lf 121506572181645) (lf 136348770959446) (lf 121506572181645) (lf 121506572181645)) (node (lf 56630687948871) (lf 7379517379178834346028) (lf 56630687948871) (lf 56630687948871)) (node (lf 7181475939) (lf 6125039683181291503624) (lf 7181475939) (lf 7181475939)) (node (lf 3391821) (lf 12349423658) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13221798021) (lf 9060401163) (lf 13221798021) (lf 13221798021)) (node (lf 1035927981061849222) (lf 954873077803057176) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130305886871693) (lf 8412670160794827784246) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906480301) (lf 96766418878476) (lf 15906480301) (lf 15906480301))) (node (node (lf 1433735) (lf 116553870016519) (lf 1433735) (lf 1433735)) (node (lf 11215841098488869093392) (lf 8486322014807327686684) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 121510599237843) (lf 9150539933640156676168) (lf 121510599237843) (lf 121510599237843)) (node (lf 1693419988264583256) (lf 7969741119849947774998) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 18143619768341) (lf 136347495432203) (lf 18143619768341) (lf 18143619768341)) (node (lf 5033746499) (lf 1026920777309929512) (lf 5033746499) (lf 5033746499)) (node (lf 999920078253801626) (lf 9150612001129799385178) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3391773) (lf 7969885240535582031904) (lf 3391773) (lf 3391773))) (node (node (lf 10805829787) (lf 1053968763756265483) (lf 10805829787) (lf 10805829787)) (node (lf 40136939708425) (lf 1053936877918748716) (lf 40136939708425) (lf 40136939708425)) (node (lf 13134604257418382426180) (lf 7969741112153366380552) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3424599) (lf 7969930285327948841008) (lf 3424599) (lf 3424599)))) (node (node (node (lf 79790579942186610048679940) (lf 109960491499544) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 15772000427) (lf 1026937269984591896) (lf 15772000427) (lf 15772000427)) (node (lf 5302214727) (lf 9150639002936354357302) (lf 5302214727) (lf 5302214727)) (node (lf 16040960177) (lf 8191327223218675843084) (lf 16040960177) (lf 16040960177))) (node (node (lf 9731940489) (lf 918828887084204039) (lf 9731940489) (lf 9731940489)) (node (lf 11437260579116744491030) (lf 8412616103305648078876) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 48934106488855) (lf 954875276960628812) (lf 48934106488855) (lf 48934106488855)) (node (lf 2105581) (lf 107762206408726) (lf 2105581) (lf 2105581))) (node (node (lf 10671595675) (lf 112155958018059) (lf 10671595675) (lf 10671595675)) (node (lf 55531042086981) (lf 981894675969933352) (lf 55531042086981) (lf 55531042086981)) (node (lf 14832853149) (lf 936836691275677728) (lf 14832853149) (lf 14832853149)) (node (lf 3457325) (lf 96768029491236) (lf 3457325) (lf 3457325))) (node (node (lf 2214830097) (lf 981870486713761816) (lf 2214830097) (lf 2214830097)) (node (lf 114912455598217) (lf 9150503889449974857772) (lf 114912455598217) (lf 114912455598217)) (node (lf 13208400242012120989734) (lf 8191210127429340741640) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3391845) (lf 999910180299456586) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 1204359) (lf 3359091) (lf 7969930296323065118788) (lf 1204359)) (node (lf 1017906985415508131) (lf 918828887084204056) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 129207314800843) (lf 9150620983040286703660) (lf 129207314800843) (lf 129207314800843)) (node (lf 13355938164155175485482) (lf 7453160222693544607756) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 42334217805837) (lf 819740897712504843) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318390243469) (lf 819740897712603164) (lf 97318390243469) (lf 97318390243469)) (node (lf 12396576851988690042896) (lf 1053958868151468096) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 811059) (lf 972878684514615316) (lf 811059) (lf 811059))) (node (node (lf 10403111059) (lf 100064618528822) (lf 10403111059) (lf 10403111059)) (node (lf 1556650) (lf 1053928081825906716) (lf 1556650) (lf 1556650)) (node (lf 66526426865689) (lf 9150639015030982262860) (lf 66526426865689) (lf 66526426865689)) (node (lf 3260681) (lf 6125057710773940551712) (lf 3260681) (lf 3260681))) (node (node (lf 85837127663781805736280084) (lf 1117009263874179079) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 125908377182341) (lf 128649974693928) (lf 125908377182341) (lf 125908377182341)) (node (lf 6376071249) (lf 6051207670890045292552) (lf 6376071249) (lf 6376071249)) (node (lf 3211591) (lf 104464745218086) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4630618117) (lf 3506557) (lf 118760812511306) (lf 4630618117)) (node (lf 30239724216359) (lf 1053942375476805656) (lf 30239724216359) (lf 30239724216359)) (node (lf 100344827939109294114947140) (lf 8486403093894271664182) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315693613) (lf 8781370831999322030092) (lf 7315693613) (lf 7315693613))) (node (node (lf 7527046286980976582794) (lf 1035913683047514123) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12819243183) (lf 774704903586414620) (lf 12819243183) (lf 12819243183)) (node (lf 14698586323) (lf 1117021358502264896) (lf 14698586323) (lf 14698586323)) (node (lf 974935) (lf 7674566193072293806102) (lf 974935) (lf 974935))) (node (node (lf 1237015) (lf 116557561364544) (lf 1237015) (lf 1237015)) (node (lf 105015575691422) (lf 954857684640038952) (lf 105015575691422) (lf 105015575691422)) (node (lf 12765570287955625000986) (lf 1026940568519524438) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3211543) (lf 882806692772347936) (lf 3211543) (lf 3211543))) (node (node (lf 990878240020267148) (lf 1053962166686400519) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 98531217821735768159698950) (lf 8043600165833586163756) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7181459491) (lf 7231844327605877866504) (lf 7181459491) (lf 7181459491)) (node (lf 3539277) (lf 118758665027626) (lf 3539277) (lf 3539277)))) (node (node (node (lf 319495) (lf 85763786211339) (lf 319495) (lf 319495)) (node (lf 22542605918217) (lf 1035937872303685656) (lf 22542605918217) (lf 22542605918217)) (node (lf 121510062301325) (lf 1026920777310191670) (lf 121510062301325) (lf 121510062301325)) (node (lf 7449960495) (lf 7453340366678639755276) (lf 7449960495) (lf 7449960495))) (node (node (lf 1695919) (lf 9060401192) (lf 1695919) (lf 1695919)) (node (lf 97318457409680) (lf 918820090991345692) (lf 97318457409680) (lf 97318457409680)) (node (lf 117112149942421) (lf 1053952271081717832) (lf 117112149942421) (lf 117112149942421)) (node (lf 141303956054201) (lf 7674638250666331865110) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 48930482233367) (lf 981894678989979720) (lf 48930482233367) (lf 48930482233367)) (node (lf 15235326147) (lf 109955995140136) (lf 15235326147) (lf 15235326147)) (node (lf 761947) (lf 8634112179761805312100) (lf 761947) (lf 761947)) (node (lf 3522845) (lf 7969930276531855818784) (lf 3522845) (lf 3522845))) (node (node (lf 10671579287) (lf 1117019160754192486) (lf 10671579287) (lf 10671579287)) (node (lf 48933703852101) (lf 900814489246040108) (lf 48933703852101) (lf 48933703852101)) (node (lf 13134604257418382180388) (lf 7305703361494888349704) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3440987) (lf 122057602613296) (lf 3440987) (lf 3440987)))) (node (node (node (lf 900799099506311300) (lf 9060401176) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8633859947400709554314) (lf 119852807929880) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7449862223) (lf 981894675969933376) (lf 7449862223) (lf 7449862223)) (node (lf 15906513073) (lf 828744804740546580) (lf 15906513073) (lf 15906513073))) (node (node (lf 10805715081) (lf 94563771711499) (lf 10805715081) (lf 10805715081)) (node (lf 11437512784544503480342) (lf 7822338307344378200092) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1777753) (lf 8634031101774372962380) (lf 1777753) (lf 1777753)) (node (lf 7449862207) (lf 7969930271034297679894) (lf 7449862207) (lf 7449862207))) (node (node (lf 14698127515) (lf 1026932874555457612) (lf 14698127515) (lf 14698127515)) (node (lf 97926681079912863791333380) (lf 1117002666804314152) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 995415378645057692) (lf 13288513606) (lf 995415378645057692) (lf 995415378645057692)) (node (lf 3309873) (lf 108862657576996) (lf 3309873) (lf 3309873))) (node (node (lf 4362346513) (lf 1116978477548142616) (lf 4362346513) (lf 4362346513)) (node (lf 7969930299079227113608) (lf 8486457131592242069548) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 135805726941351) (lf 7969876220142187741192) (lf 135805726941351) (lf 135805726941351)) (node (lf 3539301) (lf 13960151120) (lf 3539301) (lf 3539301)))))) (node (node (node (node (node (lf 548869) (lf 3359083) (lf 111063425695806) (lf 548869)) (node (lf 88521290514576) (lf 112155286634520) (lf 88521290514576) (lf 88521290514576)) (node (lf 1663051) (lf 1035922479141011500) (lf 1663051) (lf 1663051)) (node (lf 1071983720075411622) (lf 108860778528776) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1138699) (lf 126452897726488) (lf 1138699) (lf 1138699)) (node (lf 90671650296583557193433100) (lf 1026940568519524376) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 13893198023) (lf 954875276826345536) (lf 13893198023) (lf 13893198023)) (node (lf 1153052362329948336) (lf 82473304375316) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 14027202705) (lf 1026915282369413164) (lf 14027202705) (lf 14027202705)) (node (lf 135802102669479) (lf 8633995046589074866204) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973401673) (lf 1053954470104973388) (lf 5973401673) (lf 5973401673)) (node (lf 2105593) (lf 122055857782806) (lf 2105593) (lf 2105593))) (node (node (lf 8043492070650799079562) (lf 1053954472319729740) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 125907840311491) (lf 1035940071326973992) (lf 125907840311491) (lf 125907840311491)) (node (lf 778319) (lf 76974940848136) (lf 778319) (lf 778319)) (node (lf 3350935) (lf 118758262374436) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597579) (lf 3449251) (lf 130855037943876) (lf 1597579)) (node (lf 88255274378863047984037892) (lf 1035922479140667416) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8634058123378647646346) (lf 100061330014262) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 129207851638955) (lf 7305604284502109274124) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 112709673787525) (lf 918820090991050763) (lf 112709673787525) (lf 112709673787525)) (node (lf 1062946280693858444) (lf 85767678656540) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 114912724066449) (lf 128649974693952) (lf 114912724066449) (lf 114912724066449)) (node (lf 1859795) (lf 7674737328758622568468) (lf 1859795) (lf 1859795))) (node (node (lf 46731190542357) (lf 1053942377691824182) (lf 46731190542357) (lf 46731190542357)) (node (lf 4362575917) (lf 9150566931048665137180) (lf 4362575917) (lf 4362575917)) (node (lf 136903762026697) (lf 1117009263874195540) (lf 136903762026697) (lf 136903762026697)) (node (lf 3244301) (lf 6494001599448057430048) (lf 3244301) (lf 3244301))) (node (node (lf 88521223397517) (lf 126452897726550) (lf 88521223397517) (lf 88521223397517)) (node (lf 8412670172895966150788) (lf 1117012562409111592) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1585318752055656528) (lf 7305586267904576503816) (lf 1585318752055656528) (lf 1585318752055656528)) (node (lf 3408201) (lf 7969930279830390702118) (lf 3408201) (lf 3408201)))) (node (node (node (lf 11074084997) (lf 3441023) (lf 130856380121176) (lf 11074084997)) (node (lf 88859811084653856798556166) (lf 5771886616) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912724082885) (lf 8043699250522946633782) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906726093) (lf 91268860657676) (lf 15906726093) (lf 15906726093))) (node (node (lf 1302673) (lf 9060220968) (lf 1302673) (lf 1302673)) (node (lf 12819226791) (lf 9150359765465805717532) (lf 12819226791) (lf 12819226791)) (node (lf 981901281160872082) (lf 8633995070778330677320) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 16712130791) (lf 6493992586751244533782) (lf 16712130791) (lf 16712130791))) (node (node (lf 84023517546408279781031942) (lf 119852807749643) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1441187619047702576) (lf 1116987273641295912) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 121510733373595) (lf 1053967664244621398) (lf 121510733373595) (lf 121510733373595)) (node (lf 3424537) (lf 7674701306558673305632) (lf 3424537) (lf 3424537))) (node (node (lf 4228128799) (lf 1117012563415990362) (lf 4228128799) (lf 4228128799)) (node (lf 8486430125394151096454) (lf 900814488306450476) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15772475619) (lf 87970057289736) (lf 15772475619) (lf 15772475619)) (node (lf 3391829) (lf 999900284157935664) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1630343) (lf 94560952975371) (lf 1630343) (lf 1630343)) (node (lf 1333091880732508168) (lf 981896874993221656) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 8707854109071898132620) (lf 8486484158687564480566) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040943823) (lf 8191246158425383026700) (lf 16040943823) (lf 16040943823))) (node (node (lf 5435957261) (lf 136347495235595) (lf 5435957261) (lf 5435957261)) (node (lf 1507476) (lf 1035913683047809052) (lf 1507476) (lf 1507476)) (node (lf 990910679573217476) (lf 9150566955237920948296) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 140754200232120) (lf 999900282413105174) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 48930482233353) (lf 1035937874518523976) (lf 48930482233353) (lf 48930482233353)) (node (lf 15235375299) (lf 125351036977192) (lf 15235375299) (lf 15235375299)) (node (lf 761933) (lf 720652914045222924) (lf 761933) (lf 761933)) (node (lf 3309863) (lf 8781623044573571514400) (lf 3309863) (lf 3309863))) (node (node (lf 14966841503) (lf 774704900767711256) (lf 14966841503) (lf 14966841503)) (node (lf 12101460473106039078920) (lf 9150485875051465343020) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 125909249589412) (lf 882806691161735176) (lf 125909249589412) (lf 125909249589412)) (node (lf 3375457) (lf 12752191550) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 548899) (lf 3506539) (lf 8191327250706466537534) (lf 548899)) (node (lf 2886000675) (lf 125351036780568) (lf 2886000675) (lf 2886000675)) (node (lf 99740291179273090748661770) (lf 8486484153190006341676) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1925227) (lf 114358336749576) (lf 1925227) (lf 1925227))) (node (node (lf 614411) (lf 136347495104523) (lf 614411) (lf 614411)) (node (lf 90673421238059478307602444) (lf 1035953265466703896) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 16040714439) (lf 1035940071326974016) (lf 16040714439) (lf 16040714439)) (node (lf 958563) (lf 7969714097152671875092) (lf 958563) (lf 958563))) (node (node (lf 1812111379) (lf 1116987274648551468) (lf 1812111379) (lf 1812111379)) (node (lf 1107989974287311014) (lf 8412670146501176623132) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 48934106505241) (lf 8634058123372137234508) (lf 48934106505241) (lf 48934106505241)) (node (lf 3260675) (lf 7969714100451206758426) (lf 3260675) (lf 3260675))) (node (node (lf 33537319477275) (lf 116557292945492) (lf 33537319477275) (lf 33537319477275)) (node (lf 112713432342661) (lf 981901273039798312) (lf 112713432342661) (lf 112713432342661)) (node (lf 14967062734) (lf 7010429355525432049672) (lf 14967062734) (lf 14967062734)) (node (lf 3473729) (lf 7305703377987562766374) (lf 3473729) (lf 3473729)))) (node (node (node (lf 7158066364012550996100) (lf 3187075) (lf 114362497499206) (lf 7158066364012550996100)) (node (lf 11611185285) (lf 900819985864507416) (lf 11611185285) (lf 11611185285)) (node (lf 44535388921869) (lf 1053942375476887606) (lf 44535388921869) (lf 44535388921869)) (node (lf 1062978719843958954) (lf 828750301761896460) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 95118293049477) (lf 954848892238331932) (lf 95118293049477) (lf 95118293049477)) (node (lf 7449485359) (lf 1053928081825529884) (lf 7449485359) (lf 7449485359)) (node (lf 1728595) (lf 1053962166686400576) (lf 1728595) (lf 1728595)) (node (lf 958549) (lf 7969930269934786052116) (lf 958549) (lf 958549))) (node (node (lf 117108525670547) (lf 112155286831111) (lf 117108525670547) (lf 117108525670547)) (node (lf 4362592311) (lf 8634112140179386712092) (lf 4362592311) (lf 4362592311)) (node (lf 136354006204616) (lf 9150566961834990714964) (lf 136354006204616) (lf 136354006204616)) (node (lf 3244303) (lf 8191102054232423186464) (lf 3244303) (lf 3244303))) (node (node (lf 121506572230797) (lf 128649974693899) (lf 121506572230797) (lf 121506572230797)) (node (lf 56629748359235) (lf 1117019159478976552) (lf 56629748359235) (lf 56629748359235)) (node (lf 1585317652275527712) (lf 82472499068936) (lf 1585317652275527712) (lf 1585317652275527712)) (node (lf 3244363) (lf 118758396592166) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13221601413) (lf 9059893259) (lf 13221601413) (lf 13221601413)) (node (lf 127005875364007) (lf 128649974513688) (lf 127005875364007) (lf 127005875364007)) (node (lf 121509793849541) (lf 9150503894947532996662) (lf 121509793849541) (lf 121509793849541)) (node (lf 1941677) (lf 8191120057635816423436) (lf 1941677) (lf 1941677))) (node (node (lf 1433739) (lf 112155286634503) (lf 1433739) (lf 1433739)) (node (lf 35737416622121) (lf 7822239228152575868956) (lf 35737416622121) (lf 35737416622121)) (node (lf 102762974708232082422267924) (lf 8412670170690432434248) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2039929) (lf 6494001593950499291158) (lf 2039929) (lf 2039929))) (node (node (lf 100065692762246) (lf 128652189450304) (lf 100065692762246) (lf 100065692762246)) (node (lf 1441187618913386528) (lf 954863182198259752) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 120410684874907) (lf 1117021358502264918) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244315) (lf 7305793446681575456800) (lf 3244315) (lf 3244315))) (node (node (lf 4228112407) (lf 1053967664244621323) (lf 4228112407) (lf 4228112407)) (node (lf 1646665) (lf 981879282807078956) (lf 1646665) (lf 1646665)) (node (lf 15772442787) (lf 90169080578056) (lf 15772442787) (lf 15772442787)) (node (lf 3539285) (lf 7674737344151785357360) (lf 3539285) (lf 3539285)))) (node (node (node (lf 40133852274697) (lf 9060220952) (lf 40133852274697) (lf 40133852274697)) (node (lf 11745468587) (lf 1117004865827602456) (lf 11745468587) (lf 11745468587)) (node (lf 5436465223) (lf 8634103147273783115830) (lf 5436465223) (lf 5436465223)) (node (lf 131407411994831) (lf 8191264172823892541452) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 3288604689) (lf 94562295316491) (lf 3288604689) (lf 3288604689)) (node (lf 1499191) (lf 7822320292945868685340) (lf 1499191) (lf 1499191)) (node (lf 990910679573102740) (lf 8634112164368642523208) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 892989) (lf 7305793441184017317910) (lf 892989) (lf 892989))) (node (node (lf 10404098780955983101962) (lf 954875276826345479) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 46734412161093) (lf 918844280247222312) (lf 46734412161093) (lf 46734412161093)) (node (lf 6241755165) (lf 792721503199559712) (lf 6241755165) (lf 6241755165)) (node (lf 3244331) (lf 91270471270436) (lf 3244331) (lf 3244331))) (node (node (lf 4362346527) (lf 918820090991050776) (lf 4362346527) (lf 4362346527)) (node (lf 119311039013063) (lf 8412634126500250615852) (lf 119311039013063) (lf 119311039013063)) (node (lf 61029808136231) (lf 999900281473581064) (lf 61029808136231) (lf 61029808136231)) (node (lf 3514795) (lf 936857586492899398) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204357) (lf 3309935) (lf 7969885260326791331908) (lf 1204357)) (node (lf 11476983971) (lf 819749693805658136) (lf 11476983971) (lf 11476983971)) (node (lf 120410282221763) (lf 8634103141776224976940) (lf 120410282221763) (lf 120410282221763)) (node (lf 13355938164705535475754) (lf 130851011411976) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 1663115) (lf 85764591550475) (lf 1663115) (lf 1663115)) (node (lf 95119232770189) (lf 1117019159478976536) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436465229) (lf 981901273039798336) (lf 5436465229) (lf 5436465229)) (node (lf 974931) (lf 7453250299084138692628) (lf 974931) (lf 974931))) (node (node (lf 10134659219) (lf 100059853537291) (lf 10134659219) (lf 10134659219)) (node (lf 16711622839) (lf 981870486714236956) (lf 16711622839) (lf 16711622839)) (node (lf 5973385241) (lf 9150611993433217990732) (lf 5973385241) (lf 5973385241)) (node (lf 3383707) (lf 7305793443383040573466) (lf 3383707) (lf 3383707))) (node (node (lf 33537319477269) (lf 1035944469373550603) (lf 33537319477269) (lf 33537319477269)) (node (lf 125908377247941) (lf 119852807929896) (lf 125908377247941) (lf 125908377247941)) (node (lf 14966964382) (lf 8191020976244990836744) (lf 14966964382) (lf 14966964382)) (node (lf 3195205) (lf 891813892429758502) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2483101701) (lf 3416479) (lf 130855172161606) (lf 2483101701)) (node (lf 1026915284114751620) (lf 981884780365135896) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535388872717) (lf 900819986804178998) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315742797) (lf 7453205258689818394636) (lf 7315742797) (lf 7315742797))) (node (node (lf 6346382602072256233604) (lf 981870486713761803) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7449600047) (lf 7379472334386467536924) (lf 7449600047) (lf 7449600047)) (node (lf 6107619411) (lf 1117018059967332416) (lf 6107619411) (lf 6107619411)) (node (lf 8121147479) (lf 130851816718356) (lf 8121147479) (lf 8121147479))) (node (node (lf 14295474325) (lf 116553870213127) (lf 14295474325) (lf 14295474325)) (node (lf 11732417495893667069982) (lf 94562295316520) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 52232909905995) (lf 8634112170965712289876) (lf 52232909905995) (lf 52232909905995)) (node (lf 3195157) (lf 7969786161343779700768) (lf 3195157) (lf 3195157))) (node (node (lf 720662262378037388) (lf 1026940568519524359) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 98530627489893313900199942) (lf 7527091331768779194412) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7181492323) (lf 6493974564656153624584) (lf 7181492323) (lf 7181492323)) (node (lf 3440973) (lf 7969876238833885413418) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1105927) (lf 126452897726475) (lf 1105927) (lf 1105927)) (node (lf 1035927981531652230) (lf 109956934729752) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 121510062301381) (lf 8634031089679745056822) (lf 121510062301381) (lf 121510062301381)) (node (lf 1957999) (lf 972878683977744396) (lf 1957999) (lf 1957999))) (node (node (lf 1695879) (lf 116557292929064) (lf 1695879) (lf 1695879)) (node (lf 11215908654132681342992) (lf 8633895967397272535068) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 119311307530437) (lf 981894675970048072) (lf 119311307530437) (lf 119311307530437)) (node (lf 206716307144792) (lf 8191102048734865047574) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 13745439023113) (lf 954873081225707592) (lf 13745439023113) (lf 13745439023113)) (node (lf 13356277955) (lf 1035927976698888232) (lf 13356277955) (lf 13356277955)) (node (lf 990912328639266970) (lf 8634112174264247173210) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3440925) (lf 108862389141536) (lf 3440925) (lf 3440925))) (node (node (lf 10805829783) (lf 1117019159478976519) (lf 10805829783) (lf 10805829783)) (node (lf 48933703852103) (lf 1116987273641459756) (lf 48933703852103) (lf 48933703852103)) (node (lf 13134604257418382426148) (lf 8191102041038283653128) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3490135) (lf 8191291214212866113584) (lf 3490135) (lf 3490135)))) (node (node (node (lf 79791760533807327459983364) (lf 112159246352408) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11745452195) (lf 1035944469373550616) (lf 11745452195) (lf 11745452195)) (node (lf 6375989323) (lf 918844280247222336) (lf 6375989323) (lf 6375989323)) (node (lf 17248936145) (lf 118756651761676) (lf 17248936145) (lf 17248936145))) (node (node (lf 10805715085) (lf 918828887084204043) (lf 10805715085) (lf 10805715085)) (node (lf 11437512784544503578662) (lf 8486403079600620503068) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52232641372183) (lf 8043735291414593568844) (lf 52232641372183) (lf 52232641372183)) (node (lf 2105565) (lf 7674737329858134196246) (lf 2105565) (lf 2105565))) (node (node (lf 120407194837147) (lf 981896874993221643) (lf 120407194837147) (lf 120407194837147)) (node (lf 55530505150469) (lf 1026930672914726952) (lf 55530505150469) (lf 55530505150469)) (node (lf 14832804045) (lf 972865488294707232) (lf 14832804045) (lf 14832804045)) (node (lf 3506477) (lf 12349374500) (lf 3506477) (lf 3506477))) (node (node (lf 4362346525) (lf 1026906483658555416) (lf 4362346525) (lf 4362346525)) (node (lf 119310502109321) (lf 954857684774584364) (lf 119310502109321) (lf 119310502109321)) (node (lf 131407143526599) (lf 104462731952136) (lf 131407143526599) (lf 131407143526599)) (node (lf 3424613) (lf 13557497930) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 1335431) (lf 3252619) (lf 114362363281476) (lf 1335431)) (node (lf 1351717) (lf 954857684640038936) (lf 1351717) (lf 1351717)) (node (lf 129207314768067) (lf 9150638997438796218412) (lf 129207314768067) (lf 129207314768067)) (node (lf 131407546245291) (lf 82472767504396) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 80999653353768227677749252) (lf 85770967187484) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 792728653582860428) (lf 85766202261532) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 114912858317001) (lf 1117009263874179136) (lf 114912858317001) (lf 114912858317001)) (node (lf 679987) (lf 999900282278887444) (lf 679987) (lf 679987))) (node (node (lf 14161207443) (lf 100064886964278) (lf 14161207443) (lf 14161207443)) (node (lf 1556634) (lf 1116978477548617756) (lf 1556634) (lf 1556634)) (node (lf 8120901705) (lf 981901273039814740) (lf 8120901705) (lf 8120901705)) (node (lf 3293449) (lf 6493992592248802672672) (lf 3293449) (lf 3293449))) (node (node (lf 85837127663781805736280076) (lf 1117009264881107028) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8412670172896167502018) (lf 136347495612456) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6376071201) (lf 6124994647185017716744) (lf 6376071201) (lf 6376071201)) (node (lf 3227975) (lf 107763280150566) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4630683653) (lf 3539325) (lf 8191327260602071187536) (lf 4630683653)) (node (lf 56628003282983) (lf 1116992771199516696) (lf 56628003282983) (lf 56628003282983)) (node (lf 100344237589254090412032012) (lf 8633977046484216512566) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7315497005) (lf 7969732107153134878732) (lf 7315497005) (lf 7315497005))) (node (node (lf 7527046286980775231620) (lf 1053928081825431563) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16040468655) (lf 8043555121041219354652) (lf 16040468655) (lf 16040468655)) (node (lf 14295916739) (lf 7822338331533634011208) (lf 14295916739) (lf 14295916739)) (node (lf 974903) (lf 7969714098252183502870) (lf 974903) (lf 974903))) (node (node (lf 47832447000599) (lf 9060401216) (lf 47832447000599) (lf 47832447000599)) (node (lf 35738356260913) (lf 94563771711528) (lf 35738356260913) (lf 35738356260913)) (node (lf 12765570287955624935450) (lf 1035947767908483158) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3227927) (lf 891813892027105312) (lf 3227927) (lf 3227927))) (node (node (lf 990879889489035404) (lf 1053962168632688730) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 113812943986883) (lf 8412535047308448284716) (lf 113812943986883) (lf 113812943986883)) (node (lf 15504023779) (lf 7305631303900850290696) (lf 15504023779) (lf 15504023779)) (node (lf 3178833) (lf 855785096081817648) (lf 3178833) (lf 3178833)))) (node (node (node (lf 581639) (lf 2684551175) (lf 581639) (lf 581639)) (node (lf 26940786663433) (lf 1053952271081603096) (lf 26940786663433) (lf 26940786663433)) (node (lf 130305886822541) (lf 1035927976699150390) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449927759) (lf 104463000387596) (lf 7449927759) (lf 7449927759))) (node (node (lf 7600842271574581133446) (lf 119852807553035) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3691405347) (lf 954848888547180572) (lf 3691405347) (lf 3691405347)) (node (lf 121510599237829) (lf 1117002666804428872) (lf 121510599237829) (lf 121510599237829)) (node (lf 140754200477912) (lf 96767089967126) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 48929945346057) (lf 1026930672914726919) (lf 48929945346057) (lf 48929945346057)) (node (lf 13624729795) (lf 112155286831144) (lf 13624729795) (lf 13624729795)) (node (lf 6241869909) (lf 9150621013826612281444) (lf 6241869909) (lf 6241869909)) (node (lf 3178785) (lf 8191291205416773091360) (lf 3178785) (lf 3178785))) (node (node (lf 12819095707) (lf 1117021359509012586) (lf 12819095707) (lf 12819095707)) (node (lf 44535120437257) (lf 8043681230626878980140) (lf 44535120437257) (lf 44535120437257)) (node (lf 125909316706469) (lf 7674638242969750470664) (lf 125909316706469) (lf 125909316706469)) (node (lf 3473755) (lf 130853695766576) (lf 3473755) (lf 3473755)))) (node (node (node (lf 900799099506311300) (lf 119855827861528) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1417261) (lf 125351037157400) (lf 1417261) (lf 1417261)) (node (lf 14027448523) (lf 1026930672914726976) (lf 14027448523) (lf 14027448523)) (node (lf 17248690353) (lf 7010438369321756573716) (lf 17248690353) (lf 17248690353))) (node (node (lf 11879456905) (lf 981879282806915079) (lf 11879456905) (lf 11879456905)) (node (lf 105015777091751) (lf 918820091662532636) (lf 105015777091751) (lf 105015777091751)) (node (lf 5973401685) (lf 9150539935839179931724) (lf 5973401685) (lf 5973401685)) (node (lf 210014640652382) (lf 8191291199919214952470) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 10671579283) (lf 1035940073541779532) (lf 10671579283) (lf 10671579283)) (node (lf 112713432342723) (lf 954875276826345512) (lf 112713432342723) (lf 112713432342723)) (node (lf 1826911) (lf 999910175803162698) (lf 1826911) (lf 1826911)) (node (lf 3326257) (lf 7969903257133114802212) (lf 3326257) (lf 3326257))) (node (node (lf 87045020344130017658339344) (lf 94560953106456) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 936859236700815496) (lf 8634031084182186917932) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 131407143297191) (lf 107761266884616) (lf 131407143297191) (lf 131407143297191)) (node (lf 3359079) (lf 14497022040) (lf 3359079) (lf 3359079)))))))
set_option maxRecDepth 524288 in
private def p41399 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x441284ec35f2139421e0239086a0af019482b47618ec207fa0a5c0630295043e045810f031605ba8d5c5cd005d1dd640d8774a2a703ac8a943cd80ce0f328d4c6490545002e0e7800aa34f161460151a5894a11823a6c82f0e99468e0868155028546860eb80dea33f084411b519d858a19c2398c061008e01fa060c731018101ee021806100f54236023908c8ecb011c85840a38eca028a042c0490109461e2048b748f371e6c38c472b8182461c395519b8b0a35028ccc6ab20d1465e3ce87ad90621eb28cac0950572037a212c0970849464e16d80dea28b040c101479f818245140a2472f81821cac397882f103e1c643cf8077000e0eda214c0970851464603282bb01bd463e24a868a9013202441b918d908a1bfa8c5c2f3001546168c28428a31300cc051476f8e361dba8c3c82f0f7e12728c2c02101bd1cd639a80c0a307138c299514b80b2056c0a248158e5603023c2c78501811d9e09b84ec8e77056c074825f0556002e02c88150fca1d9c122800b000a1cea40ac0590e3e1d0c8a547858e6220543c2474f8e7e1d3a396c01101821cb43855181857e19c23ccc81f0f3144ce08b91328f4b1e1c3d247658eca03028bfc2bf0d0145f68b6834ea2f703e416e5179870641fa89fc211227d45de38d8726a2eb157425b85810a7944a60329128a2e74584131876b105145863559160a2e30c9c168834e8e271c4c3b4511f80c2011488f515b80c2456a394c7c30f0e1ca28b7c0f9053a0b728a0c09101f20a748a0516d904a1e328b5c21f05d545a615d8250a2cf1b4c8b2c6f3104620dc41a476b90361daa8a4c0c701a6452236ac6ab096614742af86d48e2b1c543e65129857644a28b1d0bf0b51458635986d2a2bf21143edc8370fb54426884906a904b209c41247338e6603028aec7d70fde212a3e3c8370f8d456e07f9148a2b31af42c28702a2af121406f471181ea1c42899c06303c644ca38dc81f0e35454e02e825f22a501ee07a807aa2ab04141045153806a01d2392c8310e491dee3bd82d4a0ef1a8437990771039454638188418de641dc4205141809a02da3d1c0c101421d96395882f0e451c460488043016d1c263b287670e121c4438c87a32281453e39780c0a283450403c514d903e1e7a8a5c0750006050a8a4c04500f5451e04b847f01bd450e8a180c08e7f207c39f51458e7e207c39751438e621d040a142d781d6030439982d70efb1c443be5141800e0ee2896c075018244b438c513f858e019417f82508ea320543a85139a2721d9289ec82f0ec91e6e417879a8e5b20c4396513b818e0b720a5c11702951cee0a180750e7644e641787188e6f20c439b509b812e426a89bc845226b20dc40451338602052a898c76701821c44399512f87ee02023bdc0c10ef644b6417872aa2570194163912984220942040c0610101449e18b86e0a24b0194163821104a5448e359870120ce1b4203ec04900f944861968700a23f03f403d511d892a1182834c6b320d1446e1c591198aee139a10cc2190d51445e29386de8dab13343e686d50e2b1c5441551158ad207cc2d45113815611aa888c6b50da11c5e41087171082443e3598702a21b0b341a350e78d820ecc27c45ab8de616ac87388348dc71b24371510b8d921c1c371c3170dc5442634b8702a20f1fb438a87910691441638386dea207049486d5101a13e00ba87fc1fb0a1616a287ec5a90d5e12c43f587c9099943ee3c490f98e2e210487a50f78426013411b50f58d7e1c0a879c13709d143c61a486f10b5143be3c4878190861e02876c1e7067943ae2d390e98f8e439e41b87e88e271c4c3c650e5892a1a02871c64d21c315cc37d50df8af6437632686faa1b70c5c17347c9904e1f223a4c7150e9143660288236a1af1f143ecc8430fb1435608182dc85f31c4c3c182f8a1a713e4868c7c50fa3210c3e850cf805200ac2e850cd8d8a142c09f84faa1970b0413e50c98aee19441cb8460a18f191c862c57308361182861c6d12183169c85fc825104e1faa85ec5e30df2139a85dc6bf065e0bda85cc6af0a0212c426550b7802e00ac1d050b584260c8a859c31f0646025410982c304f942c603080ff00f5420e1af9082a15f025c243835f085142b606380cb0b2942ae1eb8e06a1531e843a0c8150e81429e04a8322a14b034406b802ea1471ab42ee90a18de61fdc4138838a13f0854354509d80ce121c1e2509b891210a284cc0670dbe1b1c1e650978d021a2c15f90958922037a849c11b098d1b9636386e4a123160c2d5508f83ae080a846c0fd2117018403d420b818a034c10342058416031c102508981b2081a843c06101fe01fa841c097090e10822c9c09706b2420a2c7c59301b6163a842c4830b2901f6030810107ea01f2841c44708fe1082840c6f3068e20d441b878aa0ff08d4116802ea0fb15ec37d507b8ac2102431b853b20f31bcc3ec9077908620ca83ac6ab0da6175c839c8230feb20dc3fa5071851241be3798775103620ea836c56108121502835c55d0a7941a6369870120cf2084832c8431081418e35586b70a221b52830c121030d417e35386a50c12180c1648250a0bb1aac28f86d6a0b71aac35c86d4a0b312fc260802ea0af085c1608258a0ab1574829c58120a312dc29d504f8a12147c63d504d9952141c642504b8482098a368c6ab0da1) (q (ReplayFast.packedGroup 6 0x497c4cb91fd1376159432585151042419489a87c70eaa023426584af0d364a3c4c0928513aa186c31c8909252f4a5445e920d12954a562b980b5252705f40de52858ae61acc2e0841b0aa24a1431452918cae1bfa947d26324d2208c3da87db24be265c2b2864b011e022422186370c7e275448485c1251708c42f2525f8116023c044928b24be49844dd857109da0dac1c8839712d22604946c499087d4a2e2ad855d0ace26ec4c084bd072e13b2934c6b324d21b42944c5850a1216a2943c39109dd4a1632b857f0dfd4a0e40988070c3549fe35385e50bc601541ad83a0a4c7498c93f8565132d49fe09b927f11794a061cb85e8a4ff15a4931527d84ea0c8a93dc5c10c5149e6196927782fa0c7a93ac57308361542939c75b106949c63ff87b2a4df1f1c2c2926d8fd2169a935c1f31111498e93192698a46222285ec3912179499e09b88bca4cb17140175263911226a42c2906310561fb42d481fb129549862c1853ea4bf022c04784af097a15044dd525da22a222292dc7cd10561b4292cc7dd24af1f2426652558c362752927c6b302fa493c368525386d6023c046843506ea186c4e6864b24a3472c4ea524f8d6620848328703249b0cb418f47c186fa1e5c3e0524b8aea49260be8552a48f209426686970da149160fd85aea48704d427652418b8a170c017520d8ad2483291fc7ff103948f624a85a6a477145426684cb024a0dac0df846b03d248e624a85aea46f12f42a852358d4a1542919c375132d464e16c9192a3fb157c8fe5231a2da0d22917c21f245b04dc17552018c664802915c6330df548a6045808f0af215d44dd91fd132d489e1968348a44b09d43155223917a4886194894aa43f4594368521d84ea0c7290dc52722094866109827ca42f191c32889d5139a4856047808d23fd484e319808f011202343788567130219543238651121227544e685b50c3620443bc9211851a238e11288e2a41f2094405520d81160224905c329241307dc0cf5207a2ea48163ee9203904a1b42900c08f011a192c32189cd13aa47fe2da861aa3fb12cc2a051fb811e11e43ca51f9812203dc06f51f78ae6155a8fac35707d60f128f9c04f017147c61dc879b00f147be2e38628a3db1e6c03b51eb808602e28f4c65508d1152e2a5906084db03ac12f82b1041e09b28f3c6750df547960ec820887f30fe404151e383ce165a8d5c5cf2355478604881bca3bf15e437d51dd86c60d8435451db90760e828ecc481078d475e259853aa3ab00cc1ef843700ee474e8bb80a0a3a3191c31751cf8c8e41f28dcc64323714736333862ca39717042f151c9857e0b728d0c063234119f633f867d0df5471e06e84aca38b15dc37d51c38c9e0a9284ac1e72129470633380dea37f20ec1d251bd8ad61bca8ddc30b0d5142561659094a373170431751b78c8618ba8dac57709d146ce24083c4802305143a08010a3631c648a951af807e04aa8d1c3570741462601683a28e9f427c11b4171828a1d3c0b8428186ae0f32136c281006609b28a5c48f06ae0f1a855c0472115429e1a883b8a09f12041e6504d8f261bca421c4a50d1520fe85085da8e9b194483e41c38222070c3a687228edf03ec22d80ba8e9b1d340b7426d84da1dbc03a483d8de61e4c1a4483b86ba0d6c354483985960cf241bc7070dcd20ce022908a906320d43f685a6905f041425640a38112028a384c05f0e11209e04990a6903f413c826481b838a468a40cc1c522951cee0e2873a902b02248c4480d87c642aa03cc05900f101d602c807480ef016403b45d98d5a17622edc6ad0bb505be045816e848b0174122426d811a09b20b8c08b02e10ee602f83b8813f022404f440f811e103a1dbc05f076d0ef602f83bc8777017c1dd424980ba0922125c05d0495091e02e8246828f016c0a3414580b605120a1c05b02851036047840c8143022405044cf8d5e133a269c6af09a5134635784d0899b1abc2664411811e1042369c6ab0da51b5e35586d689971abc26545dd8d5a17722eac6ad0ba9175e35685d69007209c40147d5904e1f523c1c8270f051da641387688e8f209c3a347f7904e1fda3f7c83710651ed641b87b48ee320dc3b84755906e1d52386c81f0e191ce640f87388f2b20bc40a47938f2a1e4a3bcc7950ef11db63ca876c8ebb1e543ae474b8f2a1d2a3f6c7ef0fd91f863f787e08faf1fbc3eb47cd8fde1f323ddc7ef0f751eae3f787aa8eb71fbc3ad480790362032402c81b10091ee640d87b88f53206c3d447f990361fe2350c8430d411ffe42188068f0f210c3ff46418f0e190240bc78710311f0e3c387c28fcb1f9440b47638fca1d8a385c8310e151e5e41887968de720fc3794835907a1bca419c8350de5207641986f2902720ec379470f90721bca350c81d0d411906409864080231c3c008470d8e1a0042385c70b0021043e0e1810ea2d301948b451178d8e445a865c0952195108604b8420817f024405f40bb812202ea128c06504a1108e04b8422884f025c213425980ca096212ac06504a9094e032825284af019412b427d812a09f21e3c067078d0546031815082a7018c0a9408380c2020a05cc091017102de04880b6817b024405e414f80c6053a0a6c063029901fe030807ea0c3024c83041878126061a1e4c06707910f2e03383ca878b019c1e251ad8d8e) (ReplayFast.packedGroup 6 0x1a6417e5295806610bc050528f857a0b72946c2bd067949c63c987e2a4d71fb441a5267812a0b0c06f525d8c8e18aa3cfc05b0f3d495602a802ea4a31724914c6cb0d51488e05682a282a7077408e8152a44312341e5443f890e10fa90bc617242b0cb4909c26b0639480634a86fea1fb03e405d458d8b1a196c37f4fb78af602d40df4f958de226a42c287c513b7419437f49d584823e524e6c6f109fe43f24ddc5b30bad26a625884ff0999265e3c387f2911312c444449818de213fc4a5c58522b224262d488bd8fda212a444c4ff22b213343dbc7c9108d1dde38386e087531edc45e922107521ddc40743a993760ea43bbc9db0eb61dda1d4c9db0752265c3578889137620d2444c3a9132e1bbc444875d0fe21edc45e89a90b0a13fc92e488993b61dde3db926b1179188619691588753276c3db88bd011602243bb86ef075213f44d488890b0a07cc88a819f0eaa1fa21d4c77712960ea43108577130218ec31b89cd13aa17041c885e28c430ea44ed9213139a18ec3108981071613ba3bbc9db137620d44a58777011e0234347890924a9276e3db8569117924264dd8089011a1ab44e685c10bca087c118828d121126ee3db922292971edc45e86330c96485c4e689810d5a48542b789d5106a192419589088f6f252c3db89bb24a2276c045808f0aba49843ee87df0f92201c7db89970966480491489cd0e0e49444ed86df13521a8c27f85e324670dac26552298f6e26ec2ae808f011649843ef87b9100e48047db899701124ae42bd89810c764a527dbc08f01161edc4dd855d24c21f7c3dc894b0af204dc7db52138752192c1c8921189ce406e35385e29f6f0ea4047808909de4a1c1b5838b139a260431d844292971edc4dd894b09fa022c047855d0b0649843ed87e90b5207ec4444e6d897a446a731c2c3067925a625e84e68f6f15d492889db0f6e484c95b47b78aea49444ed87070df618cc327864b240224244e6880725321ab44094621a4a2276c04780890e0e1bec319864f0c9648043268909139a204440789810eba1eec3db92330885114638384418c861bea1d4d25113b61c1c1d4443f86be0f1a1d4c3a9024a25a4045808f011210fc2ad9229132e15dc2bc8571130222f44dd849924c21f7c3f187b90eba110437781a0887f10fc4718908887f4a6421f8451132e18847364451a5320ea4092896908a2398c1b98e6d8df6192c4e648e38c9e1bea310c4e7251e1f7c3ba8620887f10fc73689970752139447189090caa4ae27bfc7f7101539b621f88e31212195495d896891c725a41d4843f11c6265c22892991cd9114691484509cdb0dac4b483a9024a398e35785650a2638fe95684d291c70e5c71f89cd0d5a18f409b88bd129615a4939920c8c4318f4044808d242110fe1d48981087e18842b792668f7b192c34547b7824a022c04487b68c430dac044808f13020ea421f862108861ef43ae88e28f6f1edc71fc32b24cd238e4a5920d24cd1ede0d092668c431394228d25113b618cc95b443f93020ea41b5812512d2023c04489970ad64a343db87c92556134a1d4c969254e10fc22892bd0c9619541cfc39f00360ea222fc64b256d11464b492a7132e48a42288373139a192c95c445192d24a9c4cb843f0a2648a492889db011202347318fb705364ada21fc969254e265c2898565245249444ed808f0112023448492bf139a0dcc31e84512036398c7db92b7011e022422a86211302275424c843f24e24852228d2bf12d24a9c4cb8513011e022447192bd00aa0ea4228845f1cd9238e95f89cd12d24a9c4cb89090a26238c04780891c7e3dfc027845307514afe32592bd92d24a9c4cb92bba4524ae692889db256f1c1c37d52b581f602ea959c04f08a64ac61ac83a0a55f1b7c35185e4a55b1f3441a52a98c964aa2955c51b111148a62ad808b011e022428992ab23fa48a44dd88bd0ae6260424c836f087e1edc3e484d3024e2222955c55b011e02243ef87b9255626ec2b9898109320dbc21f52ab8fba1f24289855b0dee1be492889db0966132c1b58373139a4aa62f186a30dbd4a9e045808f0112498c4dd92a70df2156c2bb8981093249843ef87b9088210fc31b863b06d627548e589cca54f498c4dd808f011213bc274928f13521f6c2c587e9254e163c2ae85a7207639d424c845313014a9e2878888a54b160c934c55d0b51498e2b884bd09d14946928882324d1494692889cd226a498c4ea92978c6a4852931d2a524a2273431e89090c76260437687db24c64a9c4dd8755252d4a9e045808f24c14a963ed92a50aba159c2b485651376260445e899708364a3c0be91f6a54b1f6c3aa86ab0116023c3f7926113764a64484894b241a22f4951c275254305f4191529f8f8e1fd42ea869b09954a762b5929586ea110a947c08b011e12bc25e89bb1352150e2c58542a4bf192c37d5253897a13b2928d269104644d43ed87b524c6497c4cb864b251e0dac94a898124a618dc928525386d61594325808f011211042f185b124a54a5693192952532242494dc23105d54a66193894aa52b4a3c1b5926910461f6c93187b524be265c2b2864b0d561fbc94a89090c72494294ac08f24d2208c3ed808b24c61ed492f899723fa26ec3aa9299252a22f294cc56524d7022c044926b033d4a3e047926910461f6c04592630f6a))) (q (ReplayFast.packedGroup 6 0x24569d38914a6d7034c33980d70b2e4eaa948c06300c236ba43bcf8f27321b7433992912756035c0698595272612648708876a5234e647c786db0dba13f4339849500ce018443788730a4e0ffc43e887b06d612c42b284cb0f8a1f1c83287e90b5207dc42d806700c212541ff90df092a008400983a726d6221c32586c125221a029d9c64b0bc54c6e31e931aa7634e9c48c539389324e4a797c06300c23cba9d7c55d22a14eb61b98de6a757019c030903507b238529d4c6530df53e3e6fa8f8f20894e9625884ca9f1f3e3c33983e3092a019c03085a5274a057c2018872a74f1b2418b936ea74b034c06282092747018c6fa8ec09f1f19cc06980c500c208242d28df51b893b1627a8ec49ed73dac1308f8ea743019c032806107ae0f8c6e9539f89fe144c4ac4de184b609746f046739bea19ca791cecb1b9a056c791539780ca018c0308dd51daa056c7965315a62a142c2908958a62b21cc283887c8ce719cc822931500c63c1a98ad31509ea019c81a5315a62a24fc43e939581a6031403081fb0412371298ac93f262a21f406980c500c607ec1048ec0a62b19cc49f80d3018a082443e81fb02be3d8a824cded02ba368a797ce8b1e5e36340318061208705546d14f2f80c63a2c0308db89d173a2c0ad81611cf93a2e74581571d713a7e6d481551b2537d606b80d30b2d375e27086fa9b2f056c7a149a781ae031432684ac924b018c03088c79b5a269c6e24673a72a035c06980c50b2e19cc4928209118d249618b8924934f05546cb492581a6035c2cb8dd701aa0cf448a892500c601846d682f31be924960318f2f1e0d231e03180611b8a3cbc760471d83f6231a339c707272a034c06b85971bae019c9cb8777124a410c8248673134e1c7412089151ed1269e03080d3018a018c10186fb036637bc77381571d3d249606980d70b2e018c4929315134d3cbe06980c502b608247b44dd781a60314032806300c2375c76b815b04123cba9cecfb1209340d42f79048a737276c3f347778d8e1dda9cad39527334e5c43480d701aa034c437833d065e165c7f2539780ca018c3648312a72b13f436e9395062e21a29cac86f065e43d442587ed0b4e156c2b386fb2727193443b5391865e43d49c7c347271b1e4c426538b835a0c7a9c4c25b1bc54e1e2ba817d037124560fd8914a70b018c9c1c15b02c23a1a9c0c87303f624aa9bfc2f31e993a060ad81611d014df60fd893ea6f7115c37d537985220b729bbc5750df54dd643d81fb1271434686884caa6e7019c03180611dc637a40ad8f3e9187218446e813f11854dc611882e4a6df01940318312a6db0974707536b80ce0194992c5bf0c113f0603380611bd2097c7e0471d918e237406b80d501a61b8436488c3067a165c1979324800f1c743d083d9076e001c03b47098c4a189c30142478e12091a9b4c6a704394d9e2bc84e6a6b3010c9ac512f809244ba3d7c46d085a0dee206837b0f331e643d75365891e0f1a9b1cf3904be3cc29b0c0db019608229afc0cb019219c29aec4530ebf0d6421041ff8ebe07fa9adc21904a11ec620786630fca1ec2399c0b720fa02ea344c05b03a21cca342c3670d51092e158824a82e31a1437a86888223072c088818b02aa05c29acc0f500fd4d5e0fd9355a4621b5a9a9c813100e18529a8c8070fbd4d3e0a68314a69b0194129802501bd4d2e50b809d13d14d2641187f50ba94cfe31d933ea09f10048278404a68f011404053458a4e446a9a1c373268316d42ea533f86e21752933c1d924cd20264048614a67b0dcc94f48898aca222299dc41b08d14ce62df85e2a66f1eec3fd52b18bca178c02a92b0a66b204c3dc8444a66704c417553318aba160c29d532f8caa02d4151532d87060e54017532b8c7a0c9c11282d1051d4ca619792bca64f013c05f53258b0a3f92991c6590be13efe1208f9a9db73b6c7c682f31f7d4c86355851f0ad2487a98fc7c50fa213ea98ec56d024e4bd298dc2250bb94c6604b80930aea155298bc6c70dc14c5609f8ee6a62749ac2d453118f9a132a987c57b08cd25f631f897ca61b195c380530b8cca1a0a486c8230dad241e04b80950c7618dc48391b912194c260488095247f194c91f53078122024c2bc813703794c1606880cd012e024c2cb8554a60716d42eb52478aca491a980c70f25ff209436b52478d56145441a870f0f9a491a4bec097012a18e431e897ca5fb102429d52fb8a2e4be625984cca5ef025c049857125e14bd6258850509994bce204861aa5e312f42ab52ef8df206ea976c64f05454bae40987f90ba94ba64038616a47f08c41524987a47e185a4bec987237225f217cc2f9108d4b9e2c1853ca5cb1c542665257a4ae1c3a956d2ad09954b8e355921e9c73064471c52e18582085c12952df8576465a96ec04f01754b6e5c88b7f06e22dc296cc6390cb21fbc42292caa5af086c35452d5a0aa14242c092d38fb61fa42d451978422094a208c47506aa0ef48cb8410a5a311e41aa85ef07794b3e04784770f294b362cf85a51c194b2e35d8700a593040c963c1d901bd4b1624783caa58700ac928905902754b062da9074a57f41cc36952bd864e0d2295dc5b50bb54ae602a91bea5571aac8b2d05b064e4592953c7c910154a662d985b718dd47b68f683b68d33457c29e42fd8c62191c21042f585ea) (q (ReplayFast.packedGroup 6 0x133e2f183bd8d4e13b2158c20300c2019c1e780d3018a4c547028531001e0ac470185a1041236fa158c06700c24c547028531001e15fc29580631b4e049406b80c5095a15dc7858dbf02aa160443f84bd0aa2111c27642038c16080c15884cf1b2636b40308dff079e11ec06b80c5095a269c032806300c20d446cc8daf09ee3c2c0e88dc71bb20ef433b8d7c877b019c03280610c0e385c02b82b50bde221c42b83bd229a07e48a74d938562133c6c8c06700c2381c6ff83d11c1d133e0338065099e3e9426780671b223c2c7ab4d919b220f3c6c984cf0562080c0338e2700ce3aac06b80c5095a019c0318efb02b6379c36e8d7d9bae35f26f3c53310de07dc7c74d919b220f7c26780671fde3a9c1718f7904ba379a6f4c2f30e75379e03180671dee21840ad8f0b1ea5364e6c883df099e0f3c03389a7205d364603382b1099e40624c7c64b2671133e26783d50562018c4c7815b1de9263e7858f50899f182c15883d507b2133c27b81d108f6407c427806700ca015c7cf877b1f9a19ec3039399204d133e0318ef48563080c1e780d7018a00840098d9305620e8427184cf07b212b475844cf879e008400983a109c6133a158c98f04060f3c6c88d930c16018c15884f71d0d0ac66f3860b1b26133c215847b00ca018c7588e951d0e111c22d81d11d5a386c04783550066038415892d11d6e19ec74d825f055644b47858e928563038404780651d2a035402b801f0f3a45343d68725229e103c40a82b10c1e09fc13e8e989bcf364c03083d91b31364e0338d931d55091610682449b27263c10183cf0042004c27183a11b23460c36e9388931f0f3c0108013131e0e841018ea127121c1c299498f8406138c75044f389e637a41f08fe889e70f6c1e98de688ef1adc3684203840611dc1e780d7018a12b422b84f3262a019c0308d951d520f5475244f388ee1be41e7820301ae031425686f72061080e23b860b00ce4e846c882031cca4b342798d93205913ce1e7806700c64e7c1f083e3202a3bdc27284f3131d399610183cf00c239949cf83db07ae13c41e9898f09ca37ea732c06500c64ed41ec8fa71dfa0b8c27b8f8104ba2372101c0d3018a06cc10144778c164ef423b8e65277636b2732c06700c64eac7d08e6507c63bdc7e784f31f2d3996033902d1e16364e2d08f5488ef182c9de93bf08ee3b8a42ac47b00ae074427b88550ef703ac12f82ab0f2a1e7c38c800300e911de6c9806500c611dc7ed8faf1f823c1223bcd93079e035c06284ad00ce019403180571d523f4477c8fa3277203ac0e8825f0556111c22d90291cca023c23b877b050a3dea771d3bf00ce4ef4305806500c63b8c7f88ee51f323f147e0c4f71f2f097c46e4ee380ce182c032806307b63b8c7cb8fc109e623729dfc3cf262a4ec26c9c3cf262936460338d911b263aa41f18ea69b270f6c1ec8eae9b23019c0308d931b214e8603393a1277e0f6c1ec8ff8a77f3fc41f18feea77b019c030867d27764e1470353bb80c24eac9d883d71c1d4ee680c83e120654ede1ea83db20454eae1ed93aaa76b01846e185a11c154b362bf806700c236fc9668e04a763018470953ab87b241027bdc2e31ef54e8e38b9160a743019c0308de91bda0f5c6f553998bde221a9cace0707a637fa9c4c4e31afa138c9c453938abe4be29c4c02100260e9432883a093b71b444ed88209f43019c0328fa327423e829c2d02f07c640ca6c9cd9507ae364a9bec3cf0a6136b603080671c0d182e0078dad001e182c1e780610a62384a8c5c5b50c6a175a834c5bf0bc940c62bb8d7c9beb4e246ec4d7d803a004c83e813a9af716cc2ea460ba6fa21dc007860b1af635f46d690309afb0f6c6fa90449af7019403386070cae0f3c007806309fa460c6be83d5270a3e7c80f8d7b0cf63c2c7e690691ea135f6007806500ce181c32b8063205e35f47d28efb0cf63c2c7e98f5720d303ac12f82ab02b607148c59069111940c606b80d300ce165c818460b8c160f3c0078dad00ce003c29890328c170f3c00783d507b6182c29890228c170f6c9be83cf001e034c06291830c1608247b2460b87b6003c1e7937d2306035c0628877208212b422b89a700ca3ebc03183d5270a056c44385ef0c16411a9c2cf0523063bd29becdf51d6944b602b9385038a44b2305c6770df5181e30586a30c0d3c2e0698e35818a0822713cfed07aa3fca11ec0890066028439387230e361cfc3ca8075047a050a0c8ce271e16064471a4e27832a062c71353758cae4dae35986fea63f106c3144f8f826e216a6d6c51f0a42223248dc54d0b29245632a80b508d521de6fa93aa8ce715c437d44cf80c23662007c8771f1e4dac0078915027e133c29393b0899f003c43b8915027e36b40ab815b1f1e13f4339849500ce018429583ff06d6133c9d3891a899f12c426791f18f8e1fa46e2c5650b5124566d68877001e055c0ad936b1f1e13f4339849500ce01844ac852707fe263c1b585650b5243a4269400f9b5a4dac06980c510ee08247c784fd0ce612540338061122a4e8c9c081610a4e0ffc9ba836b26fa1b14258931f099d0016007800523e1245606980c510ee082406b8063122a165c7604dad9b8a018c03080d301ae165c6d64dc590ee371409f893f1bea4e526e2c0d3018a082406b80612726165c6e2539390ee) (ReplayFast.packedGroup 6 0x45f436851ff8c6a47fa7dbc1251f6d4f8e35f832f0e014f8606b8428a47715ec411882b0f8e1fb491d53df89a24f763e687fa9deb3bd434786910c364d442a04ef5903a4a0c3ec8ef4a0f341e48fe53db86ce0d642f152058d66145490293c4a7b34b3442353d7871a4ce29eac1dd023a061a9e9c21f06d617a2953d2a709994f460b6831ea79f16fc7e153cd83ee068a9e5d27303454f269a893c49f871b1c3014f339f863ccc2d08fc69a3f160c2c28d1ea057145c81553c78a12147c66553c589664cc29e1c4cb09f20f442d353c1865e22229dec4b3277a47f29dfd06522b14ef686b84caa777160c9d153b98b06356a9dbc6f70d154ed6079872aa7631f643f353ab824e1b529d0c51509a54e7e06c8208a73342fc36b5389a17e16ba38bc7170da14e162db86590c394df62c285a8a6af456445e8dc4a69301542355343871e11aa99dc1f70a2a4bea98ac80710921c0297dd23120b54b46833905aa59b20948b052c983aa037a95dc7ef2523208c8b05285948e0ecc526527b83ee1c9a935c5130a2a33ca924c6b320e947ee41186d0a3d71f1c89a84cb0d36186a8eac1f3149546c61628170914701d445151af80ea255a8bbc6ad1fdd454e0fb819ca25b0b1434150cb87de181a848c24122e540c6289851509fe337a815c51309fe295a814c3b31ea9409e2848a70a03307541034fef8c6a16d49414fe98a12487a3d8c4790f613f4629193569f9f191c942400781da001a3d7c3530f5d3e5635e8f949ccb18d47324191892a064242bc64910ad3f369db93b89f83157c97d4fa18c6a4d0a7cbc57326753e3e15e92c89f03076c2cb4543896e150a7bdc55d24c1210e32688429ef3039c8ea4f6b8aba4242777c5751ddd3ab62b88eac9237078448d49158af624527a9c63525753c5e19790f4935315944d4481581c22052787c64524f5241e31f89068a9707842a54ef79dc63bdc05d4f09884a108c25e835909d93be6212842306ca492277bc019003609f406e84229deb1a6c2a04eef82fa1552771c0c9019609f401684229d6f124416280de9d6313fc2654ead82fa36fa755c21104a13aa6837828a9d4f1dc4145472f844a18f44dd40098576095a000c72f000200248f64ea58422095274cd20f0da10bf62e086450bc9092e17e862a800b03ac002424781f602f2002c005048d083e107824a9d0f3fdc80186131f6939961ba92ba9c7333dc31f8bf88317062c71c8f0e9cc329cc2b189f09c571b2c1e44e278fba1f843fb884b0bae1a54381419187b2064270fc6cb0b7e180a406ce1f1c1e20347094e1fa7564e12700c37506e62dba6f3cd3906ea346a6edc0f523d5375e10982369b7f12f42a94dad81ce11cc0514d938b9600ba4edc6b313b536161ab91b29afb085c86542b19ed6097c158491b8912246a4d3c6470b9a106431448bb8c9e0b72455c103041121de0f1833c90af09d41504851809e02da40dc0830102032c00d83c48e8718ec2ea436d8d6a16cc9a486d281c718ec83a407581c601d4101c0631e163b0a03ac06301c601d41018125079e07a43a183d507b2206c1b6877d10a23c04031806700ca269c37d86771c3e3b647848607032a17bc45d485180c6214422b8ef486db0f3c1ea806310ae0db477a485787b221460318f0090370f3c1ec806301ae03142568f008efb15ec0df474381c64a4239fc57709d908ee2af84b30995038e101873f01c6055c0308f0b1b8d038e03a823b26fa038a39fc0e3079e14c4101815500ea08ee11d800e8e7b49c429e4727a4d616ba2c8c5350b211c6e33286068b5b0714077879e847b0f5480f41c3898e1aa20c5c195031638aa071c2030e36055c03a823b01c61c6c1018157001e2232071c3cf01ae031439384ad085601d438d83db0406055c1ec810d024a019402b86d710561fb49db8faf03860db481e8e7708ea0d5407080e30b5a16bc0e8856904791c9e9dd80748e37080c9d8807502b213d443e470d869e16bc305c7ed0f21090e19693a281c700ec044810d038a182c07187270e461cfc38687950486050a1b6c0d7018a116c256423b89ee21f20e1c0210026111c2c99263074101d67858074832340641ef902e80eb01d40338f5680eb21dc03a8067205d05162b98466813f1c9404f407580ea071403180671df501d60a28203006a0f3c06b80d3018a019c00e84ad08561cf43a1877d0aee15ec2b98457030e064442888ab03860db403a87270c1639a203ac16101d200d4033806300ae1c6c03a8efb0e7e043440d823b0e19070e03380631cc23bbc78b81c30c151df621580670cfa058401a8e691fa6182c8bb91528e87035c06283cf134e12b4226845d00ce1bec33e8677206e0ad40b080e900ce015c8158fd323f646c239ec06700ca3e92158c25d1ee10516030806700c6369c10182b11e1636fc0e2810d02aa05143a1877d0e7a0f3c42b8e0310ef168443b485780c2019c6df80d7018a12b442b8d7d007600fc6c2845b1bf135f6215872500c2019c0318da7021a01946e980570c16361422d8df9089a364c7008ddb06a635f26c9c0c5002602dc13f806500ce01846e98d93052637246ee825b055603bc16a460b832a182a6c9c0c500260a5c05b485788561cdc392806100ce018c6d38dbf02aa04340c488571b0a116c8d78df89afb0234107870a90af00ec305c0e30141)))) (q (q (ReplayFast.packedGroup 6 0xf14303557b81260094a7d5579820a444aabbc55d2ae5002e15982f302ae03ac00555759a4e141c66a45a58ece0e741c483970af204dc8f082eb045a16947858f4aaae745d42c0926caae315742d393b10a7d55be1938fd0a073102481c556d881253baab5c0d504f955a6aaa831f2acf07640dc47678af2192c2f186a70ecd5596515850b18150c8604980950641558e546850b1a85558629185090a3e295a7a5c02f02f253ea2d2d1e1037e06e496e8179018a00ba2cec59d201616947a5459d8b3e16747a3500f9e9240242d0900ea3c3024c8f0555f8d721adc613555d841206eaaadc81d0fb245d42a095599506102453255578ace15745335555837206f407b8208aaa7159c2ae8c46a7ff4ffc2345551857209f2aa7c359084551fe290947eaa9b16dc32c92172595552eaa586370c722fd2aa5cc1f0c7e3472a4bc26b292d40e624c9038aa93304431f8d0eaa8f1614650538fa71e1c02aa2c58b26d5550e1969534aa831824302953f891e0f12a9ec1e7063d4f5e32893d6aa774f8c197938ea9df157440e87d91026201c2c18f7b266205b434d86970c36454413594eeaa73161428489daaa6f05b42a055358d924d3e18e831f1afa05d40bc934e8ee71dcc3c68347069e0cb40f4831d037e09ac04c828aaa6704940f481b8aa631fbca97c78b069d47c627f91f0aa5b1c441ff552b86ce178aa94c5650aba34b2a93c585222954962b48567160d548e3ee87d5219954863ea87dcaa3f15a42ae8b24aa3b4194310551b8cae1a0a8a9c56922a55466284851f19b9545e595863d158954561689172a7e7160c9f955138ace15746855511865e4562a87c7070cda181ca86c2bb0d05542e2ae85671a215426635832f1961541e36585cb0d5154162ae8d54aa0715742b48b26aa0335f418e5495a92a046419154fd8aee53f2a7fc32f22a153f6058839908d553ee191831f058609f2a7cc55d18c953de24c85a6a9eb15742b38c8aa9e7157455454f18aba2b8aa77c32d064153b683986d0a9d715c425e84e724c60d64a74c0530745482604e9208a9cf15a457554e58d564c02a71c2710549538631a86391581524e31a9492a9bf0ce418e54dd8ad2159c58454db891605c22d1c32f0b36168c2cc90fba1f60d222cdc32f20b64fb4410859b21f153662b385691605535e2b3856915b953562b884bd29a7015402884eca9a3160c3ee88471ef6533e887924d82da4932a66c32f2101532e1689080a9930cbc96c54c79a56158467d54c58cb2516489b92caa8bb192ca2e54c38d921aa2a60c55d18a552fe2ae8bf8850718d41419300961b15742b48b0ca183430436b52bf8c6a4afc9a054bd86e250eaa5dd459226e529aa5cc63d0fdd4c469889340a96f0dcc7d09311a6221feaa5ac4b11a85444e2bd9112a96706bc1525407a80e1b42a58c6ff28ce169aa57c63b06ea4ab2a56c51306e6132aa55c7f70f1952a602a83a4a94f196435d86fea94b0dd494f42838b6a1b5c41187f5226a175c14191fea947089483a54a18a2a527e3598327243d52761938834a93712946425499894a2452a4bc16d064152561919413030d524e31c8bd0a923122c340548f8cae05c2a46c26b23fd50d6a1a87faa917161437f54898f0e2082913c1e9244d521e2d994858d6a41d29dfc31f0da20cb49df88209e670b4479952658bd617941cd9264a9070cb488654618cae5182a40c1f7069d45fe8bf868aa3034604345547f83f61c9a9e1c7ed0fae1f3435e93c2a8fb16148a853c3896216149e1547b8d960c4aa3cc79322e151de29586dea6af16149ab54758206422416e52ad8d5e4ab274cce9923fd51ce07c8170a8e302640d1546f894a3102a36c7cf0e9605aaa35c32d063951a62528680a66f110c99b85daa8cf125432b8680a8cb1ad43695463809a02faa30c2cd02e1517e27e91ac8d0b0d94342545d8e0e1a02a2dd0690c0e05c470f9128a8a318d4a28544d81ba032ca2654598b6e196430a5457813a110aa2ac10705b9514e3fb8e64a31f0b348c74d159a2a18f431d8bf29a2b305c31f8d14a8a318e431b8beea89f12bc266544d85ba50baa25d06f05191eee04e88350f76110aa24c5650ad2159c57e5447809a02e2a22c1f71079510e1978348a8831d743c981f706520c8c18e816d065a48241a58099059a0a8aa1fc6370c6a345aa1ec0fb017150ee3a19439a0e61b5aa1bc6370c6a2c0aa1ac7cd09a550ce94f890ca86307dc8be542f88fe122c343542d898a06142a9542b88fe108aa14c099054d509e31d836ca3e316148f889a8a84b13fc6a454238b0a4c4aa10c3650845507e1af8487084550761fd80490805506e0c38322a83318d43f75417865e314aa0ac4b3096234f2a09c33b0639504618e81df030d503e3aa878aa81b16d431a940ba142175a9a9c5b50c6a4d4a9fac0c727e950262bb844708fe139c25f84bd0851501e41187db20a950163fb8f52a8071af42c59150a80322f42d353ff885211fc23551d5a3aa2b929fec51f0a46296a9fdc0db06794fe60fb89faa7ef16a485f86d0a7eb061c065802b08514fce2c28d3ca48715dc1cc9242a7e3202c3fb934092db01d44b653ef80ea24aa9f6c32f25f525ae03a896a935b16144d64fe98d6e3fa29f5c60b069d49b63ed926ca7d319646a853e7871a24529f2c4a701bd4f8601093e0a2fb) (q (ReplayFast.packedGroup 6 0x142c52a4ef78196165a771c5750aaa3be477b8ee301b65572903c51709fe291a901c8891815447631c949c999b2224654401f803e05f4adb4cbf8d5e159498049df8d6e481a4e3c36b223926fe06d84ac93330b4437990810ef226461969213051125c60fd8a2292af07ec531490f823e053a480c78b22e11696a909054803f255c666890f12ae169400f8cbf133241ec4df401f8b4a566448795e32af6255c3258cbf2b2e007c010816d2ad60c7419689712a92264428a89010d56527c4a249718b0641ec8878971108a10243ed8f7a935b05542d449a38d56527a487c90f12ae268c4ef8cbe9347255c4d68cbe921f243c4ab89a3138e32fa8bcc12505d5435e3f488452961268e4ab89a3197d3d2e2ae926c921f255c4878ccd8af60e3432884a508c24f8465f499f864e145cace4989864e07eca3c86f2921f255c2d28f4b121e267c65f490f9e96160c4ab86af096632fc4c48953199a243a7a5c58312ae003c65fd57b2bc63d2c32595b7276632fc2f250b9990e2fa453181fb0b52182e305917099ef12242124cbf82f245e24abc957197e169467b4d91864e4aea67bd1af1b21255e4ab8cbf19ee435c85c8ce4a1af41ec4ef8d90a0774934ac94cf792ae32fc67b903b0c7224046c8503b99ee159481d90b980ea3646328959702f2578cabd8f4b0bc617941c3907e99ef194483d8cf70c7236445f3507b8b0640c62b286b30a2a480c3ee8847299e564a67bc65119ee364628985830aca578cabd959702da564c3ee87db0f921fa411d85a706d60f7c24a85e31b223d2a67bc5650d5e32145f38327103a1f64ad195928e6f1cdc3ce4cbf8b4a56644ab958d02da40c4ad38cf7197e160c67e8bff19a6327469d8499064e1aac28f883099ef34bc64b8cf717f21aac19395cc997f32fc83d8c8719fe2fa4355851f293d41ee2c1840909324f1cab84cbf98f232fc5ed8cd508120c9c35594eea06316944ab958d02da5664325903124d641ec6878ce52b22126485c8d40a0f712cc86b95e32af6132c1b585e312d63d2a818d0312a9216944ab86af2b3240ec289907b19163444a4f8beca0f7255c2d295992062552481d85130c9649fc357836f093242e483d95951a863284601916518b541ee83d8cb1195a4444a50c823104244d4832954ca0f7577440e947f20ca1ffcaa68a88a0771abc6738bdf294231f2818c5a512ae56340b684b30c9656642c195930fba1f8441287c91096529c81885132b5e132c1b5898f0dae346a818d27f20623324662851520b6565461950318b06102483d85bf256240c42c78529207541ee9028cf092af255c2bd845e9b031f6429e49578b4a56644ab907b2b4e2fa467b8cbf190e160c937832714c6163c29581fb1b024c4a83dc5a52b32255c357907b191655245f68cc1064e144c41a93c31a0141ee4ab85a52b3241ec2c7852b2ae556760fd9312aae7144c2c19044a0f71abc5ec8c77198e18e419385830fde40ac52987e903f63712666c32720f5255e21585a52b1a05e40b6957b2b323334ace95a712ae126493795c92ae6102469255c9a4de347cab8526f8a0e148453849578856334c4ab84090b0652ec66886c724dd567666685a508565664ad7959d0c6e18fc5f2559d8b4a10acacc958d02da3334ad786af2bc605d40bc957b2baa160c0078f4b2b3a2f941938c82ab3b14ac815858f0b0612cc2159599081256743ee87df0fc21f6c3e4880710961fa4aa695c920761bd495855c98b1e40ac295814d099a16a436f8f030d8e055452e55af8b065762666c5a508565664aa495af192e34b46668bf914e607ec24c83270a4216bc3f487e70fe244d483287932a9a34acae49417069156be21595490b4a5664ad795e0abc704cc11a82eaabc31abc5ef8a5918fa145c19381fb2626577e2c28cd6ab5f1abc21595490b4a56641b784990a26577cad78a8b28fe32baaefd59921725772937c45f0c9606b493f82eb0d52170c83f50b98a2649bc85c55dd99420c9c60155af8d5e55ec40e8835255a1ffc3e684af0962134c09282eb046a01d47a586a90d8e34fcad78c02abb714ac37355d986de126428990eb0475575e3ee87c90475575640e87d92b2552c635e85852961574e02781bcaba312dcae7c581219957366668a73093251faac6d58d29f642cc00c802d0742179aae5d32d0bc557262df94c30d8e169493f86f528ed571ea808608ab8b0bfc18e49ad935a003a731c3231cc60c7aae1c6bb19b5268e0078585134557061ca85e6ab7f0b449c855bd842218228c6c7ef231956ee2448422ab7312542bf85a6ab6f192cacb55b585920942ad9c2132aa156c63259068ab5f4b6432c85b7242d56b632585eaab57298cad4c1fb069d56662b29598a4db49b499855a7ab4e18fc31b8bfeab4f33f431c8be8ab4b10249e255a382da565aad0c4b320d5567e0dc81bd01ee02eaacec4b320d9566e00c802d074156662b3855d19ed435e86b9592ab2f563485985e4ab2b16fc9145549aa9218dc31c8becab2712cc9734f4b8b8a170c7a555919a1e0dbc67255878a2e561aac7c513188156362e294faab170b441a355898a3e31e2ac3ca610a2629eaa80c2ff2a015616241841308c1560e244859690e701d443953c7a0624f1caba53a18aca4e829dec55f277956068208f650b424112abfc55d1a5d55aeab58f4aaafb) (ReplayFast.packedGroup 6 0xc9c826915103f657ee2c18a8ca1f329446588fc10b0643e43e255f983f64132afbc56502fa15d418f83232166398c196826b05d654f40928555080e333490186ad2bde0c9c8bb52bd827a4af2ab6c57f095e492a95ecc01193e550c35692bd1a5e1574ab652bd993e30040be831f065a4af43c4906522b2349aafad3dd047557ce3ec95a0abe3087ca2f52a7a1660c8c175826b024a4a9a972d2e50dad57be65e832721020b445d853f1a7e23b8a981d3030dad55be5fc8c97064e42041688b8eaadb29ec4c48b94a57b4af40fd8a7aaab7089414454538d5a514aaa1c63d0c6a2ffaa9ac6d1260741cc98155298a46409aa8ec7d1104153be18c82e6a09b0c9c82692bca93b32c4a948a50a91b159428a86d110461f1c4d484cd09665774923545f86320b92a01cd3b193a29e4ab78bfea77b4f74732526f862e43fa936c32f068d46161968698a26f0c5c37246998d7a12dc2c586990e05414e2049052a24f0cbca01510b824a05b4ab450cd81621df285cc09723093f0e112945e9aff05b40dc47ab80e61eac98d490992121c0a22acee3226e1c1209ec01f08aa525c68a813d2a26449c2c78fc324da4fcc937910b0d5e1a446bf8a911a8e34cc85c8137219a0b9c18b8c6e9aff1a4420494bb266235fc3f0842706ca0d9c42586a929863c5c3638c6ca217007c22a94971a2a04f4a8991270b1e3f0c93693f324de442c9de526f9a0629a425b90b903f6142c866931318921abc18b90ff19f149b669e93f3150e07ec28593130b521abc34887eb1a521f5409b90cd05ce0c5c6324fc3996a3234655840927e655b46bf94bb084a420c213848b06ce3f0c6595127803e115409e958d292e3454893832717de305c9368a24a24f328c52584b721721c1c893926ea8f345641a085a8a8bf0b44144516b8aba2e0640e87d90c431fbc4229159249a45d209ec01f292e345409e86210d5a160c5c0916b277a0c9c5108a29096e1024383933129761f84513884b0d8e3c5c3708317142d4ef62c1855d0fde55b44228a831e2e4564aa18a3ca2d7160c2ae81fb22160c9c9368c09096e42e428590cd0b5245ac5e1526d83f6160c20494bb24da3c5c9de956b17754ef62ae850b25a64152936c55d108a212c3ed87ed20aa16a4a2f8c06a21707ec2c1855d0fde4c4c42284fd0a163c5cab6910b18c12e062c1855d1702299450e86bd096e0c9caad924d22a12e062c1855d03f62e045f584b72172142c86685a9176e45aea8e87e6970307ec19389892626142c5c050ff826e0b9a868c12522d5188609e86ad003e525c68a84550c42159c86890ff28f228dc62d8bbd03f6142ca4650ff865e1afc78b915110960c9caee87ed21fe288a868c5852b9a469c4c48b968c4334045f68a670b0a0c9c0fd850b2626566409b82e7062e311cadf8b82827b434400f85830c42329c52786bd096e142c85c90cd09f630bc09e86c9062e0c4c17282e700a2467a85cc6bd0b061f4c3eb87db109645d492687028c43434422a94970b0653d400f8d150b6a188420494bb24da42e49de94798d9254d418b833b05ca0b9c028812d029a467c18953bd984e30b45168c25096e1c1c88b850b1e96126461050b98b06007ca4b8d152976115417786bf217215e409b956902da3dec3ef87e1100e212c30d92150e0549b690393bca173527464d816d0d8e51e2310c58314863224285862118461b2418b82e716be04dc93690b88c43322425b858305de4334a7787d702da212c310831ea1a31154a4b94f5003e3454645956b1852163caa390d0aad71c1c893c6c9224d43465248ca10a1655ac64b84b106ea4344866556b9492328409f82ef0a1632bc2da8579026e55a40a98f032ad6149c63e55ed8b06157418e8323065a05b48a895eb8d2e41aaaf4c5172779525e2bd95b6933f160c4cf52018b061abc3f79497108a4802af3c21f05c9525e2c1855d0fde207442287d90ffe1c14ac98617065a525a953d2a71dc5579619395a8abc30dac2ed539ba73616a2a8ed51d2a69575635e86bf18b953062b294c0ab9f1594a5f51a78b06469aae6c5830b0a29f2aa3c5832a8d57260ec831ea62b4c5477155b78c9a4ada771c5b50c2d115622a8ee2ab5f15d40be924b0aae54f4ac14ee382fa0c8c8598ee305ca54f418b8e62a8fb348435e947cab4f42849a0445582fa115485995a3862e0b9222ac7070aea1bec2ba817d063e398ca9e81d90aaa11540dd55978aca1574694474b8e961fc2ab8c0fd037d4ba640985b525d15276a4e8c96aa53145cab84ef9aa523be2ac8c2410be15636655832718194f9624f93e4aaf74d4430a557389a24f749a05571abae5682978c57902fa4bc2a29d4530e1d55ae24c8371149254845b285210bb601cc3d5c7fb0f560f9aaa4c17d2ad152361939312a8a31f648ba53bd88120dd411d93bd0f9605b4403948d06453456a288d14aa47315453a813f1a4152766128a45192a12dca4e5521979e08945b25479a9f60c8c0149478a9df308c644949d8b02548c8ba526d896614d42b286af024a04b4266926d02da5272a58c68b0eca0ffaa4fd1dd07995276a7d832328f300b426392d6a7c31ab4a06531186ea4c42937cca32b9e30aa936c7c50f9a1f648ba8c89223a2faa77ccd33193a2ffc53c8ef9172549ae6948bf9192e2e3c5398ef98d5a2622665d26f1996))) (q (ReplayFast.packedGroup 6 0x208489a90652a9a45646a8832d0d964d3a7f4c5650506007ca0b95971a4205f435993be8e7b07b4141801f0e7a16647f48639180a30348d386b30a1248027f4c73d0b3215e40f686ab0506007c09b956902da4bfc7f49301133f148c53f473d83da0a0c00f94170e7a267c31c8bfb180a303425886b3234e45aa4cfc6ab2602491cac6832720f62fea39ec01f050607b4a0b817d0aea0c7c196873d0c722fec60288892a664d5a2cdc1ed0506007c2cd8599133e1bc4a7c855d19564b4469e499f8b3616640f68283003e04dc17590b302da4bfc4cf94930c722efc6028c0d065e1a624cfcfe91a7a328c8358c5c8b3707b4141801f282e267c37885651932166c62a499f803e0a0c0f69417133e18e45fd907b0b1a30324cfc01f050607b4a0b86ab0e7a491ca0686b90da2487c8b288212b1a267c5fd54178a2a1424690540d98aa500e83d8c64a48f326483d8caa8e7b07b4141801f02fa42cc18f82eb065a0494923873d280614242c68bfaa48f1aac923947ca8070a0c00f873d064e14242c68c989fd31aac7f452ffab1a277c39ecca3064e30120f6c283027a007c0f6813705d642cc0be95051aaa05b460c8639196e160c1938a93175a07ec4c482d1069e1a4439e506b8b061afc78b832f108a45443ed869120d54b46284859a9e1315e427681bd08a63c226c9c5c91b254696326838b23494b0619693d10a794af6a83802ea54f162c885526b870a13b291cc055074600b411b52038d7a04fc78b915da2ba13ea900c4b722d7442c368511d8966442e41188210fb64194a67853ca09b35fc8ba503b8c6a0894a9a4fef8b6a18d4a514ef981e21caa38bc6b30e2d3646a1c85d6926f15945c74773a2b24bfc4234599897a56ba141c77303da16641414773926e04dc17590b302da1dcc3598d909d330c9cadf4d91843e277c74c8a211812148c6c84e9993be1574356863d1d322e74653898915053a6631e92c08ee724dc09b82eb0af242cc0be8cbf0d66087c3b98c111b2318d4a9a47738d661b44412863d1b2232bc5d2832705a21dca6c8c63d2605277e28489de997f14242918a7c938f3d4c20487f30fb214fa49bccbf0aba04f409b82eb138a1ab449b8cbd138e307a49bc55d027a2714859816d043e1ab42da85d7281a1fcc3ec9175126d32fe09b82eb216605f410f82e7027a1e146ad8c13196227142bc8ba705a21dcc3fb87d51ea61cbc1b58d5909de13b418c84fd095e1a943538d430b0a1af427c83ab2b8d271e5d88989153124de654832718151e166588327182516662b285150b1a41ec2cc8c11195e18f41938cbe8b33159428a858d0d6618d4a9a821f05d60494a46458d8d6605f418f90b3065a0bac09286d1104620843e39065099a55b4887433788125342141ce992a86007c77c8e992a8607b4359801f05060cdc2ae94bf192e29cc0fd85230da220b43c99171171d0cdea9482ef2a861acc35586d12602208c410882b226a41943f6929724d6160c2c689db221e16a42d3865d0682071c0788337126e1e12141c2830a46287c4e3855d0b32325ca0b93a2938f1acc35592c1044a36445b042838b6a1acc355903b1fde160c82692e30da20a0c19388231056101c20487f50fda321c2ea85a70af619344e3504d97962ee49688f16a0771bc42ae94c10b36325a7f7c6ab192e505cab74e9983da04f40be831f065a500c0be832304d60c7c19686b31d3215fc9d14e998aea05f42aa9529080e3a620f6c01f027a07b465b8d350d5e358460c86390aca0c9c88e87ef103a1f8442287ff2a9a357c7f78d550b064804af695931e2e195c6be816d18e253ec365821b0c093fbe0be831f065a45646a44fc18c9a11aa666c7710f15267e2c1856520ca1f6481d90f492a30dd4a1a8e648f471fb491c41f99112337a0f6d2bd0aca04f44e287a303da307c5eb8a2b0a2e07ec0fc8c130b0657a42d48bf50fd215ec3e387db1f82442cac941f9827a05f42ba831f2ad20cb4092920283db159409e89c50d5a33340f68cbd1ab6267c54c41ed8aca04f44e286ad03da0c9c88e87cd0fc207e4ac9816d063e42cc19682eb024a42047e082d1142907e62b28a8d13122e9a0f6c565027a27144aa8951196229442c185172bd207e418f831d02da09acac9949d0fbe1f6c1b988070fd207b477141f9827a32c452895e90a2e160c4a889550aca0cb47f7816d2b2652743f087db06e6212c3f4870503db16a42d3865d0cb607b40fc872a9fdf04f45288517096615944e28323216653ec9538d7d05ca086c32b86590606181465d4ccd8aca04f40be8575063e55a4196812511123334afc8a84938b18f431a8c1e8f474af409e95f70f46304c5eb8bc50b060cbc78b90f9108a05b43e390b305d604947e08a2a8f4704f495e95f70d5a1e8c6188c6b064e45ac63147a38aca1ab43d18cbd065e57ba3d1d5f70aca1ab40c495ff063e0c740b6826b0d7e526c193832f0fde1bcc4098fef22a2413487c88450ef21fe404785890b0e087c4e293e3051a0a247a98e650cba1e8aa4dc5651962564c3ee87df0fee1f2440391ff080e1024649857b0c9a5804175821f1ea60dac1b9949b08c158060928fc114a11e8e072803d0f4557feafb85650d5a0cb482690b302da1afc87c8cb1064e4544afec5851a8543e62b285832b26457c87a504d8aca0bac09286bf21f2) (q (ReplayFast.packedGroup 6 0x8228e4c049010126fe06389be9ef34d7cb1441f983f215ec2bc86f7003e3fe47bc95e305ce02040d6812d0a660c7c19192e123920bbc19d93c7029a3e628e4c64b277e58a20eec1dd02993de637b81f9003e3fe47bc85c10af215d4185864b06320bbcaf1853301024724171964b036e0c740ba817925c216549e3814d1b2a57347ee51c98af615e42f482eb23b606b489dc303063d3fe6325930a9ceb036489d4e57a6be47220fcc5790616007c17e90870a6639d419682bd05ba030c06280c7277e041cb2582e72c720494096814d1cae3c3c32b8665258a20349e3912303f1395e2bc93c70a660c2c0c483591e823fac6f68ff91cae4d3c772564b8b8215ec2ba82e3060606dc354831b2c9539d62bc85330aea007c17e90870616062418e809504260ae416e80c5018e032c08385952c9e0c7c0bc81ad005e4f1c0a68d951cea3c3c33292c5101a298452a907b14b139d69e3853306b2573473a564f8b82192cb26c0550bc540fe32585e4a043032c16e4f798c96199ca178f0e83f307e466a4e759cea38448108f79207d3a0e1ac802e9b2b36ac7478d9502b63a0a6d5d62d1b56058475f562d82aa055c6e155d997ea304c600962d2bb1592e353864b0c5646e4333964986ca108296ec313061e078c0a6430b86164b72b22c51f2c894b7632585e325ba170400f55d9abb22f9aac5c3272b154b76adf80af015202d4325898f0122178c2f585c30b8a0a5c14e832302f24b72b23c6570c5550e635e9438ac870b1c1295583ab06155ab1fc2cb0ce11cee7b28e131fb63c1439d8faeac7703e4b13d35f02e1584632591caabef107c78755818b0630a2ab6c64b296b08c42f552dda14a00bc25680d52c4d3f162ba84c502f63f14959d5bb0aad3f162ba95f70aa6108c0bd90a48edf1634a5a8d2e82ef05dc2a9430b86160e241cb85790122584496e80c5026e48b43b7907e9e6708c4916492b825e1dbe0bc95688617192c959830b20d21dbc14b801f0cca3c3a3b7c64b20d24acc02791b9003e02d4054822b053a0e8493f963f24a255b2185d2b30c964d640489643003e1dbc2e08f0f0cce19a431792e10bca58ec8b786f72b020b9c09681ab036214cc18f830b26ca41fc40680d311e2232c49585971e650c2e9ac838710764b749df82ef06164f1c7cccee51bda3f147cc873b1e8156063b782e32a924f1c299858f2ad2069cac05645986a14546205643809e02d41d0864b0b864a2ab14c68b2c521a0ab20cb7d0a262e52b1dc76f2c7558e6b1c907eac7f05c425680dd0902181c70f8250ac7b192c1189068ac771a2c8bf917aac7304b417356378c7e0a3ab1ac1fb22e158ce1688262ac630c4c08f86a8ac5f17942e185c505d655d6096802e8edf013c3b75505aa0a55d2b16c583182558ae82390110dfa4112b14c485095958461189610ac4f19c40b856259f9637dc12f8f9cac4736bc27b8e069fbb38547838f691fba1cec7d8562180ea232ab0fc2c904a5587628a852314a9586e248848302e11dee02e877aac331a5c2655611ac2214c409b85790c9613a435385e4ac2f138c175561583f6584e2b384990b5d584602780b50c960e84ac3c5c30bc955d6ac39574ac1f30bc32c8c2cac1b45646a1560b826e0bb2a83d5292a0d3f266f88fc904be3e6a0b9c173036d439e25b858b21cd58262c18b52ac0f15e482c802f025e13a2af6d5992bd958162bf93d8ac0708c4153530f816a4c3aac7d58f18b15626ac48c850a26327aac4c5152b1157b6b0195ec999740ac6654b978b0a160c5cb400180be00028edc05323b5580e2c18cb0ac03046c35451658d664592affd5d9172957e62bd91e8abef15d42a855ef848242eaaf6cc931962327caec8c849e97160c7a555e9898a154aadfc275254256fcab755c7865e43e2adfc5c10c9209d4315874d0cf24cbaab7c5c10c9209d4315862f091610841ac82310bd14f669ec936aaadb0c8c18e8175107131e663c956d0a3614045234c79992a31e42878a44aa0f541c64f5529aa52140ca94851d148d55b6520850518f554d635992beaa6712342014d259a4a140c28e8a82aa5332542888a44aa0f32a42828a50aa0b541428c851d143554165ed8525143d53e6a7c85030a3a2882a7ccbf70a22287a692cd250a2229e2a77d4ef0a32140c66e54ef99a61434692444b88961beaa67c3732b4d52fe259855f1b01528e90c831ca93b3004605850514555076201941d2115526e2da933ea81b09aca06548d82fa155aa3ec6a509cd50e635d8d4ca81b101c30d53bf8192031c19e535186ae0f229a7c15b1ef142e624590b8a5ff04dca77503b8d6640ea968c13f1dc9491e7f78b82a43f1b2c3025201896612c46504f0986ea3c226c0cd81103945ae35e915d0dfd459635e86bf18c53fa67f4855f0ac233fa7f4cd2f0ad63442784c3731991163625984b71a4d0a0e2bc84e883db0c9c16894cc827b4d44836401f850604f400f81ed1ac23fa42c6855d0aca354c7848d329fd3148c548458d8506007c0f6858d1e12354c09e8d61026e0bac859816d13be351a784c579097a05f47568557091204dc784458d803e04f414181ed1ac234cc7f4801f027a0a0c0f68d610b1a34ca7f4d07b1aa5267e2db86168e7b14244cf459ba0f629d20f6c1ed0506007c2cd873d0dda15747f485991a7a1acc28486d11046) (ReplayFast.packedGroup 6 0x15ac31d94329edf0784a9e4df59ede37d46e74f6f9ede097c12e8f749edf3dbc1308f92ae0f192cb174da780b2016c02f8da6ae0b096c6ec57038b064daab5ac6b70b02430a8aec6bd22ba1c0a985c4b10d7a45642c284ff22b91e662bc96b4881f0d4c207879906f9010e021930aa56b013495a4fa19f421464a76570180a6139a869d3a50962434ab7fc4b725f952362e3948cadfb19442f556fb8232046c2a956f98af213b2b7bc66523dd57ae24083ca9d1f160c83287d92bd61bfa744d3e3271a4ca270cc6af0ada1fba0c6ce191d12063474756f584be391a824d04902ce056c7724e91adea059c74856f59b9a05746ce56f3804e0e8a4e3c561138d5bc629a8186addf0acc3ca56ed87d236121dcc35508ea0ee203bc03300ed5bae23f954eadd3101c2a856e7813a28aab71c0172dc55b9601580170c8e19141d141e583ca0542b71c02b07450fe608083f8adc3194c2f1508593f207ec573500f83ca42122cec59d201d5b7e8a082930439094610b82c104a15b7675580470192422aaaac6c704ae03640a841ddaaaa075c0dc411d823a077207ec0fd04115b6e0a8814f018e005c03f56d9890e0d7c1e656bd8b0a56eeadd81fb03ee27caaddca4703e62b822f3d6bd0aae154c2f383592b755b5e23e84730b4d3b2e3228ecaadab1bd415056d3883647dab68c117029d5b3e1648256ad9b078c0a852698b0249a238ac71508ed5b2e236849cad9315a498947738a121dcab63c56d024e134ab62d38d27c55b0e8329510ad830d5c1e252e58962140c97256bf8d6a196437f56bd8d4e154c2ab83672b75463e2ba92b68f9f1f3c3e387930fd20d3c8c785aea8db51b426954438652510ab5dc13724c55276a7c949cad7315dc23556b78b8e1812b5ad05909cd5ace4028848ad63107c2a856af84622692b41c5b50ff2201cb4185d6a6031aac2b7832926015ab602a8cd6a5d31ab4974567f8a0659fc36b42ab8bde3fca002c2ab00095aae6b0863b1a395aa613c826f003d1dfe0d581868433086412a42d581e60b5424e87c30efd5a9e04a82c101bd0ede23a8355076d5a9607d847f089a02e400d84209d9717043154dbf8ae236fa748c15b1d953a162e39224924b018c49296a51d22056c74256a582ae058476042f98d7a0be48ac56a3801e5a862c2893ead3f159c3f744b9821a12e427d4d979dce365c6f755498aea5522b4ec4070c515a6e3128422822b045408684ccad3316cc0715697896213e2b4ac58510f95a4e1c893b2ad23161448e50a1a1421d0ab47c51f22c64442b46c5650a2a4fdab45c58322395a260ab81551b8d5a1e03280630d460c4a001c4f700055a1631a87f5226a26ecb41cee3043e09ac15056818d521364175567f904659f63e393a4acf70c74b30c26b1dc557fe365936eabf30cb490e52258c924892af4c64b26730e4499c51538652454a96ac55d25a9523632195fea68302d4afc52c38aea5232771c6351dc546962bb91a4961b159458652818e0e210a8f6c6352681450e32892809f2f191c7cb49698aea57a240cc6532cc111962b8896888c700b4961400d80b6450a003c4650df2118a001c15b000e0f643a08819001a000c8f654b98d5a52e2b3cc5a7117a1c0ab3bc6ad0fdd59d62b0870eace7014c85b813aace3011403f566f80a60e82b36c10522ad59ae10f85dca46348c4369566983ee15a42d45181a3021a02b33ce9d1bda055c77256658b0643d2741c09301223a0ab31c091012e11a2b22c093012e155aac7cfcd1c2550e618186a8a61703d405d51af8b860e242f14f67990219646414f338d6650e24b5c5fd0d511d36365860886175914ac741f99e660c2c0fc82310c960a9cad6839b072e0bf416d906926121d3429986792c5e034c4b68075235e4e044b5820912ce19647b34f3383f2192c1188f33261524ae2bc892b005d59862e2822b0bc94e7e064939eabfb160cafe565f83b206dab2ec5c5207d596e0178179063d59667c38e1304ba3ebab25c583221520c62c28830abaf0694821c31f03b2398a4acd5d7278907e60fc90432c9625b403a850912b146be28a91aea0874f1c0fc4e8b86121aa271ace8b1b72410c6c6495d8c7e15aca6541f992ba07e41858137037a06fc0ea8e352c9707e418581372c8e4784b2b9658ac8f0e2425f84ecabff199431555878c7e18e4648495d92ba007a985d5872c9525764ae896d261557b611a82fcabb309acb23530b904e0c2c0fc95d90a66578cb2b864b0b8259642f18387261655741d0835906b65234af68fdb05a22df45c58ba70b0657faaecd5e32cae244cb089659070e5762b2cd5e30c9641fcb1755d9980215941d095d9083e0d6ca46555d8aca159c67f47278c7e12642b3872692bb257400f4e8381860334aae4cd7812e3a0a4aec1f90616192c2e085e306d6179411a86d710461f1c37d965712ba3c3c32b867713b6119c2bf83a11dde0d5cacc85330102203468f823b099612c466b495d8b82178c1b585e5012e4ac41ac841b12ba41fab2bc179025a06f2a6dc4a129b559562418596aca715942d7495da35e01d411d895caca315942b38c86ac9f030c06782dcac9717acaf183a0ac73427430355e982f657a2810c0dd20414d3e15c82bf0c554c2e2e0864b0df619e49588f0e83f307e42bd86f70c964c2cb1481050d154c2e0fc81031cea))))) (q (q (q (ReplayFast.packedGroup 6 0x2f2b0cd6190da1606e23585730852001ac0cc47f084106e60dd804b0371605e028804d037960561ba9572b0274674b1fd63f06394af692892bcb023193c339580fa4825b82c06c119030d50f6025943cb01704640ea8186b01303dc05cc04b0171601e8ee83c8b00b15dc1cb83bd09da08b411a9058a7631314261907ea737160c9cd535d8c7e18ec606531f9a2218fc60952d38b524ec429d4f278aba160c969853c9e3f18bc152848b26b93c76323931e9b6f14549714db58b9e5ef26d9cdb31b6a36dc12e8f269b6b098412d8db49b673c7c6d9825f1e39600e0148017046d02060238080b003192413a82a486cf0d9c21357ff8aee56dabfec63b0c6a343a974c63525d14fa69f48d52aff73ecc7c5825d1c2d4db69b68f251f1216847c1536da6da5fec12e8f310b423ec2bfdcdc70b4238529b6d36d1f555fe632196f7291a420c38451c18cd24702bfbc3750e8557062df95c0afeb191c33284a52eae5fce37b846aafe308bcbf7c13305d55fb60f883490f2615bc37957eb83e24d52bf4c6970ada495abf3c6d702d21d2441556678ada049c92b50278a46142c28b8d269cfb161469f4da3a04e29ec27f8a849b1b599c6c68e7d02ca368a6c6c15f02b23632813c515204d5f96531851514dd5f8e06c82529c0b37f41ef8e04a797359c9e5579780ca5eba824d0492f2d5f86096929a8f770cac31f87baafbf0cac31f809d0ade512a953c4b7254d46160b69184afbb191c31445e785fa179a8e5c64504f64cb48e557db9f5e0bcc78257d98d4a56babebc32f2b155f5635297d3826e5be4b35c2eb06d659aaa4cc36b29315f4613a948caf9f4f5c0fc57cd89620dd42b584caaf970c9ca5c57c980fa1d9434557c7802e04b4acf57c58c9209d431757c386060cf2be0c02f0b9e09ecbde57bf8272535417557bd88364742a71c22929c55eee117813905d55ee605b80c901f6431c13e573f8ad25cfabdbc02f20b20e14b7c5579818a55e408296ad08cd5ed63238655003d55fe2b2957eaf671bdc37a846108d25ec607d80b6a97f1abca5f530f8caa4c3abd4c47103a61e52963c2cb258d1dfe08c877eacbf1bdc0df476383be597a001c0e900051c7e20a82498c8e47ba113c545030d083615c9378806f097410680372f52089c3b1871e80f3092401b8078af5f084492a40498092422a853c46f07a2429a967c5c10bd146860e492cea2af041c8ab50a98922165a300c429084615cc2a945fb8bf6180435443b7828e42a41db496b8bf225aa745c11f1d15455e15f91568f871be434543cd891e0f323a2c7c30e8944e608191a080f344e403c57ad80c203fc06f525590764952bd5c1d911555ea60768078af4f1d9417557a58c4a19c2b75c4472dd540769df91e49bfb5e946fe83d920395e961e883d51c15587628f961caf4727c428a89fcaf430b94173805102755e7e512979d8c7e29a2bcdc63b14395e661308f86af2f3d04bcacdb902be3ae2bc9c15f02ca059c73d5791979614545eb41778aea05dabc7c57b08c15e3628b8d3a881f10b4207578b821a0032bc4c055074d5b2e21696ca8e531ca424e470d865215a4386578783060c7a93dc32924f55e0e36396b78cca5adab7ac00904a2523272ac32303be0c726c3ce552dea361abc0d3631b8d5dce31f87eeaee35e0cbc0537f9d864dfc798576b8e0e5dc4bb9976b0dbd496625992590a755e162b2856915495e0e0fd81f3153d5e0650181f713c95dfe2ca930501bd5df674d8d9904be3a52b38c1012ce15deebbd8b0b0a362bc2bbdc50f0a0a2bbabbcc63f05195dde647809d15cd5dd6321934f0cd21a0abb9c6a50906163c2cb89bf03c25b4abb8c7070c861a04333976f9ede165abb6c19926555dae32187070b1e19cc29555c38d7a570abb4c63b17b14fae0fd93eb0b515d9e1938329156d5d961ec83d11bfd021607f8084aec703fc0415761a5620e7abafc22d05f9270eb9989c2aebb12c428184ccaeb71944bad418d8966049c266418b83160632457c5690aca22babadc577072e598a4bcc5670aba25e28e1c091012a470abacc091012a46a2abdc4090c6e55ec29d57578c9a51a2741c6f71d055d5609f8ebaa6a71ab49a94f3b8caa41f2222c09d08893b8679d815b1dc15d4e0488093036e03340618208a5db024404a92ecaea312dc29e553183ee54c293dc56924f55d3e04b8095236d49963289264abc312bc34d95e12df15d3632885e2ae97193c95b43bd8aee0e5c1de9142ae9318dc2b787eeae8f1adca7657458ad22b7aba1c569113d53b6a7691ecae830a4c15e832303be037ab9fc56516295cf62b48565161d53c62b494f0ae775cdcb9cc27106395cde0178185063d47a61c2841723d15cd62e0802b04ea48948dc8323091606142105733812a025c8dc573184ea215cb97c2a501f202e2b96c5c50456450ab95c2e505ce0144ac85729865615a43f7572786ea47b2839d0730bb146468c886048493083412e82488f371e6c1db51f388b647cab92c5b325d5569e31a95a6ae471ae4918572189561a2ab8fc5c70c55564613a827b046d1b0e3619590ae3b5b3c0048682ae374f6c21157198542520c18e5717a2560b92b8ac22523155c4e1388322a31300648c45711809602fab87c327068d5c3616382ff26b55c2e10f9074ae1315dc1cb84e6aa7b106c7774f7586de) (q (ReplayFast.packedGroup 6 0x148466f485188ce2144230585f816a19549ff585db0ba345c31f8c18b0bb18f431d8bf4938b271460c86391ac14cfe2d9933e8493106c124585bae121a9c8a158598d76160c38150efa1de0d22ad3c6ad2b4d615e28a9392ade70054b79446d81ce11b273fc48b0841363e6c7815f1cfd61560ae8d88b0a70d248b6d16d22c161462f19241046617aaae5c8192b9543ee19790fa88db10bc23680a2a88b15a4a22533583ee510a71fce190fd21abc1b784990a2638fc2d781952669613e83292cab09b3a4cc05d6891d855b260fb96c8ae8b1594ba2580994ea18d453c57059936196464e48bd917a3c5a9c0c07527015bfe0fd8ada84b3415c12c82c91d9513e625b858b09f1547635b84b70b021b44a8e84f8a1bb15dc86e54a58c7652920c6c55f03194c4635d9310a78714049e154ad8aca52b2a45c6bd291549662af9258a3d315c48f456f78ac25bfab53c2612e0958b60ed82089f8b00a47e2520b8ad2482aac9c65521c143de14b90f6a4d715dc935407781c201daac2c0652d4d40563269014a46f15c491b41b183626022ab9c1a53015558e32196f6a3e703ec8f94463804e118a835c55d20d54c5631a931488ab18d422a54698c6a55caa29c63b28a548261939208a66f18ec99b545b8d8e18127e2c0171f8925462b58950997f32fcab153f182b258b2880c63527e1426e2b99584a02f157cac950158e0e51a26c2d09d1b0a119a702c0512201089e0f08119035a089a701c54d213537f61628625243137e6251864b0cd60f0ca2d43d39bf237f41ed83d707a637ea6fcce051bf20f841ee8e029bf340541f18df89c0b381480b584b8d46601a12bc2c704ad4fe69fc81f303f62ba29fcd3f9149d612629193992229611e8b698308e1b07dc3865845824a454ab3cc5852cf1610e32791deb0774d14352921a85ef1e0c17b57218b0a40b245ec8bd2cd11b1636283b30b6609042f953cf8c965c828b1d16308ed1d862c196788e731b1c9e7932520d20b2475544b989621adc28a85650da25a34411882110561f1c3e887ed2eba4e9427d84b90b4e00fc0e28155025603c439c8760b00b02a40844281880a0a0420153c38aca4f0a816c1f7205952ae39794ab22e15c360fd85171b890876126821ca5f31a7417b52578d5e495a6bfc4b325f214f40928d7ea94b15aca5256678d5e599a95dc6ab25755c1e2d986c2a5a314449685555872e263a9c6c2411f4940b678b938d28853dd628c8f749c0b3814816537f897a53543a74ee19dc23792991c6350c7a2f52988c5b7264507260e481c70e2d41be195809d0ade41bc14751278aea05f4acf51218d5a1abc6674f9f8c7e5ca2768c5c103f223ce1c693b285bb095c163831c829709ec10e413dab4604f45ed8b3905ca286c9a38ed102961b6c5ee85052cb1052e09e8bb516724d1c7688df51cea286c5e387070dbe13f40a586a7207e449c5f297752f060cf45f1832f04823e720a5c7070dbe13f4092813d14362f1c5ed88f311e2052c325845f0bd6156c1b5805309a65c1c55b976703e21f3a0a5cbe1027a2ed459c93471da237d473a814b14362f6cc0f86a905ba2f8c1208ed91bb23e7c0ad83751e622f64a4b914485bb2ce49a38df51cea052c50d8bc7176a23cc4789821156e07c489090d505ba4efc9bf51219bea0af4844937e9da3049409e82e5178e1c1c5ed8ed10db64484ad88251024a2f6c3838bc71da21b6c890948d17ca13f450d91272e1a0c72893cbe10e0e2f6c09284af224e2f64adb864d292e156cbb384cd03f61f3a893c6350ad64c42890d71d0c66192c326864304322f845ec8be5095e15acc0a4ed194362ed438391ad0dbe095caaa82c717ba0cbc282813f1dd537462ad95b68dd33ca4768815b1ba11a46128831d06460b1c0ef833c827b2f1c3488633143604dc55b813d2ece07c437484fd17ba15a4a1146e98d222ce437a86e3176a04dcbb3863314362adc325864d235a2f8c5ee96d1048204fc37484652312095476c46e9976a2f642b7813d224e2f7a348c137156e15a43488be1024a04f45e3976730765ffcbb44691826204e447988f12482179209ec6ad17c204f437482fd027a1ab45f086af17b604c432288f311e21a42374c6ab17ce1a4c86d8bb514362f7409f8bc7065e0be2348d1af20fd04f647888f30d5a2f843578bdb300a2f6437486910d1e2f94c21984517be102409e861502da4482c22c6af17b615c43568be10d56117c5f3413d881204f2c21c6570d5a2f843558be70cb22f8cad885bf0d8e181432587072ad644a43415121a26a2114890413d827a1852890c68d22420c7ac02c651300a0e5c09c81312482178ac20c5b32fed065e3f087db106a1fa40cb85a8b07f148cc1ec583222960ee0fb86f30f260d24196875d27a2454a877d0ef05ed60e62b48abaa59f1914967583790061b0a9abc4ff26ad60d62d88695261a18aac19d7bd0d4e5b4ac18c5230dad60be4268702933f19644cf582d8a1211dac15c4ff2f9960a68d591b6b04f09747cf54f78ace53da8f3c67923cd533e31a94ceaf731704bde8651259e3e5c109804d052e5ee296dc38d2df938fe3578e3e9c03380496d8b84878b47741e25825803200a409d508981924222c11c029005a566c93283a4a5b74b6c700836f16ed6086099812d1b25607e02991be9c03380496d581d81ee) (ReplayFast.packedGroup 6 0x9747d6474384be3b6239bd0131fba3ec41798f068e3b165c9b647159b7237bc2d08dea840724249268f2681af110400f40d38a3a049ca1a406585c63652031c5052749018632c931480af15c4929401d8dee1a1a007c7932b15001612e8ece8003003c00e800501a622ac02b806500023a4c031806130150006171800080cb019403080c59e4a371c12e8f3080af015c0fd800e80cf5e040ca8d86803b003c002805701a603140328061041207ecbc040138c6a5532007c00100ae0194031800f111a0c6443e9695305a14243b9882b065a1fb418a831f2cd21a940b6885b13be56bc43f400fad2a003a002c861003a015c0fd800500261b3c06b806701a6031410480612d123a4a06bc1370a5901d629a842080cf015c0fd8202803b1d0c4724013912a007400980670276034c0628201000a000402b806303ee14b418b88c310c2235c0938e7a80cf0014b10852709fa218446e871d11ca22542b4858522c5008609f8ebe800b1d0c06980c5041200144b688732702148c7b240058e6e035c033806500c200842018495094a213c38a8607084619ec43080d3018a082439b807500ae07ec00285230a1626c2002c06700c24e5c6e18f551eb23cdc23a8004909f015c44389d912fe148c0fd98310ace4e2239bc7430e6e23923cacd9b02b2362a3a1c00f0b0a237239bc7370d6a019c030874310461b44b1084010a2a148c442839110f51d0e03a87c70e86232c033806108011d0e39b88612c4223841c888d706d6147406980c500c601841048dab27411cdea32882b0fda218439b87428ef704dcc3f474380ce0184b1083fd092a129438e88d10a46159c2d747378b66519441187f510c21f1c1b585d906da1d0c10f86ed2c4223441c582eb11ae049428e84d28e2b019c032871a8dd314248b14477865e4d5a095c12b0e6e429a15ac5030e2a15b43ca40d58c7616cc85040018dd2000443d90ff124a1ba4446887d305a20ac3f685090d6e015c42d81f701aa59a2000c6e9124a0004446420b8abe35fa000c6e90002018c032830d065a1dcc43e40d580ce082c79f80631d7213dc374805700ce01940318061041622c475c8f3f1e5236e4194885522f9000600084770a2a015c37480d3018a019c032806300c2213c10488691d723cfc7948db90d72416c179968d105a11ec0e887930ef60d32000c4770a2a015c37481fd03de21a482d882310421f1c832878111e21ba4434856511460f3c02b80d501a6019c03084cd0d3e0cf478b93e30b0e0cbc85d8de5056a00047f044778a2a159423b84b110461f1c26688f1824a0b9a44dc52d07f91ba6785806300c2412437489250a591ba606980c50412249402b80d701a6018c0308f2f26e604dc0fd8eb90dd226c427b85971b2d1ba603181fb1d72018482484fd26e6019437480d711e2226c186936f065a1ac436891e3105a365c3c984f706920ca4458489ba05e1b4441587ed123a226c27b911491e304fc17988b106524bea451c92500ae0194031806100ea25b4785893921fe228c439832903e21ba475c979511e2246417992fa927321cc03180610a664122478c07500ca018c1869687065a24e4377832711e257fc172823112ce087ca438960927301d4033806506921e34412874d0da21ad44b3493189c60b9a492d3a700ae035406980c500ca018c030833d001e5a44b4a820903f61ba477082f31d71227e0fb935690df564418e48539e3a1a9c93a47958a064e920ffc2611ba9015e44f96a312a624fc0c493ef01ae034c2c28597097224e409b80570aba159c4a28931097a0e2c39f4057b05a20ac3f685090b0a276c3b982b70312214c02b886f22c65b5c07881e9038e1e5449281fe90df1acc43796a12185227e44f893e90df148c437489f913e5d0c2c2800f12a614248b181f310dd6216262988384f60c8aae9c0532ba5620625e9060a05f1adc35c891c847b15a497141918322383c11e902eaecb16149fb419183225d94703577f894212a4bbf44cf8ca20e5c2bb84cea4230e4429386df0dea1bdc908587f8af213ba85ec6a30d4a149c85e587d84aa4b262e282110bc920562178814800740047f9847b1fe63d147fe8ee9000637c2834c09325910e861d283a10ca241a2061c0c301015926b0895909c5302240478e288a9315242449648b0f71ab43578d34b0f31b3c6d157afa0b213b26d1d0271b45112e224844aadbb12dc64b496b8d52131626284c3005d030eb6e956b018517e61b292508187011c84580c9232e040406185f904220184bd785ff07f625ac82c852cb0ef409cbf257af808e422c080876502e117e6023908b0192465c3b2807d0bf25ebac3ad0272f455ebeb6e8047211603240308827232e1b2cbd798750d520484173913f063d61d6b6e8047211603248cb86cb0eca209c03e80612f5e58042fcc5f902e161ce197832910790ede0e583b6813f027c3ce43b789ea0edac38c4dd212561bebe2848b244961b6b118e14b0d719242e782730c5546a613a91a8a2cf1aac8b3569b89165a6ac34c185098a048a75bc0951d6d18566628cfb06e6344a21ac435085a1852adcd0c72b7249d2833d05b20ce4f8a155d00305563e6ac33c4bd098a04ea9dac47327696196ab0850b14c16146329985110324cb2c31c2751d9549ce8a9856924e550d62b58375286a5fdac30d561150a))) (q (ReplayFast.packedGroup 6 0x16fc1ce98b0b1bb2064c42929a9c0b005c1ce8e0531b963f62b1856f1a1963ee08c831eb1f362142764e05a35e209c2f186a70d463812c7bc12f2df163d6bb885aea36309f415c91b0b1e72f3c1958ae2b1e3199c3af541d891e5072b0fc3cd0d015436129961f2a1962a628a98a8b1df4b8418e58ed8d9619b41278604b1d702dc8a09626b1d307dc84258e783ee584ac72cac30c7e2c12c71c4d70d51638617195acb1bf511c15158dd904e17ac2f2839d23553a766f68e9d02c23d02c6dc081239217aa80dc39720365c22c6cd81b31af524400358d58b8a6212c69c5852cd1165e84d8596b1a312a425080deb19f0c9c1948ac0b19b27dc534809d1449010e9938043080952be25894aeb197195c166988eb193030c20058c78c7618d468c58c582da6112913d22724ed630e1c09162ad3f18ecb4f58bf904e62fa16ac33105a963062ae92a6b17f193c84a868ab17b00b400d82369def031c77b58bb8c86199434058b9a1ee0baac5bc04705d562d625e86a8b167083418e58af872662bc20258b1a02648a2c57c04509d562b61949748b157128c25580deacfb59f442245fb8782131c2fd58a98a122e329b5cd1f26d56276929989cb14f42c40b858938672624ac52c18331470cec18f58a180f60ffac4fc055313b014c175589ba1664e5a231c01b08c5626608e831eb10b04e4c4258918b2e07842ab4ee1b1223b846754f559eaa0c7ac4bc87d05cd5e86bd0980305c9625643e81beb1270cec06f58919dc218dc6615701ae0213a2861c6b30aba160c861588f8df21bdc3414e059c0a13b2c46c66b0786181ab64c3292d91622e24083c4a70f079c06f5227a44e4e1ac44d6d907fd12e62c284b8a0df18fc83758878ac64a9ac42c131005d599e2589666b0c31a9c30258578ada157c5905851863e60a608e8314b04709343a65821865a1dcac07c12f005d602e097936eafdb159c2b28cf8af83131492a57b78a46283abd7c11706255e56b1892dcaeff07dc2c286e8aed31dcc58c576786523862ba1c11902755d06809887eae771064bd95575865a60d28b4ce132cb25e648b48fda998315942b48aee95e73304aba8af2ae6f107cbe256cdafe249f40bc8f2ead6b05f493b88d103ce398ab58c22f005d5ab6b328bdead470caca5c56838c6a5a0aaefc5832bbd58e605a857b03750be609f82f8a75f160c9d74f498b0643ea775c2512c71065e2bd81969be73bac6f9815b1e91183630691eead434f5418a56958c7a2622b48c225290d58bec21962ead0f15a48b3566d80aa404ab2dc55b088158be2bc80d6ac4315fc3745619865a3f42b03c7f30ffe3b8aaffd01309d157ce37c82a6ab974ff46764cc18ac615bc6605303abce4c0aabac56115d9559e2b4856715d954de27682eb098212fc1178229005d53ae6f183431b8d4fbeb719252a44b075c0a842018196036c10051e18af202d40de817923c25fc4175822924494f962ae96b4a7bb53ac91b53b1823a07729d3c1df2acd4e5ec1282eaa713061cc06980305d54e0607c80bca6e7089439782d10ffa1db48254001800262129b7c0012f5d3ade0008eb6a0d30004834496b800225aa262c001098938160008e04a65b0004c2852e38002572a963c0013051472e00091caa57b00049d852ad8002603a933c0013045364e0008d92a4cb0004c10525580024af28e0c0012381451e0009146a4a7000492a524b80025ab28abc00122ad490600092c6a44b0004bdb521f80025d028fdc0012e7547e60009736a3570004920479980021e628cac0012cd9464e000965aa30f0004b17492b800224aa66bc00119ad458e0009606a22b00049f2510780024992870c001265942860009266a12f00048ca44638002118a7c7c0011f1d42560009192a0ff00048fc505f8002425282cc001212d40be000907e81bf000406f402f800200ba809c00120b13f86000905e9fbb0ca40f8834e9f5b461c5bd4f5986ea294a7aac11d06213cfe19497ec9e5f235c9124f29aece2b6c1958bc69e17101c2ac460da13a1832784c63d2ed13b8631d8635198d3b3e10f918a9d730c04b664e7b83e220f2708c4af0aa137ae956869725c53796a5291fa9bab14744864d87848243ba0cbc0b5268206f42039536832718f431a8be4831f16040c99393139a1f140c795f28327064c0cb95a09aff195405a82a493b31ae48b349b18a2a5862486d4a5121925fe00085c10836474413d896d098a0e6cb08496d8002106c2e091d104f625844b3839b070e5cda470c39911c1259e00096d3030649d420d85730c86431c254977f238209e4316496180025b4c0c292750836190c18d98290c5a425425480a70289254e13d831c928b02fc993804b09d924fe05f8939809601341754925af7e12f40be813725465b4c89348e58aea00040be88e5249604ccc42491d8ae6106cbde831b0aa9246666a8f0919d923c600084c52d6200ba472c2eb02fa54f4c0b927d2b3d238600083a32da60614be048dd8d52235e00091aa91a35fc444648cbafee4f74be648c3815246a2458d86530c1228e32390e0912b441c2d7488d80024a8492582710989221e0ea81a50401221617f825090ff0e1488c487d800204ccaba487b800219248d482750c5a39548ab4873849a487a434c11702992186258925690b715fc1214855824a615a427cf851c22) (q (ReplayFast.packedGroup 6 0xc64772994b017e4dc40eb423d84824c420ebc6b90d9e0c640eb823d255708140f98f4483af1b3c18c81d713d502fe36783191dca652c9b880bf0d9e0c641028f452eee07dc0fd89f113ce15949555777aee21b3c18c995b2bd23a947df98e8817f3b94367831932964dc41028f452ee202fca96423db346286431c823caa5b0b9417390b3046a5d0a05fd95b2bd254b411a8ea5017e3efc72d977717a5075e10286cf0a62075cadd8f40b2971b3c772992f003d602e2bc81f932b64cb41c888190466602abf5c3292fd53b96cd98ee532d544ae895994ab2d71b3c18c820523aa3d12772c01f336666d4c8986cf0632517cbf882e7045204b47729523094a5d762998ffeaa47245466b930e9dcb1b3c18c86b90da220ac3f6874910461f1c173812d024a1b3c296814f1dca548ccc4975d32d566d6cd986cf06321ae436888230f8e43fc1738125328e65b2cd9c6cf0d721b4441187f52be2462acd8c56929c966bea068c22b35b29e4b5a81fb254a34b2cd5c637179137ae31f856b06de37aab6dd3090ca63a72af1c21f06d65032968c329064e2aea8c3ceb31c2605847b241d783ae5b6c9684e9dabc6461a0ebd2d102a25b440eb8e9cb3530ca41938ab2a5c718e4b945143a2865d6c97183bcb34b157458058ddb34a2b22956d3332f764ab2b66d3090ca646bcc6e5319904e5b328f0c13723c1223698c888c91cb4c6447248d1a6322342486c515121913e635e84f8aa3b1424a8e5267804a499a9f2c50927c9441e1c39106b24f4c1cc9348738b9621ca949c575252561c61ad9870ac5b0414b164fc580563f121c3c5c3070d38a60458e28b0f71aacc3d526b897e49aa91dc56524753c7e78f862aaaf31ab438740ab815655e2a20c5692881605631d9814a5a7157496947bb8ade1eeabf4c68d2fd14e6e2ae939a9b6f15946db53b5855e4ed290fc091243d472e04a91caa4cf0064933407984ba01e2abdc5612af547e619091f8ae631924b9857478a1a5d1aa29c56b28a548262b49208a55b4c2495651fb864247eaa06cd7f281a4d02cd3d3f90c6a4756cd381f723a9669e57281fb13ed66960fd89e8b3336664ccf8511334727ac1958a18b3432b241958bb2b33f2f341958ae0b2d7209c53f996b18b966765748a4f194e666e2c29848b30f1494cc35999864e0ca44f385111579665e32885e4b32b2f2c1958adeb327664c56e832b1791664e193832915716646cc88bd506562ba2cc8c32706522b1281ac1f128854096812903507aa3852cc7cda31ffd663602983a6b3170dcc1b88a62b313548c2b58c491a0604fc53459878a1a291acc2c1571e09660e2b48b12b3034184731597f8ac6459acbec55d0ad22c82cbdd97b0ada157c568597b98a6158c56759798ad22acab6ed6dd192965decbb8b250ac22c1acbbc5630ade343acbac4e709de65ce25f9884b2e34a9c1969277192d65be1939506832f0dac0cb568b8de25a2a087d393254a043c80b544fa89e1aa2cb5c1fb32d565b6651975d193165ae2d481690afe04fc4688d21272634f2cb4c26b26d1659e2b489f6b2cb0eacb4b59638aca159c5bf5929872204dc91696f9046a64a287ec29d21f93f8601683611fc151c6368917d10460b343aa9471054d570611a95c0a037194480d59618aca15a45884b8397062a8c2b08aa8970715bc2b18b82b2bf2c3cbae8b18b2bb28e41978a4ab14315dc1c591a508d65b64c50595b872256b2cacd88505d520e60ef8838b2af0e4c02884eeb2ab07c4c395951a8be08a4ca85953863a395419e59518632625aca7c6cf0631653618f831d02ea5aa406f40a5845e0294153594b84a20c72ca4c1831ede1552c0dd095052239528a0cf6f1cc505fe0bf81229087192c25292db071a23cc42191410b86606aca3c565193163de32588271c0b15e4b4983911c0a1a9cc7b91aa9cfb160c73e5945a1c24eca97ec4b325f96446a0f96eb0801633ec67991115c954b632684a50aee0e2c8d2846b2db254b2ca1d90b153e0c9c54d5941b2822b0c1938ae6b2830ca41958bd2b27f0614a7d593d954618dc55758eb809a63aa621c5670aca310ac30c607283e6182c9dc87d05d505ce116902f10fa05cac30c5510d4a6182c9bc569326d64e6519856d13d1168e37885a2aa2f159c2b48aa2a8c312e4570534ba69628c2936d05b105a1e4c833946124d9528ea518bbf0c6a2f0aa51c6390c7a31baa49d4a305c94c8e991949319695386a709516ab7b56f47f059378ace2b32a47d8ab291d550ec5581709a67550c5fd86391a6564d65c4856f155d010e1238042b26707dc8b85931908a1ffcaa6592f86324dc2c96caad0ade2e1ac95cb290ade344ac6fd8df054164a61169012b24f15e409b9647245a13a4260902eb24b20748328f17065e167c41e419383262f8431c8ceab24719548e259218ae250b2c8fc6cf28bd647608c8e62b23703eca2359198ade158c62359179b2a6456ae69044b2271b3c97f591186562f42c87c6b30e014aae31c92aab21b0b44936590b86560ca459b5909acca2dd2c83cd930c095d362ef98e2870f0e1cba64253a5c2094ac82d6010275640e0268051037d4c962df932506ae5502c80c3972e9921062b3884129156356832948aadd313142a85459a8b215fcb7456038ca6580a971c5c331a90aee32992e284a7094c15d82a0b1ff) (ReplayFast.packedGroup 6 0x184e3099046aeb700ac00d813aab670baca7d80532e85513e092944ea72b0a44ad950a5a3ba42941e24fcd9f9a4e52adec6a70d4a56f2b96cffd1be20f7c7f656dd8a42141c54242eda68e020417656479be23ff41ec8ff29fe362141734feb9fe23faab09cb4f027e2e32b05c56d0abe2c9aa67c6ad299d3fc66f683d51fe11d2e3a5816aa75315d49d45489a9121b4a07dc0fb0779578e2b3855d1a1955e6c7e8b0481f75d6c1cb85770ca2591c9ff804d26de5cb405b80cb01f610a4864450d8a4a143453f5571aae215bc2b08abeaae32ae42b18beca9472b7c2b18c96961f615c6948563161d046e25e811b06b2155a1bdd1ff1dc60d4c23c837aa17f147cb0990bf20b95266b6c8460a927578c8f65403b35266829f6c56533054f9e36988252af14cf60c28322a6071fd43e385d50d361342281c5031bc948ee258923a832f4e4c11d8125032d4ace04a8091054936462b68d90a55716d495f95e323154a7e0b68e62a50f321c11d8c8aa4034cb40fc512bab162e8276dc297000d25e697b89789b23157c5714c43a4025b7250bc39700ad2766138894f86463954c064855870e40bc88346d584520baa35ccc89294a325208dc4bd256636fa05fc0bf02361ae42918a3c8d73046c05f894f0d72145453c46b98236253c36792ff149e27ec35c86d3105a1e4c9fc94428237046c4a780bf0a1228d208dc0bf0d9e1aac35c86d50236253c42a89d9185e1b4c41194f90c72459c50b856d2f45285e31c972913e12766367811b2a0e02fa42ac6d5003d046e36a80bf129e2154621811b1b2123b62d189d8911718e431b8a1c82371ae43698823185e13f4355811b11165d2480d88ec82371ae43698823104a30bc27e86ab072211946db863913b2156c2739287023612fc50b975b205e616a6dbc509144136466218855129e1b5435c80bf143227accd1863909fa661c520839108ca65fc5244c4390aa02fc27e9926985f0ca419389e690ab02fc4a7885532261ae46174a17942e5d242b18a66942f27d4b3a89ee90ab253c52585b50c6a1ae442a46d58d9e64bc4a786d50d7202fc50b8c2f8e7a18d45188ad786525a1a518c50913e5285e2848a46929f148c05f492784620e4495648ed94ca1434529488b93e614344f646d58d721b3c05f92ff325e505c31a86d490ab41d410f991e8dab16d4af89074817f1b3c18c80bf0daa2d646178a3d0dae208c41687c70f2621545e182d12b163f741968ad721fe315c1739277024a4e4c6344855817e1b3c18c8855017e1b5436b88230f8e249c367831905ce43fc0928c5727265ad463446d5817e1b3c18c86b90da220b43c986d5149e284c4458a2905a2562c19682e52256524c18e831f0572054c76d488b8d9e0c6405f86d511da222c35c86d110461f1c87f8a7905ca0b9c1188229024a625c5489393294a2a2c536857502fa130c20b85568dab02fc36a86cf11db0c6442ad3f9040a3d1236ac01f0d9e0c649b888550daa21b60fd93ec8dab1b3c18c80bf10aa1ae4368882b0fda208c3fa86ef0de2644c41382e505ce087c09299ad2d6a21b436a85d71aa521b641587ed10461f1c05f869b099a66b242ac6b9017e1b3c18c885505ca0b9c8598125026e05f464e86d5195d215605f86cf10aa64bc65a4855817e1b3c18c88550c9e02fc35c86d10d9e0c64436863b192202d497f8c9d2476253c25996b5195d21b687f8db71939215635c86d110461bbc37890ff193a529499e929f1922526464140bf8d5602fc42a8a2d14021b5c411882d0ee21e4c4368a17064e18e416891712076539451c88ed13d264e4ba4819914620a3c10f914291db007c436c0bf10aa28b4367831910da27a419488ed26e228e2476c9e90c6a66c2436c0bf10aa21b4367831911da364451c980b1886539431b90351461364636b8823226a1fd431a85b51b2247b410f836b2c16503451994a5146123b605f88550d9e0c64377992f260628e242ad5710dae20b43c980bf10aa500c9f388ed05a245c47ee98dc91db02fc42a94032ae21b3c18c92ab27ce1b5c4158749104666a43558ab303e25d245db952d11da15dc1cb9143046a08b49b79885024a170c0b5969300e62ed29f3d9a9166a18e49f352ab8dae20b43c994a325565ddc168903b1fba2b4abbbd9a932f25392ab8c0bf10aa500c56499a1176618e4cd8540390aa007a955d30316a921569558855017e1b3c18c82051e8a07c4c6e53e7b3622a72955c0bf0d9e0c6442a92ab15912156367992f10a9310e621903583f212949f34855a06a02fc367831921fe2154377863518aa3f4419692772805215636b882b0fda208c3e3930318aa5c342bf88d105ce21546325035817e1b3c18c903526e230aa81ac5b50c6a1b3c18c86d71b22208c10f87f5226a0bacb0591ed024a30941b59435335d3cf611891429dcb020438ad34705d5075e0419359268e55c205fc1d7017e1b3c18c8ee532964dc410297770e2a14cc0fb8f408e2b1ae436888230d560ca4ba48205105a1e4c41587ed0d9e0c64cc49035321a287450d81f72cd215a48a183970afe16bc0408f3d092a0f7c38a50358d721b4441687932069662635c86d1105a1e4cbb89442aeef652c10281d70d9e0c6477293710d721b4441687932eee6624beb89e6b31307ec7a257778d721b4441687932ee24ca454d41d78d9e)))) (q (q (ReplayFast.packedGroup 6 0x558c12890830c0d136e22084db11b96966022904eb4af04b4114887d24a617e49a05a55a22a11aa852c5fb2149694e8d5896ab4a32864c248ab4aacb1704c2b92ce9b6f36dcab25a4f894a0ff2d26c07b0eca0a8ad25c83b33196896546840914dd4d9621f93650c596416c828df69bbb689450a850b173d374e1588dd304b63772d24c3292889691ecfc82ea8c1b171c3065a45882a037a666c32705123334ac55a438526001a8d0d1a120890f36b6c83ccac0f581c8c55a41a9f6673c83043cd879a18b2d1fc3231caa4e22d1ed8172b3d68ee2ba817b2f8d68e6114822f12d568de98381372a6e0e4c1c09a358daa00bad19c5670aca2fa287ec04d21f92e4e5c68b9316fe5bdc5c756ab96ce2d7c4868b60a87f50fcb55598db31a5e241755a318fea35eaa18c2d12861117632780c905b20b0cc6f82a308ba1a1ad17c6a7257a17a2d16c225281568ae75282e49463148c5185425a84a34d27f8c6a70c5103561ba80d4942f0b941148ff081f7285c07d495192a2346ad14c63d0c7e340ad13c22d328961f6322987c9b6f148c6db5a258a4614245054ecd9f5e3e1cb2c825b22b63f6a6e7cf251d9a056c6e75a23965a07dc65b5a21b1522e7c27f8b94b28b46acca25a1f87664e327b9d8031ee5617e2bd985ead03364cb405a1db1a205c2d0dc275129d686669d856d1665685e2b48ac6b42b15a45965429859a50a2d09d53305015016598856f1a352466a028918907f1ab441f4ef588123bd21b4c369005d684635385cd074613b2d07cc0119fe027458a5a0d85fa5b6c00f5a0b82aa3d92d04c5db1ea616cc6b14e9fabd60f8a740ce811d3d681ec0c8680832b3654bc98d8b27e20652d02cc1f2b4e3062d01d3330272675ad00c62b0c5a173421059ffac0200bacfec2eb33f749f40d59800b3f35cc40259800b3ef0e24c4241c39076070aba0c1392e826212cfac52d08016266c4c831eb31f14b4cc759f3a38218aa1b4c4c506d15916b22974eb3e300bc20f92c6b3af4bdcceb54c7a98e157c2b58d0cb3df1a54a0559ed8b6617c2cf5d7b108c12aee55d856d0ac62fe2b22c6a72c89414629d905133d312cc6904abb9576157c55f573b904e04e4c4286472e75679e0f8819cb3cb15a44f359e3859a546ab6bd6d70b0e276acf0c63b0de567560fd99d4ab9732f4599968924e54ff6ae5852527f9677e04e8d66b3bb4d7468559b98c7618f45e4572fb3725cbc5eb421b929e086ccec59db8d5a5c92910c43f244248dacecd4fb339e6032cebc8d73169007600e8460ae5f66e4b9759d594a207cc57559d38c9a1294b5cc38b2d7167462b489fcb39f036413e8e54b39b33cc664840919cd672e2bf865710a54f7e1ba93df2fed67260be914111c9078e0a98e6303c60c7a113cf6f044e398a75dd21932a536ee6dd816702ba36926ddcdbb02be3aeacdac4e33015452e21f914b0c515a2665e832916653666cda89fc9b07360cb448d989d4737dc7a681611d45671e31f8b02b38b06040914f5994aa3d6452d580baeb6602ace1c1810aa5670629993c7202166fe0be85750986107c2ab53fb81ba4feacdecd3b0cb234e2ccac2a5036a1bea17bc6bf0e020bdc423572f86522b1ab05c32f2b1133e667c863b0c7a2fa2784cf09198618fc5f04369883e0da2a57d72f05415016cca99bd1a6933e65fd863f19f1241e3879405120d528eb058d2f0ac62c524becd912945241e69d8d1d295e353a47cc97d120e23e2cdec36f06e6345accac37106e633fa968d2d133295e7631e979ca9231ab43578a748c03154c2ac86f90892524430059bb943e222451059b986560c9c57559b78d4e5d3c80959b583ee2942cd9d74f23823782cd8c1f71481502e356940ab34730bccd153fda7fa2a4acd7c9bf335d5cee1c2973b238966be0c38e62b30b63a452646318b0a353a243c48f090e18c2730ce610ada157c4fa590d88324742c64c4890c59560eac18552b12f0f0441d98c90c11613654b85171a7159be540888914ed58de7ec8fab04b63e0aac7c2e50452625aabec2cb2af94e0e2c18b8ea4b3160c92c506f803e0c7c0d68440a03f3acccc28e128c2740f43098fbc9f9b59bc1754e098d5a41ba6ffc32b013a58da29cc5391c1136267b083d91ead360e9c1984c87c73f34ac7406780ce5df20cacd9b1b1206546c143e18c861a2a1efcb39321a18fc5b743dd87be0f8c1f083dd1c1d0f8e6ff83e3203d66b601583a4b353148428f8a14b343192c2f4566db3060e7cb799189026e48b4b3684e8b3130bac2e285c310f9661e4448a8487bf408c82083df1c25660e2bc857b073d65fe09b839eb2b307e41cf5689ad1236baca5d53f0d013bae33295631dd65232c9cc64b0b8a17a2c86cb6f16722df4550856f2fb70cac95d473ba0225f6c39d506f844a41bac82cdaf05e63762c6ec4bf32b1626608e830cb0b742749628f0e9fd73ffc458cfeb11615dde232985b1fd65ddac2dc8b12dbb577cab0c58f20893faeab096dc9f2315dc23444f389e63faa7b9cdd71bc13db60c5904513e6162c4fa4eb99d7262626f0c62b0c5a025c46b4dcd9eca384c0ad8f0483ff07fc6f08dcd04be3dca0ffcf9103fe3db2c2bc0533209602e02983a4af47084c8d857a1852e0c8aa96d52d2f411126224942aa9df53bc6a78d3b0a0233cabbbd0231c26563c1ef95eb2081) (q (ReplayFast.packedGroup 6 0x34c1e986ed0e0218cc37786b30d720bac39e91d5024a4d54a38832d243a2caa380cca30d6e14242c291d527ed1ae637680d307a66694bbf8c048a4b101c135862e86ef18cc3778821105a41943c9870133c60d1a069d91f19fa1bbc37880d334ba0bac413812502960ca45838aff25ca458457e882310424a9c9998139226a4194580954d097a4954582414b95ba290cccd8c8881a7647c67e80d30a4a4ccc175813902961ae441384c906521bc437786b322c2208c410913520ca23c41e78abd257e55341bb87af26122c6a55eca310d662c749fc976491e3647c67e91611042419441191350fea034c292933305d604e40a586b9104e0ca4377864f295e09c47ba802f293655342318af68d73209c19483270de21bbccd19991157a418c953882310422afc89a9065097a553492a9940829733f4c8f82eb0a4a04e499980d306520c9c17286f133f2668c55e9063254e2afc2b89a03060e052c47881fb2c41149667e80d306520bac09286f1248e691c577852527420f3c4f88b0b20c61acc85f92be81a7647c67e8f29333a034c26486b9079e430441382eb02724ccc37886ef0d66458495f882310420ddc89a90652a9a1ebc9848ca4a1831bc4cd199913332667c83185b5287642fe1bb87ae9e53209c67e991f05d6034c09c933305ca1bc4d0699f911ae668cccf9063254e208cc7987f50ae212f4c5a9255060e65040a5872f11e215fcd2846b9904e33f4c8f82eb01a604e499986cf268e1ae4794864f295e09c429890c131ba4954a9a836b2eed3ca6cc88f292e8e667a35cc82719fa647c17580d302724ccc37899f911ae668c85f999f20c64a9cb5098f281a733f417581250d9e491ca839a470dae034c411882b27421ae43f68a452a4e2b7a85fcf2932820dc4a134f75a7f242fc57c4aef962637544fd45259eea16d49d089f115de1494a5e4f7596263dd457c53a186ea605434b92be81a7327457480d3149d491ecd18dd525a1430664193f9217d1ebe4109065104644d42848585254e456486087af065a484c8ff45038d6e140a268c37509a133f6a419a6b274233f4c8f91612576208c41089792a4a44d483282eb2a9a4ccc09c998b248e4c263278d93261252baa41da6b2742458495d882d29ae545c3c99a470ad227bcb1a8ab8a48f45844109065104644d43fa86b32906158cc9a86cb1b2662d4cbb92472ae164d6c9a9a6f17e655345f85a6fae2a1cbc68c54838d66520ab6bc1f130a5520e5838aa31fde2ae29d0da6b07a618cc376863527423454cd38c91160e29b435985232dad4e8631e86ed34d6520cd238a1d309216145f54cfda8924aec9d0944934d60f4c31986351a2a33f46488b0703ee145435996d785d60494a3853a1a8924aec31e9449290669ac1e99161104620ac41687550f8e1fb43c982eb348e0494cdc8cf9167623d4b7496fd03ee59a4b6b93a11fa23f740d1858906f20cc416980a2a90769ac56e9161257620b431e879315724874a418856b4db08941465a6b8ace4f9ad34d333005d699e2e39228b4c715bc2085a5db48e664ad06ca9f348e642acf7c53521054f9e31d92baa5d71aac9f3869525d56436112990cb38f190c06c82c333e5662e2b48b049eb3662c7ac59a5b38e2b02c86c09d1c8125feb99897e90df08c4437414b8b9e052ab6dc5673349046e2b8811a843b172c10e52ad84625b6a939c231255948462e6990c90ff12fc43f50bda17a484288ec55f223938fe2b58e3e82e70ca493940cd819a05cab5ac8272d69599e282966692db5ccc4b640ab8af602aacd5c82730356686011981a91e3091c47856798d7a59e2c0ac56b3029487e07c921eae6309d4b988f2d33f2005c02b941124f963c6be2986f08415d1e1b89746a67f14242918a8290b704b4175443d91a2216c93b4411b3de459a1f2c63b267e159c28f94f709320dc4a4d85830b0a10f420883e480035fbc0be800111b95e7e1ba85dcaf3b147ca7b4b3b96766972123c093012e155205ed381048e02f40b883e126bd5e6e321801eadfb33e428e96e9af3e5e74bcd56a1897a48a2b4ec56b16e1587666b96e8ab0f195cb4e5565ab0e66ac5ea54578b82191431798f11d954e0e32c93f8a61309c4c58519d872a0e0c8c9513b890a467207fc0ff054d3c7e13a8f1e9e5b5cc40279800967b2cf431f8b7e8bcf15bca2b43d3aaca4c24ad995b12aca4c2436782e505d6647cae285e722864b6c299961d0dae208c3e3913b065a0ce419d93a331a215fc1e985732df63cb409d43d3a68e5d6c9c183c907a6577a9c1cb0d024a0dac2698ecd270544ee18f97431e5b0e6cb7e45e7aaca1b3c7968da32aca194c2f385ea9ebb18dc79f45e7aaca3cb417582e52612647c092865306d6014cb39913b295e5d0c353826f063e0cb419d98ab22c24e8c8cc88230cae1f1c34094490dee134c2f38d1e9e5b0bac32993092f764ab4cfb8271295d00de7ae8f2d006e370ab2ed6a1063d44ee02997432276615aab2da0d2ac956cecc4903eaacb5974c8f95ad05ca0bacc1295652b65571697095c4aacb014cab2974322755976b2e82eb027204c4d3199a0b26b64b4aa69934acbb0bac413965d33ed699699991aab4c7209c8d55a618a3208ea069c0d30a3a1a546f25a5f8c7618f45db4b3b8c7618f459d55278a16549ad2ecb430c7e2e12d2dc665291a) (ReplayFast.packedGroup 6 0x43ae2c190eb272543a695290e9272565de66a856b1991048e18d8122b2db02dc00b804d220d657ec6884669c7f18fc71f59518d762422c25d84b26a2178a9e1d3c3109553be2c18ce0923363447e049078d5a174ca1f8919107e241c2da94eeb18b63145d88b9516fa18d42da8373107d64d6c2798c527c22ec2c79ca7b00e63352b9bc5cd2e6d63165b6832915615cdeb9b9a1aa9fb1b2ca7e58c3942a2ac4a938b9eb113101c963569f8d5a5a7ac33c275243a5104196884d22b1613e2b48ab0b0732454987836b080e2562b50c24d2d410ba617482e72f5e08a417249378aba24dabf1c9a921d2549a084c0ad02114b765cb890885d35f94bf182e93006465e96e9125232e0c4406c814cafcb0b941738133025a467c96e525d8b624972b5ec5af2d7a169abf1d8252f5f5f8cb2197af25b95f8e188830f2fc621a2bcaca0706ea2822bc8c029002e62c4295577f8cb21bbc3809607a42a581a9d8c86927615dde4448ca4aecb1a1421357598a6222c48224f339e661c0aae9c579026a574cb7c5747882a5e3ab91c13507265be2b6dc5671a355b4e2ae8a7cad431b24353979486d319648c6412f80ae04d409788d706d152de356856b01a9490e921892aa2c721fc8b18399026a13ba8dad1b5074613aa280c4b10a0252dab3ed67d2915427602697b09b0b42746c28468ad1f0dac10f9a08ac4315c4ac14f27896e3c9ab02c57733d63e42ac1c4bd2b0556e64f28563141955d6a1d801eaae31594c1c553d8ad25b6aa7ed47b022e4b72889c56522253e5e7cb90f72f7953ce32199f2a4833784317848b248152f633e8466a95b025404882a28bf319242fc91eea93717e4ab14745825a548a24ec7450939520e06c80db0ce11e66c6187989ee709947b9857b017e1b3ca418f3b0cfa19dcbac89a732a1520e1328f73017e1b3c9878419012e65427b9c265017e520c2e986cf0c8e437c33b831928be0b9c0998f72a90702fc32382650d9e174ca2f93492b223dcc3349952a877191ca7e943b12a551c6323841906fe5e3aa1dc647070a1064bc75427b1125e3a9a4c57b01624d229a1c57b01624d0a9fcc17906454ed620c802ea43f0fcc7ff51138aba325a708d21f0d4e3842032c0652091129e2539112a5d704d486652c3a026237294fc9a724ba09ec017521f88364b0a854c64724ba18a4b549a449c2315ec20d8f1d2a7a65248544abd8d9e148cbf2495392a6464a476c6592c0d113631e9a2c86db0d3c9da8f6a84cb02fc132836d0c8e487413a885726624feccd58669235205c4226862c86db0db405f86cf0ba668fc18c972a8d8b40142f78f9c86db02fc132857308365914ab186c5094a165c13280bf0c8e431c2b9841b08ce02641b586b30da620848328851018e23b49d08265017e078435986d310561fb441187c72e8a2af41b6994125d52af613280bf0d9e0784ba2863d17965e4426584af157a0b5a476c6b30da6208c3aa87f52806487c9fc8ab3253e482a362c0bf04ca15ccb228597017e099420d95630d661b4c41187f51c221b1447699430e5e6502362ce11017e099435986d3104241949d08e11017e099420d95630d661b4c4148805178e2f4c59b86c517994c26a5482ea91db106cab186d310461fd431e88ed0c7a4c243978c8126422b9a984ce85153d384605f82650836174cab186b30da6208c3e387f50ae6500c90f93f917822acc5da9979261207dc5dc968f295a15fc70853f98d661b4c416879310461fd431e93f90e5e45c40fb8ad4a7f33a1454e521f985a2ecc3978b4890af09d442b9801063a4fec90f53a1a7c6672c78b533184ea654a984c577017e4c1425e81e105ae1734470c8e112cd491e2bf8852a18305b4b6950bf81660a9a831c573260a165a7baca8b2a4e3502742c569257533f620394d092c35c0cac393308b2f106cbe2921d0d4e25820f0c41b0c8e12f41c592372da607842cb4abd8d4e17342e795b912c20e3c8fc486f8ad253ca2d1c55d0ad22afa16bcf1d24ea195cb0242658b4602fc069821f0d664584410906504ca2c7483a426581a602fc2d1886f2332195c74286ef22c220a43b580d30ba633f405f85a310de46649d1847d04fe087c2c48abd1e522d7c49789331846323c120866104c60b5c1324f2983ee614a55ed3a30b121dcc8b088210f0220a43b5919908fa034c10f8acd114e2a8c5828add209609043308fd12bde0b4c17a81130f3d168e2e980d3043e33f4cc98abd082264dc2d194d6957b174c55e8cfd99fa02fc069821f1e5133f667e80d3043e18eca4380bf0ace1044ca0948d1bae5efcd2d4cfd817e034c10f8cfd1e531acc07186d31042419458e4cfd8c76034c10f9449248e104265ac585162d2c76324921d04ea55d2580c5230b5d2bbe1b99a6090df08bc196886e957b664c31e99b934be2ae4197972303e25ba2478c27524fa63c472a802b030d1ebe173972b129d1c064dd984f0fe5034e1e980d30d723234581832903ee4584c298823065a1d5417598c5063d1ae61e980d30d721c04a6c92ba8e030f4c06986b90de2633c41382eb348e1acc09280bf0da6208c41087c7226a41943d7832916322caccaf92a72a9a4cccbdd8b210e022ca23d7c6b30da620848328823226a1f1c05f82eb024a209c6518cb532da4a9caa693332f7632ac6598701b0ce495235cc6370c7e))) (q (ReplayFast.packedGroup 6 0x2f1419585690836558c63985b30c7a135441f836b06e651bc863489f9252165a43dc38d03f1213eb94952e8f2b35bcc0e8d6889c3170447944db89fe16142b284b1291645ac422884b0f8e1fb44d692f488771ab431f87f50ee21fbc98d843b051d13561128b5a856316cc2f94005800a0ac426a825b1ba613d46cf44d59b9213d46ce42b18562098412f8ec482c73654bc984d527e2058c6cd44d5af2661546c54449910e410a002cc7909ea3b1c0028da0873f36ec6f94191863204f422481910b7e213c175419188920c640c8813d0f2a0bacba986c7073e01548b18237233e085426a439fadf21a9c4274191863204f4363839f0dba138442786a70b7e17243ca819100aa0e8cc91874e83230c641cf8449027a1b74270884f0f2a172435386c709da1be40c8988b329506462248319027a138442786a70b7e1e5427686f90e7e015c2e38205010204f418c950f1d56181c33584db032226fc0a8858f1b06573481244db9d5654f410280811dc23ae475d84db27de66ac7c8484f8d8e1aa426a95bd1d5603741e247958a560e7a38ac3dd31160f8a311c2d11999138622482ea89ab1aa47f095408893209c1718319027a1b1c1cf852b266604e4b40439f863246b409e4195aae6410a09ec82706321c1c0ca962f0a5604f418c8195292e053c1cf8081089204f40ca82e319965524b6e4195827a0c64383814f032a1b6c27084d530224dfa26ad7ff09b613544df8e633302061c9c4909f0d5200ac2e8981910f5135638384d511c61104bd19a3e89ab1c1c37c84d522fe1a0434586a932a6188c9af820c89c314ac0ca44dba1ee511c0649952832b3ae409e82e301020c640a781952ffe498c27093512dc6136ccd7880c89c304f4171819524c60c64bff8eb9010213ac26d83dd137e660226dc2050102577c2c788c713da28bc8168a40832b3ae409e82e30102053c18c84db26a20e7cadb820508ae1e54406819489b73ae409e82e3010208143ca8449032b27b452a8a2f1482295c197889e827b0654916871505d604f418c884f0db6065438381390262138426c84db0d525ffc47189bf04362bccb2a923695e71a14a15413d8632213c36d813d029e0baccda98070321213e175884f032a0c64383814f2ffe26fc57984e52312238c220965527ba6762579c84f2bd60f8c09e484f827a20be1ee93511019065609e8319029e0654a4b8715073e14ac224471da6c220ba0cac19505d50b761208ac2832b04f40a7934730165d6c1e4819484334d1c1f141958a560f8a09ec13d05d503fe32780fe827b065418c8707027a238c0a796d1268e0864a4b99830aea06d4665852b0b1e577c14f884f05b908669a38125032a4e5c10c8b7116962d749e08b72843314ac6659168832b0bac18c8707027a238c2b895df0b1e15e410299230c9e4d1c09c94af04a23da4bb88f891c2a09747d8413d827a0baa0accd8f02ca05646d2413d827a053c18c8195292e65fa0cac13d029e0c64c0584e52ffe46247848255032a2ddc5508a0516962d745b786ad065e3cfa0cad1c91bea39d48109475032904f61758319027a1b6c0a78219245a14aa10cd347040a14acbff84d909c23c24ab3821927de37d473a9021032b19f438e413d85d604f491687150632525c0a787072da20b74665819503fe39d4946906e85bb2dc45028b4b16e6380409f85051de1065612882dc827b0bac0a783192da24d1c09e8195272e09546658cc12cb22ddc31e93ee832b5ffc2328f0915e6163caef820527de06547b453ef96ee2a845a58b5d2ee21ab4c39516380aa08a48b186dd0db63cec9f75163b30659b48b18f3b0db246fa993c5792a6d4aa680f815902ca36ba14fc25100120a7a85bc01733593a7e34284209d230c7415e995293d327942b68a0892db13ac27786a50dee1b7a07fc07b01fe020a224ce9f07b906568ea89eb044a3a420a7c319089247243258707032a463ca4b92ad256e163c2bc852b2b3642dc66586df255e053c92586a3003e5dd4787866712da0194c8a496d905e43543de4195863211240ca86db255214acba682ea832b0c64383864b2e3a11249a886df255e1a94351823105c64adcbd8976b2eea0654bba864b2e3a4d448e481e3040a1e544f4896d08ae5734406991693d3472410287953346332c9a893272ec23c3c32b99a5101a4114a2a89e90b0a282acd2ca551436294c52b86af0c7e21024f4c067334a27a20cac23123920e5c9319327040a078c0ca9455101a577c463991793d62812463c8c700c927ae50d8a2f1d322902463d793118d0656102819513d6645c29098e18a0e282a4f5c20500ce360c4f389e913d6573474c4195840a0652bd8c64b256e1c1c95782312ef6115cce552a989c614aa0cacf9115422814bb881949f23019c6c189ec8ecf673c0c394fa889311243b3852b25511126c70929b06324aa436e961105d608d432592b72766170cbbd97b1089214ac7c899cb9d76471e06491c6aef7517472b87bca5530c6438392a89ee3404c2754c799ba63dc23cacd9518f25e4cbbd81f10f2966964fc9a1f13e566765a4813f16c53a367468dc102ae3af2b7fc1f32dfd666e04a8e8713c5434e2b690d2af5f1b2417397af045a0b92cccc1f72ca50ba636482e905ce04c48cb82e4843b09c410e598ba0fe0a9acbcd2e12c860c7265ac5831969) (q (ReplayFast.packedGroup 6 0x14c482348ed865a33a4b3d8cee8c1b13c435e8da10da6208c3fa860d19d233bc8c5821f05ca0bac52e93470a222de429895c52cb1183627886bd1b421b4c41587ed10461f6c7b386590ee60cb437e831f02da54648ba966919ca49dc57c44f191da0cb42788cdb13aa3364306895b05ca0b9c10f805114ae0c8c72a811915e2337432188d733e637849df865723320ba466f4af18cb218d43804a5791da0cb44ea8cd90c1a13c4ae18cdb04d65cac0308cdc91db13c466d89d519b21834172831d043e09acb9588ed19b92756306937117ba295c4ea869115e1295e52b8c7b16e613c466d958b0f1a55ac4128d8895e32dcc63d8bdd05a218342788cdb186e4efc120928f1f192756278860d05ca08b4cbc8a5716e6336cc4c89d5186d295e63d860d09e20cb41978c37063a4b84c4c460d98f613c4ae18b7303220c5c66f8a570da620b43c9860d07a608c45ee82d11fba07e4578460d89e2570c0c8831719be1b4c4109065104644d43fa8b7319b633643978bdd0c1a4b2c196921d063a598466e460d89e2336cae18191062e337c36988230fea2dcc66c872f17ba195c32c860d19b936ee18b81909b13519466f4603ab8a6142278c60319b213c432b866519ba333466f86b323321b4c1968823226a59ea666c6c72ad61b82301c6030d962dcc63d963d17ba0b44ab58cdf07a6087c8b98239264a263a301d63d09e21994ad8866d1d7513c62788da519be3bac05f44f18c0655ac66f8dbb09e117e618b85c70d960b9cc3585f92b460144cff460399ba1b2c63d8b7312b655ac66f91610d66208c41687f50f2636ec66c86351fde462c5ee821f05d603fc1728a571b120bfcc7d860315ae2bc2301c8730d9649dc66692652fde42943014dbb8d9631ec5b985bf2c7a0f4c3028bdd043e08e4a8a4da58d8e1b8638381910dc136264ad86052d4e49947ee8af089e32dcc66f8cd922c2208c3fa88290ed613c45ee860dabf231ec98c8af106525b5c52b44f1ae2a08943978cdd19b6190c365860d18f608e4b19425989e213dc78241498c9605249ed8259084e1084b0882fd01ba032c245945726f205c23afc8b12d26368a12cc259063e151c48d864b27b6025ca16902e873b36246e342598c96025c81f85eb04b20e74d3242598c9640fc9ed85c50bd63f342f5839523f106063aa90d68293192c6e4961105fa11fc3af8da5012e374c0c082590d9637cc9258149022e5bec37b82e32a1a0c320a4c6a50b8212ac3258dbb029267126f9c64b2ebe372212cc2fd012e170412c4181812e11fc3258dc90b820bf4b08875f0302096695e86a88303374c255864b1b921704b0882fd08fe1d7c6d286a504b208b41f4871b08fe1d7c04b924b063e0604c5597750e0e1b3212cd129042209649258ff9291a1bdcce195849ba7192c6e482fd045a192c6e485c12c220bf423f875f2ec236946df818524953726a1596eb2a5536eec55827933e5369623f96110ebe153418f4da199e2196467947c1885a5b2c1a987c09b3f04046ced08b106662da6cdc6f52fe536560fd8c7e9b1f07cc8424d8b83ee2f426b7c3272995330666080bf0d963336660801f026e0bac10f930704524c9cbdd901306d60a0c27e86a90b6233326b4c82724a9333683986d69997024404b84669983523413d85c72e9e330436586a904ea0164c6e4cc1a91a09447b996b72fb2696a63cc0550722375a0a7d7f90d96696a066c63d20e101661098059019a193425293491bae23cc2e091b0819b03346eb8051009a4a4c023805500b2025400f96a9029e58bcb7c85792cbe1a94c0b93612ff2527c0ea8929b1560ffa0a7c0cd1bae0144026929300b2007cb54801b0c86011c02a809512521c1c0a7956315e662ac0ba8763063d2bceb0f83fe925303344948dd7008e015402c936115e612ac296840495e70254850994c9253007c32196a9019a375c028804d2526015400d8059012a597c0db814f02ea558cc55961f2961033602c8213012a007cb08838312524ad425584a32d524674c5590a1019926b60ae815f1b8d24a602c801f2c22084c04a919d003e01643258095042658441c1831b1252199c4d686f70d1643f47c7887d036d26b6b0897c721c124a634081710dee43f4bd581ba8c2b12cc7a5405980b2007a219c3dd23b20f8a09ed8171bad016602c813d086612a42bd864d042602540fc8dd7317a43dc02a80510882625423481bd0cee189c0ea90a88867193410991b126923b446eb4059842618548d880590cd20ae40b84059842618548d884330dee04f40fc8dd73206014401890f72472062486a929302e237f402c853130fd185621986f7027a07e46eb871d320510ce09e8189003e58bccac96112c9262f487b803100a24a4c0a78058868b10cc1a2833f1e9910ce79c83411f95053e3218625340d01660408533278e584487b956325c239dc8118e13207a3ebc700805901c2097c2198fdb014218541068e7511561c8c11f90ad23423d9209ec707027a192c86f801f23be170493f94c32562558c0a795da827b04f41068707003e437c3219628827b375c02890db04a2032490c972b2f0604f2463c509280d227e31a86ad2b4e4f84409836b043e201ca0644d59252106cab18c731c222b642b4889f178a0cac4bf8c710b6618f426a88c7107e31641b584bd12cd231e7088ad9113e) (ReplayFast.packedGroup 6 0x5afa386cb0d115e213a1cdcb0d2892156cadb973f115e45844109065107e4fb43869961131e16fc40c839b109f1314914483faf721704bde82731f9e0e6c262470da892156cadb973f22c2208c89a86ed0b6e196490b919881ff1b24a3b40fb9b1e6612072c57b2e9640d2066c1f706521e4c3ae834f28524f3204dccbb019a2cc40fb80e5013603ec1188baf10d2358c38686371a364b6c67880ff152e6134299820500e6370a386c0fb01ca4a6c0928cbb019a2cc404d8d390d5e11b61949445249a05ca072cd5f019a2cc404d8d390ada32ec194870d1a3611b46b180e5299e33c2072ccbb019a2cc404d8d390d5e15b43868d1b08da358c31a8329288a0cb418f85b501ca0dac1c7883f043e5d0c175470d99760334598809b1a7215b435783290c765114379832d0eba0c7c0b68f8d22a5039665d80cd1662026c69c856d0d5e03ec19480e508da358c31a9445103a0cb43ec831f02da405cac98d5888db03ec32a809b1a7203345988cbb13ba09d42cb8d59288249f43f18eaa81cb03ec32a80cd166232ec4ee86f7094a11847e08407015a03946b18597243a10546ac98930b0640b463940e599760334598809b1a7215b435780fb065218d48bb86f304d6510204dc09b1abe1ab4072409b81363cf407d40e59abe03ec04d8cbb019a2cc419489dd03ee039431a8d630b2e48746ac832d06921e248328fb081cb32ec0668b3103ee15a407d809b0caa10ac13f832913ae1fbc37994450f161d74196833106660d3c18f921d02da358ca209153241616d4135803b01ca261c32d80a2813703ec13f8cbb019a2cc419489d71a3650140fb864f0e1a213c6af863b0de651143ae832d06620ccc18f921d02da51046b1920b04d6026c8bb92e908da1bf42d5484f81f608c43868cbb019a2cc4a028d1b01f60ca4b98995b1ac633c431b849928fe2a5a386ccbb019a2cc40fb80fb0d5a357c1188927175e03fc54b820519e201cc6b240fb983a37f468d863f109e357c65d8baf05a20334598832901f6358c2e08951019a2cc465d82d12d2633c424c8de70e1937f660e884f1abe2ebc0668b31197603ec6b185c112fe07dc4798d5922e233c42c187910fda59a46f3c521152d254669c8e190f1637f2427ccbb019a2cc4356863d109d14062bc81372a6d03362808951175e379c13a80cd00b20bf46af4de792a2379a066c6ad197609ac13a8c1d064e089416880cc9a9b3b44a2b961092a31404b6d855d1c223562461c2750c865fc481193191caa235ccd991e7118514064ee8d63003e3fe43788f911abe25446788de71f9a34e42808d4c9f9b09c4bf88137202614c41414de786460c740b6817d065a356434c8d4c92a3007c7f086f7204632ecd1b8d3912a20c8c0b6817d1ab2160c7e6901692a3007c7f086f713ba408cd1b8d391f22358c65d895105d6049454b81fb23e235324a8c2712d5227748119a371abe087c87b895102da05f40ba8d591e9a160c68d8de7138d254613896a913ba408cd1b8d39063e06f40dd812503b261347a68950a04705e4b2b97a110b53fe600f8d6313ba3fe468d96db0c6e408c69c86af103a1f648128d5f03f24cb47e295a51ab140966b18ff91a3618dcb6d90231a721abc38787c930563532811cd631ff2346c31b96db003e193c65d89dd1c0a357c356969f10261e2c3fc902322ee09acb8c81372d1e4c9a811c40708124bc46ac4ff9803e358c4ee9035016a357c7fc8d39204615746ac817d097a47a419182712485408e2da889e9ff3358c00f90351abe16d42b2889e9fc3007c3278d632c5e34e42b28cbb21be4ddc68d8d590b0612cc204853b1f9b1f6c3f4970d152d3f2e138827b003d3ec66a6858b1e653e46bf092009f1b049c54b4f89846240fa7b3c26f05453d3632a91152686548a796c18533e119d60f986748ec315743b04e059c0a07e278fd1451acd3bc60c288549d8f160c9e2958723193b165ee83229d5705b480b45818b02157441a93130fc207a482640fb983a18e43078cbb01f6357c356884f003e2cc2427cbaf05a20c9c0fb884e81f72ebc60e8cbb05a218e4307801f16623aac3c587550ee25d9c69c81f72e5203ec10f914305d6346cb88820533bd03ee59883270c72183c144828f04d602741918d1b02da611407d4eab803e2cc45d78c1d19760b446fecfdd152d210e32584a5071a210ccb698d69be74cc490e82cb2631374e02c948c9b93142c7934da1a7ae5c6a6c4c32f169507fe7d38fd504be382a002c00503fd33a62c294012915337e2419386858f0b1c17f995299bb135c1d24cdb83e615a42d74cd98a6a163a217c42f1cb531ee3238850986f58446eb4bdd80b240fa5b9c5312d2614b22a2c5450b1d295e0a290ac8ecf00ac016801f0ecd27562c1890892b749bc476c19121fd21a632985c12b7e09d49678f1f2f7a3cb233ac51721d1183611883d2859313c435e860d0cae0b2467886d32332208c89a88ec8593183432b84f10d7a19d41648b7d16f61b4c31a94a08ceb54e467642c98c1a195c27882c92a7233ccb038af0859318349af9483258a195c27886bd043e020c175886912b633cc31a89d50cea61b416484912699275612e9311109320044029135109255324adc6d327b220a4b11880504ba67b233ad4831bea19d433d867923021244175886930d9183630684f130ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15ccca482c710a61934b2a8ef710a137a6014993e9b6b0b1c2b9930512fe0e346da9267327e441a6dac573260a0b1c4bf8ef12165357ec3d89c5103a5c9483287ff2a9a3582185d60b06152ffe2a7989a856b19341638bff056934ce42a83a494af1934254947314ad2ffe4298ef7313e02dc5ff8c098836104c20b8e0323c60c7a5ffc573329259540a242b5856a013e2b9804e856b36d415a44e39abe2db215ad0e306d60b1c4298707126e087c02a8dd7063a0cb4c3d823909c62ffc15a8d333442650ca724bffa9f21b5c41187f517fe633c5608bd11b164d525ffd18b0bb22b146048bff0d2a16148694d33856a08e46b792bb2a521acccc894ed319d0ad6a708d330c7218f415a8d4689c75cbc4e29a0509c635bc6af49378ae650b41638853126e0baa6dac573285a4c1442a48d19fa63e9477d8f57200a37a47034325b1260c9241fc21304f920c632684a529524274234454ba94e5acc98840a78c9a15cc20d9645306636d48e8862d1e5a060c3538669238263442a880a714ad138e65e8cb729ce569a13ec27d2aa244b2163c8310ae64c147c582c709c602d4059883f0a9633c2271c8d1106215cc9828f8b016620fc0c280b5058e152c05690632b6e1934250909b091a3adc14e91071d220bac92a88332e866284271880d05913ade1638491094205c2468c8310ae64c147c582c7329202b413782931d6e687241fd1f72e261312418c64d0ae61bec20982c7012e20c484a81e72f0d20c64188417058e153404b864d107e42d4b58483f854e5b540598271005d20c61638417082600a400b91e323f10b1e2b98247058e234441842c78ae650b41238eef0aaa154435384c31f1602cc8fd802f063620fc14e96df058e0b9241fc5730aaa154426182471f1602cc326942d107e1bea7c5c573329219340a294bd1ece6342418c573285a193420984172b2620c40c19095107e08bc85f483fa3f600bc18d82292da920c62b98417285a193419185531b7e09c435286a7005e08bc05982eb054e615c41f44d589aa31aa3ebc6bd0b0a12c427f86af284621844188835231a45440e380f10fae11cc15b978b09f522ee06d80cb01ba034445d90588d834f0ca8840998ae61594863841b06d6119c2658099095e430490543b58d820ed4b4b423383fa594c079834e84571704be2822b04665cd420f802e85af131416b47398b7e178c8fa87388f7b1ef43b2864b276652c41b18af29e7b01541d185272f112ebe03e8bae9d57408473a90969bfb1a9c2ef84ec832f12cc0cb45f18d6a52242f84de791ae671a106c20d1d21374698297c09b8768ac7cd4d9387d61ce26c7c6571aff0cb48cc4d659cea408408390971d21358e19382d1051f0cbc9c741998a2e2dc2070c63d104620a441687f50ee210ec3b5879326360a3c1349171007206640704d5f803e51145584d59a4524d6a69ccfdf1c2e09847c54671819e0344b9986709a372a6469d812716650afe06482bf232133c6c48858e997714d42144c73802e49f405b4c1d88de10dc1e887288b2714d42c94baf8f7a421c81f487f90fe285a598c13b00a20b92070c07701c2474a586d9b113d92a5e80c9042926f014c09d479baab229f227ac3db09ea1e6c03b484f8366479a394c0e70e5202821cdd2c92b6908e611c839b04fe007c427893705de0e6c13f82390ab6214c54b95971ee656dcabf4a978472213c4ebd4971da124de49b8239109e0e6c13f8853298124de49b8239109e0e6c13f8852926f55ac49b957f22c220b43c988230ee2444c427839b04fe08e437686f105a2562c196801f063a3b44135955b2b2d213eb289963109e55741cd82d12b3208e48b0882d0f2649e4b87484f8736658c2ad884f044a117cbf6484f87365944cb1959904721bb4427862304d64a82457c6c9062e0b941738051115e465a4c3c17d24ee0c8c196826b0c452546a49918a873708e41cd8951130e557421e9598930f0e6c4a889d7152e3dcc4c34a9792a208e42ad89dd904e02d4b2b97f113ba548c1148fcb1afd277625084a9312665324ebc239255a651c4eb8239255a565c378817d24ee58e419681e930a5275e2b28d34930f55fcb5a823892a308e4ae78853346524761c78006915f0c5c92a96a12f81214e708801e909f49e411c470d845608ccd29439b8ab61c1cba5823921be68ca11cc2390e1a5cf4132839b2e7d1c3611c9449161a0e6cb9f897f017d0e6e6e89448847351242ad95b72e7e1acc8b0882120ca0e6c2bf8703065a208c3b882392ae21bb4378831d04d61c34b9e97851f865d12386c39b161a51242ad95b72e7e1acc8b0882120ca15fc381832d063e152c4bf959527da529ccb0439b961a51242ad95b72e7e1acc1cd93ed285a08e4ab894490ab656dcb9f88af2f0a3fbc42a973c87372c34a24855b009f193420d927510a61a9c26186fb236e247433b846708c209ec02791f884732c34a2488af0b2e0e6cb9e93ed0b6a51242ad95b72e7e193437686b324924afc10f836b04721c3405982a7107f19f47e0423987365cf458694490ab656dcb9f9161104241944148805104644d42da86ed043a65849888659107e08e4cb486168e1b512458688af0ab656dcb9f91611042419441191350d66131441f99610e1a17246c9884f0afe1c0c19691f8909f2c342ad96fb05d520fe2ad86ed28b2) (q (ReplayFast.packedGroup 6 0xc0475148e19dbe378c0ab8e9a917b04dcb9d4855ab160c9c753878a90a3296c1128a1a90634d3ca2a46b98d92486a033c32b00cd038641182d101c252e2336c7070c861994bc196f50d051716383838d27ae12943de43d59eae3d441ea8dc68b4b12341ff45818b4a574226bc16d24f90c962938325150a224427e84d70b8a15e4c9481371526015c99386ad151a28ac31e8581064e29422e2c3250a4e17143368a2b0c7a18e454984a9153119b62e286330a4e0c944fe84d7150a161427e8927152618ec31a8a6f1532469425290c5080e2a3452884b703ee4b4a2e2c3250a4e27f4542858509fa19b449385c48cdb0c9429389fd150a161444884fd0cda04e42e2ca930d5a171209cc1310272689ccad466d8a4e0c944fe8a2b0656674426b8a850b0a015c546858f17021ab4549969332b612a4267836728c6012c10b8e6e89af149c1928a850b0a13f41c5839114de2a4c31d86ad09ae27f42e2d6c914a1135e26f84d70a9b408cd1b44d7a1fe48b41c884d7072601643a786a3063a50e42a644f588561ae2192c66d09ea209c30696930b8a1a8c254864b235e0e44af4995b064a1bdcc428dfc864b192c3de950d04fa128c255989330520c9227ac4f514fe13f436b88310ee60cb493b98c1150d20c636b882b0fda659c8ea937c8cdb13d427e80bf0dae12a44108a7f14725b0c525454d8a4e4bfa27ac4f50a9a469420384fd0dae20ac3f6882500065734a68866c89eb1534252838b09ea245400f454d89ea13f436b88230fea1534660922d0d66087c8c58a6d2d322a522a6c6d710461fd4069821f231629b44fd863b2602293a27ac64309fa1b5c41587ed10461f6c27a8577234a129466581e1080e573438b832d287648742a690550cdb2924b3489f48a9b27ccb6996a3144113d632184fd0dae13d466088230ba613f42a685670c765a7c2f28a810c1348bca4345e590561fb43b9937d254e0cb41a09277149115365328a430ee60cb490e92772dd22874aab89a289eb1acc41090651046174c069821f0a9a5ba4cd184f48a9b1acc90e8275065a1dccc1a80e314c913d6b43969f13dd12a61c8961088275c1c4cb8d7a8593401c7768df71cbe401427a9010858f196411e96b327c50b0609381f128d90ad652c8a5f0812294a10bda2515310516b2685e481f3520c34140b7a8aa1a02042c6bb271d01fe2e185e880cf15bc31f870e809f37dc1ed9004809729bcb7389fc801f0b448be4003801e000c16390e310a615cc982804b00ce5ecc20d84171bd200bc027902f3271013e38380bf138a61ec03f8fc1009e12a454b407f817e5cbc3488711016e032407c8ebb0109013e383987b047202fcb9789c50fde1e2c3488fc1094a12a433f807f010a087c0a2804e810b02fc6fa808516b60cbc5b64145843e0b8c7e498c5175902166fa84e280cf012c0078003058e438c4298573260a1c1c00c8145042e259cce789391f82246433f908900ce0144a2f4067927261ec11c80bf2e5e27143f7878b0d220bac10f8047009f013cc9a93e100ce2cca027cc19196e31c4d1193288097003c00182c721c6214c2b99305314a013c00c814512ce53ec10b80850a9a012a10bc01710a9012e383804b009a3f0448c84a50cee537c1618533278e58aa025c2050e0e0bac02580451f822464252867f29be0b0429993c71bea5dc47b241458032003c00182c710a615cc982864d345e021420d854f29f5021600d864d08c211a4418804b05d5013e0078003058e438c4298573260a5ecc20d84171bd200bc5ff82c721c615cc982885300065ecc20d8de9082e00bc007804f272e54b410a921928720c72007c003058e214c2b993050c9a12f402b89671bd2021400797bf314a4954b028413082e604cc42804f31a224648bd8170810b0b1c2b99305000612f44b38de910a9003e8718573260a000c25e89670e0e02fc88c84fd00ae04941638853138a517c859816d001e358435695ca801f517c10f80bf10a65cbc042800f29ce4f82007c0bf2e5e5efca2f821f1bae64d49f0918b063a685c3fe832d001d02165968cb718e222f42c28d4880070b1c8718573260a1c1c00184bd072e0e141cc838b11c237a4042925528be1a446eb8ebb063a0374abe40858ae6438c982800307320e1416384bd072e0e2c47087072442051491b84132dd6604c0b88085042e0b2413bc5311019085ea2f8dd71d210516001838b072e438c3838573260a0e641c282c7097a23846f4802f18123dbc0a286770cfe01f4c68827729be0c6405f86911f923a1c5d8404f84ee537a001d89f058e214c2b993050006106c053804f329209e4c688ef718f5000e6da8e03005a0e9425280030d4e172c10a8145181224da0a2c2c710a615cc32688510aa24d7c52b40039b6a380c01683a5094a0ad41d5836b058e214c3268573042e608c00181452c762142001c36b056a36d4701802d074a085cc5282c71812104c25283ab0ae64c14c098171126e42cc6eb854f063a537ca1c91bb1f1e5eb40014217a1c61c1cc3d83ab04720b1c4298573017e5cbc4e2881d0ffe085c2038c090c12357c04d46098d2202fc30386090cae19b43528ebb32a6154c175826b02da049430c95ca842f129416388530c9a15cc0a2885101f20324065817132a6604c10b86091dee48d2701c2c71bd215cc9828cd72c3a) (ReplayFast.packedGroup 6 0x1f1c91943fb94160fec04c90bd0b0a169c3638a1101fe2dec3e78a128b4f026407f910487f7026485e98e107bd02666ee8a150dae026441143ab8006283204cc099142a1aac43283d30c1a08b411a89ff20261eec4f28f9f25c6281c5098397117a1cfa04cca15013262a450a83d3140e0eac30689fe8757285436b88230d56219413f8f9f13ca07e402c93f91409026650a98a90dae20ac3f688230f8e1d54328823914121aac1d581f913ca18344ff8a032ee263d497192a5092a284c04c8a0c8757282c50a8ddd10c6217c1e783ab04720fec21593d7142210de35b86d110561fb49be95390b0a0724330865f1df2169a1fdca1507561adc6ee83fb06d6496c5bc43fb942a0f4c50383ab0a5a1adc6ee86d110461f1c5bc898f2766170c827807b008e39dc8458437095641021d5c3250722119450693e52a3a12541d583fa96f7192c38380ff0dbe1a8ca5385e3108a212c1b587c70fda2de4b49901b07be281c28394f696f3282411c84b11d6124c62e099008d731ae466682e9862e0ba246dc64b131e364c6d24739969207dc54e46e1840a5dc41ea40ff8dc2263c36385bf31c61b844c7836b0b0a192c27e87070472435c3e387db274a1ce407f8da48e73236c4c795b100aa1c1c2df86c70c9617146fc83eb07e61ce438f98bb12d62e4a370d56b16f2149c0c886e10d4624c49d94b798d7a161432584fd0e0e08e486b87c716f226a49d2812506d64a6c17596112ef620fc24a946b2cf12de627e8b4f16c20cbc48481fb14112dde2b092fc90631994418422bae6608aa5bac6bf1ac5039e073929496e30d6c66e48c78d6e231a14fcea5053d13462b584d0819f033cce34b6f8af268da5aed74f29e511162b784448bcf18fc2f34b4b8a42585259cc55f23ad1c7e2e598228cdf19bc38f497992f208e257ac5c9312d063e2af818e8003209c00040d58d5a035228cc5191bd52a86b319a54952f1704d084247848e5872222c63f0889296e19499e6940b08d4d1349a78ad64f7a00ec64d00392596413994c807b00f460e496385f21a7c901495f8a2e5fdc1ba95f4919b0cbc23b888903d23edcbb847cfaed641121efc19916ba257c1ef87070f9e0cb46c48c7b21b64e2c47147cf87be55ac0cc8193119a2dbc31d896316ba257c1ef8b4b0d7e1f3c5bd864308ba463c59c8b75064e4eba3e7cb4b07be257c4ad8b71119a2dbc3e7821f16ba06640c994531cca0c9c3f98b3920ca5ad4c8448cd87be1c1c86f895e8f9f257c1ef870721be06644af83df2b462d746c4819312c62dbc31d87cf119a2dec4d3918f0c9e2ce419392d912c9269e0cc819316de18ec4668b7b07be2d74ad18d891f5a53144b2cccd16f123361ef870712be568c5a586bf16ba36244b186430882463c2bc8b7516e24ebc87c832702da49f459c47cf92ca257a0ccc95f119a56cc5ae823116720c9c1ef895f12b62dc45028239033207ec383864b26ee1f3c5ba823b06d6584400f496392be0f7c357895b16e1257e5508b5d07be13c42c2902d2ad62d2a1efcb7d12be2dbc5ae83df16f618dc4b18aa1065215bc95d496387be2dec5be8963043e458441187f5231607e40c9496392be0f7c5bd8b7d07a6064c35992bf245a38021efcb5d12c62ce419383df12be2df410f83d303261acc5b7863b01a6459c4b2d22d2d39258e5be895f07be087ccfe80d287bf2df44af8b6f07be064c31d948716f25f445be8b5d07be064c4af8b6f0c76521c5bc85c716720c9c4b184110d9615ac2b086a916e212f45ba4963832609946e9945e87bf2df4306895f03f20f7a4afca0516fa2d740fd8523306220ac3f692a500062dd233ac63525550db67bc988e832731fc0c98ccf06da000c4af8ce10cea40c4676467586da000c6708193199e1c1c86f8af514b619a6093867486db19a45f0832706da064c8908f090fde1e2c5bb8bff22e1257e00194ee86db064c667856b0abe36d466141938cd22f8463f8327032630ec6048bff21f5064e63f866917c2064c6768b7714b60db4661895f18f62bd24afc2d1064e15bc04e81f11fba1e2c3aa910303450db60c997ff19d9064e3348be118fe0c9c4af896512c61acc8b08821105620b483287ed0f262a5c215800319c21574b8194ef2576195c3818193134e0cb4199836d03d207dc57a92eb12a52a5e359866917c231fc1938cc31e12159c8b3466998fe357c61d832f0cd22a5c67646699abe11743348cc30e0e357c61d832f0c9e33ac6ca8af5231e477c6708ccf081259948af93c49b2b19a4770974b1abe30ec1979a49205a44842b894ee8cd3357c61d8003292e2bd4a77902c88bb5d2c3838df3243a4cc4334845c9abf31fcab58ced1abe57e454b4d5f99d633b435986d3152e208c410882b065a1f6c83287ed063e05b46ca8d5f0de20d0460493fd0b51357e35986d3104a208c3558d5f2576330c2ae8db5800633826cacceb0dda3b840018ce129de14fc30897029abf5d24b3a8af524ee338263dc6c9062e5f92604c58509e12ffe6ca8a5a952f1dcc2784a9585221a0c89d868a94af095c7cd4a1d859a46a24fdd893243927163e387db032d17162e292da932f18dc9794967843e038a418c5c70e0e190cc5d88310d0524de397899704791eee3258e048a4b5f7c29287ba92330e5c2bb901331f10b6616c8f66845708ac43443019b06))) (q (ReplayFast.packedGroup 6 0xc07281c10c6a4a4415a86ab0c1e2894070876707a641ec11682351232287a110c221038103960e086370c6a183c367801f01ca29a443c81f90f76166c531916114ce160c88e40e58c1e007c0e086350006039419bca870b0645849ec882505ab1844a6842218c6e18d4445860d14d1070694883370fea0b540e0918b043e470c2da85d506d60884280823884434a4435587ef226a0cdc3fa86b305aa070495585b50baa458411083530a2a0dd42f28a6486a7070494891350c1e0cdc8b0882120ca02fcaa683530aea05f493b832d0676560c8ac8a7086a72a246608a728443183c19b9291226a1fd435982d503824aac8b088250a6a4a9c3cd94d083830cdc8b0882120ca4a443fa918b043e16d42ea8041226a4a5c35580d301320884175820507ca1fbc001894f04d647fc1a985f90b064a9c885910f09760cb418f93d5301a07047b78a4706520d0442c80111d8117e64fa832914910f962b483e485ab4a4430782b50d56007c16a43378c1e0cdc00f9291056a0cdc35582d5b3ca0b522cdd3a91f8a3a0c99643378b36183453485f90c1a4584412843d066e2a1a2fcc60d25221aac2cd8a690ace1fbc2fc89f68b371acc306859b13ee5a1c2fcc3291495166e306800323c2166c54343e58aba000c4fa42b58d564b8c31c827f0c1e007c15a82d5b3461fba15ac60f003e1aac2b3855d13de000c070c9f525c6288a053c229054d003e04c8a4101c22984053819303f218345868c2f143622c4359800e81c3026415a8a5f014e064c17e956b046230244f540a794820ad452f8875014e298416a80e114ba19b433285f881c30b5407080a714c20ad452f86430b660f9437783290bae27b43f9921d231e4194196985914b10f962d980a714c21c1c15a8a5f05aa238c2ad80e10ba6502c31d8a53292e564c5868a590b0643ec51783170f5d0b5607080a714c21c1c15a8a5f143620c4193863d14ba16ccb2d940a81c3087c0538a610ba60ad452f809910a2568c22e40a78ba60ad452f86cf01c2087c04c885105d60b9413a99fd348e0c64053949481c3458404c80e11436208483288230fea1acc15a8a5f243a2c7419685d701c61bbc1bb8a5324621bdc7b989dd1619038619380e0857f08c4ad142b585aa183c38383e50cae0afc32786b703261ab431a865914ba46b434084fd1482125493d89ed231e3cec8ef8a59056a185452a46b7857e0f9432c963d14b90afe1f2865705aa1c1c43a86b70326192ca2e86830cb22974a2a8e7520421b1c2df82be87cb290435c864f07ca064c2da82d50e0e1ea419489ed12b6437c8c78a5514a6296425985832af51ea635c82d50e0e238c2ad83e51482193c0c986350d5a4ba440e86f304d60c8ca20816d13da3a3c8c78a588d730f940c986b78d5a02645208a1b0c1e007c4f68b0d25c624021f2c2d501320f9450d8a4116ea55ac51743e5ac7a4ab452e86bb05aa206432587072a1a026452098db0c1e27b4586820506525e0406282cd152a51ac9c742d585aa298443a809922c2208c0fc87f5226a064c8f697150c6a16d4924836b1436087ca0685011eb10eae31a92ba85ab27b453082d514820ca48b086b3105a1e4c1d58b0d069d0eae520832905a2286c30681930c6a5a1a07fc5332089026635b83ab07ca285404c8a0f22c2209441182d50af603fc35688650aba1c3ca5c863513fe230c50946b787ca285407f8099141e69ac50343e587ca1c1c86f82d487cb280c07f8099141e281cb4f88452ad62804a888a0a85ab026450786ad13ca19444f482d507ca55ac500866d1406284cbb8863530e50f9616a865113d203fc04c8a0f142a4aec31e863513fe5f4450942d58ca227a450480ff0132283c50886b7142a1ad4a5b98a90132283c8b0882d0f2620ac3f680ff257618f44f28a0307ca5dc4c7a966924620d3c2c382d48d6f1944504809914160ba45008a03065e5dc49ab46518ca20f7c35b83e58132283c367916110561fb441487a910461ed43fa99a92ee20f9495283ab140d1ade04c8a150d722854500865114060f7c4f28ccd1416284419797710ad2161428399508ca3194435b8a15062e280c50089e50132283c356983b140e18ec1979a488d6f1adc367916110561fb45058ddd2ee24df2328c7cf0ca228523e7c325106d194635b83250ca11ade19289e50ade56e47368a068ca3458441186b301fe0264507886522ce52e431d89ff10fe281a2e1c77b09a704dcb3540ff81fe134c504832510ca170c4f28579245a04dccab879914061b5419389fe8b870ca450144d389921bc43778099141e134c50a85c32f2a45842d388228b87134c50a916100065a2c50644d39416280c26486f10dde026450784d32f2a169c3f488450a271bc42c284ff28f1134e19389ff0652279404c8865119a280436495a305d20c5cd2b82e681ff026450783df14060ca44f280ff12b628241b9832713fe1bc437785a7108a170c10f85dd0ff61f3426990db14025ad419796651419134e04c8a0f06e6049428984d28b87026450783df14060ca44f280ff12b628241b9832713fe1bc417595a333f60494b5a8a1328d212cc50645a78fea0fee98190d10bb903fe501832713fe0ca44f286f1142a10f48b08a0d254e282a04cc09907f603fc50543fb87f608e450480990c961c1c50586df096213fc35190d70bc6) (q (ReplayFast.packedGroup 6 0x650406992bb043e64b48c589f68ac713e48b0830f13de65042b180030f6127de60d84f5165d158e41187710a6a4a9cd1f86ed0ac609ac5618aad1f862ca24f7c4f922c2208483288230fb60c3c42987b12a8a162c32b93a3065a0c7418f92e102da61442a186a3080e5f7400f47b1905a1e4c4118771181e2e8c6a882d1064e562c112863d132113e68b084f90caa1ec421e80b523c227bc91d8d2a93df478411c92a68f6313e48b080030f622ca4c438d508f6313e400191611042419418786cf0f6248743d7830314051ec63d8863513be630459149df8d662b5a3d8cd57310e2cba27cd16110460c3c355882713be08a411784f90f622ca468989ef06525d246ae886f84ea3cb493e47b1861e45844ef821f10461fd43d8811b10dd27be6a8992b254d13e68b089df045e08a413f86cf104e10f427c8137202615e4274902316de14c227cc6cf298e4a9c6958d0d0a0613e24efc2eb01a6049409b843d298e4a9c9728d2a90df631c8c585dd1a320dac1ba93011a6e140459747b1b0424872187c30f10de08c43d882e9013521bead187b101350c3e5e9830f013645844118ca503c232cc1e98235045a1aac3b99539065a195c18f816d13be32b493b91f915ce57dc9718cb8861f0c5cbd795a321b6014409286c9062e467c187832d10de4dfcbbb8c9a90df568c86d80511bae0c8ca0986c9062e467c1899a3f035a4ec23d8c7b10b0a32923d8d3a3065a1ec493b8ae7309229323d8c31f02da32944ef8cac89f3026c60a843d1aa1135e13a8649243a49f441c862c8823104427c87b11ee6078426b8bc90a062f2a26bcf73017e099443792a309ae322a437c0bf04ca140c9518c9709af135c4ef47b188223dcc13286cf19124bfc4868c94826b15e409a956889f3644c132441184ca644c35986d304721044410906503c24f9c7b983fb176e54445f5441184723dcc05f826503c21acc3698823104220ac83287ed09f210446f98bb92a222fda27ccdf317d2144c5f544118c760dd42d343fb84ca0eb66f980be8487142436b882b0fda1614bce88210fa254e438b82b709f2231c87383ad0f6107864fb841104fe174c1219161104620b43c9843903c228c44f783fb2f96000c437903b2a3d0fee54f903b15d1078613f843907f627bc0f09a3f33a609ec87b88bd05d527be56e8aa32c6a27ba1fdc27f08721b3c2988a0701a62b745518aed13de087c1fd4a07904e15dc0019a3f04f665d445e83992bfd086e001821a84970b2c125424393ee16641214a039cfa3ccc1968602848718f44fb813705d6087ca43827f1982016473e824306392806b5498d093ef10444fb83271402518456f4a0193ee0c9ca9486d70472104413f8a01192a41ecaee890d10a63222500c4b932e21dca4ffc00316c927de35982390c7a459a4f6c57b0c8e5e3c23580b110e9104631e8411044a0cac10f92bb0312034c001886e88230cac31e8569082113d62cd9170887313d410f84390c7627b44fb832b34c527de4f6843909ea087c31d948704ca159c486841125a20c9cca086b322c21b2c071937f0d36592c57149ed89ea087c21c82650d9e18eca4389ed15861acc8b08567121a1b2c8b3882b25a21fb49bf85e5234e36dc2d449ed8c7613d410f856f08220ca48b0882b0fda2864a93999e887310acc6794d913da2b045e88d8b0d6627dc1a4832d22c20c7c411882b22ce05b43aa87ed2416633421c8b0093ef1e34412982d180927b631f842b13d75364c6792ba93d365ccbad909293cf13f4014801702623dc41c888b093cb1afc19790fb22a218ec4eccb0903ee324a4d6cafb188240b464249199d023a32466ca9130922caa461c02d0c92173c139886491174efcc6f47a9904e1ea4017487f999619f4a56487990624754cd3924890eb025c9da48658c5639fc317485f9f925cb41ef485996da07dc558485196da69245584831b3aa36623b3cdcd135a1d9a40cd739003d11362d9844c8f9f38347d4825f1fad1ea6109941121691e6ebfd80091a711e66128800905411d9e6d781671d851346bfb869b09a1170e02e96ee836f148428b8cd082a706dc0a981628a1b16cc4af44658a1659e208dc76709fa1b3cc3c811b267e1cf4c93860d146236dc31c97da82374cfc31a987909fa046c8b088230fea170a08dc6350ece4aec51885b50c6a1b3cc3c811b09fa0cac6db88272492087c06982eb13b25d0208dd879267e1e6c27e92f724c611941b5811b02321ea43cc86b3257e14341e98389205d1ea627e846507221cf427e846506d654d499f479b89fa1e6cc3c84fd097a1194736970906d61e64a9a850c8f37349428f8e6d0f33003c28884f08ecf08e427e86cf0a46159c2ae851f0a1213c45328e6d197d0e76102839d07bd1c4eb9593948d7304640d28b308c23149c6dd40218a160082002cdb3000a56ea2f2c5e50c211ade7928f3104b63ce230ac317243606421ced771073918464f381f7143117960fd81f31569117e02a883b1b76441490d83f31e7a08c411685df08be1be4345857d2c9e25aa2eac6f92965140698385008b370c9c31e87712eda59da1fdc2d100e607ec134871322e10f960bc88d70c8e0c7441c862a86a755ac3364337864a1e6215ad7150131088631d87f50ad60dd41fd41c1864a14c2070c1c10c6a088400180e10c1a0cda070c8270442) (ReplayFast.packedGroup 6 0x234194920d0eb21d7440381ae830302ec28186330c6e19cc453897312ea483427f8180851b092c0df894d12661c1c32786731276250405d88a10c6e193c0df87070ade023c2c284ff29760ea4b1e90d7129244d494b424b837e15ccadb41bf92aa02ec460920d0ea61f640df8987139106fe05d88c112aa48343ac88070eba15a4194808f011a000c4c581bf13a2192c12589e10c6e06ba125c98b0eb21ee43ba895501762304194808f0112023411585c1122218fc14693d30bcd06fe05d88c112aa4834001898b0eb615a419486ad0c7620d205dc0bb037e2444043824b13920d9e95097f104e21314ad7424b8176255444781fb011637244d941bf81762554045808f037e2724473888f05a23dec93895e4837f02ec4aa832701120234473888f05a256a43c58771051618fc001898a83730cbc0a9c08b011e3dec8af9664826b0cbc49040bb8b02022404680bb0d92436c18b8f55067604d4191877f1c9104d636483171eaa022c047831b06ce3c4a05dc58102a6007c043813502f217bc17382eb037202ec35186c70db21b6c0c890df037e472cc5e998d1bae011c82741bf863a654c9df80ce837315e44ad86110ef6655c63c838111ae055618e995327f6092a05dc5ef05d604d42c081b902a6007c31280bb273e0164ca940bb85d605e40f18087037e055449c88d707ca0c748e893bf01750f9613d90f724a658420aac08f0112023470e8e371c9a055418d886b065e39720dfc2eb010e0f943be81bf2cbe3a7c37c944c87cb05e4342902f127243dc4a983e527f63a7a312c5ef05d604d40bc858102a6007c04380891c3624e446e86250d0a131a312c08f011a016474b45ef826a05d42c081b902a6007c09281372bae1dfc0478089011a163c2f781fb1c5a38ec71b831b0c4a38c437e8e3c8bdf21ac1978626826b16040dc8153003e021c045808f01120c7c82183231cc60cb49df827b026a17bc092812d0266189c0fd8f0d1c4221d405d4627b37621acae68e9910c517be9d387630df21bdc49c8732826b007c191827b0af204dc87f81350c2257fa2c0c153003e021c45799c88373054c00f81b90b0267244a345818372245c04788710b0225020dcc153003e023c36483170372251c173926f10e2049449d851724b106e6043808b011e02242ba927702fa0cec19c8f131c4a0c8c20e907f04f6189c0dc896a86cf1b24043808b0112436c09683172b463894342902f21ed06d6047808d0c7206be30d868f0de5054ea4b89230f6606d40d781530ec60d9c2128e9f23521b249464367a1b64fea0a9c1af036a248c4ee908301121ecc90e8367084e10941b280cb09164d84a6189df2eca1b1c1d490570bde573417382eb21561b6c0a949df811202347288e4f0dfa392a4eec08b0112023467b891b04ea388a491c1af01121ecc047808d1c9a38a418d8e5d12464d840df8e3713ba151473749dd811e022437e8e73090a16847354923835e02240478e29011a393418d8e5d02ea06d404385951cde5d2c84a81a91ca638dc1a18583128d1ece0d787b313ba38a23d9c1b5035e1ecc4918367084e0d94a6193fb063e27760d6974a9247122c98c47b381120234212980104ea0b8c72441b58aea5d2a0d7c1af016a022c04787070c9e610cba5918f036a4ab43d9897b12ee3dec3ef8807252e49f44c247b38f6618dc31d927d139d1ece4918239011e02244ee899306ea110c3d987ff252e49f44e049dd8116023c0448f7b0fbe1ee44038443252e0dd493e899a9247252486d8922915f436c09688ae930f022c0478f7a9247022c49189952b8e26e20d7c1af2e9517be7228e790bde399a4b3c089011a0cacd3647b18aea15c445645038ad2159c45344f9a3964a82269c43d128d008e011802b142e600a187c30f2ad6026a187c4d3061e140c1e987b1065a13e23d8c4d30a060f4c18791990cae007c02c8eca89f3016418e430fa2c213e4215882d0f2620ac3f6882309a6650418786ab0ace1fbcc7281f70f620d3a27cc82d0f26134c18784f917e22e1c58282d11fba29aa27cc4d30a060f4c10f882d0f26208c3b89941061e13e45618aad16360b44ac5832d063a09ac14486ed00064a9c59144f989a620ac3f6830f09f21ec64b382d10f62301a4b3cb9b0f631424c6944f9905a1e4c2699941061e63a41a744d38d66134c3d880d3043e259c36988230fea462c41090650c1a13e46828d4b163a038a4b3c60d09f235123d8c60d09f235148b0882d0f26208483286b30caa134c18788270f6209d458e921d0006504ca6f832d343646641758657043e18b483a84150dde037c1a380ad14391ec630684f91a9618d430684f909a60c3c4ef8b1a89a7134c2cdc57b13b9134e30684f91a8a458441187f50c1a13e426945118d662c744b399fc89a72a04682863b1baa348c26985008a07140c2888c068ac707ec9524511861e4584416879303c22ea460a9635151d140e8b088230fea0c3c27c85630a061ec4953858b0dda531c2b09579274643fc689832d2faa180a281c56309f245844168793104a208c18789f713de261c2818511144e166c04c49878c7618f45f84503861e07845f8850326022ff44928ac28b374584416879310460b448b88327044a166c4c3843b160927be68a89ee93ef1aac5d48c151a26562c033832d24ee2ca24f7c7f5003e)))) (q (q (ReplayFast.packedGroup 6 0x6040438596835f1f6c045808f049606bc10f82d723fa0a34047808b0fb647f410f8771026a02240468327050e0b4428142d78ee204d4044808d11f60c9c14382d111b1092e3b881350112092c16b88fb2656236216bc24b0fb61dc409a808b011e02248fe82d72656140e469800311bd0b5e047808b0fb647f4146c8f70006240a125c7db0116023c4ca897b23fa000c4dc41539042419405d81350d56054c125856b051a0b5c1e98905064e5dca16bc771043e06fc482808f01161f6c8fe8771043e06fc481842b0eaa04d416b8443a41a226216bc181010e06e2146c08f01161f6c12591fd08560a340c080bb07a6034c95189b8851b023c04587db049647f40c080bb010e183411795f91372643c32b8f2f04ea4cf2125c771017626541e9821f037e183447d41bf826a022404683272ef1054e05d87b5049618ec41687930fb6060409a808702a606fc95d856f115a66fc0be9227064609ec43e41bf830204d4193832911f64a8c4564153817618ec4109065104a060409a86ab132659d4193832911f614440a94181837e0b5c0c089850c7602ec09a808f01120784485890d0ace0a344cd86d710461d543da920d088622fc269c36b0a0106060df818101750b5e0df80bb03020b5a146c11b017506fe14681bf05af022c05d916110461f6c04780031ef62702146c0bb026a02fc0df808b22c2208c3ed8755139e021c04783d31ef648344e088bf02fa49dc7e2801f1e2a0c0c38641bf817606fc966880a837f02ec09a80bf05ae0ea436586ab0116023c04681bf051a25ec8b086371046186c3ed85b10d3641b44dc98b5132a5d9c2b588b90fde0c9c21e8904851b02ec05f86cb011e022404685bf2b6263b414697651f7639c414b9218851b56c405d80bf010e4af4aca41bf817602fc16b83a9010e022c047808d09a616c434a869b0da6208c3ed81bf2aaa56c414682390cae150491486190c724af405d860d120506fe045808f037d134e05d82d70752023c046861d0cae0a34948808b011e1f6c0dfc003037d0a3632680bb017e1b2c04385bf2b62263c0a288731c3e5bb44b5828d272a05c216bc08f011a4e12146c08f011a42bc7dd428ba2c202ea125c08f011218ec94e41bf9ef626e20dcda3b033766fc8174181a2c2483c94b413581760604450819b043e04d40dc894903c267f447741b9843e06be1e980ba826b066c10f80bb129a04d44119135252e0f4c4a4419b8302228405d819b129a06bc4a481b58c1a007a09ac13510e106be8c58f7f252d066e05d819b129207844778181114202ec045808f22c2208c3ed8f7b09a5066e0c088a101761b3c04385c113ae0f4c30681f9045a08d45ee9945347635320c0c1810176021c045808f033625241e9860d045a08d410f88ef065615a40d78639129a1704479892d20ba208c3ed8f7b05ae251a0d7c0bb0d560224046944a833702ec045808922c2208c3aa81af036a087c175812510e215a40f9819a835f02ec8b088230eaa022c04486ef0dda06ba0dac0bb22c2208c89a9297129a1dc4464948712ce0ea4be888ee830324cc43880bb0ade148c0f9813510561fb49be8940826b60c405dc08b011e022405d8135030206e4477832b10e206fc49d824b040a15a40f9819f0eb21d4c3ae88070fb21bcc0da8f7b1ae635b46b3894d128e151c20d854f1289092e0dc81bf127604d447786390c7a18fc4a68949126224ca0dfc1b910e2060409a88ef0656022c044856d024e06843ab87c9263a25020dcc1350372219c0c0920d0eba1fc4a9388fc837306040df81b903e2218a0dcc181241a1d6c3c881bf03722314a218180837f0604194808b01120234168824b037e0a2c376819f0eb61e448b8424b83ee06020dfc7750f1e45c20c0c0bb114204d444c8089011a225c16881b9113a0cbc0c086ed10a906e6ab581be830302ec45081351132060445686af112e0b441938089011a5f5ca66878b0c7218f43b888bf11720a1c10f82fc830302ec45081bf0e0e092c3718181113a15c40dc88b6849702ec4508897026a06fc04486110a4e081442e88a503f601cc71787111b7106060df80bb0e0e228444b813511320b44044808d0dc62274197922b10a9054e045808f0a8622ca09ac1810176022c0478135114222dc7bd81b90fbe22744038181037e02ec15f831711721ebc94b88be826b06040df80bb0116023c09a8329128e3dec3ef88070496253490e9a1b065a436c0a989168497023c0469297270a092c4a441358ad20604045808f011204d44a38f7b0fc61d740d7c19f03e621c209ac569030206fc05d808b011e023490681f70ea61d6c3ec87911ef604d415f831713721ebc8bb89c0826b04d41a44181835e06fc0c08707114624cc3248673127602ec4508569011e022411597d112920ea41ba85b3266e087cd2341af830206fc0d7920d0ea6419414643e58d5a6782146c64904ea1c1c47197d107521aec93e921d0a8e0cb4986862c835f02ec0c080870b2e229c11588b90c76140c32481bf011e022438388e30f620dd422187b5035e22ca125d63d07510606146824b037e02ec0c088bf130a15bc383974b0c9e15c44cd920d0eaa26bc0d7c4ff21ad06060df87070176140c0df808f011a06040d788b3114e1614ba5864f29761ec41d484ff21ae1f1c8f5982b06d6263c45c41af811e) (q (ReplayFast.packedGroup 6 0x8741e445e7904e0c5c86d82bf2b1e285cc0543dd86ae38ac413827106c20f74c42887d3016193c9b882e32b62612a1eec01706ae0bac94d90f704fa42dc1d185771b090d86413989d005d009e2f3802b004e0d8400d92550796032c04195eb23ba1b2429883dc8bcf38ac40d87150bce186618b85308bdf0164bf745e7a3660bb4b9645979d4a1e622c5d3fb23c516269df820c882718d432c84128b030b94389831c8a8f25c45e7454383e607dc5244511a77a60aa281d531196113e65fc81e11a51110e40c919287b7218462d43a9af76404a139c229049a09cc9b44369a812108a19bcfdb04be3eba17cc105211d0ad661b921885172d5c5cd813f05f2161434f915c84fb0a646eb424b904e04e41c8892700ae163cafe82eb045a08d49b78f710df21bdc99c809b0f7a12a4a8683ef094609f4b1f939c815715ec00c8017302e640c055822b82ea08220dfc17d003e170476241818d5e46f2025c04b03022a4c0df822b13ae007a115ca51037e28ac0c08a930096000c5468583013227f441891710f221fb4b3484fd2036368a0dfc1811526012c0018a8d253608c4956812525b6450c53d93c7106243a20c0c04b00062a3415a86ad037e0604515824b2fa227f454c863514a20ca45c08a8483030ad404c8a510c7a1ab40c083270de506fe15a8099013629440df8a2b042f0c9c22641bf94a2026c35d86ad0096000c5468583056a193412589fd065206fc54c863506d106fe90e8275065a5104c1741a186561132025c1a11456012c5498a6f037e29ec2b5809914a2060419383e48343068411599fd042d08ae0d081bf14f629bc0258a9313fa691c54c8a51065208aa0e0cd7b0b4e64c43f941a194de06fc53d856b112208a411781a11532487413a927d065a3cb40b68a8d0d322a120d0c21f034227f4537804b152606fc53d9453065229420d0ca6f00962a4c31d8217243a5f4498c832d0515012e53781bf14f615ac025823110d256c454c809b0cb229ecad6836b150a368cb3e404b94de06fc53d856b0d5e02644488a2b0c7e0704546833713fa24fc025832b106a38fc3ad8a6107520c8c0b68185034228148bc43a9865618fc13597df1d52087c12d82fd1afa391a19bc01f347613e40fc41c18c96224429a81c113fa007c74e80591a9907060df8a7b14de14d4515863f0ad6062404e832b127e110a0dfca6f112206fc4fe856f066e0ea4196831d03820f6c515893f009618fc1958443abf62a34542858f1ad62e021edd29b24e609c4cfb41c183820ea60df83a9109a1e4c4fe8a5110620ca41a44337837e27f419b8a5110620ca41a4878920ca0ea68ac8a84866f5efc25e81bf11220cb418f8185038246acb498a51040a20c4007832f147e565404d9221150a14c43af902883830cb418e8a6f037e27f42b780991526294419483e5030228ac13a81c0856b67440df8238851b212411e428b8cae1c0404d4217a55a2a4c1258a6f1532085c196828a842f2a640df8a7b063a49dc1358a8d042e4f248ff428b8b6a06fc53d83750c760a2c10f85db0ff62a146d187cd2f990a2e0df8a7b05d60494cc3424b9122092c2528915261e0d64ac7859b0631092e0df8a7b04724f1c0018a8d2bf62714c1c87e9247906fe09b81bf05ce0c642cd8a5111221eec5498099245a28ac0c087fd056a1cbc54c8dd3013506fe44887bb152604dc537863b037e003c1b882eb043e092c2b390a2849706fc52888910f760c9c51585010a6259b20dfc8910f7615e49168325037e655c02c96bb0496600cc5e88d70c862192125ca2b03820cac00f89fc83832a4c54c8a6f045629ec31a86ad0ace20743ec8a85038221042c286592dee026c54684bd0ae25aec9318a5113ca5c040988d69147d08ae2b386350d5a204c3fc9726837f5eec9168229066d0606112863d064e0b443c9877913220d1a0a9d8f3172904d6afe9560809f1d9c39d88d1001e013c1ed94eb250902ee2c3865f27b1023e2b481eb0b1216a2046c6b303d61624b46408b8c72267a043c0bb010e4a42044c3191f35021e145818101761b3c0a980870112517c175922d01a622f4001827b292902260438153104241943ed87710eaa04d4045808f0112023410f822b04960c9c0df828705a23dec281424b888604d2115c1810c8602ec492824b00b20c74196910f27e607848d34087830209d40a980bb0d9e021c90e927d2f763954115945f33fa0b94999830331022372115c15304520a34173821f030249f490e832d04ea208483287db0a22061411585470a8602ec0c080872f7608a480986a90b8e0ea435a85b1043e038c88789770b1625d22a1c0bb0c1a022c04796af0a8626e22a3c181010e5eec80986a90b8e0ea42d880bb0c1a1fd4046873f06d60e2c2ec8193300e3ee41d989a484570c0c1154511851a0b9c0c082751caa5eec90e80871e5e4b0c16597c2851b060404381372e6e6212125c0bb0d9e021c702422bb29e02ea0d7c22b2add054e0c0808702a606bc12589730b2e092c3ed808b011e3dec4c9424b82a606bc3ed808b011e47f414685110496060409a80bb010e08a4117921d04ea0cb493e9211005e05e444088b70a3a5faa288c08f01161f6c8fe89770302021c16bc229045e21ba146c08f01161f6c8fe818101760a3406992a312ed0a360c0824b04ea67f44a782ea8497) (ReplayFast.packedGroup 6 0x16fc2ff96310dca01e415d8091085e263203cc98f0bda0fb46f883cf00ca17fc7cd82ef00de3ff407680791eee0e447ff86e50b7e63b48139a2124323f247da916f041e396c89e871900ed01be2df810a80cb00e42df86cb0c0a387c439824f00de0194085c3e9276501be2df860527ae1914b998f0f028a3564262908280cb3ff42df860527ae507c03783eb07da0192037cff727ae16fcb7085e31fda35f437a842d1d0e4c5c68e40658b7e1814372840533363564870811f2c023634025403980de00e42df83d30e3e1d347f980651ffe03fc9d980e7818637c41f985e11ffa039c7fb848b1b41039e23783cf0bda0ee41aa879d0f421eb43928741072216fc3659595020643840e180910a6a396c2068815013a039a081c2ef0216047c09096011dd23c5475081cb02ae050a07fc5bf0e3e1b2cb99961121c2580417340658b7e1d341e980c3049e3fcc38f93d7079e1b2c17784fd02361004201973307060e546ac90e112d6042c08f812130323ba478a83b71fed00e603785bf07a64f5c36583c3078217fc03296311ffa00e408d9733205d00e61e785d31ffe0fac1f896111fda37c4211803901da1f047fb406f8b7e0f4c9eb83cf0ba61b2c80186051c3e21cc06183c3078201946f88ffd08e601bc7ff83eb2dc258447f68d7d084600e4743840f1fed01be27e811b080a5ccc787839512d6420a032c3ef07d23ffcb08811a809f161435e855d1b9249344844025802e0094027956b0102003c10296ff0a623d146e38f6505c60594749404faad60094040806e804b005c1ef804f2b460bac9a380ff0c9e01949168533278e3b3401292e1208e0a8433c999480cb013c32780ff05d64d1c00b83df0206094c03298248207003c10296ff018903fe027864f2566005c17593472b460b9400783df01fe0814b7f80c508c60c1412698850a661d9a07fc04f0c9e4acc36582eb24ca03fc016824d2a8103fe02782eb245a568c9e385330c9e4acc09697ef002e5f04b6e404f802e0f7cad182eb268e03fc36581031bea5adc73a801f1156013c062410381fe209c36582eb05ca0bfc1269501063e171ca4d95630d52153c43e89e881ff0bacad182e5002e0f7cae293471bea39d445580c5009e48b429993c71d9901be00b800f07be14c44588e131ffe0b8cba9901f230e0c149cf936122720cda012c2e52b460bac0128065802e003c17595a305ca0f7c09b85311162081476683050ecd009600b800f07be14cc9e38e131d9a5e6418282ff1fb61d9cce081030412076c37e80fe802f009400b806500de02041f1406f80ca009400b821905d5019630c8064809f20c41e9804e80cb009400b82ed09e655ac298402580ca014c8e48025002e55ac0378131026e46fc184998e8263005c01291c92ad601bccda813106123faa098c205239266d4406883b29d2000c80788b11eca384c822977100e65732037c11700a607e48c1813b101a0e5c4df814c80cb009403282eb05ce0c2411685df1d1620ec1b04065804a0b9c184883b26120094ab58017023a01942bc81dc80cb04748e48531101a498c17c91f31162403c8c38f6c809f20c4013c5e503c24752012c0250d960194013922d2fde20ec1d04027904e05dc029802500ca56c4c05813109ba4952012c065004a585c0128027062e14ca012c065004e0c5c8e48017101a0094413830305fe013c9e3806f07a60bf481f96eb0d4e6624175805323b65d0c8fb813480df4724b2c8099303e407a027c04f245a209c353835d05d6014c098988511ba4b5c8d5835d23e653a422c82a50435013ec5a86a930e20baa012c017239220340328027062e0bbc0bb818b062a1a8c01280872392369c02793c7104e09b443e83591f5e596480890331c263c147c3903d0566026403781cf048a11d4898426db016665cb39404fa45a209c8e4974101a6012c1028766804b009401685e7245a13948e482050cfa013a0c5d5c5004d05de1758065804e0c5c00b82e300ca1a943658303060e14c48e4818b009e2034b16810511620814104901f208a05dcae6418ba392203408398b280cb09b42ef86a904da177c02a822d104e25ac8e48027062e09dc2f082e306d6005c93f92530a5e4f1c090880d08ae116c0de8205031601944f9804b1cc259fc4f842778bbe0154116882720261aa2136c027062e01548e4801710760e8c136844704ed09b601383172572015441d83a305c6472400b830d233e375c3a78b71101a116c22c91c50cee15dc33e88b11fb6407c7de86131c263ebc1368e76861b4ae402a883b074615dc18682290a6257fa186c055004a5bcc11b85770caa21fa013c0270d9651ec126882705ca5e5c189830d216e177cbc886e4862709343659797061a4f1cbae430db1fe008a013c02731de0c32013c0270d920c4c89295a2804f0b948e480172c8e209c1779125061e0ce419d82ab22ae465429888b11f31005e01383c9002e173cb60827b090d005e1e4882706ae38ac1b080172dca0f748a598b12d8219bc8d143ddadca005c1ab85c70b824d9485b959126650f261ab8e2b07ba0f241b099cf29f637a4090811902f21aa417585df27110f26b60848f06ae21cc1e445e780520064699959a87bb0d5c2f388271c560f74191861b05d64a6c36a805524a642dc09085312369186e1918357104e014c08c802f0452))) (q (ReplayFast.packedGroup 6 0x14c0fc802515d62f5c6428b6d18624e341208d791bb214941ec86fb1926115c7d5417f80a607e401280bf013605fc357821b15d62f5c5b68c31197a4b8c400823c843705fc26482390d5e014c0fc8025017e5cbc04d821b17622d6ca648b468437014c10d8bc5058e307a10dc05305a2086c409881d299a201c832954d18e9086e029954b0c72000c63a93b91d3105fe3258025017e014c0fc8153804a636c1028319106236e441382e705ca054c11691af3109014eab5817f00a639d494687070c96086c2f59611107e0c7210dc17f00a635940bf80531cea4a3410d964f0e0e517472b822705fa57b418f822d20de67dcba1422782fe014cb2790211cea192c383917f2f5a51749468e5705fa09141738227048e117c36d82810321091e1c68dba848b1c1c0a4844f24bd089e02c91b9003d05fe32587070d161a0c2428227255e46b436f86e70ce21a9435186c90bc608b4171819121c24f3cc0991c11d7205fa113c64b0e0e1bec32587070d0655ac1cd868b07f2121410d82271f9209140c842278e0e192c341956b04361a2c2428227048b0fccb089812844f55ac10d83f90a5623b4af5819909be1b8210dc8db2359014eb6687070ca6238c7c486a70b8216fc41382312ad656cc94d94b5044e014cba1831f04364fec0e184572301086e30093db0ab1086624188ba841f50b412342079e363c442d08f188403112c34341db83b621620eed089040241a4ae4820683b7026c1208c3103ee2b620c0c2c5285e5e9203fc18103b6351432989ab0462183404d81dd124e01fc6dd8a1683bb348c3578a81194a076c6a281810c1a026c15f8c5f065e08c40ee8d05255a0bf458d8f5d1a9507760ed8d45030208c4306809b26e24b6c6dd41db8302077431d86351a0a352c1878f7303b5077618781810c9e1ab46528c5f065e07746a580bf01361c1c10c88450fb6083cd248b1b231e34fc86f962f1a0a2ddc6914219994a317c78b820f994a317c19781810c9e1ab42088e7d3492026c8c78b1a83bb060420881db88ba026a0c0c1db180e06046a2863d194a55ac5cd8c5f044a5f5c1978b750f16188c32b826b0fea301c65282d103023514112863d064e10ecb8a85d71a0a49746a541db8136301c8b681da8303301c54081810136611c0ed418195023294603832717360b44ad487910f261fb40c084f10a422d2c2b18d05000634fa0c0cca5064e42f42e28d231a0a18fc0c041db97363294beb830f18bd072e87f86112d75070e2be974a8317083c64b85830396327c0ed81c303ba062c64d946527b24e8c4118657065a1f6c787840727a23dea107c1cb193e076c0e18bcb0d56000c0df8c8715be3e7c94841dd8396327c0c597052a7232520edc1db0396327c0c593d9274657e4b8241cb8396076e2c28c948397062c64d8b6103b632640e5956b184a09041128bcb0a96117464e41db96c21c1c0c58c9b0c9655ac612971d04823e6c5228c950b0a04fc75c86fb1dae15148a041cf8fde435a0e5c18b1936072c0ed85b30dde175c3f987fd0eda1e1c0e78c9d0822327c3838441184a2d8412086c33196098a0edc1cb0822327c0e78c9d0316326c2d98239281618f422e8bca839f18d4356823923161fdc387818b2efe326a0e5c18b193616cc0e58c9d0c6a55aca428c9e8397072cab58c9e8397062c64d85b30ba61ad40e1916101c6208c64387f50bb20dac01284a5218e245464b8adf0b06612452241c399322f2c31e818b19365a445b0418b831633340c58777148a55ac6128c950b0a04fc75c8691311a5dbc783418b993e062c64c803903163264ad8821f131e0dac64f860d179616fc32586ab017e374c7758adf27ae1494643418b993e070c172818b05d5070e20881c310e6458441187f50d9607845e5893d043e08bc8c58c9d2ac6171c203896b192a231c64b418b993e070c171818a838745844109065105207845e5864f127a195c335866523325c0c64e832d192e5a0cbc390948317327ca948411004a2d8449e887303160c140e18495094a430c0698c97026604b4be041c3948a327c11c817122b6325429685850dd207a43b3418b8a5a3b3205bc0b70d0505de0fd80c480ff0e2403f416582fa449c2ba9816807316fc01c9693004900e62df86cb0d9e0f4c012822d2b8200e4171852d1b463acc413896b15ea163c01790451d1657349548f05211a682a0a6c2730751050e112821f001e2ed41758c210d760c7418f921d04d630fc32c8ee310162044401879333da096c7ee870711c606b456541358bda0cbc1208a571fc5021e04385c28263021c21b4011810e0042090c0872f15047e04387d68217021cbd44103810e1cb207fc0870b5903b60438688801b021c00640e7810e1e7a060c0870e550246043870a80f3021c39a4077810e0302037c087229d019671a804a80730b9403c85bf00de1d347f9806500724f5c1e785ed018637c40738485131e0e441f9921f2a9e1b947fb83b90f4a1c840768091136a268472d850500ed03b60378ff3079e17b403280e7090a01e49eb898f2a9e3fdc1dc87a10e8216fc3a680c31be21c7c36590e1020648a2073c5bf00de1d3406180791fe61c7c032840301ce0ffa03cc0ff00df01942df86cb078217fcb18806f2e6640bc17e406f8b7e01bc1f593b280df00e403293d7283e3fdc0378ffd0d96) (q (ReplayFast.packedGroup 6 0x94c1238c3f0cb216dc122821b03da048c029918f032630e49a98409113e30ca129c1ed0bda09142cb83df04823e6c6dd8122848f048c1238244849f161c0604247804a1172122c12300a6003c09183df0436064c1228217004a2ed41978707058e2f942d986ad03da091c7848bd91e7e2adc8ef918f17b6257c5ef424782461c1c0128bb5065e07b483e8ab703e2510c3c4906527425ab2122c227032616cc5e3821b03da048c1ef81a115b6463c4ad870721be31f4007818b12be31da113c0530245086e2ad81ed256e048a0f6c1230df2014cadb86430326086cab583df048e07b41138c33198e24dc66241ed87be048cab5821b00a6064c3568633048e091464081ed1879091612383df024655ac0298193048a085c610424787be048cab5821b0c9e190c3198bb517c60a345f2422787be089c091856b0ade091c12782411b763e6a122c3df0246014c0c9864326e60914641424f8436048c668824d92b62bda123c1232ad630d44ad8aca848b0f7c091956b0436014c0c98c21126e3202113c1232ad61a4210dcccd024506666dd86e6815f02a4057921d312649f4c37817911ad054e2bf888c8293009405f4123804a052405f81530292009409140f3855a03cc06041318a1204c20bfc31f063a50ec0ba8a0082a7052402fc60d004a3bac02f4149804a05246738c4102a6064c0bf8c85065e160cb3289ad108a37cca2f87f50fb633cc10f8f5306d606642808b3919a906662039341339905fe62081530d7e064c356814919ce2f9c31e8c85064e0cbc9d741538292339c0fc8583135905260a98afb02922f9c1ef802518823214beb878b0ee20b440018cc92be237fa0a9c14917ce0f7c0128c41190a5f5c3c581f903265f2c001859932ed05260018cc9004a3214620814915f60ca499a878b2d3e64bc0c94149804a5ad2091c411032503ae0c58d911886132a05dc4d518e90286bbe81570e862382047d3990b51022627e92631b45021e04386af0c9658f40449339172a300474c85851a4d02260fc864b0d5e054a043c64b0112021c11c93392aaa07e4a6e4089ac7a552c9eb9555011218e45f38c010d82302a044d63d183e2ec43188e98810f58f4043963d3492007c5634087864e1bcc3c997d709c500d65ad832f11d2192c04d992f168e00d4193824b04722e5435792d91762170417e961111e6087c502836b171614945589a3b00d72f746a64035b25e07e404d8035168e1bdc42c8ab116b6192c8168e890afe160c32c8ba71762170417e9611028a08b4107405f806a1bdc02981f9004a192c2e980bf0d660f4cc3e821f00be03ac09186d1104620a441687710ed61e4c04482d1064e562c8b8832f066607dc0fe826922e60cb45658ad5063a01ac05d826b010e0a1c14487230c7e0282044c0250d661b44416879302920224368882d0f2620ac3f680bf0c1e05fca018bc11566023c05d823f048905fe197824132823ca45614149976a4cd455b412387a608d41168025104e13f4091830b2a0a45b4ac54123a35e6214aff40eb80a60664cd4805303f2650c02f8025017e58441b583d3046a08b410f85c10c96209c35982270cae3b2c31493db249603acbb0814904f26214cdb8877024503ae3258025017e1704314961100a607e4223817124da0b3439c917c80bf009405f961106d60f4c10f85c10c961aac02981f900be066454f8b3716d2149428f8b5f22226404411818b0f8e08ec4bf8b6480bf014c0fc83d3004a02fcb0885c10c960dac10f86ab00be32045e38adb28ca14944118c770f8e000cc808c7d0316562411d405f80a6458441187db03f20f4c01280bf2c221704325836b043e1aac02f8bd315ce09342928657191e3c743149901195a101c9e2818a80bf009402981f907a6087c8b088230f8e147c02f80bf2c220dac2e086ab0c962ecc5648525184664040c5823b12fe30a202fc053004a02fcc3e83191f7d00d6123821b0d56192c0bf85c12eea02dc32b961106d60bf410f8baf004a5c7402981f9006a066454f8b370a4a147c5af89db0b0627fa01ac6ab2c220dac17e821f0b82014c0fc80250c9600d46108bb31592147c29289db184625fcac040358d6658441b582fd043e1704325914b049a51947df824127b2466441082e30be245cc7d28dd91d2a074c19a87810d3a16e42dd805f08f600d407582fb021a040a126c6ab0b82014c0fc864b17a62b9c29293d9191e160c0018cac848f086c325817f0b825dd405b86572c220dac17e821f004a089c123832f2331091e01286b300a607e4a018247187a2b545e0851f2861091e012860f27b246640299465105a1e4c41587ed0662074c0fc80bb0b06091c5da99331595091ea01864b0ba609145688ab30df6000c2b88acd0a322b3a122c51f0ad207dc99098e70b5e45c48be864101e623ac03c42278d56170402981f90c9606641138b35153a149428f8b4d13b6000cb0442278a3e419a10dc64b02fe1704bba80b70cae58441b5914b004a5c74029809b0436014c0fc972f004a192c113984f16b62ac442c8b47065e4f8c422884d10961ed43c987ed06960b3434584950b5e111427e964120362e2a113c0532e5e02145638bc52d8a4cd2042c05305a22dd40428ad9065a07dc18f917102da1e2c3c487551d1e4824a848003189d086eb08836b05fa087c2e08baf0c96) (ReplayFast.packedGroup 6 0x45844168289057e087459281f70c9e614ca20832d04e2030a10ec2ad04ca458441187f5004a209c144918b0756087c11c953d05d6087408583252e810afe1448caf29e20eaa061c2ad04ca1b2cb2e8205055a099418f93d522c2208c3fa82bf05d6087c061918b1b062a2a15fc31f27aa1b2c1888025104e63ecc0682e308c6036c069802f0852129449c891c855b0afc1568d531742458441186ab164226dc1448149079e5d2468584a5105a1e4c65581f7150e08141a798531ec2612416782d3058b0ccc12742bf855a0524413828907a6183411699d921660b1415f8c11033e4f5c2528c0f236219646bf831c858b18341e9814905120afc95d86390c7e343c9eb838d094a63ac0038d9b27ea210a15fc239099e54f2156c2ad004a017c03c8c64857717d42f986fd25f10ab615683d3043e170430693b3095223cc1b5945704d654f43558289257638e4b3f8b1718065f7c68042ad85122c845d08cab22c220b454387931fba07c416898532bf23032144c28905760ca465582bf055a0aec1948cb0857f4584410906505760ca419586ef179e17e4159810b195d0aee5718327157e0ab459382891642458441090650dde0acc592810b13e90ace3598275163a5c2c12842ad8de20ab41598ae32ad646b456884fd0bf21afc19781fb196a2422159c329055a1ddc8d6861104ee17e2156c2ad16460ca465642ad855a0a2437886ef05662b8c5908217157e55ac568828d08ba2c92159c2ad0dde0ca4159956b18520a3422e8cae855b2d941948aa885130aec14482ac85770acc144c289046221a45928329195d0a2614482bb0652014c65842bb8512014c59342b386560ca45e742ad957e0c9c57142898c1e1bbc35983d30c1a08b4d2086d31046208489a90652a9a0a24aca80be8513303c1958b22833f4aec31b8bed0c1a342a085c60f017e1acc36988230fea462c10f86351042419489a87c70216034c91697ef05d6049409688272a9a0c3c92a84af033e062c11c81fb0a46347c9fb419f8a3a1594266410b8c1e1acc36988230fea44d40858675003d042e3078149094a10ac0cf80bf0d661b4c41187f52316087c95f8041105a1e4c41587ed0e9244d41e788b515522b8c1758205024a52540fd852304d605ac77191ff06f63d84130806d0cba5b2c6e2810b0699067e30786b30da6208c3fa918b043e4afc1b581490312034c0cf855b0aee4aec1948277831609ce0db8ca0833f1934252860f1f82118403d90af07fd028e31b86350dda1bbc3c5878d0eaa20948b08d1700962cb4ce981f1033a049c69a403181a600c411788270146487493e832d2332195c797818504ed028e8b088230fea034c10f918b0c7618f43598b07192207dc918924d13062e243599161105a1e4c411875503ee48c41a783330662482c8a982d30076028c5368587309100c631d863d0dda1acc8b0882d0f2620ac3f688230eaa034c59d8ab911ea66e40fb9231069e0ccc198832d05a60c7418f8dd702da00c40cf96e90146148cc248471248909b6069821f2a7a09b435186cb04e64aec1448287054310e4cc94289a2c220848328823226a1fd418789bb27e655344664287a43a09d4c78833b0056506a139d16110561fb413988f1004e03b4b748523254909b613682730f5e053c301832d04ef4e8c65a95cd0a465facaa34273aa7a458441587ed0236669c2d492a52ffa4fca136c8272a7a034c10f916110461fd495d826d04e6462c2eb99910b6208a41d486a884e708142c793f323aa3da2136c0d3043e458441187f50f5e053c301830f065a26ec9f993a281db67749ae863d17d901e617780bf0c8603b4069807904ca323421c8263a43a09d49df858931bd03b600182ef017e1b3c07642538b9e00a413d98832f7a5042076c3190f5d01e6177832f00f24cd43c6882520b60bbc132873c80f30994bb4405d902e1f9403c80ed00ba0bd2128c64f0646395417582a1054a0b6c0d5877f000602e2126c375138d091e1258024848b009401a8b6c84670944b8f410b82161efa113c1052141086ea0b94248397505c0f094f8836f049cbf14193aa4e012a0a1d335281e454a007c025001d048e32b988e801f048c666800e81830ccc198847104660302007c143024630f411381931902003c0db81cb0c7633142bb974a8397050c61e822703263204007832f0d5a048cd24824c836f0cbc35686bf0286048c5f183270c7a69249d78af70396338a007c239028630f4640832f044e064c35686bf07be07b45f1821b34922bdcb5a800f19c607ec0db89d48437050c091863508ba33ba0f6c6ad0c7a35ba0a1c253004a07b440083df043608f40a18acb0652308210dc1ed0f1600941298247187e2be4641944303e2003a0a1c12300a6064c0f6884507be2004012821b0cb24f8411e92cb065a050a0f6d135004a094c123824503da048c02981930b66098c377826d0cb2185cb42826b1d2109b657c83291905098e091805303261ab4383802504a6091c122821b0fde3b8431a8c3f15f2320cac98ce5001e07c47a44253804a07b4091918f04da30e42c1812303da463c1368c3904c6196402981930b66094c37786bb10121024a4b8c3284db098c09183df03da463c12082c70a96160c63e4263824609141238053032616cc0f6918f0e0e3394a4b9843198e334c4af800e84a7))))) (q (q (q (ReplayFast.packedGroup 6 0x1fbc076802500c6010432181e11956209c8b0882d0f2612949a1947112a60cb48954043808201ac60680630082190c28a8827121a2fb4021832d05f21bbca19802506d609da021c5d30082209c031831d063e5aa47e5817902ea63444f6836b2cfe010a17ccbcf00c61acc1824289844e018c359804105f60be4413828903c22f3c17e86ef01da05fc19683058a8e48c217ec063008233040f08609181d0bee02089c30f750be60208227104e1eec6a980410f7632ac60680631a7a14243b9832d02fe03b4a8989a2844f010411385790a9a0092113c2270b360102113c22700c6010417c8d5305f6363c98c42f980c6458441182f9029e343c1108d2c85f3018c11382f922c2208483288230fea0acc1878d0f308234b217cc06305f2195c8cc832d05f64874bfe42fba43a354a17cc04105f24c646a942f980824c64bfe4289803e0102113c60d00c7018c14482271aaa2e9c60982251a2218ec3568cb10f0a542c4cc42bf8082183c00f4063851235541138d1100820afc697806333fa0bac6ad81250b6a1dbc4d34063851235541138d11057e34bc1ba8fe900960be40318d4285f3087c1448d55044e344415f8d2f06ea18ec3e587c50ff2419473285db163a356a15fc0410af243fc8118b6f02910a2602092ad05110a3e27f96788513010400f806b8b8201aa13bc1a1094e037a113c041049e35541138273182632c45d3863d0d5a012c0fd8989295608e404d8dd3245909ce2cd8df2844f01040ca89cb04e6007c127822730be627cc2f91e10749089e00f864d016a0b64016802b0036548c33f84a131a24cbc0ba9639044e0c7a139c01f094a2454987837f0852536c2cd80cb041a517a127ced103bb4ab400f40dfb1260c7418f827902ea037a0e1c00f002e517a0d0c49f2e8d065686f804082130dcc00740439a7a078460140418082065402186c7243604240ee82fb057e1ab40e1828904720684139824f16c909ce14481c303ba0bec08482bf047206841398239065e07b45fc81f708ee300a0d0cb53177a30a416894b903ee54ba021c2fb038601040ca81090512010c0d08ba1181a32ac5878c651a520b445ba86af299a195c80a80ec8343010c0ee81c304ee0a3c656897d03422f3a147c27700860bec0ee81c3051e2ef4633997b03410a3e13b804303ba070c147856d15764dcc695428f865e09dc0ee81c303da5c8460142778d5a0bec0ee81c316ca2d4c127cb41065e18f4d24404385f607740e18041032a042414482770d4a1ac49a280ed051e1ab40218b6516a602645c1995480870a2408481dd05f6010413b86b1032a1a949a281c301da0a3c0218c67195a303cc7e824e80870a2408481dd05f6010413b86b1032a1a949a281c301da0a3c293804305f230a46458bcf2a42090404e8e411d4a391a17cc109038603b417d81dd05f22ef4c8c81a085f31ab40e1828926e60cbc51185a31cf50a3e5d08cab150e35446328d0b065e07c41208f3f0d2643ba13bc041243606520eec04115c60774ab58ad083bb2aa40e18abf196a3a620e1c041032a0a240e182f905f60774383928106a65d5cc1d91ad059a195c27e827715c62b4465a939084ef150c13b828f04e7062c1398a48851f0d3c9c8878931aa316a13bc2392336347cae68635024e495c1ed97e9051e310a0eec1c3008206540ee8ae3149260ec13b41dd85f6070c020819505124a0480a82cd05b6195c0ee953b18cd07762c786bb05f60a241478ad118b607dc2c281dd1ed10beeab5804085f3010408482f88387010408481c305f32c84ab582bf98ca32acb908d3c855b6634827421d803608bccc69a5905d5070e020956b08ba54f402081950e0e070c35682892ffa1fbc3f4974b0afa149c10e8495055a010414487ef108a1fa4ab596bd057e16aca5380fa857f551c2c2992518b50ab67ba8b24843b193c345868123020b6ca0e41c380820654363921b038501060208cb100822e9c10e8c1305a204246aa863d0d5a2c9c14495030a050876020804b008204246aa86ad164e0a240f8821d0f1a0d24196921d1ab618d4a81870e843b1fdc0208b2702123554356821d065a487418f8d5b02da18d48c5821f05d604940b9421d80822c9c0f8828906921e24832960c832b01040078025043a2c9c5d38cb10632012c03981f105da36e40ca82e6849f0cbc0f6421d9b76163c1028f452002150c65a4149804a0642084c1092d9a014c0208b271a5e012c0db8d42821301040298c13174e04240128c6b196257f474c41098082014c5d39503164e304c144824b1a5e1abc061931f19620b4428140c38c964b6c25288f327ae0e341c385c131d6366cc6c405f80be0522020c6b30512209c15685d304ca4584012882120ca01040618649243a09d4d0d8b1d065a0cec19c82eb2332087cd26865720ea18b41028031222a105406f82db0211030e15680c303c2168a061c2ad04ca4584416879310561fb401283cf10460a2495d94b90c762afc5a088ff179e288c7ee81f1059e0b4cc29852330920ccc127924480830ab41329161105a1e4c41191350fea00941e785d30d660a240619a3f04d6087495f918b075647fc10f804108620bac1bd99d90992609210ecc11164a2e9427a8cae81870ab41329161104241944119135004a0f3c14480c3061e004c4de951f2d3e04c46a040c3855a) (q (ReplayFast.packedGroup 6 0x1fc2d89228846702c4012422b8d9e368c102852d1ec9073e3569694816360ec0018233026e0e2cbda84a70aee598c0e784ed24d61a9c26080b126de08ac05a801f12a6620c41c929e8457598c3be93ff12a609ec92040b18aee0e2cbda84a70162433411581bc8467000c2c781cf046657f4141c319106208147a14233839e10440018041234a101c05f84a900f2475496a8c5c839f12940e74227924e149c89b82e8841f12f4b6c9237091a33c20e7c003039d07b62859422839f073c03d99d2839f073c1c583ff215e46920e7c38b0c8e5ae403d81ed2236699c0e741ed8716191cb5c807b03da136420241ed83da191cb5c807b0aee0e2c277948d039f073c1ff41ed83da15dc1c586472cc65ae413d936f317201341de41ed871615dc32384612cc6106413d9884839f0e2c2bb83ef293107263248827243a09d44fd905f3191067e36785c10ebd065685582ea828b15cc020405f80be03ba09acbb732662b32085c3d3257a3f3a077c41100b903b6a69874e81cb158c020405d81da017403c8ad301ca07c451c405d8d9e4bfc02e40ed8d9e017461592ff00f1039603c9161105a1e4c3598ad318560ca45aa80bf246245c4afc8bbe80bb0174007851f0dae208483280bf01ca28e452593e300f20c9c32b93191449039602e800f0a3e02fc36780ed18560c9c19480e515a503b602e86cf001e147c18c80bf00f203b419380e58632003c17680e500e637cc5a1405d801e147c36786d7105a1e4c410878120ca0c6405f860f021628e4cae8a4b21ea448c97d8347013211f415781c901de017429981350cc5042e007851f0d9e1b5c414876b063202fc0858c2b16aa01cc0a28bbf2bf23f420a2c2d12bce09a2085c00f0a3e21b4007851f0d9e0c64076cb6705da01cc072c5331bd9037e708804081ab17f411940c1865e2dd4aec86228087170432281450dee5844bb7820e8083010c02980410182035400780df0932322a06fc0430e0e0652020c0c1195601041b580de8083030452480d5001e2d94021870701ca328428780410f56610c5e740e581aa003c03980c10082062c1b9851b07ce1e9c3fa87c7294a47b494391cf195d037e0608a4901aa003c02180411b762d9417690ff00e64eb40c540d58086014c0608a49018232842c780d5008655ac28580c10b0a01040218c29027e078c7818ee70a4e1b7436d818b21be322cd2583751de5035665580c18182073c06f8c6501aa34a469e941527e613fc9018a8681ab010c06a80c1039e037c6328ba1008203949f98e9918190356021804112b6030406f8d290d5e073c6328ba101da303419780d5008608e46b7863906a6354a076c00f0182037c5d08043008203b4694974b1dca15eccc18a871a1607ec039849906de37ec38e8dbc81db01044ad804281bf014c02140d58086014c0e780c1008601045438c65065e1c1c06a864f01be07ec076834d02160b349f491df27c634a442585170f461a2a076c0d50182073c632878920ca4f8c08593e881ab010c0608d511742073c632870704820104606958d16ea5f5c9f4878d0f2611043c190df0ab642ec07686930de50306021956b0182010c02081ed1be631a43488a3716a6174c38394972e96610c623955318a607ec28b837501aa319c3639a4b044e087cc13819e844f144462d41ed8182010c35681cf16a62ef4193863d044a26642ad95b72aa5073eab5804281ab0dd42ad865901aa5dfc880821f04d6175419141a184ea192418e995327f60b2cd0040e5826e149c5b784c10505035e8ac87b730550306060804100861c1c06b864f23be2e3c197974b0ab61afc04c81fb0a2e4b7206bc0c10082035c02182c70e0e03940d098431a59068606b82c701ca2a2c0fd832f0341039606082ef0215035e020804305de030406f8df301ad037e2ad974a81af035c6ab80c10c9e010402187070df6477c03f80df0a162a2206bc043065e1b1c3bb80d701ca18545458d2d03f606869ab8d4081cb010c060974b008646b436387770c2a13f406fc0e50082037c2bd85b50342299c4658a7c8343010410f857b0b6a0cbc0fd93571a0245e4a1a40e581ca29ca0cfd17928d9037e020857b0c6a030432780430e0e067c06f8f530fe61fec83287ed27c6519c922419f94e6299c2888a7c81bf01042bd80c10c9e010c383832f0d5a03941ba80df039e3402072c32f0d7e347c0fd890881bf01042bd83751a0207ec4c040d781be010a060c0c10ab6010c38380d70081037e3bb91ad0c2208e2060c32f0d7e1ab406083270c7a07b45cb91508183288c60191a70a8e142c48440638342037a021c0c10082018c02180bf01ca09fc0358cab18ca0cbc3b98d3c81cb03940318043017e042e6f9804081cb03040318043017e01040358c0c8183018c20880438086030413f82be8183089c020804300c64584416879310561fb4306810b0dde1bb431a8637033e32ac4db802523c20394a0b83cf1a525c347e880c1248909de32780b505b215ec413995f02ea628a085c0410086183c031916110561fb40858cab04ee046c69e877305124aec8f0951285131bc41a0937c84ef042c655806322c220ac3f6882120ca208c35582391a521fbc2898d3c8217018c021804102160392113c2bf0087089c020801f00820a24113806322c2208c355823900d613e402181e12b1a) (ReplayFast.packedGroup 6 0x4a942c193bb092a07a4105832d2876062a110c5230ac5085600085d310a649dccdc96192dd1063600092ba82cb458441687931042419441185d303c2000435581652832007c0138ac514522f541a498490dfa5c0c95d8041000634520b2c01f047204cc8b088230fea034c767952482ab33e4b7e818d2dd104ce058805e825b05b40bc831b311247f2000d16110461fd413c86f10dde174c00092d1334608842d3851d33260dac09682eb043e462c2eb99910b623e5c83d8040825b208c3e38125272608f2000c15522c2208c3fa82790dde174c00082eb043e600cc5e94870bae0c3c2d886cb0d52131c42981648003055410a82bf060604b413c82e30266209c8b088230f8e1bc43678265003e235c000944f0542010215fc279024a458441187c70de21b3c93b804104ca4e4c150c18b064e4a9c5fb4265b2de527210ac13302aa1bbc2e982e5043e08dc108948729fa0c3a0aac5d30d9e02fc132831933920b94173972b317a014411b821502a909e637886ef0ba6017c058916110461fd43ed82a1245a04dcbea8579043e4dfcaf08041347a05b497341bf8c765e7a035c1bf00d5010e3228f0f1d96107413c8043016d0abe0ec8f8f3315089e92380408113022465b4193a43a461493e408981120abc59640898096022402081f31a92013e285804e811335242c282bf065e31c419682dd342a2cb4194831d063e00945d6816d032604940258089036e4fac69a82d10162089c60c4193a2a61d743f8819285af000ca1f985d05ae691a16ec2af196d0b1ebdd9a34851b4a8c93e80af008205b48d4828d22190abe15782bf9a9216148ac884d10961e4c3f68a9303f6142c87842af865a0c7c0b6927700822a4c0fd8dc91a910a363c587890fb64194884423d80060102113c17d165a089c63897211a91089e0be8d1704ea50fcd118b2d030a0c6c0c1816d1ac209c413789d3004a62ac113987b0ae25efc6e891fb1a92081404d83810b0a35d46b8842d2975089e1949749103a05cc42287ff024a5534175809b045e5f020a6c2270049028e91f865505463a4401280b130f60b34191816d063a0cb411e814d196e2cb469a83290ada0d1c0519080847b32f469d9689068e1e2c3ed8003202e01020a6d23f0caa0a8c7488025063a0af44138e55222a0b34152821f065a0c8c2da814d0ffa08f43c98aeb10f20d3211ec635247e19541518e91004a02c4c3d831d057a209c72a9115064605b415294e30fe641943ec87ff0026026c365823d1542119c9298407030a0104a51876f0a8108f63f987d90ff2156c2b9881300820ca40c8d0170315053632a8f5306d611ac6cd80070ae64fd485c8680802f0f3c00b40e388323b6c90840df85ce1ae4821406785ba2aca031c0ef047a1b1c0298ca300c6053438380df11c6038c653806719121bbc0c880410ae2062c1ba9a4b040a56ec7a8423d80c603bcab58c2716c6038c65386ef051a01fa0c8c7070a6a10242c1857d297601fc88b8ccc829b019c64480e3194e037c32780ef0e0e4ddc020840900a6328c8ef818b148e0dd428b895881c7038c06fc063333e007c0778063333e291c0338c8900a61c1c1a986431946477c9bb807f03161434020406781de019c570870721ba000c06f818a80cf525c077406381de0ba45b1814d00ce328c07786bf032201fc6668063202a211432b823d0dfd06461578067194616cc0c88bcd0c7a0afa0c8cb63048217b4177814d0c9a03bc38395930082370c52381910162062c83e866915c108f60019546829b0b1c5e6864f00ce328c644863b055e1ab4077956b16c6309c409870f100a1f240718ca7047a1b1c3bb91ad05da13f430a8a47029a062a11ec23d00fd038e07180ee858f32240338ca301de0b1c1a986c70eee329c30a8b6303160894a2942ed86ea0dc40c5921b001d0ba6ab58c26858f019c651807f0b66019c6518c890c760abc15fda2d16c50abe157856719110abe326855b256e03ba06fc0410cd2291a033c05301dd018e06f8bcd00c60d4c07740638c9e1f1c653806319521c1c36391ad199a486c27e818b148e05341ba8c892b26019c020818d15c10536b63823b15c2463c02040ef80c632a2071d56b08b9018e0318a4680cf44d43fa86350b6a2542031c6cf00ce0abc0a68ca301de062ca8386b300c5037e3fa82250e5e038c03f4063a2c2208ca528c890f8e250c86f86f501be003c00180410476157c1b589c5094e018c00f40df9f422bbc06f8ca681df05340778ca2855f0abc0a68ca2855f557c3678f73191203bc0c595071bc9053636780670216541c3068bcd04720534a72863f0c7232244eb8ca6829b183436780670216541c36b818b2d1606fc020410bb1ee017a077c0670ba603bc91680b1043e458464488230c76038ca43807e81c71f6c3fa918b01c6329a077c02501dd038e1a98ca922c2208483286430b8e250c0f08411179a1b2c35484af029a541c29689611f0e68e4020406795c2250c35586cf01c6062ca8386b30dae4eac4118821104a010483282af0c1a2f34ccf80671c32322431c810b194d0abe57086cf01c6541c36b882303161f1cb6386b327560104651837500063222071c0e300bf009402f40e395c202c40698c8901c6099405f84a91945038e8b08825043e1aac4a186b300ce2f3430682290752328c31d948701c6))) (q (ReplayFast.packedGroup 6 0x430c38b89db104620ac24a8473065a195c15b87db0fda4a9407881c7011e101c04b853b0a7e12ec0b7875100ee2354aba8892811f4324787801f1549015e02b85150dae208c410882b0f8e1f6c83287ed011e01042c1823b021e405c90290c32e064a9438b8751039a11e421682b701e2233c03b408f80ae14542b2801d07a601b40478a9b154618fca72832709722a9a047c01f34765ccc0cd4057803a0f4c413808f0082015c0dc801e80af00740368aa53286015a047c06d003a160c0478aa322c24f64412865729a2101c2048f0f155d023e00e86cf011b01ac00f406d80be0074046806d0dde023c02b8b3c811f458441187c7011e0074036808d11f20f4c28a8a051bd258441b596c70131023e020858330920262046c189003a030c02f406db2163a1200ec0010d660234555801d170a159c5b381f706524aec9188b3b0c6e01b2046c08f00020234020924f0b0a2e62046c08f0dae20ac3f68001011a2d9a047c0012f6d007600e80010dae20ac3f68b67003a00040018041011b158c507401d8002147c28a801d001d015e02f80b10216545c1c8860d07a61b3c95d916111f220ac09c8a0509521fb402b89e7013264f4c1e804080db57e45d54031847204e41c8936e803b02c45c84017846a0f4a000c01d002e034c018806d097a130425f80012f761ea200bc017043e023200bc01722c200c400088230fea18ec26985dc811b48b4018406d8822005c31d8031003a458441187f52fa6034c10f85d7137616c4914830e802f01b4018801d000202342bc8cc1125e24d46448c8f22c2208c41087f520ca10442c295392d7e195c648986b011e083c097836b1af61bb400b8130811f24bc02094f5048604c2046c01d029601b603680bf22c220848328823226a007401885d3011a03949d1808f0afe004c91b826d198239f2072c01d0062023408d916110561fb44109065104644d43ed87f5065a0c7c18e816d04d603948c580131dc6087c37e80d3198205f403f80412bc65d42072cd0722ea1614020966925e22c1a046c001104e458441587ed104644d4018801d080e0394196831f063a246c135827123fe023402f8d0714da00aca938b6f160d03968b088230fea00c400e8001011e47b48c5836b043e1404069408f8ee6341a046c427310a6484163406d803a00c4000921d065a466432b986b00da4eec020406d904e166443794d501a500c600083fb22c2208483288230fea209400086ab0362087c8c5808f00da062c018863b04721c3c19482b3162500c6036818b003a023c57e83290d66174c018968680db023c02f83cf03620004114822f22c2208c3fa821f231600740df806d011a03cc454907b10de0102046cb0713060392036c5150aca00740d8916110461fd410f808f037e017c1e7882b0fda1d243e382ef0ba65aac56e808d1486049c98e81f319b66124266816b2fce11c425a806d093a051a079d16110460ca470c8329003a174c01840e5865220b43c9882b0fda14540fb966933320d241a7847103a603ca047d16110461fd40d8821f011e06fc000822f231620ac3f6801d01ca3244536907b2e1a054c02040e58002023c83d92a30081023e8b088230fea06c410f918b10561fb4000818b011e1bbc0c08a79087a148c07241818002458441090650565023e0c5805f079e4584411882b0fda007411c969f030225bc55e8b7f14c60b4c16781fb248a3f44162808e8363017c000801d01a6470c1b3801d05d604948b0882b0fda01040f081cb036262a495241cba2c220ac3f68abd254906c636785d30002007406982eb05ca193c092804103c206c4166818d10b64584416879310461f1c3fa84d103160d3419681cb018a0bac0d2831e83970c1cd2595c50bf667d20d8c64f05d60b940c682a7036206ac0e58db283c3458441187c70fea209400e86ab03c218ec268967503160d049dd41e1a2c2208c3e38abd2726255c0c541cb85fe0c7a0c6d15b00f60a9a0c0c82d0f26208cb4f95aa82ff19f423541178aee598c9b740e38caa209cbe8827513f607249089365082a199c2508492819b10548e6401d819a458441187f52316087c8f6836b00be44d400084a504a209ac77191ff0cae101cd21801c819b3dcc000859b019a017c05880030082038c8b0882b0fda41ecc1f8a7881c741ec58940cd819a017c252800101621b3c296817f01c6045a0bfc05f00021294863891534360baa08bc117291a0a5cbfa4117822e129432a817f052e366c0038181040105fe1e69a4d07f9045e32a87650522693ca4683cc819b017c05898790006010402f836b0162458441187c70476062c02f836b22c2208c3e38041047605fc20380b110424194066865726d5033602f84a500024c3cab180b11ee60e3c1b5823922c2208c3fa882d0caa18a431686a70b621a8c04a92e111ba176410f82eb024a045c066831530422c2a0bfc04122c22094a684165a2c220848329199221e4eec32b82268267154402040279b7e0102000c1e1000208e42b3855d0ad201042cc8133157100062e98001082206340b280270082000c0184027804e458441587ed0a6a4a940e5851f001e02c41364165831a0854020882702ca45840f085d304165ba42c193bb223a0cb40bf8a1e8417063410a8041104e05948b0882b0fda208c3ed87c70a460884cdc857b2186) (q (ReplayFast.packedGroup 6 0x51e04481970082000cc9782208113051c357820f0416086c379875d0296053cd24832d0111083e09c810b032e01040a386af029608e493b832d1ade00c209cc197008204e41b34197828e052c09c85350abe07840258669041e5c340a787e90f8e1f6c00f8f910476065c0008375030108d6334804a8113053c0a5831f02da012c11a8a5a80030004044426980020b5a051c001014509960008282848f000412342458002091205dc0010175021e000808683b700040ed40858002021201ac0010069092e000824a849f0004d07406580020192025c001009509260008850848700044ec423d800220c211ac0011a3508b600084e28137000404d422b8002630a113c001120d0886000943e84370004d0c421580025cba107c0012f19082e000968884030004afe41f3800266f20f8c00130b9078600093b883a700042c641cd8002552a0e5c0012a05071e00094dc837f000469341b98002318a0dac00119fd06c60008c4e833f00045fa419b800234220c0c0011a3905be0008c9282cb0004558415580022c220a9c001158d053e0008b328297000465e4147800234ea09ec00118e904e600089e2826b00046a74131800230c2097c00118b1046e0008c00821f00045eb410b8002307a079c001122503ae0008bc481cb000457540e180022e2a069c0011815033e0008b9e818300045a340bf80022db203cc001163d01b60008ad880cf00045ca405f80022c52021c001133900e63ec9065258243d2018c001176100764b48040802f12f402040018d9e005c01880012b7e01aa000c01d0002017c00b80310d9e209c32199c928be600c02c831d32a64fec9df82cb019e379cd0085cf00aa12944f6401d80020eb400b40018062190c8b088230fb6005c413803100be000401c801d04f6010c2ba817d337e04f4c9d40438062000400b805f22c2208c3ed8039003a17bc0008031002e017c8b088230fb600e400e959127e64e8c196831f02da48b4079401da2c220b43c988230fb60004018805f002e0074191831d02da05e40be832d0082466432b862b0c5a378435384072e4647f45fd958b031500e641392a304ea02bc93e804129be504c8d4816d02f24254333986b0c5a3d34203951324c1005e033803900861834018801722c2208c3ed800124fa09b40b680f280cf00e40698043045201b4018882710dd010e01c9161105a1e4c00e8001008610e45f78b0332663232021c6cf008600e4069801700be00c4b9985c1140a12a4cc782e31d1661a2021c039002e00c48b088230f8e017c3678205008617049d9819f09522dcc2c7836b208a3d9407595cd03e232d2021c04122c2208c3e3800101c210e41368155160500ae0158a05317900e601c800100be02c406191d5045500e601895f902c9005e03c860d0072005cca083d3043e00c42e0864500be007435593b3018612a411c836b0086019c4cc80bf0c7e312a05fc239007200c400e80c12fae18fc3c5878d19f61f1c41289b08087010c5e0406795ce14946474043b2822b0c5e98bfd065e4cea00bc067059a007401c803100f261f41e9822d002e1704b99805f0d9e4ecc1c1804280cf01e4306801d07a6087c848940322e65194416879300721acc02f80c3326e459c05f863f00ce52045d940bf826a308a03cc00132d5017693b80408073039401c805d017e00c408580011ba601e421c8c48821702fcc8f405d8072000405f805d00621b3c058821b0dae208c3ed95630472101c20d804127e64142079c04104724fcc29e975133d10396be8803081c300044f540bf81ca00e401886cb0b8e1aa4ab18407095e458441187db00020384c5a80412a2602fa070c6cb0b8e1aa432184af22c208e407095630b8e1b2c354854f0a925234b5b88e5063e5cac89f80d281cb00c42e386cb0d5212bc8b088230fb600e4000805f01621994ab18249080e08e405f804081c3208483288230fb6000402093f30a76101c9ba91ee817f4fcc29d406dafe208bc0694043863200bc1738fc9023245247314039806256c4a468665042600e402f93d70086053a01cc66530c500c6036864b017e01b41e9860d22c220848328823226a00c437b855b01c220fc07292bb003e00e2072d1612aca1acca35837681c3183402f857b018500c6036860d00be039406180f301ca02fc03683d3045a005c306805f22c220848328823226a00c407086ef00736644aa680393281038602f83d30c1a4aec47c8a05040a458441187db216637a40b693d5023201046c1917501c22a0a018c979006103ce03683d3215600748b088290ed601b41e9821f00d209a41668101017e01b401c962681cb06d4036408f8866003a036c06d0002023c6a385851199023e04780e50082160cc2480e081cb01b404780030ad2458441587ed104600048ea928900021b3c35580ef315a340a047d16110424194412806d011e50dc001804105aa5c0a047c06d0002023c95d94d9000665f2047d16110561fb4000808f2746046c58c828915c9023e0008585163101de93c804080db007c03b800122c2209c036808f06ce0102047c82500024a9ca688d030812351a03bc003017e01048b08277104a33f2036c2390b32544a02bc2db3009007600e860d00ae08f402b806d003a1b3c83d80770a3e003c058824f154901de83d85830aba015c036801d0dae) (ReplayFast.packedGroup 6 0x114175406187f21c1c03084a50331018608087070dce20cc03e91050d4a13ac8d680531b760874845404d87aa003a01bc82f001d001e03d912f07f2001a01ad04f011d00ce01a80be8047015cb6680370066000c0588251004a478472a8323030e0c64011403380ae0134b668001006e00cc196822100c2209cbdd8251004a08a41d4821f00ca4fe45b740658d5a00c407b823d15e2026c6b486cb267a5d94020858f040202a2030c057009a5b340008031006e193c413945f012a14041b38323043e0dac020820102da3d4c4e387f328a2066a026c037291a026c32780b3104e0cec02691a930020b6c84a92df03922d748e085cd0c5a0f3420e82012739013601b805700c2028c05981af00021ab419183390676209c19680af2e62376c14e804d00ca061443799d704225f0c7e4824880cb015c01b80a30166209c05780cd01965cc4026991b1bb60c8c19d8033065a230c3bf828727aa62fc03286f72bfe2a5c1808324816700dc02b80a327f64efc05980cd2546135c05c8420819b511cb9840b9a91a1b3434240b3806e193c05940a38c9e028a030c057006e193c03080a38162484405180e309ae09cc05680b385b2654a056c253012e02cc229802f022e046463940a38c9e0b6c91140618dde0cb43278061104e06bc000863b02de066c2c29867051a0552030c64f28be37cc131405780c208e401b832d104e0944191821f046205b400080a306ce010402b81a100621a640208201033609340df4057806e09441148827045e0c8c0518179005e3954019832d0c9e0ce401298ab0096693402b9893077e033405c82a3035602b2066c35b113502e601b8251004a08a4413822f0646028c0bc802f1caa0ce4c5580330c9e693402b9893077e35a404d9643017206b417191e7055502e601b82510c9e69340258033065a02b618082e6814700dc128822f06460184019832d0c9e0254051894f27aa012c05690b10a5a058a056c04b31be0a8c07a8d8281470944118987b000208a41178323104e08e47968269267a00c407b80a52f820dd40e0809a812b3a444454061806e193c001882704a23954191823100c2253c0c3906105ce44fc04a82a3015a028c05c9893063102e69fd80252872623486740a3806e193c04a82a3015a39540018061104e470431696a502e102560018e550646094403081870c9e0a74cd080cd01450186997859b1d2100de0308275272a0b9444282eb22b60cb404a8271052600dc019831b2c7202e4018823d0632009496d800130f618d406282488173193c2bb817f070a0e64d34403784ea01849ca803104e20c6c04a8033065a0b941758037245a517cc42833b048e0c0cb10823d0002088434280410b1e080435680f7015310247ad403780c209d49ca82e5110a0bac899915b05860254019827f01520004956992f06760094c5583cf009608f46d1852d006e3c8a054c23904ea01849ca82eb024a00c418d826b065a1ab431a80a9014a03dcc0a80b90966010207bc16f3492055205cc3750c6a169cb939815108a1fcc25786970e061ffc2bf8f0b23fd02a613a8061272a0bac172915b05b609c416180950386517cc9d833b31260c0c1df883b125101860548061001e09d418d82c30066193c012833d27f6079c4df80f7008202e40e18297021503de34586f70aaa50842a940b9806214d42c18425207205bc0d8902d02a902a6030831b058600ccb1c80030082009419e81e70b060992052c18b3492017a030c27500c24ab40008031065a02a4052809a815300cc18d806101520b0c04a80f7017102a632780a90956042e9db81ba81ef036c335954281730cb413a803100c24ab4000831b012a09ac019989328be0a5c8b281bb02464c52030c27500620c6c161809504d60cb432780f70172000408584ab19be128cc49869100c2026c09a865722ca4c5209ad88f30c2080413240618d760182085c17104d6195c22a857f0d161bdc08585550aa60d94b4d410b8b06010205cc64f2c7a52d494d960323e6589c05c40f781ee08c496d40f7800601042528031000205c432b858308a9029e3358680814b2bc432c86bb043e4c5413582508027004c04d4033af5600cc10281d90c9e029419e9043034e0b62052d2ed03b2193c19c802504124d8425580f7055e0a8c171831b276e55a2019c2050216076409a820926c203dc8d480310c9e029c0c492ed277e009417380a506ce0f3c3a280410b2a10941008ff51ff637bc72c840b081200cc394413583b203f2085c1d922a902260bd80408063022401896cd0112042c0c080b1001e052c001804103c215740cb814f03ee04d435e84b70a0e080a0cbc10b030200c48f08088828f3ab4020410b826a000431d86ad0216053c105856f027b1fbc3f48139aa4e012a085c0890af200c42a685670296003c0128507093204f419796788063007c0a78031032e0222018c139003e053c0858181006222c209cc01f029e052c0858147030215bc0fb8139001e00c6044814b049600c400082d11c11051e04480b1003e051c0a741978162051e0a3814b205a000c0f0413982960c9c044872709321ab444a8001065e091c09e4089832e01040448139000607320a3c025027904e60a380890c66052c09c814f03ee083c118929b26e258f4018818d2b8a0814062420f8112065c02080030441)))) (q (q (ReplayFast.packedGroup 6 0x44c00640438062000405a8023063e18d43568043009501b60a298d10302119a021c0790b0a61d402f80e5000607ecace811d0a5a08149ab91f1067e04946d597a71e6d004e01d801700ae000405480310c6a008c19086ad016a000c18e831f04e205b40bf8043024a012c11e80130de61d740ce81ed00f1004e05a823d00965eec0178003016601d419485850396142c2d4806d0fd21f9c92a913520ca004a03ac0b5016608f402581250c6a0394a93850b0fd21fac3f391350e8e41940b4954d027e026c92881308087008c18e827100760c7c0bf97bb029e005c05484ed05d6335c9ca81332c365dba01dc03b01c208cc03a403b81c2008c03a831d04d602d40018057000202a40188635041205b407992e90cba1ab441a87ed0de61d7440e87d9085609fc0c8811700be010c06a80a5241607dc199803b1b5a3daa08bc0e1004601d418e826b016a000c02b8001015200c431a820902da03cc97486ad297e1bf411e883c81e7009405880f301ca08d40c540f38652017c2c1821081c3008c18e826b00ae000405480310b6a02d400180e102f60ca408b815481c3008c18e826b041205b402b8001015200c407080010d5a18d405a8003103a1f64310819a80eb08240b680a90062008c02b8001063a09ac03a80f301c204b40b740e18c6a0382096c023063a09ac000863501c241ac0d840f380ea008c18e826b041205b402b8001015200c42da80b501e604b40bdc00302de045e4cb880f0fc2414c0594075841205b402b8001015200c431a80b500ea03cc09680e502f6062c08b80b282f702c4059881f047a3c9a096c003065e1a6405940f380da0ca4098407580ae0004356820902da02d400180a9006218d4011831d04d616d494180750d2e12dc29b812c81ab017c0b9818a815b09d43249331243a3954064928d0596637c8d4862d083202b2059c063065201e202bc82701664a6c02b992f063e009408c932c816708c405940ab82a64cd4087408d828a0624230406b8312558a014c029216a084c72a96f080b32624025401d8a2e012a00dc0b5011a00560c3801d002a035407997ef043e02d403580010c7a016418e8323065a05b400d40758b06360200dc5831c4e405a00ac0f32fde24e40c3801d0036005400c80ab016a007c2bc94d3312a1a9c02c936100e904b610081b881e702ac05a801f01e6375c4138237064605f43218029005a173c0cf40f3816a007c175922d024a14b46d18643015603cc03580010c7a007406a8cd90b06074c7c29257044a05ea055c0b5003e209c055820b013604b411b993b03861294a38420b816a209c00f8dd3291a558c13d8419327502aebda80ab2fdd04b6bda821d01aa007405a8827003e01ac000863d0d5a0064014802d310609ec963895302da101c096820b0fba0c9c3fb872f017d0876bda801d0437160c66c80b12eb103ce0798238812f025c0c7420f82da55dc0be40f3816a007c2ae897901e501d603a862e8417157c83c419f805e09ec6f0862f091601d20bdc327017d03ce0be80172ba615e40be817b3106603cacf406b816a01ac37a801d021e012c0fd804f01a501ae0798657016a007c86f820b030e477c06a801d0b06067c03586650002026c1ba86bb0dfe68c442240f3830e4394079420b816a01ac0f840f3830e00748ef80d5096602d400f80f30416101c316862904f6173402c993a841752747a54187816a5e6a0c2c6bd0ec24934abb40d5816a046c033801f00d6035411c80010136085c0c540d5816a007ca46827b1ba6558c413993b29360d7c06a401d82fa209c0b180b5003e00740c38041031e12447f8401d816a007c0b1817b31060614017976f00390616c0b97ee82f705ec0c2818e82f34c1c2bc817d002e063cc4195d3030a24aa0a5c29b25dd02d605a817d041102d6104817902da02d42ae814b02de160c10581b1041e06d4108d5a10fb61fa4b86804a841f2dbc012420b865e1a640cd414b829602a4018414b8296000401185b504161f7c4039213132d082e2048f7a8413008c18f404182fa058c020417582325bc2091c9f93492293205acf3b016a15ec38380230246209c90e881920465fc418f952302ea6342101ce150a7236c20d0cf611eae06846e34133829e04ca100d4ff00c50356ab1948d0c861c6c06a870883cb08141778a4d01f6142c09f8ebf03ca3d8a0f0c13f05de142c0e58b67196609043488eb91da9072e2858585065e258a0e4c017029e13a20e3c1a11ff900ce029803283830f3c1be41bf879e0eea007c3af001d06be1d8800e83570f4400741a787ae003a0d0c3d9001d01c6038800e80e701cc00741978766003a0c9c5350af901062aa8040831f155c0204189883601020c3c41d0081060e0c18040830b107c0204181882e01020bfc185008105f60be804082f7130c02041638aea01020a7c5710081045e27f8116814f128c053414b904e3e4209ac47f06d103d627f80f4824f014c0fc41238c9e0b6208fd0bd0495045e375818e8023016c008410b8aca047a07bc55f21d503d62b2967c81c713fc67440e18ac23bd2066c19f01c21e2c0b7824322e102e6093804a8167091ca2f40afacce012a001c1cb0006071a054c023243900e625b81930072085440e40a382a607dc08740958d5e31b460a8cb31a260c9c197895c811f018c1978b5080cb) (q (ReplayFast.packedGroup 6 0x55ac383818b03ee1ab41948c5121f661cc2c1863b19ea05144714057831607dc1948b8d17ee52e448040518d761af403f404d9ec2383c0ad8f008097451c0184015800255ac00a4043a40e062a019cb5109fe2d3a00ac0010eee014c383801500664efc19e82e505ce654c10680512b2209f407c4015802a3f9a01dc07f0a160a2a019c0010046036401982e505ce398c0bf805102fa04ec29388368067160c06c80dd0b224e7c00a8fe52e2e3e6c15e8fc701920b940f190ab1bde365c12f80988053161403f401580020cb418f831d05ca0b9c0118119042600542938b31035a00a4ba590d88053008c41390e1009500960be9742804700046dd82e7268e00046dd82e7004a008c0149043020a221a014c029008600ecbb84029800200a4019804d03421c1c22c937a805300a4021803b00663b941ce4023800236ec01980231fe500a60008dbb05ca0b9c0288025238e1c1c0298ccd32a600a4b95827d06da4ada025d61103b9010e000803b01323b9401281e312b636ec06f852b209100ee0008dbb05ce4d1c00080251b7600ec01986911fe63f240118107041900ee0a482e48067052401940398ba255442fb82950d0100de0d282048067000417282e700a20094348882700661b1c1e593512bd6032c398820d10bd00ce8ee9807078a54fc06d991d320d00a617280250b12160200ec6b721565e02009c00d2da2243c274400d80021bdc0cc80010df21bdc006868b0dbe1a94c5790b100250036000800d00a61bdc3738d9f0292128c255801d2dda4264c5e8029251e3aac18e402980021bdc36f86c912da5b4436386f92e3a15e41028df50065007600086f70dce05246cf8579001a014c0a78401072613941758029046d003600085790dee1b7c36486c70d4a1b9c37c800d09ca052417597c90026128c05699ab3026623a009c0010dee1b7c36386f90d02100c2478280800b02641028004801b139c88c84eb26ce00340098001235a0184a1e814f0df205340a482e32da2165c102921b2be61004351867b33de18a400e80338ece026200ec205018a1e6c9c180fa8037014c000400d89ce00340094015906e0002009c0010dee1b9a006c00d05c613aa006c00109ce1bdc37c84eb0dbe1b1c006818d080900369a380368003000400d801d023e091c18c88b10065000e04980968003004c000800d03e10006006801500021ab410a80030fde1fa401c80d30272054a01cc03900021ab410a80030fde1fa403a822a8073003400a8001002605bc10a80e5000618ec03186ad0279004e00e821b003a02c42bb801700260094a2f8691317a03b4a6986cd1bae0c74ca993fb2af900ce298803a8063005c099401d801a01e40198239003a046c35787ef0f1600c4075801b015500c6177801b02a6012c069401d803a00e403c80330062019c021801b02ca033c025d6670215010e357832f045900c602180790072007401882390066012c357987b00ae04bc012801b0185015e5ba832f010e07ca025c7ef103a21143ff89992a9a087c112809b2b62000200ec2390072010c03c801d0236019c025868d0d2661ec76884e1004a08f4775812f01360cbc6c3404b80ce00cc02c401d8472010c03c80330d5e20743ec801d2ac6101c9e28188803b012c04d86bb047200cc02180790d5e20743ec87ef0f1600e432680570002017c252801d06d602349d7924d202d007611c8079089a00cc00e86af106a1f349d280ce80bf000408499da80af3b44270806d048900e602180790c9a00cc087818b0d5e00e40008239106a20743f087ff00be263c04d86bb00d600c42e08ec700ad01ae96c92150115017e3578079106a1f341b5838d20564e94077403983161abc02180790066006c02f800301ca018c2d985b52cce1614085809b006200e403540798036085202fc18b0d5e00cc00d800301ca018c35e84b12cce161408587ef20ee541c8a887d305e213ea021c01b042a010c01980790236062c02f824f05a201d40fb8795270239d478f40798036010c019807902de043c072809d01ca000c10a86af106a1d6c11e80b9034501e610a86af009601d600187ef0f1601b611e91708087006c0b28067006602fc0608327015e033a019c00d006618fc0364033806606d4021801b046a0552021c033001a07340f885c111f2010c0b181f9207e281404497c6808700cc00681cd03e217049d9836b019a1f1c02140338066000431e800d00db046c025c0d30036012c0a940338c6600cc018863900da01d4012992f01d6046c069810f014611da03ac38d2ada030a036c1270af621ecbe784a51f8201eca13404b836e012a02bc1890b8205142f4808d08d2006c84e403389c214a49e380571da2138430780250d223bac019809b30b601b47d1824103b603ac0dc80bb0262182c934406d89c2009476885c10c661bbc0cb80d301de06e40428e990cae160c0c4862880af1704319928a808706d411c9877274a066a01dc205047a3d02011c1c71be1003602b80a90076004c011831f030605fc0b6831d04de09c4135800100620c8432780b50006010c006812505d6087c14b9395045e00bc036807506524ba4a47822680eb062c031851102dd003600085b50c6a1ab400180d502e6018ca8386bd0b0a12c40db89a910c222243e289cd1f2a1f4435081eb03ea196c32e84fb05e2) (ReplayFast.packedGroup 6 0x195c00780990022072c5ce4011809a17b432b8086801f0cbc35d8e992fae4dcc12082d10f1a1da43c188032bde0bd434982df05c2016c0e8904b04ce0aec11184f700be01cc038800f0021017e04d801b1a8e68a402f855b1add00061978659017e000419480c705de17b432b86430182026412080c28183190c02685ed0cae008c34186812e3a02dc083928f1cea367c9cf86c502a20fbc1cf40018cae196405f86f1065e0bbc2f6804d0c9e165c3418681014a041c24a80010df608341758021024a11240608b9d02ee2a0a060c465111229e205fc0c1065e0bbc32c86bb0cae013405f864f0d060b349c883470f1a1e243c987831006419405280c904820bd415884f70df6008c2ad809b07ca341a064d511173902fe02682ef0bda195c0648b45010f190cb8e86830d0202dc083928f20424d3c36285cd017e0fbc04340c98d5a0bbc2f68241018618cc326864317e628a479f80c7803e2b12061c04d2e3a1a0c3408f9d020e4a3a060c01b0cb2195c02680c1182e190c3418681016e041c94782b906390306026801b05de196432b864f0d060b6c106804d0c9e1a0424a82ef065e1bec2ad8857152211946a340bf890210fc1e383630c5100560f0801481733ae400a40a3a27e0052023c04722aa07649b08205020a2592023c0150112011c9cf80a321aa1f0c02c80b8817701ec88f80fd03aa06f205cc097011208149cf80a3002a011c02a801f32a61bec2e3861f0c09028e1028059208606a405140b58d7a4e6a059c163014502be18f805d02da3722030c057162100060308000815b0d4c00040aba8b60002054c66d0001029622e800081475d2c000409da436000204dd0150001023694080008117445c0004089a35a0002043d0990001021636f800080eb1b2400040558d8e0002029c527000101363838000808f1b740004045800246b4140404385c6005201bc057154900ce02b8ace8057015c4f8402592a6110a005c04d001600ac01280330132000400a82e3012e0c7c6fa803720824db436e82192edd00ce012801505c6016401981fb0086372cb688da9012e0224cce4043824a00ac01981fb031603dc026815b063e01d40be9770806700ac092804d047216bc3f487eb0f8e1d1c0b4816b002a0b8c09280590472025c18f80371e8e3c84795825d2c264bd404740258056049411c8069006600943a585ae804b01340158033008a04940fd818b01ee009418f4033802a456c1718099012e58da015c04d00b200ac0f18097063e00dc01988332292456c02280cb2e8605f42c185911dfe3ea47af8fd702ba0212019c04d063e00dc02c81e3008e00cc0af81671d7900ce04c80330085011e026831f006e005402c81e305c6372c6d48dc102ba00cc04c4043802a0b8c7c14033812e0222015c04d2019002e000804d0046209c18e82eb008e00cc0058291272a014c383802b0c860d4c02a8af28017000402c81e305d60c7c04b801500161b6c02189191d0208149b08f81010e05f41078583011e402a021c31d04260c7c04b8059013258940218063065e28d2021c097104e008c2c281850f9e05fcbb792530b49002e8048fd51f4e3abc7058efd03fe002a019c023009a0c74175804709fa010c18f809700b2078c019808b0119010e0298055080900ce04c803300860cbc0ac408d810e167c3e7408baa665dba029c0010522014c6eb4087813608149b08f8102fa160c3e7404785d601348468f6100020bac85580c9008e1d9418e8015010e023482086dd225e022c15a408da156032c3b2908d012e01640f184fd0b3e5dbc2ce8fa91fae021477f4087811a07ec82080798a2e062a026c059277e367403c809900b24efc8f281e3009901e602c93bf23ca025c00a8079010e0b8c2c490ab01365df404e81e703be1f3c2c185850222081a04ec079002a0b8c02c8097277e42ac2c4977d021a479404d81c503c6246419e82a9013a1f3c2c2858701fe039c0748dde813b01642c5409b9e56370412f8f34810f016404b93bf065a0bac41980871bea4db40f3928c812f0164348408d8002005436e912f21561d94023964901924864045c2990d1502267d5825d04b6383c8ad8fd8810f403402c93bf0891021602c82f3068628b203ac01505c6016441386912da23b4c764807504b6097406480c701963b74bd68da880f301649df869103c63b4c03a82eb041a42ac76e825f1b5101d600a82e310663b2412e8da88023040c0d780108097036c06580dd0906012a036c0010a4e008a033c179003d017e22880008043000400a86110019005e2bc801702fa051c0c7832309123e040a5401380b2017c00080630a4e003485e80b1002a004c0338707243646b435284e711c60dac220932329ae0084035806d03c2292a036c6ad1af6104c3fc9991102501ae031858503c9008610280630ca25dc40104067800202c46118b49217a30ac00a8527001a1c1c90d91ad0d4a13a447182e3017a64345d9405f80be0004102856903ee0ca4293800d217a02c4383921b235a1a9427488e3024a02f437d863327964d2c23686ad1aee142c62e405f8002149c816857f0b06009c0e4816d024a050a02bc18b00ae0164b9080010b0a08e40c58329169e28cc285952727d61f9c16682d120ca2ee4a45864f0e0e546a02bc23900ae006c6904059aad6000202bc00100ae))) (q (q (ReplayFast.packedGroup 6 0x4e7c9b08f81002a238486a80b30b063ad40ab8f06802b08140928043036600548f397fa80433ecc7c980211db2056c0ab8f311d2a213c102402180b25b449128e9502c23cc200cc059001e0b3412f8015024a058405092251e61004e02c8013002e145c03e40138002017c26d80628013016400080091d4a5b3c69c8077006201f2007c0230036004c27e808900b2003c020808d0062006475280212c49011602c805f00d6012a020c059277e47949fd801309fa022412b800f2ede00c4bc0859f1c2900c602c80990a2e005a007c01b0046016400984fd011200c49df93fb057a1624876928d001e011417581df094a01d4c88806d04060102018c01309fa022402c80091bee008605c805900260084c828a3509fe00c2010c50b0a2e0084197806480670164526832f1475004e00d80710026017c01980628027006c038805103f602040398059002600740e780490d7a072c9cd8003016600ba024c01b00e601c4028808100b200740e7801303f60122028c01b00e20204042805103f6016400995d518ba021e9cd8b7527c6301442680b30f264cd458c405180360214038808100e607ec0e780590026012602480471b8d012603f805100924e6c6e38bbb01660812042c0710107006c019c059006501c60138080809302042f682411c2e5b3c6ec4027803601cc013805f0092018a013c073004e000402c804f007201ae0158030809f01640158a34804f006c0398005004e01fc024c039007701640094027803601cc02c8013004e00e453f4027815a01cc00d8059002601c401c8a3515060cbc35f8635262a692413589f3004e0c8a01cc0230d7a161407a80e329160dac24a884707fe1f54cb24005803601cc0028035009600e405686bd0b0a00ec03585b500b2004c01886ff19d220245ba8845092a101c02787db261e02ccb7b8048810301dc03ec01b00b2026400b801300f307ec26d8b510d7e4f8c744939b109a2cfc059879328862a9a03bc01b00be018c02c80990067004c26d4003800600ca02bc00300ad002e001800a806f000c01b404d809a029a03ac003055901ce001823880e3000ca48406d80065d6a035c0033011019e026868a80cb000c628406180062fda02fc0030315016e001806080a7000c585404f8006287a025c00314ed01260018a628077000c53c4039800629c201ac00314e900c60018a32805f000c5dc402d8d0a32ea015c00104820cbc9f182f7108e1a74c1b402782da05f480b85830fc2212c3824019800637d412a8019005a0e9c01a402580b24efc0ca4021800601e200fc22f00c90076001818b18aa072c69040178006062c5a781cb17190056bbe80431be900360be8163037500160158003809a000c0458022800700540068003002e5d8c0024017803a59c4080807d0e7e12b2002c003001a02049ac80150796001402680172b7603ec0cb8f7d1cd23f4c14285e52be6238a00bc00d002a0f2c001801f1ec23d5c0d381ab1eca44bc7a84015801a000c0658082801b000c00e8053001a139c00a80cb009100560018053001a0074274915b009a5c0400a98a707c2604a002c01d0af2001402990f2800b000c2bc81d68007008c001801d009a014c006808509ce5c0427480750702001414080d101b64fec012817500a60134042807527f60c7a002c053001a01342208017003e014c006801d09d2013404280752da2139c3b3962f0042036447196ed32a642cc33e8d7d000900860268053010a01d4731401780a6003400e970109ce0e042748119012600bc00f804d010a01d4b6887670006164cb768cd90d4602c4471962f017a5bc406c81df0592005c72a804d001a238c00e84e72dda13a404280752da2007c6be92190cfa37d439b88d104b2023a00bc27b236d000e00e804d029e000c00b8027006205fc0c196d90046014c20083930702100c09a88d72eea62aa00bc017003e5dbc246804b092200840d095bb01f6065c00090368043014cd094017809a477c00b8066803f0814026962e803b0134352806d01090056029800d009a0fd4a3e8084802700a40008011004219343278013151e2ea404a8d3100da005403f401380421be4008802900021ab4011807f003a01b404e86a509d204dc009806b039627e200ec00100fe193c3218633009e00e49df8257203a007c94780fb0246007401d404f80020cbc00f8a4d03162b9cca096668073000403f864f0c8618cc00f80b901f60814baa81228043195c00080110042013434180b705723a42010c021009a08e401186fb014a026c341868100fe3a4416d849509464e5484b82eb024a00e419684652cdd00e618f89650326060a010c04d00421bea008c657002100a600086570052004463640298002195c356802301360044625863b185a01fc51d80290ace142c0fd96c91296013c03b8ad48023008c04b804d011202a405586072196172c2e4817100723a42000c05900021964008805b16b1004632b801080b7195c011809b0cb2000402d801b009a31bc94c8c61147a313402f850b0df6232c0108c5680bf006c637864f178607eca55405b800217b432b80592c1e0046321804d0d021a0c083800e8003008c00082ef0cb2018c0088a4f16d604fc120809703c63b62008c04d05de195c32186810d0612ac007c0a51d563a42000c00104fe0cbc17786590cc2) (ReplayFast.packedGroup 5 0x125c160946d1e9e38cc094809f037d001e004801300f601cc001808300fe0164003806303f600340108079000a073c0568c451a0e2fac35f93e30c6a4e6c422976701662bfa009c009000a000c00a80630042004c07a807b06ea001c5214015801201640028099004201ec00980ad002a28d454186bf065e2dd498a8a2104d6193cd2682a4800f0024011808907ee02b402a8d9f0c9a3f04003804d005a051200ac0091b3e002c010800d000a000c03986bd0b0a12c4a4580f522d62114423884b06f21f1c3ea87ed13520454b4b96690255004e004807b001a0014001807300fe00cc06b894b111229ac0f480fb024a1df2006c00309fa145c27f808900fe018c0278098800b0164002800d003628e2006c01b000a000c01484db18b9001600d8005001a072c0098b99005601fa008c067003e42c2006c01b0006018c00984db000232ca002c01b1496006c01186bf000601cc19780050bda022427e80ad110629fc548858512965444147930b111203c40f78845108e05043e391350faa4e94b4b803f214e0d44237879d229a1e5c048806f038216f432e8434800b006c004832f0d7e000c002800101324f8c5ba8d9f001601ec53f8241108e289414f84ff0b0a5c8444480f50faa5a5c092803d004a390a002c01b151d000e00d80590006007401a4003802a17b40448039000a016402f800d00ae000c0e58052801b006c02c80150022022427e803900e6017c2f68005039e07ec006806500c21afc9cd80b2801b006c02c801100be17b40448039000a07ec27e86bd27360032002c4fd000a017a00ac015008a026200ac059002a005c03f805900021aec00c800d0b061bfc42388032e0e019200cc05f006e00ac001400d801201ec0b180bb0019005602f81fb00b201cc35e850b002a072c4a5800100060cb49cd805c801f01a4004c009007201640138073011213f401080310076003c0e781fb003200bc0018065016a02ca007c023007600c4004803900b2009c0398047001e020c0e781fb0032247c5dd864f009a025c062981b26c50066018803b03f600240108039008e003c19793e3109a1e4c1a4834d059a098400c834501463c9201dc03100be020c0314039811213f404040318012022427e8070804f002404484fd00e2004e00d8059003a0164010801b2baa022427e80831732018c62e81fb010d0026004801300fe020c00a4021803600ea00ac50b00e6017c02d81fb12960cb405740138132002403f804b09fe009a004c001001202640228013009e018a009c07309fe00e2004c0090172003c00980010032008412e80151b06010c6e74015801e004c00c8001040a)) (q (ReplayFast.packedGroup 2 0x1614258948b013245ac422884710961f1c3ea88030fda26a41da970733da16a4516823f03de07f409040098012001c6cf800d00b20014039806300fa085c0158bbb0c9e0042003c009001e008c0068059000a000c03980130106008403f80631b3e01ec03c80470112073c0fd800b07ee0fc400383750936) (ReplayFast.packedGroup 0 0x300e6001402c800d000e000435d80090106)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41399 : (runProg 6 (evenMask 217) (s41399,get4 s41399 0) p41399).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 33] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6441 := (m.poolC false [18, 51] [57] 0 0 (by decide))
  have Z6621 := (m.poolC false [33, 51] [57] 0 0 (by decide))
  have Z6645 := (m.poolC false [34, 51] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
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
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h48 h52 h63 h64 h76 h84 h90 h93 h94 h96 h107 h112 h116 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u29 := (R u93 Z1447 93)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u93 (R u90 Z1268 90) 93) 121)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s41399 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3786,(R (R (R Z7766 u28 28) u52 52) u116 116),(R u1 Z4 1)⟩,⟨(R (R Z805 u76 76) u96 96),(R (R Z4753 u76 76) u84 84),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨(R Z1868 u116 116),Z5275,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2659,Z6863,Z2659,Z2659⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z4019 u76 76),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1079,(R (R Z4871 u76 76) u107 107),Z1079,Z1079⟩,⟨(R u71 Z2010 71),(R Z5593 u96 96),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u120 (R Z2925 u116 116) 120),Z7048,(R u120 (R Z2925 u116 116) 120),(R u120 (R Z2925 u116 116) 120)⟩⟩,⟨⟨(R u71 Z367 71),Z4222,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1373,Z5004,Z1373,Z1373⟩,⟨Z2244,(R Z5717 u107 107),Z2244,Z2244⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z7285 u52 52) u116 116),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z638,Z4535,Z638,Z638⟩,⟨Z1740,(R (R Z5139 u84 84) u107 107),Z1740,Z1740⟩,⟨(R u48 Z2402 48),Z6689,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3572,Z7557,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3858,Z7812,(R u65 Z27 65)⟩,⟨Z868,(R (R Z4775 u76 76) u107 107),Z868,Z868⟩,⟨Z1919,(R Z5431 u96 96),Z1919,Z1919⟩,⟨Z2755,Z6917,Z2755,Z2755⟩⟩,⟨⟨Z269,(R Z4071 u96 96),Z269,Z269⟩,⟨(R Z1124 u94 94),(R Z4909 u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u120 Z2059 120),(R (R Z5617 u96 96) u107 107),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R (R u57 Z2948 57) u61 61),(R (R (R Z7135 u28 28) u52 52) u116 116),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u65 Z431 65),Z4339,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5030,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R u48 Z2260 48),(R Z5755 u107 107),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3359,Z7406,Z3359,Z3359⟩⟩,⟨⟨Z677,Z4584,Z677,Z677⟩,⟨Z1760,(R Z5166 u84 84),Z1760,Z1760⟩,⟨(R u48 Z2463 48),Z6753,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3647,Z7613,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3880,(R (R Z7844 u52 52) u116 116),(R u1 Z45 1)⟩,⟨Z926,(R (R Z4826 u76 76) u96 96),Z926,Z926⟩,⟨Z1948,Z5452,Z1948,Z1948⟩,⟨(R Z2795 u56 56),(R (R Z6957 u52 52) u116 116),(R Z2795 u56 56),(R Z2795 u56 56)⟩⟩,⟨⟨(R u7 Z317 7),Z4115,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1167 71),Z4931,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2119 121),Z5655,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3032 57),Z7199,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z509,(R (R Z4435 u96 96) u107 107),Z509,Z509⟩,⟨Z1609,(R Z5065 u84 84),Z1609,Z1609⟩,⟨(R Z2320 u61 61),(R Z5792 u107 107),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3427,(R Z7449 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z705,Z4635,Z705,Z705⟩,⟨Z1794,Z5217,Z1794,Z1794⟩,⟨(R u121 Z2538 121),Z6788,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3690,(R Z7690 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z3978 u76 76) u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z982,(R Z4847 u76 76),Z982,Z982⟩,⟨Z1971,(R Z5477 u107 107),Z1971,Z1971⟩,⟨(R u63 Z2843 63),Z7009,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4166 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1251 57),(R (R Z4982 u96 96) u107 107),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2175,Z5681,Z2175,Z2175⟩,⟨(R (R Z3119 u116 116) u122 122),(R Z7248 u28 28),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨Z557,Z4490,Z557,Z557⟩,⟨(R u65 Z1700 65),(R (R Z5117 u84 84) u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u62 Z2356 62),Z5858,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3471,(R (R Z7481 u52 52) u116 116),Z3471,Z3471⟩⟩,⟨⟨(R u71 Z746 71),Z4715,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1833,Z5252,Z1833,Z1833⟩,⟨Z2605,Z6835,Z2605,Z2605⟩,⟨Z3739,(R Z7734 u28 28),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3803,Z7787,(R u1 Z14 1)⟩,⟨(R (R (R Z809 u76 76) u96 96) u112 112),(R (R Z4758 u76 76) u84 84),(R (R (R Z809 u76 76) u96 96) u112 112),(R (R (R Z809 u76 76) u96 96) u112 112)⟩,⟨Z1879,(R Z5281 u107 107),Z1879,Z1879⟩,⟨(R Z2663 u116 116),(R (R Z6872 u52 52) u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4031 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1098,(R Z4878 u76 76),Z1098,Z1098⟩,⟨(R u71 Z2018 71),(R (R Z5599 u96 96) u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u120 (R Z2929 u116 116) 120),Z7064,(R u120 (R Z2929 u116 116) 120),(R u120 (R Z2929 u116 116) 120)⟩⟩,⟨⟨Z386,Z4235,Z386,Z386⟩,⟨Z1377,Z5010,Z1377,Z1377⟩,⟨(R u48 Z2248 48),(R Z5723 u107 107),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3318,(R (R Z7292 u52 52) u116 116),Z3318,Z3318⟩⟩,⟨⟨Z652,Z4546,Z652,Z652⟩,⟨Z1746,(R Z5144 u84 84),Z1746,Z1746⟩,⟨(R u63 (R u48 Z2411 48) 63),Z6731,(R u63 (R u48 Z2411 48) 63),(R u63 (R u48 Z2411 48) 63)⟩,⟨Z3614,(R (R Z7564 u52 52) u116 116),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3862,Z7819,(R u65 Z31 65)⟩,⟨(R u90 Z895 90),(R Z4780 u76 76),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1923,(R Z5435 u96 96),Z1923,Z1923⟩,⟨(R Z2766 u125 125),Z6926,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z287,Z4080,Z287,Z287⟩,⟨Z1129,(R Z4913 u84 84),Z1129,Z1129⟩,⟨(R u120 Z2072 120),(R (R Z5623 u96 96) u107 107),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),Z7154,(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125)⟩⟩,⟨⟨Z455,Z4364,Z455,Z455⟩,⟨(R u62 Z1516 62),Z5042,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R (R Z2289 u107 107) u112 112),Z5762,(R (R Z2289 u107 107) u112 112),(R (R Z2289 u107 107) u112 112)⟩,⟨Z3380,(R Z7413 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z682,(R Z4603 u107 107),Z682,Z682⟩,⟨Z1764,(R Z5178 u84 84),Z1764,Z1764⟩,⟨(R (R u48 Z2477 48) u64 64),Z6759,(R (R u48 Z2477 48) u64 64),(R (R u48 Z2477 48) u64 64)⟩,⟨Z3656,Z7624,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3884,(R (R Z7852 u52 52) u116 116),(R u65 Z65 65)⟩,⟨Z941,(R (R Z4830 u76 76) u96 96),Z941,Z941⟩,⟨Z1952,Z5458,Z1952,Z1952⟩,⟨(R u126 Z2807 126),(R Z6972 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4139 u84 84) u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1174 71),(R Z4953 u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2136,Z5661,Z2136,Z2136⟩,⟨(R u121 Z3048 121),Z7210,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z531,(R Z4447 u96 96),Z531,Z531⟩,⟨(R (R Z1629 u28 28) u64 64),(R (R Z5089 u84 84) u96 96),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2332,(R Z5805 u107 107),Z2332,Z2332⟩,⟨Z3437,Z7457,Z3437,Z3437⟩⟩,⟨⟨(R u7 Z714 7),Z4643,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1815 u107 107),(R Z5236 u96 96),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u121 Z2547 121),Z6799,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3710,(R (R (R Z7695 u28 28) u52 52) u116 116),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z141,(R Z3990 u76 76),Z141,Z141⟩,⟨(R (R Z996 u28 28) u52 52),(R Z4853 u76 76),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1975,Z5484,Z1975,Z1975⟩,⟨(R u120 Z2855 120),(R (R Z7020 u52 52) u116 116),(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4184 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R u90 (R Z1338 u89 89) 90) u122 122),(R Z4987 u96 96),(R (R u90 (R Z1338 u89 89) 90) u122 122),(R (R u90 (R Z1338 u89 89) 90) u122 122)⟩,⟨(R Z2185 u122 122),Z5693,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u62 Z3188 62),(R (R (R Z7255 u28 28) u52 52) u116 116),(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨(R Z569 u28 28),Z4495,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1706,(R (R Z5122 u84 84) u96 96),Z1706,Z1706⟩,⟨(R u62 (R u48 Z2364 48) 62),Z6057,(R u62 (R u48 Z2364 48) 62),(R u62 (R u48 Z2364 48) 62)⟩,⟨Z3510,(R (R Z7486 u52 52) u116 116),Z3510,Z3510⟩⟩,⟨⟨Z758,(R Z4736 u76 76),Z758,Z758⟩,⟨Z1845,Z5258,Z1845,Z1845⟩,⟨(R Z2611 u122 122),(R Z6841 u28 28),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3759,(R Z7741 u28 28),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3809,(R (R Z7792 u52 52) u116 116),(R u1 Z18 1)⟩,⟨(R u65 Z840 65),(R (R Z4763 u76 76) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1897,Z5288,Z1897,Z1897⟩,⟨Z2722,Z6878,Z2722,Z2722⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4044 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1103,(R Z4890 u76 76),Z1103,Z1103⟩,⟨(R u71 Z2023 71),(R Z5604 u96 96),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2936 57),Z7079,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4247,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1390 u89 89),Z5016,(R Z1390 u89 89),(R Z1390 u89 89)⟩,⟨Z2252,Z5730,Z2252,Z2252⟩,⟨Z3326,(R (R Z7305 u52 52) u116 116),Z3326,Z3326⟩⟩,⟨⟨Z657,Z4558,Z657,Z657⟩,⟨Z1752,(R Z5151 u84 84),Z1752,Z1752⟩,⟨(R (R Z2449 u107 107) u112 112),Z6741,(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,⟨Z3618,Z7584,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z35,Z3868,Z7827,Z35⟩,⟨(R u90 Z908 90),(R Z4802 u76 76),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1929,(R Z5441 u96 96),Z1929,Z1929⟩,⟨(R Z2771 u125 125),Z6937,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z291,(R Z4086 u107 107),Z291,Z291⟩,⟨(R u7 Z1141 7),(R Z4919 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2086 57),(R Z5630 u96 96),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3018,(R (R Z7165 u52 52) u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u90 Z476 90),(R Z4426 u96 96),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u63 Z1562 63),Z5049,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R (R (R Z2293 u76 76) u107 107) u112 112),Z5774,(R (R (R Z2293 u76 76) u107 107) u112 112),(R (R (R Z2293 u76 76) u107 107) u112 112)⟩,⟨Z3386,(R (R Z7421 u52 52) u116 116),Z3386,Z3386⟩⟩,⟨⟨Z689,(R Z4614 u107 107),Z689,Z689⟩,⟨Z1770,(R Z5188 u84 84),Z1770,Z1770⟩,⟨Z2507,(R (R Z6777 u52 52) u116 116),Z2507,Z2507⟩,⟨Z3668,(R (R Z7630 u52 52) u116 116),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3899,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z964 u84 84),(R (R Z4836 u76 76) u96 96),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1956,(R Z5464 u107 107),Z1956,Z1956⟩,⟨(R u126 Z2815 126),Z6981,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4146 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1193,Z4958,Z1193,Z1193⟩,⟨Z2161,Z5667,Z2161,Z2161⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7217 u28 28),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4461 u96 96),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u1 Z1663 1),(R (R Z5093 u84 84) u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2342 u125 125),Z5823,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3446,(R (R Z7466 u52 52) u116 116),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z723 7),Z4687,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1819,(R Z5241 u96 96),Z1819,Z1819⟩,⟨Z2556,(R Z6808 u28 28),Z2556,Z2556⟩,⟨Z3716,Z7714,Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z160,(R (R Z3999 u76 76) u96 96),Z160,Z160⟩,⟨(R u93 Z1054 93),(R (R Z4859 u76 76) u107 107),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u7 Z1986 7),Z5497,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2877 u127 127),(R (R Z7025 u52 52) u116 116),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u7 Z343 7),Z4206,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1353,(R Z4993 u107 107),Z1353,Z1353⟩,⟨Z2194,Z5700,Z2194,Z2194⟩,⟨(R u62 Z3193 62),Z7268,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z621,Z4514,Z621,Z621⟩,⟨Z1724,(R Z5128 u84 84),Z1724,Z1724⟩,⟨(R u126 Z2380 126),Z6317,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3528,Z7515,Z3528,Z3528⟩⟩,⟨⟨Z770,(R Z4741 u76 76),Z770,Z770⟩,⟨Z1853,Z5263,Z1853,Z1853⟩,⟨(R Z2635 u52 52),(R (R (R Z6846 u28 28) u52 52) u116 116),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3764,(R Z7750 u28 28),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3825,(R (R Z7801 u52 52) u116 116),(R u65 Z22 65)⟩,⟨(R u65 Z853 65),(R (R Z4771 u76 76) u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1903,Z5301,Z1903,Z1903⟩,⟨(R Z2743 u61 61),Z6897,(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨Z247,Z4055,Z247,Z247⟩,⟨Z1109,(R Z4899 u76 76),Z1109,Z1109⟩,⟨(R u48 Z2041 48),(R Z5611 u96 96),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u57 Z2941 57),(R (R Z7116 u52 52) u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4322,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R Z5023 u107 107),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨Z2256,Z5743,Z2256,Z2256⟩,⟨Z3351,(R (R Z7390 u52 52) u116 116),Z3351,Z3351⟩⟩,⟨⟨Z667,Z4574,Z667,Z667⟩,⟨Z1756,(R (R Z5159 u84 84) u107 107),Z1756,Z1756⟩,⟨(R u48 Z2455 48),(R (R Z6746 u52 52) u116 116),(R u48 Z2455 48),(R u48 Z2455 48)⟩,⟨Z3635,(R Z7593 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3876,Z7834,(R u1 Z39 1)⟩,⟨Z917,(R Z4807 u76 76),Z917,Z917⟩,⟨Z1940,Z5446,Z1940,Z1940⟩,⟨(R u62 Z2781 62),Z6942,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z295,Z4099,Z295,Z295⟩,⟨(R u71 Z1158 71),Z4926,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2099 57),(R Z5643 u96 96),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3022 57),(R Z7192 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u90 Z486 90),(R Z4430 u96 96),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u93 Z1590 93),(R Z5061 u84 84),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2310,Z5781,Z2310,Z2310⟩,⟨Z3415,(R (R Z7442 u52 52) u116 116),Z3415,Z3415⟩⟩,⟨⟨(R Z701 u94 94),Z4627,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1788,Z5212,Z1788,Z1788⟩,⟨(R u57 Z2521 57),(R Z6783 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3675,(R (R Z7671 u52 52) u116 116),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3973 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z969,(R Z4841 u76 76),Z969,Z969⟩,⟨Z1962,Z5471,Z1962,Z1962⟩,⟨(R u63 Z2836 63),(R Z6998 u28 28),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4151 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u120 Z1212 120),Z4964,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2166,(R Z5674 u107 107),Z2166,Z2166⟩,⟨Z3104,(R (R Z7225 u52 52) u116 116),Z3104,Z3104⟩⟩,⟨⟨Z550,(R Z4478 u107 107),Z550,Z550⟩,⟨(R u65 Z1692 65),(R Z5098 u84 84),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2347 u125 125),Z5830,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3455,Z7475,Z3455,Z3455⟩⟩,⟨⟨(R u71 Z739 71),Z4702,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1825,Z5247,Z1825,Z1825⟩,⟨(R Z2584 u52 52),(R (R Z6816 u52 52) u116 116),(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3733,(R (R Z7725 u52 52) u116 116),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z164,(R Z4008 u76 76),Z164,Z164⟩,⟨(R u93 Z1064 93),(R Z4864 u76 76),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u7 Z1993 7),(R Z5588 u96 96),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u120 Z2913 120),Z7035,(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u71 Z363 71),Z4212,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1364 u28 28),Z4998,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2210,Z5711,Z2210,Z2210⟩,⟨(R u126 Z3207 126),Z7274,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u93 Z631 93),Z4524,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1732,(R Z5133 u84 84),Z1732,Z1732⟩,⟨(R u126 Z2393 126),(R (R Z6441 u52 52) u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3534,Z7547,Z3534,Z3534⟩⟩,⟨⟨(R u48 Z776 48),(R Z4746 u76 76),(R u48 Z776 48),(R u48 Z776 48)⟩,⟨Z1862,Z5269,Z1862,Z1862⟩,⟨Z2652,Z6856,Z2652,Z2652⟩,⟨Z3780,(R Z7759 u28 28),Z3780,Z3780⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3787,(R (R (R Z7768 u28 28) u52 52) u116 116),(R u1 Z5 1)⟩,⟨(R (R Z806 u76 76) u112 112),(R (R (R Z4755 u76 76) u84 84) u96 96),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨(R Z1869 u116 116),(R Z5277 u107 107),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R Z2660 u116 116),Z6864,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z4025 u76 76),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1081,(R (R Z4872 u76 76) u107 107),Z1081,Z1081⟩,⟨(R u71 Z2012 71),(R Z5594 u96 96),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u120 (R Z2926 u116 116) 120),Z7049,(R u120 (R Z2926 u116 116) 120),(R u120 (R Z2926 u116 116) 120)⟩⟩,⟨⟨(R u71 Z368 71),Z4223,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1374,Z5006,Z1374,Z1374⟩,⟨Z2245,(R Z5719 u107 107),Z2245,Z2245⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7287,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u93 Z641 93),Z4537,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1741,(R Z5140 u84 84),Z1741,Z1741⟩,⟨(R u63 (R u48 Z2404 48) 63),Z6714,(R u63 (R u48 Z2404 48) 63),(R u63 (R u48 Z2404 48) 63)⟩,⟨Z3575,(R (R Z7559 u52 52) u116 116),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3859,(R (R Z7813 u52 52) u116 116),(R u65 Z28 65)⟩,⟨Z876,(R Z4776 u76 76),Z876,Z876⟩,⟨Z1920,(R Z5432 u96 96),Z1920,Z1920⟩,⟨Z2758,Z6920,Z2758,Z2758⟩⟩,⟨⟨Z270,Z4074,Z270,Z270⟩,⟨(R Z1126 u94 94),(R Z4910 u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u120 Z2062 120),(R (R Z5619 u96 96) u107 107),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u121 Z2955 121),(R (R Z7143 u52 52) u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z436 u89 89),Z4347,(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),Z5031,(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩,⟨(R u48 Z2261 48),(R Z5756 u107 107),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3372,Z7407,Z3372,Z3372⟩⟩,⟨⟨Z678,(R Z4590 u107 107),Z678,Z678⟩,⟨Z1761,(R Z5167 u84 84),Z1761,Z1761⟩,⟨(R u48 Z2467 48),(R Z6754 u28 28),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3649,Z7614,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3881,(R (R Z7846 u52 52) u116 116),(R u65 Z62 65)⟩,⟨Z928,(R (R Z4827 u76 76) u96 96),Z928,Z928⟩,⟨Z1949,Z5454,Z1949,Z1949⟩,⟨(R u126 (R u120 Z2800 120) 126),Z6962,(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4130 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1169 71),Z4932,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2126 121),Z5657,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3033 57),(R (R Z7200 u52 52) u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z514,(R (R Z4436 u96 96) u107 107),Z514,Z514⟩,⟨Z1614,(R Z5067 u84 84),Z1614,Z1614⟩,⟨(R Z2321 u61 61),(R Z5794 u107 107),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3428,(R Z7450 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z707 7),Z4636,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1797,Z5218,Z1797,Z1797⟩,⟨(R u121 Z2541 121),Z6789,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3696,(R Z7692 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z3979 u76 76) u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z4849 u76 76),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1972,(R Z5479 u107 107),Z1972,Z1972⟩,⟨(R Z2848 u56 56),Z7012,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4171 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u90 Z1328 90),(R Z4983 u96 96),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2177,Z5682,Z2177,Z2177⟩,⟨(R Z3120 u122 122),(R Z7250 u28 28),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z559,Z4491,Z559,Z559⟩,⟨(R u65 Z1701 65),(R (R (R Z5118 u84 84) u96 96) u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u62 Z2358 62),Z5864,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3495,Z7483,Z3495,Z3495⟩⟩,⟨⟨(R u71 Z748 71),Z4716,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1836,Z5253,Z1836,Z1836⟩,⟨(R (R Z2607 u116 116) u122 122),(R (R Z6837 u52 52) u116 116),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3741,(R Z7737 u28 28),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3805,Z7788,(R u1 Z15 1)⟩,⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z4759 u76 76) u84 84) u107 107),(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨Z1885,(R Z5283 u107 107),Z1885,Z1885⟩,⟨(R Z2664 u116 116),Z6874,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4036 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1100,(R Z4879 u76 76),Z1100,Z1100⟩,⟨(R u71 Z2019 71),(R Z5600 u96 96),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u120 (R Z2930 u116 116) 120),(R Z7072 u28 28),(R u120 (R Z2930 u116 116) 120),(R u120 (R Z2930 u116 116) 120)⟩⟩,⟨⟨Z387,Z4239,Z387,Z387⟩,⟨Z1386,(R Z5012 u107 107),Z1386,Z1386⟩,⟨(R u48 Z2249 48),Z5726,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3319,Z7300,Z3319,Z3319⟩⟩,⟨⟨Z653,Z4547,Z653,Z653⟩,⟨Z1749,(R Z5146 u84 84),Z1749,Z1749⟩,⟨(R u63 Z2413 63),Z6733,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3615,(R (R Z7566 u52 52) u116 116),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3863,(R (R Z7821 u52 52) u116 116),(R u65 Z32 65)⟩,⟨Z897,(R Z4782 u76 76),Z897,Z897⟩,⟨Z1924,(R Z5437 u96 96),Z1924,Z1924⟩,⟨(R Z2767 u125 125),Z6928,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z288,Z4082,Z288,Z288⟩,⟨(R u7 Z1135 7),(R Z4915 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u120 Z2075 120),(R Z5626 u96 96),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z7156 u52 52) u116 116),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R Z461 u26 26),(R Z4422 u96 96),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u62 Z1520 62),Z5043,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R (R (R Z2290 u76 76) u107 107) u112 112),Z5763,(R (R (R Z2290 u76 76) u107 107) u112 112),(R (R (R Z2290 u76 76) u107 107) u112 112)⟩,⟨Z3382,Z7418,Z3382,Z3382⟩⟩,⟨⟨Z683,(R Z4604 u107 107),Z683,Z683⟩,⟨Z1765,(R Z5179 u84 84),Z1765,Z1765⟩,⟨(R (R u48 Z2478 48) u64 64),Z6760,(R (R u48 Z2478 48) u64 64),(R (R u48 Z2478 48) u64 64)⟩,⟨Z3658,(R (R Z7625 u52 52) u116 116),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3885,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z943,(R (R Z4832 u76 76) u96 96),Z943,Z943⟩,⟨Z1953,Z5459,Z1953,Z1953⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6973,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4142 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1175 71),Z4954,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2157,(R Z5663 u107 107),Z2157,Z2157⟩,⟨(R u121 Z3059 121),Z7211,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4451 u96 96),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1630 u64 64),(R Z5090 u84 84),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2334,(R Z5807 u107 107),Z2334,Z2334⟩,⟨Z3439,Z7458,Z3439,Z3439⟩⟩,⟨⟨(R u7 Z716 7),Z4644,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1816 u107 107),(R Z5237 u96 96),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u121 Z2548 121),Z6801,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3712,(R (R Z7703 u52 52) u116 116),Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z157,(R Z3991 u76 76),Z157,Z157⟩,⟨Z1023,(R Z4854 u76 76),Z1023,Z1023⟩,⟨Z1976,Z5486,Z1976,Z1976⟩,⟨(R u120 Z2857 120),Z7022,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u7 Z340 7),Z4193,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R Z4989 u96 96),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122)⟩,⟨(R Z2186 u122 122),Z5694,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u62 Z3190 62),Z7261,(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨(R Z572 u28 28),Z4498,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1712,(R (R Z5123 u84 84) u96 96),Z1712,Z1712⟩,⟨(R u62 Z2365 62),Z6089,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3512,Z7494,Z3512,Z3512⟩⟩,⟨⟨(R u48 Z762 48),(R (R Z4738 u76 76) u96 96),(R u48 Z762 48),(R u48 Z762 48)⟩,⟨Z1846,(R Z5259 u107 107),Z1846,Z1846⟩,⟨(R (R Z2612 u116 116) u122 122),(R Z6843 u28 28),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,⟨Z3760,(R Z7744 u28 28),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3817,(R (R Z7794 u52 52) u116 116),(R u65 Z19 65)⟩,⟨(R u65 Z843 65),(R (R Z4764 u76 76) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1899,Z5290,Z1899,Z1899⟩,⟨Z2735,(R (R Z6879 u52 52) u116 116),Z2735,Z2735⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4049 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1105,(R Z4892 u76 76),Z1105,Z1105⟩,⟨Z2024,(R Z5606 u96 96),Z2024,Z2024⟩,⟨(R u57 Z2937 57),(R (R Z7080 u52 52) u116 116),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u1 Z401 1),Z4248,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1391 u89 89),Z5017,(R Z1391 u89 89),(R Z1391 u89 89)⟩,⟨(R u48 Z2253 48),Z5738,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3333,(R Z7356 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z658,Z4559,Z658,Z658⟩,⟨Z1753,(R Z5153 u84 84),Z1753,Z1753⟩,⟨(R (R (R Z2450 u107 107) u112 112) u127 127),Z6743,(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R (R Z2450 u107 107) u112 112) u127 127)⟩,⟨Z3619,(R (R Z7586 u52 52) u116 116),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3873,(R (R Z7828 u52 52) u116 116),(R u1 Z36 1)⟩,⟨Z909,(R Z4803 u76 76),Z909,Z909⟩,⟨Z1931,Z5443,Z1931,Z1931⟩,⟨Z2772,Z6938,Z2772,Z2772⟩⟩,⟨⟨Z292,(R Z4087 u107 107),Z292,Z292⟩,⟨(R u7 Z1146 7),Z4922,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2089 57),(R Z5638 u96 96),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R (R Z7168 u52 52) u116 116),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u90 Z483 90),(R Z4427 u96 96),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u63 Z1563 63),Z5052,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R (R Z2294 u76 76) u112 112),Z5775,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3388,(R Z7434 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z691,(R Z4615 u107 107),Z691,Z691⟩,⟨Z1773,(R Z5209 u96 96),Z1773,Z1773⟩,⟨(R u57 Z2509 57),Z6779,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3671,(R (R Z7632 u52 52) u116 116),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3923 u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z966 u84 84),(R Z4838 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1957,Z5465,Z1957,Z1957⟩,⟨(R u126 Z2816 126),Z6986,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4147 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1199,Z4960,Z1199,Z1199⟩,⟨Z2162,Z5668,Z2162,Z2162⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7222,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4462 u96 96),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u1 Z1666 1),(R Z5094 u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2344 u125 125),Z5824,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3451,Z7469,Z3451,Z3451⟩⟩,⟨⟨(R u7 Z725 7),Z4688,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1820,(R Z5242 u96 96),Z1820,Z1820⟩,⟨Z2560,Z6811,Z2560,Z2560⟩,⟨Z3718,(R (R Z7716 u52 52) u116 116),Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z161,(R Z4002 u76 76),Z161,Z161⟩,⟨Z1056,(R Z4860 u76 76),Z1056,Z1056⟩,⟨(R u7 Z1987 7),Z5501,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u120 Z2907 120),Z7026,(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R u7 Z344 7),Z4208,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1358,Z4994,Z1358,Z1358⟩,⟨Z2196,Z5703,Z2196,Z2196⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z7269,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨Z626,Z4515,Z626,Z626⟩,⟨Z1726,(R (R Z5129 u84 84) u107 107),Z1726,Z1726⟩,⟨(R u126 Z2382 126),Z6325,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3530,Z7518,Z3530,Z3530⟩⟩,⟨⟨(R u48 Z771 48),(R (R Z4742 u76 76) u107 107),(R u48 Z771 48),(R u48 Z771 48)⟩,⟨Z1855,Z5264,Z1855,Z1855⟩,⟨(R Z2637 u52 52),Z6852,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3775,(R (R (R Z7752 u28 28) u52 52) u116 116),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3830,Z7804,(R u65 Z23 65)⟩,⟨(R u65 Z856 65),(R Z4772 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1905,Z5303,Z1905,Z1905⟩,⟨(R Z2744 u61 61),(R (R Z6899 u52 52) u116 116),(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨Z265,Z4062,Z265,Z265⟩,⟨Z1112,(R Z4904 u84 84),Z1112,Z1112⟩,⟨(R u48 Z2045 48),(R Z5612 u96 96),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u57 Z2945 57),(R (R Z7126 u52 52) u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4330,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u93 Z1487 93),(R Z5024 u107 107),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2257,Z5745,Z2257,Z2257⟩,⟨Z3353,(R (R Z7395 u52 52) u116 116),Z3353,Z3353⟩⟩,⟨⟨Z674,Z4575,Z674,Z674⟩,⟨Z1757,(R (R Z5160 u84 84) u107 107),Z1757,Z1757⟩,⟨(R u48 Z2458 48),Z6749,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3642,(R (R (R Z7595 u28 28) u52 52) u116 116),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3877,Z7837,(R u1 Z40 1)⟩,⟨Z919,(R Z4808 u76 76),Z919,Z919⟩,⟨Z1942,Z5448,Z1942,Z1942⟩,⟨(R u62 Z2789 62),Z6943,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z296,Z4102,Z296,Z296⟩,⟨(R u71 Z1161 71),Z4927,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2102 57),(R Z5645 u96 96),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7193,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4431 u96 96),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u93 Z1591 93),(R Z5062 u84 84),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2316 u61 61),Z5784,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3422,(R Z7444 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R Z702 u94 94),Z4631,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1790,(R Z5213 u107 107),Z1790,Z1790⟩,⟨(R u57 Z2522 57),Z6784,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3677,(R (R Z7676 u52 52) u116 116),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3974 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z971,(R Z4843 u76 76),Z971,Z971⟩,⟨Z1963,(R Z5473 u107 107),Z1963,Z1963⟩,⟨(R u63 Z2839 63),(R (R (R Z6999 u28 28) u52 52) u116 116),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4152 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u120 Z1224 120),(R Z4979 u96 96),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2169,(R Z5675 u107 107),Z2169,Z2169⟩,⟨Z3107,(R Z7238 u28 28),Z3107,Z3107⟩⟩,⟨⟨Z551,(R Z4480 u107 107),Z551,Z551⟩,⟨(R u65 Z1694 65),(R Z5100 u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2348,Z5833,Z2348,Z2348⟩,⟨Z3456,Z7476,Z3456,Z3456⟩⟩,⟨⟨(R u71 Z740 71),Z4703,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1827,Z5248,Z1827,Z1827⟩,⟨Z2585,Z6822,Z2585,Z2585⟩,⟨Z3735,(R (R Z7728 u52 52) u116 116),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4010 u76 76),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u93 Z1067 93),(R Z4866 u76 76),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u7 Z1995 7),(R (R Z5589 u96 96) u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u120 Z2914 120),Z7038,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u71 Z364 71),Z4215,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1365 u28 28),Z5000,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2212,Z5712,Z2212,Z2212⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R (R Z7276 u52 52) u116 116),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩,⟨⟨Z632,Z4531,Z632,Z632⟩,⟨Z1734,(R Z5134 u84 84),Z1734,Z1734⟩,⟨(R u126 Z2394 126),(R (R Z6621 u52 52) u116 116),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3545,Z7548,Z3545,Z3545⟩⟩,⟨⟨(R u48 Z777 48),(R Z4747 u76 76),(R u48 Z777 48),(R u48 Z777 48)⟩,⟨(R Z1865 u116 116),Z5271,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨Z2655,Z6858,Z2655,Z2655⟩,⟨Z3782,(R Z7760 u28 28),Z3782,Z3782⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3789,(R (R Z7780 u52 52) u116 116),(R u1 Z6 1)⟩,⟨(R (R (R Z807 u76 76) u96 96) u112 112),(R (R Z4756 u76 76) u84 84),(R (R (R Z807 u76 76) u96 96) u112 112),(R (R (R Z807 u76 76) u96 96) u112 112)⟩,⟨(R Z1870 u116 116),(R Z5279 u107 107),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R Z2661 u116 116),Z6865,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z4026 u76 76),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1088,(R (R Z4874 u76 76) u107 107),Z1088,Z1088⟩,⟨(R u71 Z2013 71),(R Z5596 u96 96),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u120 (R Z2927 u116 116) 120),Z7050,(R u120 (R Z2927 u116 116) 120),(R u120 (R Z2927 u116 116) 120)⟩⟩,⟨⟨(R u71 Z369 71),Z4231,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1375,Z5007,Z1375,Z1375⟩,⟨Z2246,(R Z5720 u107 107),Z2246,Z2246⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z7288 u52 52) u116 116),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u93 Z644 93),Z4539,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1743,(R Z5142 u84 84),Z1743,Z1743⟩,⟨(R u63 (R u48 Z2407 48) 63),Z6724,(R u63 (R u48 Z2407 48) 63),(R u63 (R u48 Z2407 48) 63)⟩,⟨Z3610,Z7561,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3860,(R (R Z7815 u52 52) u116 116),(R u65 Z29 65)⟩,⟨Z877,(R Z4778 u76 76),Z877,Z877⟩,⟨Z1921,(R Z5433 u96 96),Z1921,Z1921⟩,⟨Z2761,(R Z6922 u28 28),Z2761,Z2761⟩⟩,⟨⟨Z285,Z4075,Z285,Z285⟩,⟨(R Z1127 u94 94),(R Z4911 u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u120 Z2068 120),(R (R Z5620 u96 96) u107 107),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u121 Z2956 121),Z7148,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z440,Z4350,Z440,Z440⟩,⟨(R (R u93 (R Z1499 u89 89) 93) u125 125),Z5032,(R (R u93 (R Z1499 u89 89) 93) u125 125),(R (R u93 (R Z1499 u89 89) 93) u125 125)⟩,⟨Z2262,(R Z5757 u107 107),Z2262,Z2262⟩,⟨Z3373,(R (R Z7409 u52 52) u116 116),Z3373,Z3373⟩⟩,⟨⟨Z679,(R Z4599 u107 107),Z679,Z679⟩,⟨Z1762,(R Z5168 u84 84),Z1762,Z1762⟩,⟨(R u48 Z2472 48),Z6755,(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3651,(R (R Z7616 u52 52) u116 116),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3882,(R (R Z7849 u52 52) u116 116),(R u65 Z63 65)⟩,⟨Z938,(R (R Z4828 u76 76) u96 96),Z938,Z938⟩,⟨Z1950,(R Z5455 u107 107),Z1950,Z1950⟩,⟨(R u126 Z2803 126),Z6968,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4131 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1171 71),Z4933,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2128 121),Z5658,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3034 57),Z7202,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z515,(R Z4438 u96 96),Z515,Z515⟩,⟨Z1620,(R Z5069 u84 84),Z1620,Z1620⟩,⟨Z2325,(R Z5802 u107 107),Z2325,Z2325⟩,⟨Z3430,(R (R (R Z7451 u28 28) u52 52) u116 116),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z710 7),Z4641,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1813 u107 107),Z5220,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u121 Z2542 121),Z6790,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3707,(R Z7693 u28 28),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z3980 u76 76) u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z4850 u76 76) u107 107),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1973,Z5482,Z1973,Z1973⟩,⟨(R u120 Z2852 120),Z7018,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4182 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R Z4985 u96 96),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122)⟩,⟨Z2180,Z5683,Z2180,Z2180⟩,⟨(R (R Z3121 u116 116) u122 122),(R Z7253 u28 28),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨Z561,Z4492,Z561,Z561⟩,⟨(R u65 Z1703 65),(R (R Z5119 u84 84) u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 (R u48 Z2360 48) 62),Z5969,(R u62 (R u48 Z2360 48) 62),(R u62 (R u48 Z2360 48) 62)⟩,⟨Z3498,(R (R Z7484 u52 52) u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4733 u76 76) u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1839 u52 52),Z5254,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R (R Z2608 u116 116) u122 122),(R Z6839 u28 28),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,⟨Z3756,(R Z7738 u28 28),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3806,(R (R Z7789 u52 52) u116 116),(R u1 Z16 1)⟩,⟨(R u1 Z814 1),(R (R Z4760 u76 76) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1893,Z5286,Z1893,Z1893⟩,⟨Z2665,Z6875,Z2665,Z2665⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4042 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1101,(R Z4881 u76 76),Z1101,Z1101⟩,⟨(R u71 Z2021 71),(R Z5602 u96 96),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2933 57),Z7077,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4240,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1388 u89 89),Z5013,(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨Z2250,Z5727,Z2250,Z2250⟩,⟨Z3321,Z7301,Z3321,Z3321⟩⟩,⟨⟨Z654,Z4548,Z654,Z654⟩,⟨Z1750,(R (R Z5148 u84 84) u107 107),Z1750,Z1750⟩,⟨(R u63 Z2415 63),(R Z6738 u28 28),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3616,(R Z7578 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3864,Z7823,(R u65 Z33 65)⟩,⟨(R u90 Z899 90),(R (R Z4800 u76 76) u96 96),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1925,(R Z5438 u96 96),Z1925,Z1925⟩,⟨(R Z2769 u125 125),Z6934,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z289,Z4083,Z289,Z289⟩,⟨(R u7 Z1137 7),(R Z4916 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2078 u112 112),(R Z5627 u96 96),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z7161 u52 52) u116 116),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u90 Z472 90),(R Z4423 u96 96),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1553,Z5045,Z1553,Z1553⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),Z5764,(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,⟨Z3384,Z7419,Z3384,Z3384⟩⟩,⟨⟨Z685,(R Z4606 u107 107),Z685,Z685⟩,⟨Z1767,(R Z5181 u84 84),Z1767,Z1767⟩,⟨(R (R u48 Z2479 48) u64 64),Z6761,(R (R u48 Z2479 48) u64 64),(R (R u48 Z2479 48) u64 64)⟩,⟨Z3663,Z7627,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3886,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z958,(R (R Z4833 u76 76) u96 96),Z958,Z958⟩,⟨Z1954,Z5460,Z1954,Z1954⟩,⟨(R u126 (R u120 Z2812 120) 126),Z6976,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4144 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1182,Z4955,Z1182,Z1182⟩,⟨Z2159,Z5664,Z2159,Z2159⟩,⟨(R (R Z3069 u107 107) u127 127),(R (R Z7213 u52 52) u116 116),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4455 u96 96),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5091 u84 84),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2336,(R Z5809 u107 107),Z2336,Z2336⟩,⟨Z3441,(R (R Z7459 u52 52) u116 116),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z719 7),Z4675,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1817 u107 107),(R (R Z5238 u96 96) u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u121 Z2550 121),Z6802,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3713,(R (R Z7710 u52 52) u116 116),Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z158,(R Z3992 u76 76),Z158,Z158⟩,⟨Z1046,(R Z4855 u76 76),Z1046,Z1046⟩,⟨(R u7 Z1981 7),Z5494,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u120 Z2858 120),Z7023,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u7 Z341 7),Z4196,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z4991,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R Z2187 u122 122),Z5696,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u62 Z3191 62),(R (R Z7263 u52 52) u116 116),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z599,Z4506,Z599,Z599⟩,⟨Z1714,(R (R Z5125 u84 84) u96 96),Z1714,Z1714⟩,⟨(R u62 Z2367 62),Z6233,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3515,Z7497,Z3515,Z3515⟩⟩,⟨⟨(R u48 Z765 48),(R Z4739 u76 76),(R u48 Z765 48),(R u48 Z765 48)⟩,⟨Z1848,Z5260,Z1848,Z1848⟩,⟨Z2613,(R Z6844 u28 28),Z2613,Z2613⟩,⟨Z3762,(R (R (R Z7746 u28 28) u52 52) u116 116),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3823,Z7798,(R u65 Z20 65)⟩,⟨(R u65 Z847 65),(R (R Z4766 u76 76) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1900,Z5298,Z1900,Z1900⟩,⟨(R Z2740 u61 61),(R (R Z6881 u52 52) u116 116),(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4050 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1106,(R Z4894 u76 76),Z1106,Z1106⟩,⟨Z2030,(R (R Z5608 u96 96) u107 107),Z2030,Z2030⟩,⟨(R u57 Z2939 57),(R (R Z7105 u52 52) u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4318 u96 96),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1393 u89 89),Z5019,(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨(R u48 Z2254 48),Z5739,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3337,(R (R (R Z7360 u28 28) u52 52) u116 116),Z3337,Z3337⟩⟩,⟨⟨Z663,Z4567,Z663,Z663⟩,⟨Z1754,(R Z5155 u84 84),Z1754,Z1754⟩,⟨(R (R Z2451 u112 112) u127 127),Z6744,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,⟨Z3620,(R Z7588 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3874,(R (R Z7830 u52 52) u116 116),(R u1 Z37 1)⟩,⟨(R u90 Z910 90),(R (R Z4804 u76 76) u107 107),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1936,Z5444,Z1936,Z1936⟩,⟨(R u62 Z2777 62),Z6939,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z293,Z4089,Z293,Z293⟩,⟨(R u7 Z1148 7),(R Z4924 u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2093 57),(R Z5639 u96 96),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z3020 57),(R (R Z7170 u52 52) u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z484,(R Z4428 u96 96),Z484,Z484⟩,⟨(R u63 Z1571 63),(R Z5058 u84 84),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2295,Z5777,Z2295,Z2295⟩,⟨Z3390,Z7439,Z3390,Z3390⟩⟩,⟨⟨Z696,(R Z4616 u107 107),Z696,Z696⟩,⟨Z1782,Z5210,Z1782,Z1782⟩,⟨(R u57 Z2512 57),Z6780,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3672,(R (R (R Z7650 u28 28) u52 52) u116 116),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3939 u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z967 u84 84),(R Z4839 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1960,Z5467,Z1960,Z1960⟩,⟨(R u126 Z2818 126),(R (R Z6990 u52 52) u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4149 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1205 u56 56),Z4961,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2163,Z5670,Z2163,Z2163⟩,⟨(R (R Z3094 u28 28) u64 64),Z7223,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z547,(R Z4463 u96 96),Z547,Z547⟩,⟨(R u1 Z1672 1),(R Z5096 u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2345 u125 125),Z5826,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3452,Z7470,Z3452,Z3452⟩⟩,⟨⟨(R u71 Z733 71),Z4695,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1822,(R Z5243 u96 96),Z1822,Z1822⟩,⟨(R Z2581 u52 52),Z6814,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3719,Z7723,Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z162,(R Z4004 u76 76),Z162,Z162⟩,⟨(R u93 Z1058 93),(R Z4862 u76 76),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u7 Z1990 7),Z5504,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u120 Z2908 120),Z7031,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u71 Z361 71),Z4209,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1362 u28 28),Z4996,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2198,(R Z5708 u107 107),Z2198,Z2198⟩,⟨(R u126 Z3201 126),(R (R Z7270 u52 52) u116 116),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u93 Z628 93),(R Z4519 u107 107),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1729,(R Z5130 u84 84),Z1729,Z1729⟩,⟨(R u126 Z2384 126),Z6329,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3531,(R (R Z7520 u52 52) u116 116),Z3531,Z3531⟩⟩,⟨⟨(R u48 Z773 48),(R Z4743 u76 76),(R u48 Z773 48),(R u48 Z773 48)⟩,⟨Z1857,Z5266,Z1857,Z1857⟩,⟨(R Z2638 u52 52),Z6853,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3776,(R Z7756 u28 28),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3833,Z7808,(R u65 Z25 65)⟩,⟨(R Z859 u89 89),(R Z4773 u76 76),(R Z859 u89 89),(R Z859 u89 89)⟩,⟨Z1911,Z5305,Z1911,Z1911⟩,⟨(R Z2745 u61 61),Z6911,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z267,Z4063,Z267,Z267⟩,⟨Z1114,(R Z4906 u84 84),Z1114,Z1114⟩,⟨(R Z2053 u56 56),(R Z5613 u96 96),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z2946 57),(R Z7133 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4334 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R Z5025 u107 107),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,⟨Z2258,Z5748,Z2258,Z2258⟩,⟨Z3355,Z7398,Z3355,Z3355⟩⟩,⟨⟨Z675,Z4581,Z675,Z675⟩,⟨Z1758,(R (R Z5161 u84 84) u107 107),Z1758,Z1758⟩,⟨(R u48 Z2459 48),Z6750,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3644,(R (R Z7603 u52 52) u116 116),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3878,(R (R Z7838 u52 52) u116 116),(R u1 Z42 1)⟩,⟨Z922,(R Z4809 u76 76),Z922,Z922⟩,⟨Z1945,Z5449,Z1945,Z1945⟩,⟨(R u62 Z2790 62),Z6945,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z297,Z4103,Z297,Z297⟩,⟨(R u71 Z1163 71),(R Z4928 u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2115 121),(R Z5648 u96 96),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7197,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z493,(R Z4432 u96 96),Z493,Z493⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5063 u84 84),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R Z2318 u61 61),(R Z5790 u107 107),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3424,(R Z7445 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R Z703 u94 94),Z4633,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1791,Z5214,Z1791,Z1791⟩,⟨(R u57 Z2525 57),Z6785,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3679,(R (R Z7683 u52 52) u116 116),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3975 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z973,(R Z4844 u76 76),Z973,Z973⟩,⟨Z1965,(R Z5475 u107 107),Z1965,Z1965⟩,⟨(R u63 Z2840 63),Z7003,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4154 u84 84) u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z4980 u96 96),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2171,(R Z5676 u107 107),Z2171,Z2171⟩,⟨Z3116,Z7243,Z3116,Z3116⟩⟩,⟨⟨Z553,Z4482,Z553,Z553⟩,⟨(R u65 Z1695 65),(R (R Z5115 u84 84) u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u62 (R u48 Z2351 48) 62),Z5853,(R u62 (R u48 Z2351 48) 62),(R u62 (R u48 Z2351 48) 62)⟩,⟨Z3458,Z7479,Z3458,Z3458⟩⟩,⟨⟨(R u71 Z742 71),Z4704,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1829,(R Z5249 u107 107),Z1829,Z1829⟩,⟨(R Z2586 u52 52),Z6832,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3737,(R (R Z7730 u52 52) u116 116),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4014 u76 76) u107 107),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1072,(R (R Z4868 u76 76) u107 107),Z1072,Z1072⟩,⟨(R u7 Z1997 7),(R Z5590 u96 96),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u120 Z2920 120),(R Z7043 u28 28),(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4219 u107 107),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1366 u28 28),Z5002,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2242,Z5713,Z2242,Z2242⟩,⟨(R u63 Z3231 63),Z7283,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u93 Z635 93),Z4532,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1735,(R Z5136 u84 84),Z1735,Z1735⟩,⟨(R Z2396 u112 112),(R (R Z6645 u52 52) u116 116),(R Z2396 u112 112),(R Z2396 u112 112)⟩,⟨Z3550,(R (R Z7550 u52 52) u116 116),Z3550,Z3550⟩⟩,⟨⟨(R u48 Z778 48),(R Z4749 u76 76),(R u48 Z778 48),(R u48 Z778 48)⟩,⟨Z1866,Z5272,Z1866,Z1866⟩,⟨Z2657,Z6859,Z2657,Z2657⟩,⟨Z3783,(R (R (R Z7761 u28 28) u52 52) u116 116),Z3783,Z3783⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3801,(R (R Z7785 u52 52) u116 116),(R u1 Z7 1)⟩,⟨(R (R Z808 u96 96) u112 112),(R (R Z4757 u76 76) u84 84),(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨Z1871,(R Z5280 u107 107),Z1871,Z1871⟩,⟨(R Z2662 u116 116),(R (R Z6867 u52 52) u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z194,(R Z4030 u76 76),Z194,Z194⟩,⟨Z1097,(R Z4877 u76 76),Z1097,Z1097⟩,⟨(R u71 Z2016 71),(R Z5598 u96 96),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u120 Z2928 120),(R (R Z7051 u52 52) u116 116),(R u120 Z2928 120),(R u120 Z2928 120)⟩⟩,⟨⟨(R u71 Z370 71),Z4232,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1376,Z5008,Z1376,Z1376⟩,⟨(R u48 Z2247 48),(R Z5721 u107 107),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R (R Z7290 u52 52) u116 116),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨Z647,Z4540,Z647,Z647⟩,⟨Z1744,(R Z5143 u84 84),Z1744,Z1744⟩,⟨(R u63 (R u48 Z2409 48) 63),(R (R Z6729 u52 52) u116 116),(R u63 (R u48 Z2409 48) 63),(R u63 (R u48 Z2409 48) 63)⟩,⟨Z3613,(R (R Z7562 u52 52) u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3861,(R (R Z7817 u52 52) u116 116),(R u65 Z30 65)⟩,⟨Z887,(R Z4779 u76 76),Z887,Z887⟩,⟨Z1922,(R (R Z5434 u96 96) u107 107),Z1922,Z1922⟩,⟨Z2764,Z6925,Z2764,Z2764⟩⟩,⟨⟨Z286,Z4079,Z286,Z286⟩,⟨(R Z1128 u94 94),(R (R Z4912 u84 84) u107 107),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2069,(R (R Z5621 u96 96) u107 107),Z2069,Z2069⟩,⟨(R u121 Z2961 121),Z7153,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z453,Z4356,Z453,Z453⟩,⟨(R u62 Z1515 62),Z5034,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2282,(R Z5759 u107 107),Z2282,Z2282⟩,⟨Z3375,Z7412,Z3375,Z3375⟩⟩,⟨⟨Z680,(R Z4602 u107 107),Z680,Z680⟩,⟨Z1763,(R Z5170 u84 84),Z1763,Z1763⟩,⟨(R (R u48 Z2475 48) u64 64),Z6757,(R (R u48 Z2475 48) u64 64),(R (R u48 Z2475 48) u64 64)⟩,⟨Z3653,Z7623,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3883,(R (R Z7851 u52 52) u116 116),(R u65 Z64 65)⟩,⟨Z940,(R (R (R Z4829 u76 76) u96 96) u107 107),Z940,Z940⟩,⟨Z1951,Z5456,Z1951,Z1951⟩,⟨(R u126 Z2806 126),(R (R Z6969 u52 52) u116 116),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4138 u84 84) u96 96),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1172 71),Z4935,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2131 u107 107),Z5659,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u121 Z3046 121),Z7204,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z519,(R Z4439 u96 96),Z519,Z519⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5071 u84 84),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2330,(R Z5803 u107 107),Z2330,Z2330⟩,⟨Z3434,Z7456,Z3434,Z3434⟩⟩,⟨⟨(R u7 Z713 7),Z4642,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1814,(R Z5235 u96 96),Z1814,Z1814⟩,⟨(R u121 Z2544 121),(R (R Z6791 u52 52) u116 116),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3708,(R Z7694 u28 28),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3983 u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z4851 u76 76),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z1974,Z5483,Z1974,Z1974⟩,⟨(R u120 Z2854 120),Z7019,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4183 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R Z4986 u96 96),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩,⟨(R Z2183 u122 122),Z5685,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R (R Z3123 u116 116) u122 122),(R Z7254 u28 28),(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨Z564,Z4494,Z564,Z564⟩,⟨(R u65 Z1704 65),(R (R Z5121 u84 84) u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 (R u48 Z2362 48) 62),Z6041,(R u62 (R u48 Z2362 48) 62),(R u62 (R u48 Z2362 48) 62)⟩,⟨Z3505,Z7485,Z3505,Z3505⟩⟩,⟨⟨(R u71 Z751 71),(R Z4734 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1844 u52 52),Z5256,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z6840 u28 28),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3758,(R (R (R Z7739 u28 28) u52 52) u116 116),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3808,Z7791,(R u1 Z17 1)⟩,⟨(R u1 Z823 1),(R (R Z4762 u76 76) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1894,Z5287,Z1894,Z1894⟩,⟨Z2719,(R (R Z6876 u52 52) u116 116),Z2719,Z2719⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4043 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1102,(R Z4889 u76 76),Z1102,Z1102⟩,⟨(R u71 Z2022 71),(R Z5603 u96 96),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2935 57),Z7078,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4246,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1389 u89 89),Z5015,(R Z1389 u89 89),(R Z1389 u89 89)⟩,⟨Z2251,Z5728,Z2251,Z2251⟩,⟨Z3323,Z7303,Z3323,Z3323⟩⟩,⟨⟨Z655,(R Z4554 u107 107),Z655,Z655⟩,⟨Z1751,(R Z5149 u84 84),Z1751,Z1751⟩,⟨(R (R (R Z2448 u107 107) u112 112) u127 127),Z6739,(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R (R Z2448 u107 107) u112 112) u127 127)⟩,⟨Z3617,Z7581,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3866,(R (R Z7825 u52 52) u116 116),(R u65 Z34 65)⟩,⟨(R u90 Z907 90),(R Z4801 u76 76),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1928,(R Z5439 u96 96),Z1928,Z1928⟩,⟨(R Z2770 u125 125),(R Z6936 u28 28),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z290,Z4084,Z290,Z290⟩,⟨(R u7 Z1139 7),(R Z4917 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2083,(R Z5628 u96 96),Z2083,Z2083⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7163,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z473,(R Z4425 u96 96),Z473,Z473⟩,⟨(R u63 Z1560 63),Z5047,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R (R Z2292 u76 76) u107 107),Z5766,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3385,Z7420,Z3385,Z3385⟩⟩,⟨⟨Z687,(R Z4607 u107 107),Z687,Z687⟩,⟨Z1768,(R Z5185 u84 84),Z1768,Z1768⟩,⟨(R (R u48 Z2480 48) u64 64),(R (R Z6762 u52 52) u116 116),(R (R u48 Z2480 48) u64 64),(R (R u48 Z2480 48) u64 64)⟩,⟨Z3665,(R (R Z7628 u52 52) u116 116),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3895 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z961,(R (R Z4834 u76 76) u96 96),Z961,Z961⟩,⟨Z1955,Z5462,Z1955,Z1955⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6979,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4145 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1187,Z4956,Z1187,Z1187⟩,⟨Z2160,Z5666,Z2160,Z2160⟩,⟨Z3071,Z7216,Z3071,Z3071⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4456 u96 96),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5092 u84 84),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2339,(R Z5812 u107 107),Z2339,Z2339⟩,⟨Z3445,Z7461,Z3445,Z3445⟩⟩,⟨⟨(R u7 Z722 7),Z4679,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1818,(R Z5239 u96 96),Z1818,Z1818⟩,⟨(R u121 Z2551 121),(R (R Z6804 u52 52) u116 116),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3715,Z7713,Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z159,(R (R Z3998 u76 76) u96 96),Z159,Z159⟩,⟨(R u93 Z1051 93),(R Z4857 u76 76),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u7 Z1984 7),Z5495,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2863,Z7024,Z2863,Z2863⟩⟩,⟨⟨(R u7 Z342 7),(R Z4203 u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1341,Z4992,Z1341,Z1341⟩,⟨(R Z2188 u122 122),Z5698,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u62 Z3192 62),Z7265,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R Z620 u29 29),Z4513,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1723,(R Z5127 u84 84),Z1723,Z1723⟩,⟨(R u62 Z2368 62),Z6305,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3521,(R (R Z7499 u52 52) u116 116),Z3521,Z3521⟩⟩,⟨⟨(R u48 Z768 48),(R Z4740 u76 76),(R u48 Z768 48),(R u48 Z768 48)⟩,⟨Z1849,Z5262,Z1849,Z1849⟩,⟨Z2632,(R Z6845 u28 28),Z2632,Z2632⟩,⟨Z3763,(R Z7749 u28 28),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3824,Z7799,(R u65 Z21 65)⟩,⟨(R u65 Z849 65),(R Z4769 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1902,Z5299,Z1902,Z1902⟩,⟨(R Z2741 u61 61),(R (R Z6883 u52 52) u116 116),(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4051 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1108,(R Z4896 u76 76),Z1108,Z1108⟩,⟨(R u48 Z2032 48),(R Z5609 u96 96),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u57 Z2940 57),Z7112,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4319 u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u90 Z1424 90),(R Z5021 u107 107),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u48 Z2255 48),Z5741,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3341,Z7370,Z3341,Z3341⟩⟩,⟨⟨Z664,Z4571,Z664,Z664⟩,⟨Z1755,(R (R Z5157 u84 84) u107 107),Z1755,Z1755⟩,⟨(R (R (R Z2452 u107 107) u112 112) u127 127),Z6745,(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z2452 u107 107) u112 112) u127 127)⟩,⟨Z3633,(R Z7590 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3875,(R (R Z7832 u52 52) u116 116),(R u1 Z38 1)⟩,⟨(R Z913 u84 84),(R Z4805 u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1937,(R Z5445 u107 107),Z1937,Z1937⟩,⟨(R u62 Z2780 62),Z6940,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z294,Z4091,Z294,Z294⟩,⟨(R u7 Z1149 7),Z4925,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2095 57),(R Z5641 u96 96),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3021 57),(R (R Z7172 u52 52) u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u90 Z485 90),(R Z4429 u96 96),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R Z1574 u29 29),(R (R Z5060 u84 84) u96 96),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2306,Z5779,Z2306,Z2306⟩,⟨Z3413,Z7440,Z3413,Z3413⟩⟩,⟨⟨(R Z699 u94 94),Z4625,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1787,Z5211,Z1787,Z1787⟩,⟨(R u57 Z2518 57),Z6782,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3674,Z7663,Z3674,Z3674⟩⟩⟩,⟨⟨⟨Z88,Z3955,Z88,Z88⟩,⟨(R Z968 u84 84),(R (R Z4840 u76 76) u107 107),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1961,Z5469,Z1961,Z1961⟩,⟨Z2825,(R Z6997 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z329 71),(R Z4150 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1206 u56 56),Z4962,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2164,(R Z5672 u107 107),Z2164,Z2164⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z7224,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z548,Z4474,Z548,Z548⟩,⟨(R u65 Z1689 65),(R Z5097 u84 84),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2346 u125 125),Z5828,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3454,(R (R Z7472 u52 52) u116 116),Z3454,Z3454⟩⟩,⟨⟨(R u71 Z736 71),Z4701,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1823,(R Z5245 u96 96),Z1823,Z1823⟩,⟨(R Z2582 u52 52),Z6815,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3722,Z7724,Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z163,(R Z4006 u76 76),Z163,Z163⟩,⟨(R u93 Z1060 93),(R Z4863 u76 76),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u7 Z1992 7),(R Z5587 u96 96),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u120 Z2912 120),(R (R Z7032 u52 52) u116 116),(R u120 Z2912 120),(R u120 Z2912 120)⟩⟩,⟨⟨(R u71 Z362 71),Z4211,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1363 u28 28),Z4997,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2207,Z5709,Z2207,Z2207⟩,⟨(R u126 Z3202 126),Z7273,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z629,Z4523,Z629,Z629⟩,⟨Z1731,(R Z5132 u84 84),Z1731,Z1731⟩,⟨(R u126 Z2391 126),Z6333,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3533,(R (R (R Z7529 u28 28) u52 52) u116 116),Z3533,Z3533⟩⟩,⟨⟨(R u48 Z774 48),(R Z4745 u76 76),(R u48 Z774 48),(R u48 Z774 48)⟩,⟨Z1859,(R Z5268 u107 107),Z1859,Z1859⟩,⟨Z2651,(R (R Z6854 u52 52) u116 116),Z2651,Z2651⟩,⟨Z3778,(R (R (R Z7757 u28 28) u52 52) u116 116),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3854,(R (R Z7810 u52 52) u116 116),(R u65 Z26 65)⟩,⟨Z864,(R Z4774 u76 76),Z864,Z864⟩,⟨Z1914,Z5308,Z1914,Z1914⟩,⟨Z2749,(R (R Z6915 u52 52) u116 116),Z2749,Z2749⟩⟩,⟨⟨Z268,(R Z4070 u96 96),Z268,Z268⟩,⟨(R Z1123 u94 94),(R (R Z4908 u84 84) u96 96),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2057,(R Z5615 u96 96),Z2057,Z2057⟩,⟨(R u57 Z2947 57),(R Z7134 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4336 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R Z5027 u107 107),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩,⟨(R u48 Z2259 48),(R Z5753 u107 107),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3357,Z7400,Z3357,Z3357⟩⟩,⟨⟨Z676,Z4582,Z676,Z676⟩,⟨Z1759,(R (R Z5163 u84 84) u107 107),Z1759,Z1759⟩,⟨(R u48 Z2461 48),Z6751,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3645,(R (R Z7610 u52 52) u116 116),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3879,Z7843,(R u1 Z44 1)⟩,⟨Z924,(R Z4811 u76 76),Z924,Z924⟩,⟨Z1946,Z5450,Z1946,Z1946⟩,⟨(R u62 Z2792 62),Z6955,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z298,Z4107,Z298,Z298⟩,⟨(R u71 Z1165 71),Z4929,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2117 121),Z5653,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7198,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z503,(R (R Z4434 u96 96) u107 107),Z503,Z503⟩,⟨Z1608,(R (R Z5064 u84 84) u107 107),Z1608,Z1608⟩,⟨(R Z2319 u61 61),(R Z5791 u107 107),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3425,(R Z7446 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R Z704 u94 94),Z4634,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1792,Z5216,Z1792,Z1792⟩,⟨(R u121 Z2535 121),Z6786,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3689,(R Z7688 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z3977 u76 76) u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z976,(R Z4845 u76 76),Z976,Z976⟩,⟨Z1969,(R Z5476 u107 107),Z1969,Z1969⟩,⟨(R u63 Z2842 63),(R (R Z7007 u52 52) u116 116),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4159 u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u57 Z1250 57),(R Z4981 u96 96),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2173,(R Z5678 u107 107),Z2173,Z2173⟩,⟨(R (R Z3118 u116 116) u122 122),(R (R Z7246 u52 52) u116 116),(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨Z555,Z4489,Z555,Z555⟩,⟨(R u65 Z1698 65),(R (R Z5116 u84 84) u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u62 Z2354 62),Z5855,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3469,Z7480,Z3469,Z3469⟩⟩,⟨⟨(R u71 Z745 71),Z4714,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1831,Z5250,Z1831,Z1831⟩,⟨Z2596,Z6834,Z2596,Z2596⟩,⟨Z3738,(R (R Z7732 u52 52) u116 116),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4018 u76 76),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1076,(R (R Z4870 u76 76) u107 107),Z1076,Z1076⟩,⟨(R u71 Z2007 71),(R Z5592 u96 96),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u120 Z2924 120),Z7044,(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨(R u71 Z366 71),Z4221,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1372,(R Z5003 u107 107),Z1372,Z1372⟩,⟨(R u48 Z2243 48),Z5715,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7284,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u93 Z637 93),Z4534,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1739,(R Z5138 u84 84),Z1739,Z1739⟩,⟨Z2401,Z6661,Z2401,Z2401⟩,⟨Z3551,Z7553,Z3551,Z3551⟩⟩,⟨⟨Z779,(R (R Z4751 u76 76) u84 84),Z779,Z779⟩,⟨(R Z1867 u116 116),Z5273,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2658,(R (R Z6861 u52 52) u116 116),Z2658,Z2658⟩,⟨Z3784,(R (R (R Z7764 u28 28) u52 52) u116 116),Z3784,Z3784⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41399 ok41399)
