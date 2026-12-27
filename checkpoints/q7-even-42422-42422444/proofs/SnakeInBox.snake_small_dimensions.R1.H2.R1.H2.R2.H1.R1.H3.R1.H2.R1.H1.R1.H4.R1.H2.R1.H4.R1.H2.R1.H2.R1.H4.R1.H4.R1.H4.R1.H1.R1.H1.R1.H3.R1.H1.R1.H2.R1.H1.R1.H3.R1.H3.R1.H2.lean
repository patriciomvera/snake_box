import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s21854 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 119856968712216) (lf 90117) (lf 90117)) (node (lf 15235113123) (lf 9150612001129799385178) (lf 15235113123) (lf 15235113123)) (node (lf 44535388921869) (lf 855777391849848868) (lf 44535388921869) (lf 44535388921869)) (lf 1859763)) (node (node (lf 95117487743109) (lf 9150485875051465343020) (lf 95117487743109) (lf 95117487743109)) (node (lf 3959857203) (lf 108856349081608) (lf 3959857203) (lf 3959857203)) (lf 1744981) (lf 3195157)) (node (node (lf 29139004465157) (lf 8633977046484216512566) (lf 29139004465157) (lf 29139004465157)) (node (lf 1564735) (lf 7305766414088694906892) (lf 1564735) (lf 1564735)) (lf 6376087631) (lf 1105931)) (node (node (lf 1286173) (lf 9150666030031676768320) (lf 1286173) (lf 1286173)) (node (lf 125907840311491) (lf 891795194289373206) (lf 125907840311491) (lf 125907840311491)) (lf 1974473) (lf 1117009263874179083))) (node (node (node (lf 1335431) (lf 9372062965723380514840) (lf 1335431) (lf 1335431)) (node (lf 58827831877675) (lf 9150639028225121796196) (lf 58827831877675) (lf 58827831877675)) (node (lf 5436465227) (lf 891817184522125350) (lf 5436465227) (lf 5436465227)) (lf 17114783975)) (node (node (lf 1187975) (lf 7379517383576880857140) (lf 1187975) (lf 1187975)) (node (lf 3557064724) (lf 999913472794427400) (lf 3557064724) (lf 3557064724)) (lf 6376071191) (lf 3227941)) (node (node (lf 1237015) (lf 9371972910223507357750) (lf 1237015) (lf 1237015)) (node (lf 106115691405471) (lf 693635708891643924) (lf 106115691405471) (lf 106115691405471)) (lf 7181459523) (lf 819740903148535836)) (node (node (lf 10805813397) (lf 119860189937736) (lf 10805813397) (lf 10805813397)) (node (lf 6912811079) (lf 7969885235038023893014) (lf 6912811079) (lf 6912811079)) (lf 129207784521898) (lf 17046683659))) (node (node (node (lf 4630683653) (lf 8043681221830785957916) (lf 4630683653) (lf 4630683653)) (node (lf 26941055131661) (lf 909804095508938760) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040714443) (lf 972881979022753840) (lf 16040714443) (lf 16040714443)) (lf 140204310388959)) (node (node (lf 3288473613) (lf 8855337974269622157364) (lf 3288473613) (lf 3288473613)) (node (lf 12953510041) (lf 8781316788803793485836) (lf 12953510041) (lf 12953510041)) (lf 8120901657) (lf 3260721)) (node (node (lf 48929945346069) (lf 9150485882748046737466) (lf 48929945346069) (lf 48929945346069)) (node (lf 4362584096) (lf 7231889370199221420052) (lf 4362584096) (lf 4362584096)) (lf 6778552356) (lf 954857688331354156)) (node (node (lf 10805829783) (lf 9150639012831959007304) (lf 10805829783) (lf 10805829783)) (node (lf 48933703852101) (lf 936833390257422362) (lf 48933703852101) (lf 48933703852101)) (lf 132507192090799) (lf 9150395792063801491480))) (node (node (node (lf 9740205138888510980100) (lf 9150620974244193681436) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 4228243495) (lf 882787994900283400) (lf 4228243495) (lf 4228243495)) (node (lf 114912724066449) (lf 7969930296323065118788) (lf 114912724066449) (lf 114912724066449)) (lf 3211529)) (node (node (lf 1812127763) (lf 9150666023434607001652) (lf 1812127763) (lf 1812127763)) (node (lf 1531963) (lf 7674539165976971395084) (lf 1531963) (lf 1531963)) (lf 50033282596890) (lf 3178833)) (node (node (lf 1269787) (lf 8633977051981774651456) (lf 1269787) (lf 1269787)) (node (lf 15235342531) (lf 7674755343157132083220) (lf 15235342531) (lf 15235342531)) (lf 135805726941383) (lf 12214255627)) (node (node (lf 10625612834976808763408) (lf 125358553464916) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 58829979623499) (lf 7305766425083811184672) (lf 58829979623499) (lf 58829979623499)) (lf 7584202800) (lf 8412580072309605793816)))) (node (node (node (node (lf 155659) (lf 126454038577176) (lf 155659) (lf 155659)) (node (lf 55528894275619) (lf 9372063002007264231514) (lf 55528894275619) (lf 55528894275619)) (node (lf 43985633099788) (lf 108856349163556) (lf 43985633099788) (lf 43985633099788)) (lf 8523817079)) (node (node (lf 112711552966797) (lf 9150539918246993887276) (lf 112711552966797) (lf 112711552966797)) (node (lf 12550840499) (lf 972881979022753800) (lf 12550840499) (lf 12550840499)) (lf 48384216547348) (lf 3277079)) (node (node (lf 99516339626131) (lf 112162400469046) (lf 99516339626131) (lf 99516339626131)) (node (lf 69823350956091) (lf 7674737324360576057356) (lf 69823350956091) (lf 69823350956091)) (lf 139652943790286) (lf 819738704125280280)) (node (node (lf 18143888187405) (lf 112163608428616) (lf 18143888187405) (lf 18143888187405)) (node (lf 125907840311429) (lf 7453250300183650320406) (lf 125907840311429) (lf 125907840311429)) (lf 61030076604459) (lf 15301640199))) (node (node (node (lf 1597579) (lf 6863008536317934354460) (lf 1597579) (lf 1597579)) (node (lf 102816082665643) (lf 9150666050922397696102) (lf 102816082665643) (lf 102816082665643)) (node (lf 5302214727) (lf 972885277557686310) (lf 5302214727) (lf 5302214727)) (lf 8121139288)) (node (node (lf 1302667) (lf 100067638165556) (lf 1302667) (lf 1302667)) (node (lf 34638307680295) (lf 5903624713299868942348) (lf 34638307680295) (lf 34638307680295)) (lf 6375923735) (lf 3227943)) (node (node (lf 3691241495) (lf 9150666024534118629430) (lf 3691241495) (lf 3691241495)) (node (lf 140200551866551) (lf 7969687075554907602964) (lf 140200551866551) (lf 140200551866551)) (lf 15369789635) (lf 981870490002604060)) (node (node (lf 1302559) (lf 125357748158536) (lf 1302559) (lf 1302559)) (node (lf 927851487757353094) (lf 8191327228716233981974) (lf 927851487757353094) (lf 927851487757353094)) (lf 69826572574827) (lf 7379400274593406222360))) (node (node (node (lf 13221666949) (lf 8855337961075482624028) (lf 13221666949) (lf 13221666949)) (node (lf 26391299309580) (lf 693635708220506120) (lf 26391299309580) (lf 26391299309580)) (node (lf 1712209) (lf 936857579513495600) (lf 1712209) (lf 1712209)) (lf 140204243271870)) (node (node (lf 3288604689) (lf 9150503893848021368884) (lf 3288604689) (lf 3288604689)) (node (lf 16711606425) (lf 675616913140924428) (lf 16711606425) (lf 16711606425)) (lf 66526426767385) (lf 3309887)) (node (node (lf 18143619751945) (lf 9371900854828492554298) (lf 18143619751945) (lf 18143619751945)) (node (lf 1597507) (lf 972858889278455828) (lf 1597507) (lf 1597507)) (lf 56631493189671) (lf 1116987274916986924)) (node (node (lf 12819095707) (lf 116561923440716) (lf 12819095707) (lf 12819095707)) (node (lf 396360752573235268) (lf 7305793443383040573466) (lf 396360752573235268) (lf 396360752573235268)) (lf 140203773485287) (lf 100065759117336))) (node (node (node (lf 352267) (lf 7379508371979579588652) (lf 352267) (lf 352267)) (node (lf 16040452267) (lf 999881586956746760) (lf 16040452267) (lf 16040452267)) (node (lf 8855378520966094717072) (lf 8781623065464292442182) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 3326217)) (node (node (lf 14161191059) (lf 8412553067204515938358) (lf 14161191059) (lf 14161191059)) (node (lf 34088820293658) (lf 7674566187574735667212) (lf 34088820293658) (lf 34088820293658)) (lf 122610245066955) (lf 3318163)) (node (node (lf 85232590831888008332066826) (lf 9150539929242110165056) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1613893) (lf 693636808403271702) (lf 1613893) (lf 1613893)) (lf 15504023753) (lf 1116994971498381370)) (node (node (lf 106113677893785) (lf 136353669906516) (lf 106113677893785) (lf 106113677893785)) (node (lf 99740291179273090748661770) (lf 7969876233336327274528) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16175186128) (lf 8043681219631762702360)))) (node (node (node (node (lf 548899) (lf 139648178307096) (lf 548899) (lf 548899)) (node (lf 55528894275589) (lf 139653278580836) (lf 55528894275589) (lf 55528894275589)) (node (lf 114912724082829) (lf 1071961172301299748) (lf 114912724082829) (lf 114912724082829)) (lf 8523800679)) (node (node (lf 7527046286980775231620) (lf 128654404042796) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12282388643) (lf 936856480001851400) (lf 12282388643) (lf 12282388643)) (lf 14295916741) (lf 3244315)) (node (node (lf 117110136348821) (lf 9371900852629469298742) (lf 117110136348821) (lf 117110136348821)) (node (lf 69823350956079) (lf 5903633724897170210836) (lf 69823350956079) (lf 69823350956079)) (lf 139652943691934) (lf 954846693215076376)) (node (node (lf 17594132365324) (lf 9150503904843137646664) (lf 17594132365324) (lf 17594132365324)) (node (lf 8412634141899923931268) (lf 7305766419586253045782) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 58830449360938) (lf 15435874315))) (node (node (node (lf 7158066364012550996100) (lf 9371765730346996776988) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 129205167055019) (lf 9372063014101892137072) (lf 129205167055019) (lf 129205167055019)) (node (lf 7449731143) (lf 972891874627551270) (lf 7449731143) (lf 7449731143)) (lf 2040055)) (node (node (lf 1695879) (lf 7379562419573154644020) (lf 1695879) (lf 1695879)) (node (lf 531458844581576742) (lf 666609713886167052) (lf 531458844581576742) (lf 531458844581576742)) (lf 531473140044840982) (lf 3162411)) (node (node (lf 6715326495144419672198) (lf 8412580091001303466042) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9371810785588751548590) (lf 7305631310497920057364) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 15504007331) (lf 1053928084040663068)) (node (node (lf 6375612447) (lf 136352864600136) (lf 6375612447) (lf 6375612447)) (node (lf 1035941177349128326) (lf 7305631313796454940698) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 62129856897071) (lf 7379472332187444281368))) (node (node (node (lf 319495) (lf 9150539909450900865052) (lf 319495) (lf 319495)) (node (lf 11611226252) (lf 882786895388639240) (lf 11611226252) (lf 11611226252)) (node (lf 62127843418185) (lf 7305793463174249873470) (lf 62127843418185) (lf 62127843418185)) (lf 3162371)) (node (node (lf 14026940557) (lf 8634058110177997701172) (lf 14026940557) (lf 14026940557)) (node (lf 1482905) (lf 7674521151578461880332) (lf 1482905) (lf 1482905)) (lf 136354006106264) (lf 3293511)) (node (node (lf 10268893333) (lf 9150611983537613340730) (lf 10268893333) (lf 10268893333)) (node (lf 5033746499) (lf 7453367392674450538516) (lf 5033746499) (lf 5033746499)) (lf 531485236082262054) (lf 900818886352863239)) (node (node (lf 14966841503) (lf 136353133035596) (lf 14966841503) (lf 14966841503)) (node (lf 14027399367) (lf 7969885237237047148570) (lf 14027399367) (lf 14027399367)) (lf 9372026984762366017742) (lf 9371765728147973521432))) (node (node (node (lf 1400971) (lf 100067101294636) (lf 1400971) (lf 1400971)) (node (lf 35737416605713) (lf 882793492458504200) (lf 35737416605713) (lf 35737416605713)) (lf 696403) (lf 3260685)) (node (node (lf 12013756563) (lf 105565330604086) (lf 12013756563) (lf 12013756563)) (node (lf 105015911276699) (lf 765688905285812236) (lf 105015911276699) (lf 105015911276699)) (lf 1794261) (lf 3342703)) (node (node (lf 120407060603027) (lf 125357211287616) (lf 120407060603027) (lf 120407060603027)) (node (lf 55530505150531) (lf 6272613643467817746454) (lf 55530505150531) (lf 55530505150531)) (lf 2040039) (lf 13422362631)) (node (node (lf 864779649745649808) (lf 9150666041026793046100) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 129206509461699) (lf 7674755349754201849888) (lf 129206509461699) (lf 129206509461699)) (lf 811091) (lf 8633977029991542095896)))) (node (node (node (node (lf 1204357) (lf 9150620972045170425880) (lf 1204357) (lf 1204357)) (node (lf 10846928735012479320070) (lf 139653681234026) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14027432077) (lf 972891874627551268) (lf 14027432077) (lf 14027432077)) (lf 7986798647)) (node (node (lf 385055) (lf 9150620983040286703660) (lf 385055) (lf 385055)) (node (lf 6863008549520194945170) (lf 999907975236206600) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 119311307415701) (lf 3211553)) (node (node (lf 7822230220957885309074) (lf 128655075131446) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 96114251527134608856825886) (lf 7231799298206673846292) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 7181475939) (lf 1116976279800709144)) (node (node (lf 86322065875085) (lf 8486457146985404858440) (lf 86322065875085) (lf 86322065875085)) (node (lf 1630279) (lf 7674728322658879438870) (lf 1630279) (lf 1630279)) (lf 129207851638955) (lf 16643981319))) (node (node (node (lf 4630585349) (lf 9371783744745506291740) (lf 4630585349) (lf 4630585349)) (node (lf 8633913991695816810634) (lf 76968229961736) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14966989007) (lf 891806189405732906) (lf 14966989007) (lf 14966989007)) (lf 69826908110942)) (node (node (lf 7600842271574581133446) (lf 8043681235024925491252) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 135802505322647) (lf 7453151215494289850380) (lf 135802505322647) (lf 135802505322647)) (lf 8120901717) (lf 3309867)) (node (node (lf 819742003734659206) (lf 8043681238323460374586) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1581121) (lf 936830091722522644) (lf 1581121) (lf 1581121)) (lf 1876069) (lf 810742500255236140)) (node (node (lf 4228112407) (lf 9150611991234194735176) (lf 4228112407) (lf 4228112407)) (node (lf 40136939708425) (lf 84665616859162) (lf 40136939708425) (lf 40136939708425)) (lf 110621361574202983892762670) (lf 8486276976612030644248))) (node (node (node (lf 40133852209157) (lf 131951865233436) (lf 40133852209157) (lf 40133852209157)) (node (lf 3288719399) (lf 999880487445102600) (lf 3288719399) (lf 3288719399)) (node (lf 12396716465226540220432) (lf 7969903271426765963326) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 3260675)) (node (node (lf 1543675923) (lf 128654940913716) (lf 1543675923) (lf 1543675923)) (node (lf 2040001) (lf 6272586616372495335436) (lf 2040001) (lf 2040001)) (lf 50033349713947) (lf 3244363)) (node (node (lf 10805780629) (lf 9150666026733141884986) (lf 10805780629) (lf 10805780629)) (node (lf 14161584323) (lf 7453376399873705295892) (lf 14161584323) (lf 14161584323)) (lf 16577847527) (lf 837769595577647158)) (node (node (lf 35736342732825) (lf 9150639015030982262860) (lf 35736342732825) (lf 35736342732825)) (node (lf 972891882211819716) (lf 972865486348140576) (lf 972891882211819716) (lf 972891882211819716)) (lf 9372022478413690945710) (lf 9150422813661565763608))) (node (node (node (lf 42334217805837) (lf 9150449846254446313516) (lf 42334217805837) (lf 42334217805837)) (node (lf 11216124826914795126800) (lf 972865486348091400) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 14698586323) (lf 3244303)) (node (node (lf 46732801122323) (lf 7822320307239519846454) (lf 46732801122323) (lf 46732801122323)) (node (lf 104466155454618) (lf 7969759128750899150860) (lf 104466155454618) (lf 104466155454618)) (lf 1745053) (lf 83571943604235)) (node (node (lf 6862900449933387776138) (lf 9150611986836148224064) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 55531042054213) (lf 765694402843934742) (lf 55531042054213) (lf 55531042054213)) (lf 1974501) (lf 14227767303)) (node (node (lf 2617548835) (lf 128657491050586) (lf 2617548835) (lf 2617548835)) (node (lf 8634058124478226456714) (lf 8191327234213792120864) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 2023651) (lf 112160387203096))))) (node (node (node (node (node (lf 155653) (lf 8486484142194890063896) (lf 155653) (lf 155653)) (node (lf 124256760709283) (lf 9150621008329054142554) (lf 124256760709283) (lf 124256760709283)) (node (lf 42336231399437) (lf 891806189405683748) (lf 42336231399437) (lf 42336231399437)) (lf 1728691)) (node (node (lf 95118293082253) (lf 9371846803936382615596) (lf 95118293082253) (lf 95118293082253)) (node (lf 3557187619) (lf 118753161691144) (lf 3557187619) (lf 3557187619)) (lf 48933972369477) (lf 3227925)) (node (node (lf 46732801187861) (lf 8855337975369133785142) (lf 46732801187861) (lf 46732801187861)) (node (lf 35738356244535) (lf 7969849200743446724620) (lf 35738356244535) (lf 35738356244535)) (lf 8523604059) (lf 702645114081869848)) (node (node (lf 18143888236565) (lf 9372062987713613070400) (lf 18143888236565) (lf 18143888236565)) (node (lf 125908377182403) (lf 972859988790001686) (lf 125908377182403) (lf 125908377182403)) (lf 2040009) (lf 14630469643))) (node (node (node (lf 1597575) (lf 9150359765465805717532) (lf 1597575) (lf 1597575)) (node (lf 90067113590792198824411146) (lf 9150666049822886068324) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5436465223) (lf 972881979022753830) (lf 5436465223) (lf 5436465223)) (lf 17114783927)) (node (node (lf 1302673) (lf 7527091336166825705524) (lf 1302673) (lf 1302673)) (node (lf 12148170901) (lf 999917870841004040) (lf 12148170901) (lf 12148170901)) (lf 5973270551) (lf 3309861)) (node (node (lf 30238650343447) (lf 9150620988537844842550) (lf 30238650343447) (lf 30238650343447)) (node (lf 140200686117051) (lf 6272586620770541846548) (lf 140200686117051) (lf 140200686117051)) (lf 7181459491) (lf 819740903416971292)) (node (node (lf 10805813389) (lf 8412697192288196706376) (lf 10805813389) (lf 10805813389)) (node (lf 6912794691) (lf 8191246163922941165590) (lf 6912794691) (lf 6912794691)) (lf 1071985919098699946) (lf 1080989262411497483))) (node (node (node (lf 4630814725) (lf 109961632350236) (lf 4630814725) (lf 4630814725)) (node (lf 24741897609229) (lf 936825693675814920) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966972615) (lf 1071961172301299760) (lf 14966972615) (lf 14966972615)) (lf 140204310388927)) (node (node (lf 2214731785) (lf 9150485879449511854132) (lf 2214731785) (lf 2214731785)) (node (lf 16711688375) (lf 5682272791614206427148) (lf 16711688375) (lf 16711688375)) (lf 66526426865737) (lf 3309873)) (node (node (lf 18143619768329) (lf 9150503897146556252218) (lf 18143619768329) (lf 18143619768329)) (node (lf 4362469408) (lf 882786895388868628) (lf 4362469408) (lf 4362469408)) (lf 15369781444) (lf 981879286095626284)) (node (node (lf 12819112095) (lf 9371999941716876279880) (lf 12819112095) (lf 12819112095)) (node (lf 44535120437257) (lf 891797393312710682) (lf 44535120437257) (lf 44535120437257)) (lf 140203907735783) (lf 6863008534118911098904))) (node (node (node (lf 9740205143287027277830) (lf 9150638988642703196188) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 7449468967) (lf 891795194289242120) (lf 7449468967) (lf 7449468967)) (node (lf 132505178579089) (lf 8781623064364780814404) (lf 132505178579089) (lf 132505178579089)) (lf 3227913)) (node (node (lf 10134659219) (lf 9372062981116543303732) (lf 10134659219) (lf 10134659219)) (node (lf 34638576050203) (lf 7969687071156861091852) (lf 34638576050203) (lf 34638576050203)) (lf 423388398255423514) (lf 3244369)) (node (node (lf 50031738724379) (lf 9150485886046581620800) (lf 50031738724379) (lf 50031738724379)) (node (lf 14161633475) (lf 7969930269934786052116) (lf 14161633475) (lf 14161633475)) (lf 1108016365720846534) (lf 1035927979182309430)) (node (node (lf 10625612834976674545680) (lf 126458065109076) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 58829174300739) (lf 7969849211738563002400) (lf 58829174300739) (lf 58829174300739)) (lf 62129789599792) (lf 8486367048604578218008)))) (node (node (node (node (lf 286731) (lf 128653061865496) (lf 286731) (lf 286731)) (node (lf 29140078338053) (lf 126459138850916) (lf 29140078338053) (lf 29140078338053)) (node (lf 42336164282380) (lf 118753161773092) (lf 42336164282380) (lf 42336164282380)) (lf 8121147495)) (node (node (lf 6346382602072256233604) (lf 119858310889516) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12148170915) (lf 1071961172301299720) (lf 12148170915) (lf 12148170915)) (lf 396363501956268052) (lf 3293463)) (node (node (lf 117110136283283) (lf 9150503894947532996662) (lf 117110136283283) (lf 117110136283283)) (node (lf 35738356211759) (lf 7969885229540465754124) (lf 35738356211759) (lf 35738356211759)) (lf 122610177917086) (lf 819738704393715736)) (node (node (lf 17594132414484) (lf 8412634141893413404744) (lf 17594132414484) (lf 17594132414484)) (node (lf 125908377182341) (lf 8191120063133374562326) (lf 125908377182341) (lf 125908377182341)) (lf 60480320979018) (lf 15301927012))) (node (node (node (lf 1335443) (lf 7084369465202851627036) (lf 1335443) (lf 1335443)) (node (lf 102815948431523) (lf 9372063008604333998182) (lf 102815948431523) (lf 102815948431523)) (node (lf 6375989323) (lf 909835981346619430) (lf 6375989323) (lf 6375989323)) (lf 991350)) (node (node (lf 1695883) (lf 9150404814656219037748) (lf 1695883) (lf 1695883)) (node (lf 30239992635415) (lf 666609713080860684) (lf 30239992635415) (lf 30239992635415)) (lf 7986733079) (lf 3260711)) (node (node (lf 84022336846697872777953286) (lf 9372062982216054931510) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 140200551866543) (lf 6272613642368306118676) (lf 140200551866543) (lf 140200551866543)) (lf 15369789603) (lf 10469212171)) (node (node (lf 2214846491) (lf 126457259802696) (lf 2214846491) (lf 2214846491)) (node (lf 8486430125394151096454) (lf 8781623039076013375510) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 62129856929871) (lf 8412417942723020161048))) (node (node (node (lf 1105927) (lf 9150485866255372320796) (lf 1105927) (lf 1105927)) (node (lf 24741830492172) (lf 720657306387382280) (lf 24741830492172) (lf 24741830492172)) (node (lf 44535523156041) (lf 972886377069330480) (lf 44535523156041) (lf 44535523156041)) (lf 140204243140798)) (node (node (lf 5436088337) (lf 116560312827956) (lf 5436088337) (lf 5436088337)) (node (lf 1581237) (lf 7231799293808627335180) (lf 1581237) (lf 1581237)) (lf 136354006204616) (lf 3350935)) (node (node (lf 48930482233365) (lf 126456320278586) (lf 48930482233365) (lf 48930482233365)) (node (lf 4765294659) (lf 7674701299961603538964) (lf 4765294659) (lf 4765294659)) (lf 61029808136231) (lf 819754097288069172)) (node (node (lf 14966579355) (lf 9150539935839179931724) (lf 14966579355) (lf 14966579355)) (node (lf 119310502125765) (lf 7969876230037792391194) (lf 119310502125765) (lf 119310502125765)) (lf 131407411994831) (lf 8412535036313332006936))) (node (node (node (lf 614411) (lf 98967589650476) (lf 614411) (lf 614411)) (node (lf 16040583343) (lf 720660604922314760) (lf 16040583343) (lf 16040583343)) (node (lf 1080978823360086160) (lf 8191327257303536304202) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 3178765)) (node (node (lf 10403111059) (lf 9150422830154240180278) (lf 10403111059) (lf 10403111059)) (node (lf 34088820228122) (lf 7969714092754625363980) (lf 34088820228122) (lf 34088820228122)) (lf 122610245066907) (lf 3260783)) (node (node (lf 85232590957989897410068490) (lf 9371900858127027437632) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 46734143692867) (lf 6272586621870053474326) (lf 46734143692867) (lf 46734143692867)) (lf 1892581) (lf 12885426187)) (node (node (lf 106113677893777) (lf 139652204838996) (lf 106113677893777) (lf 106113677893777)) (node (lf 99740291233317385855918090) (lf 7453376406470775062560) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 974947) (lf 109961363914776)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8855464059666025971736) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10773132750418740527108) (lf 136354877866086) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 112713566560397) (lf 972885277557686308) (lf 112713566560397) (lf 112713566560397)) (lf 1040503)) (node (node (lf 253969) (lf 136350985551916) (lf 253969) (lf 253969)) (node (lf 12282388627) (lf 972885277557686280) (lf 12282388627) (lf 12282388627)) (lf 14295916693) (lf 3277083)) (node (node (lf 117110136283269) (lf 119858981978166) (lf 117110136283269) (lf 117110136283269)) (node (lf 69823350956063) (lf 6272568606372032331796) (lf 69823350956063) (lf 69823350956063)) (lf 1144036915530023070) (lf 10201653272)) (node (node (lf 88521223397525) (lf 8043735289215570313288) (lf 88521223397525) (lf 88521223397525)) (node (lf 8412670170696942895236) (lf 7969849206241004863510) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 131407411962059) (lf 15704342539))) (node (node (node (lf 872488965) (lf 7084387479601361141788) (lf 872488965) (lf 872488965)) (node (lf 129205167022243) (lf 666609712007053320) (lf 129205167022243) (lf 129205167022243)) (node (lf 7449862223) (lf 999913472794427430) (lf 7449862223) (lf 7449862223)) (lf 2040025)) (node (node (lf 1433759) (lf 105565196386356) (lf 1433759) (lf 1433759)) (node (lf 531458844581576726) (lf 7010429357724455305228) (lf 531458844581576726) (lf 531458844581576726)) (lf 531476438579724310) (lf 3195179)) (node (node (lf 711652314142883974) (lf 9150449853951027707962) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 9371810785588751548574) (lf 7674566191972782178324) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 15772442819) (lf 1116978477548142599)) (node (node (lf 2080595991) (lf 139651399532616) (lf 2080595991) (lf 2080595991)) (node (lf 1646665) (lf 7674566195271317061658) (lf 1646665) (lf 1646665)) (lf 69826438324327) (lf 7822194189957278826520))) (node (node (node (lf 581639) (lf 125354795368476) (lf 581639) (lf 581639)) (node (lf 11611226252) (lf 891794094777597960) (lf 11611226252) (lf 11611226252)) (node (lf 62127843418129) (lf 7969876249829001691198) (lf 62127843418129) (lf 62127843418129)) (lf 3187075)) (node (node (lf 14027071633) (lf 9150566944242804670516) (lf 14027071633) (lf 14027071633)) (node (lf 2039989) (lf 7969669056758351577100) (lf 2039989) (lf 2039989)) (lf 1117012018828214424) (lf 3342663)) (node (node (lf 10805780631) (lf 9371972912422530613306) (lf 10805780631) (lf 10805780631)) (node (lf 3615931174303144902723) (lf 7674728321559367811092) (lf 3615931174303144902723) (lf 3615931174303144902723)) (lf 531481387455791142) (lf 954862086377865268)) (node (node (lf 8191210140627843104918) (lf 139651667968076) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14564270279) (lf 891800691847495712) (lf 14564270279) (lf 14564270279)) (lf 9372026984762366017710) (lf 7084387477402337886232))) (node (node (node (lf 1663115) (lf 9150404810258172526636) (lf 1663115) (lf 1663115)) (node (lf 62126769446957) (lf 891800691847462920) (lf 62126769446957) (lf 62126769446957)) (lf 6107603027) (lf 3293453)) (node (node (lf 14161240211) (lf 8412580088802280210486) (lf 14161240211) (lf 14161240211)) (node (lf 105015911211163) (lf 891789696731234316) (lf 105015911211163) (lf 105015911211163)) (lf 1794253) (lf 3252619)) (node (node (lf 120409073885339) (lf 128655746220096) (lf 120409073885339) (lf 120409073885339)) (node (lf 55531042021443) (lf 720658406972850198) (lf 55531042021443) (lf 55531042021443)) (lf 1892553) (lf 13422878792)) (node (node (lf 864779649745617040) (lf 9372062998708729348180) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 129207314768067) (lf 7969903254934091546656) (lf 129207314768067) (lf 129207314768067)) (lf 811059) (lf 8855337958876459368472)))) (node (node (node (node (lf 1335429) (lf 9371981900930087698456) (lf 1335429) (lf 1335429)) (node (lf 10847144907794593103878) (lf 136355548954736) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13758931085) (lf 999917870841004068) (lf 13758931085) (lf 13758931085)) (lf 974903)) (node (node (lf 647199) (lf 9150638997438796218412) (lf 647199) (lf 647199)) (node (lf 1482805) (lf 936859778536783880) (lf 1482805) (lf 1482805)) (lf 14295802005) (lf 3244321)) (node (node (lf 7822230218758660702340) (lf 136351656640566) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 96114251522628260181950494) (lf 7305586274501646270484) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 6778806339) (lf 774704907143184412)) (node (node (lf 10537361557) (lf 8634031099575349706824) (lf 10537361557) (lf 10537361557)) (node (lf 4899528771) (lf 7969876227838769135638) (lf 4899528771) (lf 4899528771)) (lf 130857656139978) (lf 16644104312))) (node (node (node (lf 1409392645) (lf 7379562406379015110684) (lf 1409392645) (lf 1409392645)) (node (lf 8633913991695749628042) (lf 765688905285599240) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16040730831) (lf 972870983906361386) (lf 16040730831) (lf 16040730831)) (lf 69826908110910)) (node (node (lf 1187857) (lf 109963242962996) (lf 1187857) (lf 1187857)) (node (lf 1107989974220161174) (lf 7674512144379207122956) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 5973385241) (lf 3178801)) (node (node (lf 1253401) (lf 109963645616186) (lf 1253401) (lf 1253401)) (node (lf 35738356162593) (lf 882786895388786708) (lf 35738356162593) (lf 35738356162593)) (lf 6778798148) (lf 819749699509993516)) (node (node (lf 6375596055) (lf 8634112164368642523208) (lf 6375596055) (lf 6375596055)) (node (lf 48933703852103) (lf 891797393312612378) (lf 48933703852103) (lf 48933703852103)) (lf 132507192090855) (lf 9150359763266782461976))) (node (node (node (lf 40133852274697) (lf 136349911810076) (lf 40133852274697) (lf 40133852274697)) (node (lf 4228259887) (lf 720658405899026440) (lf 4228259887) (lf 4228259887)) (node (lf 12396716465226540187664) (lf 7969930293024530235454) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 3293443)) (node (node (lf 1812111379) (lf 131953475846196) (lf 1812111379) (lf 1812111379)) (node (lf 16711688345) (lf 693631311650439180) (lf 16711688345) (lf 16711688345)) (lf 51683154083914) (lf 3260747)) (node (node (lf 14563877013) (lf 9372062984415078187066) (lf 14563877013) (lf 14563877013)) (node (lf 15235326147) (lf 7674737328758622568468) (lf 15235326147) (lf 15235326147)) (lf 16040911047) (lf 954863185621057590)) (node (node (lf 35736342732817) (lf 9150666036628746534988) (lf 35736342732817) (lf 35736342732817)) (node (lf 1663051) (lf 7305676353091263610912) (lf 1663051) (lf 1663051)) (lf 1974385) (lf 9371783742546483036184))) (node (node (node (lf 80999653353768227677749252) (lf 7527172396562072010796) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11216124835161333678096) (lf 93461307228168) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 14295916739) (lf 3260687)) (node (node (lf 29139004497941) (lf 109963377180726) (lf 29139004497941) (lf 29139004497941)) (node (lf 104466155389082) (lf 855760899175481356) (lf 104466155389082) (lf 104466155389082)) (lf 1679517) (lf 100064618266635)) (node (node (lf 8043492070650799079562) (lf 9371972915721065496640) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 55531042086981) (lf 82466593603606) (lf 55531042086981) (lf 55531042086981)) (lf 2040037) (lf 14228185172)) (node (node (lf 2885984291) (lf 131956025983066) (lf 2885984291) (lf 2885984291)) (node (lf 8634058124478159274122) (lf 8781623044573571514400) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 2023635) (lf 9150503878454858579992))))) (node (node (node (node (node (lf 286725) (lf 9150566928849641881624) (lf 286725) (lf 286725)) (node (lf 29140078338083) (lf 9150639022727563657306) (lf 29140078338083) (lf 29140078338083)) (node (lf 44535388872717) (lf 972870983906312228) (lf 44535388872717) (lf 44535388872717)) (lf 135255098540210)) (node (node (lf 95118293049477) (lf 9150503889449974857772) (lf 95118293049477) (lf 95118293049477)) (node (lf 3557187603) (lf 93461709930504) (lf 3557187603) (lf 3557187603)) (lf 48933972254741) (lf 3162391)) (node (node (lf 46732801122309) (lf 9150485880549023481910) (lf 46732801122309) (lf 46732801122309)) (node (lf 35738356244527) (lf 7305793435686459179020) (lf 35738356244527) (lf 35738356244527)) (lf 8523604047) (lf 774702708119928856)) (node (node (lf 18143888236557) (lf 7822338331533634011208) (lf 18143888236557) (lf 18143888236557)) (node (lf 125908377215173) (lf 765694403246637078) (lf 125908377215173) (lf 125908377215173)) (lf 1117024664420122824) (lf 1117012562409111563))) (node (node (node (lf 1204363) (lf 7379508363183486566428) (lf 1204363) (lf 1204363)) (node (lf 90068884478223274941366282) (lf 9372063007504822370404) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6376005711) (lf 1071961172301299750) (lf 6376005711) (lf 6376005711)) (lf 16577781943)) (node (node (lf 1433745) (lf 7822239241346715402292) (lf 1433745) (lf 1433745)) (node (lf 12148162708) (lf 5534689831825006821388) (lf 12148162708) (lf 12148162708)) (lf 6376022087) (lf 3162407)) (node (node (lf 2080579607) (lf 9371981917422762115126) (lf 2080579607) (lf 2080579607)) (node (lf 106115691372719) (lf 7231817312605183361044) (lf 106115691372719) (lf 106115691372719)) (lf 15504023779) (lf 954848891969896476)) (node (node (lf 10537312397) (lf 8634058121173113978952) (lf 10537312397) (lf 10537312397)) (node (lf 6912860231) (lf 7674755344256643710998) (lf 6912860231) (lf 6912860231)) (lf 1957999) (lf 1117024658312331376))) (node (node (node (lf 10000375941) (lf 8412616103305648078876) (lf 10000375941) (lf 10000375941)) (node (lf 26941055082509) (lf 972854491231649800) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714439) (lf 891820483057057840) (lf 16040714439) (lf 16040714439)) (lf 140203773386943)) (node (node (lf 3288473609) (lf 9371846808334429126708) (lf 3288473609) (lf 3288473609)) (node (lf 1499289) (lf 675616912335618060) (lf 1499289) (lf 1499289)) (lf 48933972287513) (lf 3244351)) (node (node (lf 48930482233367) (lf 116560715481146) (lf 48930482233367) (lf 48930482233367)) (node (lf 12953575585) (lf 891794094777827348) (lf 12953575585) (lf 12953575585)) (lf 1892455) (lf 11543085067)) (node (node (lf 14966595743) (lf 9150666034429723279432) (lf 14966595743) (lf 14966595743)) (node (lf 48933166948361) (lf 7674701303260138422298) (lf 48933166948361) (lf 48933166948361)) (lf 132507192058031) (lf 7084369463003828371480))) (node (node (node (lf 106507) (lf 9150666010240467468316) (lf 106507) (lf 106507)) (node (lf 7449600047) (lf 936831191234035720) (lf 7449600047) (lf 7449600047)) (node (lf 1080978823360118984) (lf 7969930297422576746566) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 3260681)) (node (node (lf 10403094675) (lf 7379535399074901999670) (lf 10403094675) (lf 10403094675)) (node (lf 32439015923739) (lf 6272613637970259607564) (lf 32439015923739) (lf 32439015923739)) (lf 14967070923) (lf 3342673)) (node (node (lf 50031738740763) (lf 9150503900445091135552) (lf 50031738740763) (lf 50031738740763)) (node (lf 15235375299) (lf 8191291198819703324692) (lf 15235375299) (lf 15235375299)) (lf 16175128805) (lf 12483387450)) (node (node (lf 106113677910173) (lf 128657088397396) (lf 106113677910173) (lf 106113677910173)) (node (lf 58829979607107) (lf 7305793446681575456800) (lf 58829979607107) (lf 58829979607107)) (lf 7583957040) (lf 9150449835259330035736)))) (node (node (node (node (lf 548875) (lf 131951596797976) (lf 548875) (lf 548875)) (node (lf 55528894341157) (lf 128658162139236) (lf 55528894341157) (lf 55528894341157)) (node (lf 43985633050636) (lf 891817184522125348) (lf 43985633050636) (lf 43985633050636)) (lf 991351)) (node (node (lf 7526974222789667537028) (lf 9150566939844758159404) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12148170899) (lf 891820483057057800) (lf 12148170899) (lf 12148170899)) (lf 46734747664404) (lf 3162395)) (node (node (lf 99516339658901) (lf 116560447045686) (lf 99516339658901) (lf 99516339658901)) (node (lf 35738356211743) (lf 7969930265536739541004) (lf 35738356211743) (lf 35738356211743)) (lf 139652943790238) (lf 864774700399067160)) (node (node (lf 17594132414476) (lf 8486421118188385828936) (lf 17594132414476) (lf 17594132414476)) (node (lf 8412670172896167502018) (lf 891795194289455126) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 60480320978986) (lf 15301640203))) (node (node (node (lf 1597587) (lf 7379517370382741323804) (lf 1597587) (lf 1597587)) (node (lf 129205167038635) (lf 9150666053121420951658) (lf 129205167038635) (lf 129205167038635)) (node (lf 7449731147) (lf 936857579513495590) (lf 7449731147) (lf 7449731147)) (lf 8121139288)) (node (node (lf 1302663) (lf 7379535397975390371892) (lf 1302663) (lf 1302663)) (node (lf 34638307581975) (lf 666609713215078412) (lf 34638307581975) (lf 34638307581975)) (lf 7986536471) (lf 3309863)) (node (node (lf 100615582834835) (lf 7379562422871689527354) (lf 100615582834835) (lf 100615582834835)) (node (lf 140200551866527) (lf 720657307461222420) (lf 140200551866527) (lf 140200551866527)) (lf 15772475619) (lf 1026906486007955484)) (node (node (lf 2214846487) (lf 128656283091016) (lf 2214846487) (lf 2214846487)) (node (lf 1035937878814244998) (lf 720660605190799386) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 62129856929839) (lf 8486204919017992585240))) (node (node (node (lf 73735) (lf 9150503880653881835548) (lf 73735) (lf 73735)) (node (lf 26391299260428) (lf 81367081844744) (lf 26391299260428) (lf 26391299260428)) (node (lf 62127843434573) (lf 972891874627551280) (lf 62127843434573) (lf 62127843434573)) (lf 140203706269886)) (node (node (lf 5436219409) (lf 9150539922645040398388) (lf 5436219409) (lf 5436219409)) (node (lf 12953493657) (lf 7305586270103599759372) (lf 12953493657) (lf 12953493657)) (lf 136354006204568) (lf 3162439)) (node (node (lf 48929945329673) (lf 136351925076026) (lf 48929945329673) (lf 48929945329673)) (node (lf 5033730115) (lf 7969849205141493235732) (lf 5033730115) (lf 5033730115)) (lf 65427854647335) (lf 819754097556504628)) (node (node (lf 12819095703) (lf 125358016593996) (lf 12819095703) (lf 12819095703)) (node (lf 13490512069) (lf 7453376403172240179226) (lf 13490512069) (lf 13490512069)) (lf 140203773485263) (lf 8486322012608304431128))) (node (node (node (lf 1155211) (lf 9150395803058917769260) (lf 1155211) (lf 1155211)) (node (lf 35737416622125) (lf 972862187813158920) (lf 35737416622125) (lf 35737416622125)) (node (lf 1080978823225868432) (lf 8191327260602071187536) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 3195149)) (node (node (lf 12013723795) (lf 7379562420672666271798) (lf 12013723795) (lf 12013723795)) (node (lf 32438948806682) (lf 855760899175383052) (lf 32438948806682) (lf 32438948806682)) (lf 122610245001371) (lf 3285391)) (node (node (lf 102815008792731) (lf 119859653066816) (lf 102815008792731) (lf 102815008792731)) (node (lf 55530236715075) (lf 7305604289999667413014) (lf 55530236715075) (lf 55530236715075)) (lf 16712081639) (lf 1026926274868150283)) (node (node (lf 725166411895472272) (lf 9150611997831264501844) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 99740291233317385788735498) (lf 7674737335355692335136) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 974931) (lf 8412616101106624823320)))) (node (node (node (node (lf 1106053) (lf 9150611964845915668504) (lf 1106053) (lf 1106053)) (node (lf 10773348923200854310916) (lf 131957099724906) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14027432133) (lf 936857579513495588) (lf 14027432133) (lf 14027432133)) (lf 8523800631)) (node (node (lf 647185) (lf 139649520484396) (lf 647185) (lf 647185)) (node (lf 12550824099) (lf 936857579513495560) (lf 12550824099) (lf 12550824099)) (lf 117112149942421) (lf 3293467)) (node (node (lf 6641530511650192507012) (lf 9150566945342316298294) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 69823216705591) (lf 675621311187435540) (lf 69823216705591) (lf 69823216705591)) (lf 1859683) (lf 1035911486239457304)) (node (node (lf 88521223397517) (lf 116561655005256) (lf 88521223397517) (lf 88521223397517)) (node (lf 8412670172895966150788) (lf 7305793441184017317910) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 131407411962027) (lf 15704612970))) (node (node (node (lf 1409359877) (lf 7379535384781250838556) (lf 1409359877) (lf 1409359877)) (node (lf 6862972516324592599178) (lf 693631310173929480) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14027448523) (lf 999917870841004070) (lf 14027448523) (lf 14027448523)) (lf 2089087)) (node (node (lf 1695903) (lf 9150449850652492824628) (lf 1695903) (lf 1695903)) (node (lf 12282388631) (lf 7231790286609372577804) (lf 12282388631) (lf 12282388631)) (lf 1777753) (lf 3244331)) (node (node (lf 819738705199775878) (lf 7527172404258653405242) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 9371810785588483047582) (lf 7969714097152671875092) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 15772442787) (lf 1116978477548142603)) (node (node (lf 4228112411) (lf 8486529204579442917448) (lf 4228112411) (lf 4228112411)) (node (lf 44535120453701) (lf 7969714100451206758426) (lf 44535120453701) (lf 44535120453701)) (lf 110620845065368920025317422) (lf 94568200896536))) (node (node (node (lf 1237127) (lf 126454307012636) (lf 1237127) (lf 1237127)) (node (lf 1417356) (lf 936830091722391560) (lf 1417356) (lf 1417356)) (node (lf 12396576851988690042896) (lf 7674737351848366751806) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3195139)) (node (node (lf 114359947894924) (lf 125356405981236) (lf 114359947894924) (lf 114359947894924)) (node (lf 16711590041) (lf 693631310845132812) (lf 16711590041) (lf 16711590041)) (lf 1794139) (lf 3162443)) (node (node (lf 119307817394327) (lf 9150620990736868098106) (lf 119307817394327) (lf 119307817394327)) (node (lf 13356277955) (lf 7969876226739257507860) (lf 13356277955) (lf 13356277955)) (lf 16040911075) (lf 1080962874132037643)) (node (node (lf 1318945) (lf 9150611993433217990732) (lf 1318945) (lf 1318945)) (node (lf 14564270277) (lf 972865486348124192) (lf 14564270277) (lf 14564270277)) (lf 8855513644349823500462) (lf 7379535382582227583000))) (node (node (node (lf 1155085) (lf 9150422824656682041388) (lf 1155085) (lf 1155085)) (node (lf 62126769446929) (lf 909815090625380360) (lf 62126769446929) (lf 62126769446929)) (lf 745555) (lf 3162383)) (node (node (lf 1220629) (lf 9150449851752004452406) (lf 1220629) (lf 1220629)) (node (lf 102816351084699) (lf 7010528436916257636364) (lf 102816351084699) (lf 102816351084699)) (lf 1794205) (lf 3187075)) (node (node (lf 120409073901723) (lf 136352327729216) (lf 120409073901723) (lf 120409073901723)) (node (lf 46734412161093) (lf 7305631311597431685142) (lf 46734412161093) (lf 46734412161093)) (lf 16712081637) (lf 13422362635)) (node (node (lf 864779649611399312) (lf 125358956118106) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 8043708269824413548682) (lf 7969930276531855818784) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 679987) (lf 9150485864056349065240)))) (node (node (node (node (lf 1597573) (lf 9150638986443679940632) (lf 1597573) (lf 1597573)) (node (lf 10847144912193109417990) (lf 139654620758136) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 936861435992506508) (lf 93461709930534) (lf 936861435992506508) (lf 936861435992506508)) (lf 17114800375)) (node (node (lf 81605370723245044590002182) (lf 9150666019036560490540) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3557179428) (lf 972888576092618760) (lf 3557179428) (lf 3557179428)) (lf 972894631594852500) (lf 3277089)) (node (node (lf 7822230220957683957892) (lf 139650191573046) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 106115691405495) (lf 7674521155976508391444) (lf 106115691405495) (lf 106115691405495)) (lf 6778806307) (lf 810733698323546123)) (node (node (lf 10537361549) (lf 8855392028460266979400) (lf 10537361549) (lf 10537361549)) (node (lf 5302198343) (lf 7453376400973216923670) (lf 5302198343) (lf 5302198343)) (lf 130857656139946) (lf 16643981323))) (node (node (node (lf 2483134469) (lf 9150449837458353291292) (lf 2483134469) (lf 2483134469)) (node (lf 1417261) (lf 76969035268104) (lf 1417261) (lf 1417261)) (node (lf 13893198023) (lf 7674737340853250474026) (lf 13893198023) (lf 13893198023)) (lf 69826907979838)) (node (node (lf 1140957193) (lf 8412616116499787612212) (lf 1140957193) (lf 1140957193)) (node (lf 1499317) (lf 7969660049559096819724) (lf 1499317) (lf 1499317)) (lf 8120901705) (lf 3211569)) (node (node (lf 18143619768341) (lf 8412616119798322495546) (lf 18143619768341) (lf 18143619768341)) (node (lf 35738289045536) (lf 891794094777745428) (lf 35738289045536) (lf 35738289045536)) (lf 6778798116) (lf 864785690750451723)) (node (node (lf 6375858207) (lf 9150620998433449492552) (lf 6375858207) (lf 6375858207)) (node (lf 44535120453641) (lf 936833390257405978) (lf 44535120453641) (lf 44535120453641)) (lf 140203907735787) (lf 7379508360984463310872))) (node (node (node (lf 9739988966106397196292) (lf 139648446742556) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3154468903) (lf 82466593488904) (lf 3154468903) (lf 3154468903)) (node (lf 114912858317001) (lf 7674737355146901635140) (lf 114912858317001) (lf 114912858317001)) (lf 3318163)) (node (node (lf 3422724115) (lf 136351522422836) (lf 3422724115) (lf 3422724115)) (node (lf 2039961) (lf 7010456379322219577356) (lf 2039961) (lf 2039961)) (lf 51683154083866) (lf 3293515)) (node (node (lf 14563942553) (lf 109964048269376) (lf 14563942553) (lf 14563942553)) (node (lf 13624729795) (lf 7969885233938512265236) (lf 13624729795) (lf 13624729795)) (lf 16577781959) (lf 954863185889493046)) (node (node (lf 87045020344130017658339344) (lf 9372062994310682837068) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 50033081294923) (lf 891800691847594016) (lf 50033081294923) (lf 50033081294923)) (lf 62129856716849) (lf 7379562404179991855128))) (node (node (node (lf 81000833945388945089052676) (lf 109962706092076) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1466419) (lf 3221520392) (lf 1466419) (lf 1466419)) (lf 14295916691) (lf 3293455)) (node (node (lf 46731190542357) (lf 8412616117599299239990) (lf 46731190542357) (lf 46731190542357)) (node (lf 102816283967642) (lf 891789696731316236) (lf 102816283967642) (lf 102816283967642)) (lf 119860996178076) (lf 109960223064075)) (node (node (lf 8043618171440365453450) (lf 9150620994035402981440) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 55531042021381) (lf 891795194289356822) (lf 55531042021381) (lf 55531042021381)) (lf 1876169) (lf 14227767307)) (node (node (lf 2886000675) (lf 136354072559706) (lf 2886000675) (lf 2886000675)) (node (lf 1679437) (lf 93461307244580) (lf 1679437) (lf 1679437)) (lf 2023603) (lf 116558433779736))))) (node (node (node (node (node (lf 548869) (lf 125354526933016) (lf 548869) (lf 548869)) (node (lf 55528357404707) (lf 9150666044325327929434) (lf 55528357404707) (lf 55528357404707)) (node (lf 43985633099844) (lf 104457765781540) (lf 43985633099844) (lf 43985633099844)) (lf 2023543)) (node (node (lf 112711552835717) (lf 116559775957036) (lf 112711552835717) (lf 112711552835717)) (node (lf 3959873587) (lf 118753161773064) (lf 3959873587) (lf 3959873587)) (lf 48384216547396) (lf 3227927)) (node (node (lf 83418980732527781374738436) (lf 9371846809433940754486) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 35738356244511) (lf 7969876222341210996748) (lf 35738356244511) (lf 35738356244511)) (lf 12913288357382577569822) (lf 810731505138958360)) (node (node (lf 15944730714125) (lf 8043699260418551283784) (lf 15944730714125) (lf 15944730714125)) (node (lf 125908377247941) (lf 7305676347593705472022) (lf 125908377247941) (lf 125908377247941)) (lf 1925227) (lf 1117012563684425818))) (node (node (node (lf 1335435) (lf 9150395794262824747036) (lf 1335435) (lf 1335435)) (node (lf 90068884532267569981440010) (lf 9150639029324633423974) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449747535) (lf 891820483057057830) (lf 7449747535) (lf 7449747535)) (lf 1144050661371723958)) (node (node (lf 1695889) (lf 8043600170231632674868) (lf 1695889) (lf 1695889)) (node (lf 1499191) (lf 5682263784414951669772) (lf 1499191) (lf 1499191)) (lf 6376022039) (lf 3211559)) (node (node (lf 3691192343) (lf 9150639002936354357302) (lf 3691192343) (lf 3691192343)) (node (lf 140200686117039) (lf 7674539170375017906196) (lf 140200686117039) (lf 140200686117039)) (lf 15772459235) (lf 954848892238331932)) (node (node (lf 720662262378037388) (lf 9150566955237920948296) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 98531217785703672605851654) (lf 7969930271034297679894) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 62129856929895) (lf 1144050653250650119))) (node (node (node (lf 13221601413) (lf 8486403079600620503068) (lf 13221601413) (lf 13221601413)) (node (lf 26391299309604) (lf 675621309442588680) (lf 26391299309604) (lf 26391299309604)) (node (lf 16040845519) (lf 972885277557686320) (lf 16040845519) (lf 16040845519)) (lf 140204243271902)) (node (node (lf 5435957257) (lf 112162266251316) (lf 5435957257) (lf 5435957257)) (node (lf 2039991) (lf 6272568601973985820684) (lf 2039991) (lf 2039991)) (lf 66526426865689) (lf 3277119)) (node (node (lf 48929945346057) (lf 9150539925943575281722) (lf 48929945346057) (lf 48929945346057)) (node (lf 12953567392) (lf 936830091722620948) (lf 12953567392) (lf 12953567392)) (lf 61029808365607) (lf 1116987273641295879)) (node (node (lf 10671579287) (lf 9372062992111659581512) (lf 10671579287) (lf 10671579287)) (node (lf 48933703852041) (lf 7969849208440028119066) (lf 48933703852041) (lf 48933703852041)) (lf 140203907735759) (lf 7379517368183718068248))) (node (node (node (lf 221195) (lf 9372062967922403770396) (lf 221195) (lf 221195)) (node (lf 12819226795) (lf 972859988789870600) (lf 12819226795) (lf 12819226795)) (node (lf 941365585509941392) (lf 8191327255104513048646) (lf 941365585509941392) (lf 941365585509941392)) (lf 3293449)) (node (node (lf 12013707411) (lf 102266795671606) (lf 12013707411) (lf 12013707411)) (node (lf 34088820293674) (lf 7305631306099873546252) (lf 34088820293674) (lf 34088820293674)) (lf 14967070875) (lf 3277151)) (node (node (lf 85231410240267290920763402) (lf 116561118134336) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 8338874188302428700867) (lf 8781587009179482718228) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 16711999717) (lf 1116994970222804999)) (node (node (lf 106113677910169) (lf 131955623329876) (lf 106113677910169) (lf 106113677910169)) (node (lf 99739700883462732043010058) (lf 7674728328156437577760) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 16175194321) (lf 9371810764144247308312)))) (node (node (node (node (lf 286739) (lf 136349643374616) (lf 286739) (lf 286739)) (node (lf 55528357404677) (lf 136354743648356) (lf 55528357404677) (lf 55528357404677)) (node (lf 14027432139) (lf 972881979022753828) (lf 14027432139) (lf 14027432139)) (lf 8121147447)) (node (node (lf 7527046280383705464964) (lf 125355869110316) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12550856883) (lf 909834881834975240) (lf 12550856883) (lf 12550856883)) (lf 48384216432660) (lf 3195163)) (node (node (lf 99516339626117) (lf 9150539923744552026166) (lf 99516339626117) (lf 99516339626117)) (node (lf 69823350956087) (lf 5682272796012252938260) (lf 69823350956087) (lf 69823350956087)) (lf 1144036915530023070) (lf 918817895927611416)) (node (node (lf 15944663597068) (lf 8633995070778330677320) (lf 15944663597068) (lf 15944663597068)) (node (lf 7822338331541218279556) (lf 972859988790083606) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 60480320782378) (lf 15436144742))) (node (node (node (lf 1597603) (lf 9150404801462079504412) (lf 1597603) (lf 1597603)) (node (lf 102816082649251) (lf 9372063010803357253738) (lf 102816082649251) (lf 102816082649251)) (node (lf 6375989319) (lf 972886377069330470) (lf 6375989319) (lf 6375989319)) (lf 991320)) (node (node (lf 1433735) (lf 9150422829054728552500) (lf 1433735) (lf 1433735)) (node (lf 65425170161703) (lf 6272559594774731063308) (lf 65425170161703) (lf 65425170161703)) (lf 531476438982475846) (lf 3326247)) (node (node (lf 100615985504407) (lf 7822284280641524072506) (lf 100615985504407) (lf 100615985504407)) (node (lf 7084410014100092207262) (lf 7231844334202947633172) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 15504007363) (lf 1026906486276390940)) (node (node (lf 4228128799) (lf 131954818023496) (lf 4228128799) (lf 4228128799)) (node (lf 1035941177416278150) (lf 6272613645666841002010) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 69826572574823) (lf 9150287705672744402968))) (node (node (node (lf 188423) (lf 116558702215196) (lf 188423) (lf 188423)) (node (lf 1417386) (lf 855765297221763080) (lf 1417386) (lf 1417386)) (node (lf 62127843434569) (lf 999917870841004080) (lf 62127843434569) (lf 62127843434569)) (lf 1148553160883421374)) (node (node (lf 10805715085) (lf 119858847760436) (lf 10805715085) (lf 10805715085)) (node (lf 16711688373) (lf 7453160222693544607756) (lf 16711688373) (lf 16711688373)) (lf 1117012018828214424) (lf 3227975)) (node (node (lf 48930482233353) (lf 139650460008506) (lf 48930482233353) (lf 48930482233353)) (node (lf 5570601027) (lf 7305793440084505690132) (lf 5570601027) (lf 5570601027)) (lf 531485236082262086) (lf 864790088797028363)) (node (node (lf 14966579351) (lf 128656551526476) (lf 14966579351) (lf 14966579351)) (node (lf 119311039013063) (lf 7674737332057157451802) (lf 119311039013063) (lf 119311039013063)) (lf 140203773485231) (lf 9150404799263056248856))) (node (node (node (lf 1269899) (lf 7379517379178834346028) (lf 1269899) (lf 1269899)) (node (lf 62126769446959) (lf 87964151709704) (lf 62126769446959) (lf 62126769446959)) (node (lf 1728595) (lf 8781650096957661364312) (lf 1728595) (lf 1728595)) (lf 3244301)) (node (node (lf 14161207443) (lf 7822284278442500816950) (lf 14161207443) (lf 14161207443)) (node (lf 105015911276715) (lf 972854491231846412) (lf 105015911276715) (lf 105015911276715)) (lf 999919527894007962) (lf 3309935)) (node (node (lf 102814874558611) (lf 9150566950839874437184) (lf 102814874558611) (lf 102814874558611)) (node (lf 46734412128323) (lf 7674539171474529533974) (lf 46734412128323) (lf 46734412128323)) (lf 1974503) (lf 1116998270033264704)) (node (node (lf 864779649745649816) (lf 9150621005030519259220) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 129206375243971) (lf 7969885240535582031904) (lf 129206375243971) (lf 129206375243971)) (lf 974899) (lf 8486403077401597247512)))) (node (node (node (node (lf 1138821) (lf 9371972893730832941080) (lf 1138821) (lf 1138821)) (node (lf 56628540203047) (lf 136355146301546) (lf 56628540203047) (lf 56628540203047)) (node (lf 114912724033677) (lf 972886377069330468) (lf 114912724033677) (lf 114912724033677)) (lf 974951)) (node (node (lf 253963) (lf 9150611975841031946284) (lf 253963) (lf 253963)) (node (lf 12550824083) (lf 972886377069330440) (lf 12550824083) (lf 12550824083)) (lf 14564368533) (lf 3178785)) (node (node (lf 7822122132367603810436) (lf 125356540198966) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 96111964126363120197550110) (lf 7010438369321756573716) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 6913040483) (lf 1116976279532273688)) (node (node (lf 10805813403) (lf 8412670170690432434248) (lf 10805813403) (lf 10805813403)) (node (lf 8412670172896167501956) (lf 7453367393773962166294) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 131407411765419) (lf 16107233392))) (node (node (node (lf 2483101701) (lf 9150422815860589019164) (lf 2483101701) (lf 2483101701)) (node (lf 8633859947400709554314) (lf 720652908340805640) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14027448519) (lf 855777391849898026) (lf 14027448519) (lf 14027448519)) (lf 69826438225983)) (node (node (lf 1695919) (lf 7527172400960118521908) (lf 1695919) (lf 1695919)) (node (lf 12819292311) (lf 7305577262904345001996) (lf 12819292311) (lf 12819292311)) (lf 5973385289) (lf 3260715)) (node (node (lf 819742003801809030) (lf 7822320309438543102010) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 9371806279240076607646) (lf 891794094777729044) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 8634112179769926238370) (lf 1116978478823964700)) (node (node (lf 6375596059) (lf 8634103157169387765832) (lf 6375596059) (lf 6375596059)) (node (lf 48933166964805) (lf 765696601867190298) (lf 48933166964805) (lf 48933166964805)) (lf 110621361578709332299202606) (lf 8412490000317058220056))) (node (node (node (lf 1630343) (lf 128653330300956) (lf 1630343) (lf 1630343)) (node (lf 3288719403) (lf 972858889278226440) (lf 3288719403) (lf 3288719403)) (node (lf 101553901283135817486237712) (lf 7969885257028256448574) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3227907)) (node (node (lf 1204243) (lf 126455917625396) (lf 1204243) (lf 1204243)) (node (lf 1581209) (lf 693631310979350540) (lf 1581209) (lf 1581209)) (lf 52232909840411) (lf 3195211)) (node (node (lf 14563877015) (lf 9150639005135377612858) (lf 14563877015) (lf 14563877015)) (node (lf 13624713411) (lf 8781532965983954173972) (lf 13624713411) (lf 13624713411)) (lf 15504007367) (lf 1116991671687872523)) (node (node (lf 35736342749213) (lf 9150621000632472748108) (lf 35736342749213) (lf 35736342749213)) (node (lf 14564335817) (lf 891800691847512096) (lf 14564335817) (lf 14564335817)) (lf 9372026984762097385646) (lf 102264782405656))) (node (node (node (lf 42333143932933) (lf 7379562415175108132908) (lf 42333143932933) (lf 42333143932933)) (node (lf 11215908654132681342992) (lf 936836688792256520) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 680003) (lf 3211535)) (node (node (lf 29139004465171) (lf 7527172402059630149686) (lf 29139004465171) (lf 29139004465171)) (node (lf 104466155454634) (lf 7305676342096147333132) (lf 104466155454634) (lf 104466155454634)) (lf 1745101) (lf 3219847)) (node (node (lf 120409073868947) (lf 139650862661696) (lf 120409073868947) (lf 120409073868947)) (node (lf 55530505183301) (lf 7969714098252183502870) (lf 55530505183301) (lf 55530505183301)) (lf 16175112393) (lf 13691314252)) (node (node (lf 1335331) (lf 126458467762266) (lf 1335331) (lf 1335331)) (node (lf 8634004080183119200394) (lf 8191291205416773091360) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 64877763379250) (lf 8043699234030272217112)))) (node (node (node (node (lf 1204359) (lf 9150666008041444212760) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 9150621013826612281444) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 108856349163558) (lf 1695823) (lf 1695823)) (lf 16712130743)) (node (node (lf 1187979) (lf 9372062976718496792620) (lf 1187979) (lf 1187979)) (node (lf 3557179412) (lf 972891874627551240) (lf 3557179412) (lf 3557179412)) (lf 6376071239) (lf 3195173)) (node (node (lf 7822230220957885309060) (lf 9150611981338590085174) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 106115691405487) (lf 7969669061156398088212) (lf 106115691405487) (lf 106115691405487)) (lf 7181492323) (lf 810733704162213916)) (node (node (lf 88521223348365) (lf 9150539933640156676168) (lf 88521223348365) (lf 88521223348365)) (node (lf 56630151028807) (lf 7674737329858134196246) (lf 56630151028807) (lf 56630151028807)) (lf 130857655943338) (lf 16644137080))) (node (node (node (lf 2483200005) (lf 9371810766343270563868) (lf 2483200005) (lf 2483200005)) (node (lf 26941055131685) (lf 882782497342062600) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966972619) (lf 891817184522125360) (lf 14966972619) (lf 14966972619)) (lf 69826371108926)) (node (node (lf 2214731789) (lf 8486403092794760036404) (lf 2214731789) (lf 2214731789)) (node (lf 1581239) (lf 8191020978444014092300) (lf 1581239) (lf 1581239)) (lf 5973286937) (lf 3244337)) (node (node (lf 13745439023113) (lf 8486403096093294919738) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362584112) (lf 936830091722539028) (lf 4362584112) (lf 4362584112)) (lf 55531914428452) (lf 900814488306286599)) (node (node (lf 10805829787) (lf 9371981927318366765128) (lf 10805829787) (lf 10805829787)) (node (lf 48933166964745) (lf 891797393312628762) (lf 48933166964745) (lf 48933166964745)) (lf 132507192090831) (lf 98966247473176))) (node (node (node (lf 79791760533807327459983364) (lf 9150611967044938924060) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 4228243499) (lf 855766396733407240) (lf 4228243499) (lf 4228243499)) (node (lf 132505178595533) (lf 7969885260326791331908) (lf 132505178595533) (lf 132505178595533)) (lf 3178761)) (node (node (lf 5570207763) (lf 139650057355316) (lf 5570207763) (lf 5570207763)) (node (lf 1116998272919437464) (lf 7305604284502109274124) (lf 1116998272919437464) (lf 1116998272919437464)) (lf 51683154018330) (lf 3342667)) (node (node (lf 972865490711134356) (lf 8486403099391829803072) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 14161600707) (lf 8781541973183208931348) (lf 14161600707) (lf 14161600707)) (lf 131407143526599) (lf 12214919222)) (node (node (lf 10625473221738958618640) (lf 119860995244116) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 50032947060803) (lf 972865486348222496) (lf 50032947060803) (lf 50032947060803)) (lf 7584202832) (lf 105563317338136))) (node (node (node (lf 81000834017446539126980612) (lf 8486403088396713525292) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3691421747) (lf 118753161674760) (lf 3691421747) (lf 3691421747)) (lf 981901281160872082) (lf 3326223)) (node (node (lf 46732801155093) (lf 8486403093894271664182) (lf 46732801155093) (lf 46732801155093)) (node (lf 855786745484361882) (lf 972854491231944716) (lf 855786745484361882) (lf 855786745484361882)) (lf 1826911) (lf 112159246352395)) (node (node (lf 8043618172539877081226) (lf 9150639008433912496192) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 117111478853827) (lf 972859988789985302) (lf 117111478853827) (lf 117111478853827)) (lf 2040049) (lf 1117009264881107028)) (node (node (lf 12013887651) (lf 139652607492186) (lf 12013887651) (lf 12013887651)) (node (lf 44535388921925) (lf 108856349081636) (lf 44535388921925) (lf 44535388921925)) (lf 1859795) (lf 9150539907251877609496))))))
set_option maxRecDepth 524288 in
private def p21854 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x35561a281f29aa709ac3234d51867207ca6a7c1cd01c7038c0984d4d8dc21152346c6450a2119c6322826b0669077607081ab0cde19ac33886870d1a1a74095816703ba0a9c6a5c2e106720cba6a4ccf700b9198e01a866300b90d6e1ad83590c09351e13f829c823713e408d4d2584b23356060803d048a3352691c0d308cd347622884069a3311cc1ba84869a270f4c1d74ced82863372671c18103dd33560328cec9993014466446a580a21a9264dc2591935194e02986528def06b4671469384be1a4a37ac25b19a91bce0358d1c8de306b468946ef8846348a376c0651a490186026806080bb013402e405f809a017a0b3c06702cd0866028821880ff019403f422580d208920b4c06702d105ae033816a874f014c1d3407b80ca01ea1f4c06b07d10876028821c8257013c09543e780d60f9a1f5c06b07d501f6032807c844f01a411343ed80d60fb232bc6f30cad1a8637986a08d071bcc34146e98dea3462328c6f50ca11b5637a86d48d971b2c37846e58d961b92373c6e90ddd1a8e37486a28d3f1bb4373469d8dda1a7232ac6f70ca9196e37b869e8027196c00946598cb2004a32bc6570025195632a80128ca319440094d4585c606d412f831699f301340d580c5029200d40c18cf8998f01446634cdd81c2013c66e4d3d835634f2654c071195111b6038846c9a87034c64443f580e60fd2048c06d0121023e036808e87ef01cc1fb423b80e208ea11ac071046908de0388236847301c411c43ab80ae0eaa098c055026104e602a8138811b01b4046408b80da022a099c055026531f60378c7c82f701bc0bd417980de05e20bec06f02f90eb602b83ac875f015c1d74c9586ba32526a0c26b19fd34e630c85f682a3054469c4d3f80aa07040a9813099f333e402e4d3d80ce036c0c181669a7714cc0184d3981c604d602a813499d30314674469b838204de02a81368d2701a40da82e30d26059a331c6630de61a6c0ef4d3580ce34d269bc5e708d50ec602b83b09a6b05ac349c693044d34ce31984d09a1f07142884c878b7a1932349cd0f0d251b2637486c88d5b321c35646df8d961b7a346c6f50d1934c603280c1048a00f403d4d0d802634343564d2f838202e2359c6b3044d34b613485d88cf7184c31d44d989b217da10dc0510435027633d809c9a5711d46414833887202e2414c829061e20ca366c6cd0cbd326e0268c9a9a3b0d4468e46a58d4a0272663c25d198d1b5e37b86d687f301cc1fc4675809a027433a86f50cbe01840028cc887f701cc1fd4d29855a000a693c61b0bed3496019807e993709ec64d8cc69a43108402683511a41348e0268d21877a0e9a33fc67f0139347e04e86750dea197c0304d1d8b120fb268dc2e50bed346633a809c894b12942fb4cc99992086a339c6730d5934560268d149a2f33dc35f4063809a018a68ac03700b9344e0a180c304b2000a66ac33b04f5000e02680030dd21ab410c800f000a3352001c04d0cce1a2c00146a58d4a0872363c6ed0d8d3366009809d19b2195235cc6e90d71344602a81cf02651b4e36586d2990f1ba434a46778cee027222dc09d08b6321c33a4cf999f20772111c0690445343e37686b68ce71ba43394d0d8dd2196a685c4731a13131c244467d8cfa0272683c281053d3416143831505d1340e14082e89a0311cc2fb4cff887602e265fc0a3015232fa67ec281053933ee11286b3813a336435946b18dea1ac2354c6f30d5133e634d8cf78de6198a674c05119d133d60a181dc99df034c0f94ce9806a0172336c6f70cd9330e661827899cb1bdc35946a599d21aa232ec05119dd194e35286ad0ca6197432f86d119c919e633c809c99cb339403046cf8de61b3a679c1cd19e3015415b813699df07f410d400380ba000c0954ced80f609dc33686f70d7933ae03984350171339e673809c8d0f1bcc3434ce98de619e2673c67b0d1204aa361c65d0d85339600383a68d0b1bd43424ce3809e00dc061814319c30174660c09d1982197a66fc6ed0d25334666886a499bb06cc0954cdb8dea1a92347c6f70d1d1b3637a86cc99b31bdc33b4cd7813a19d4329869703bd3356095805d19a71a14668c6f50cbd333e34c86818dee1a02649c0731925333632e86ac999714642c54cc98d5a027432e867c998f07f410c4cc584ee330e04e86bb19831bd433a4cbf808a022a65ec0a3014a0cda65dc6110c7505fe037817e866718243154331866602cc1984cb98b86192265bc60b0c5132d60b1818a996711c42444cb18c2a18f2657c127056532b630e864899570be417d8295046d32a61008269046d11b6133823488cb1194053846c994f185418782b0994b12dc238848699470064016838e99432c1c1228c46993f0c8c17c4c8586ba321264ec073087a0d741fd4c9b8d4a1bd435d4c99814e02d40f643a980ae0ea2344c6ed0d11155e2ab855d0c09325e05580b10061325602b843d0751324e21f83fa992318cc0ae84d2991f111c05c4c8d81d211fa645c1c50a1507d605080ad03e107be0fa80a303dd322621c846a990f1bd43704c8580e610f41fa450d838a07b2284c50d016a1422641c3e109b532061f0858e98ff0f84270462d8c1a13043164c7d81e605ea63dc60f0c5911f623d847d006131e613985e498ef0a1c18182e698eb11d426d4c7384e6091a638c45113a1) (ReplayFast.packedGroup 6 0x2a021cfc2dd0c660b6405880ad0142015c02a81f30b0615c42bf846b18022a7c5d38c3118ca30645fa8c4d02861dcc12c86f90e2a0e7c37b4bd596fe29fc0a18bd498031c4c25f877294d3015c02a8aa314d2128c54c4bfd8c2216bc31c4baf816202842798466975b13dc2334b8b85b207ca5c4c30f19612dc60a1814916392dae27c84fb071d2da619183469657185c6e84b238162028469b4b2184b23322329c65304352c4e2ff860304052c3e14782f895f707e457ac26304351b8e6ac86e295e300740118029005e11f424e4aed992e0eaa572c44507552b762098adb86ae0fd256cc6230c911b761f485b50dce1b7256ac4d702d50d961b2860495a3058c26e45c38b862b2e31086468f3f0de43cac5190a751d961bb853a8ec7145c29d475d80f210323acc28d02160a923a6c5a70a3e162a3a1c30f06811d0602380908e773344030473981fa387a398c6190a3e17da397c62119711ca63948ad107fe2b2a394c40108062e62393c35119b11c8e3068dac8e3f0dec29d470586f6121a08dc50b0c99027e709809f0e3e094439d82d705961c1427c811a8e0b1ce438282870e821c6e07f829e823713c43a182cb0e720b5c382806f0e36046c07d8163024e2c3a38fc2d90f3e1d64388c60f0c551c2e13f80aa8e0709fc14f411b804a005c16b82cb0229027e04f8764815703ec14f409f9c260b5c165809f01561d3438587111a0d02ae16b82cb02360d14055806d00e21c0c38f8723048a2b1c1568af08e472e141568c1c8e3f01b40388c37048a2bd2381c2d70596046c1a280ab00e21c9a055c06d01560b8c1efcae515b102ae56d8ad4813f0b5c054809f03da009416b801705960454709807300e20f7c391871f0e061d7405582210e6235dc3978707841a33f2055c703004a005c08a80710156049c58940ab8e0602ac054807300e21c1c27887290ec6049c5b84763827a2e2426b850b17151d76039807100de1d746bb873104422dac591813d175d1d7638f806f0e5e08345908bad027a2da21efc2d90f3e0b5c1658025002e04543ae822100e601c43ca85a10a5a1d8c31543dd87ba0f7c66c4ad795862b5c1568adc8ec7183c305876295cb090c11f8afa95b701b40378243047e2b6a56ccaed0482301a3aec07115b21d740c2818716551d7656c806d00e22abc0c18ae48ea70f842c5472798022de41568bfc8e2303fc27c875c8e0f1c9c3a9870702061c423a9c0fd01f61d4a393c7030e3e03fc3934caf8c3632ba70fc471097612225dcc103053d2ede28c822107c2164208dc06d004a005c037811b034d2b56036807100de2b545db82411771387627f84dc8aab15543024e1b8892177a56cc06d00e201bc56c8baf03122c8a128c07100da094270cc5190a79385e30782b29c2b0a1c14f4e13804a02a409c4ae18312060c5704e1188e61222707c18715d5383611082e683ff07fc10086048ca301440fc86509c1701ac21586e89c1309840de86789c0f03040648a369c0b07e41094e0383920bcc0bc4e01888a0eba6ffc345187d37f623984dc9bf7146429f4df988020ffc55a4df784e60cfa6facabd028e2a926f9c13f029a2e3a6f8c0d3019e2aea6f7c23f044537b61e383c3173503860d980e102cd37ae2398c829a9335243374de980e2099c05c4de781b203845534de58482378e0fe82229bc307ec12182229bbf1894302422584ae07ec11f82249bbb071c07581389b9710f46e54ddb83920bcc133832e9bb30bcc2364dd78b1a3756180821f05ed374e18e828f05ed374628b85f6823f145c29e4119823e006408c4dcf8b5218ea6e6c2670669372e1ae83aa872f11c4246438d871a00741cb4dc981a2023a6e3c04708260d5c1c74dc58c02150a6e1c3690815370614482fc89c7140c2714daf80ca01a46d74dbf85120a926dec27f061e0aca6ddc22d05f936e62d4858e9b6f149c2cd4db58c1218a26d9c52b0a5200c26d8c111054936be1398248831f040c0c74dad897218a26d5c22d0b3936a630686289b4f08b417b42ed85020bb26d2c6070c51368e28c85909b4311cc27046d180a21b443678ccd0cf2002c10d4d9f80da033c05c4d9d86aa0f2c1d44d9b808e023218dc2e306351b361d386cd00c120ce0e280d310653666296859a98fb096c19d867d0d920c5a622cc7d18960f146224c7d87720efc62344eb89d631f26cbc2c502710ba60dc82ad02550aae12e81fd19d2197c66d86b1198e089c15582ad05d134ee29a8d3a8ac31354285455f8abe15843024d958c6a14421afc36106be1812359c06904be0b8c3594cd199a2086a6c9c419034602326b6c0451ad936461ad838e9b1f055c6884d8d83f234546c5ccd10431362602a81cd0171361e2e686469b0b16f42cf4d5d84ba07f403480510cf219f435486b91ab934be02a8d2e9b07145c29f4d8185c606d40b34d7f851e0bf26bec3210171323e0e88c8e9a83073402a8d408d33077c03e866d0d31358e2238d629af7110c1d84c8f84d6323a6bcc443075d35de29385a09ac719146b14d75886e35aa6b9c153026d35c621b83a89adf0a041734d6d81a2069420c808c9ad70d541d44d69805e0e426b3c28705d1359631984ce9ac709ac2eb4d539aa60cba6b0c3550761357e0fe8cdb0d62357610c8227054e0b841974d5b824e08626acccf700c1355e22283550755)) (q (ReplayFast.packedGroup 6 0x10845e18ce904b2330205fc0bf035a015402b81ab16da0ecc05880a11c42119a05fc15b02b205240618035076602c405680a100ae007c233846b07fa068434c84f709f613cc20a817b15be1c9405f83790af21cb205fc0af015a015c02a8b05172a2f2405f80d903ba19bc628868705d11a6605880a10766106423341a1816202841d9846702b6015c0ac81a108322bca0d0c0b10142119c1fe8149018600d40d040bf831202fa341c06903fa195205fc0bf00f912ae27d846685ab041c34186908343062434c415b82b2056c16e805700aa298c59c81a1095618a43cd41a180ae2ce454c415b80ae015453183b3015a02846008a9709a2056c5c58a7282b704f438941598766015c0ac81a105aa1c040ad8a528e030ecc02a815b0e0129265388a77076a29ca207c3b514c90b5620781a107660b5402b8a4902b62cc2524c15d1a650b5658e83b305aa00e420781a102b206c406180b10142119c02b80550096056c58d814314922c8c5af843300ba197c70586e916b2019459d4b1d85aa0f0c20781a10766015c5ad815b82b62c72378c2ad0de12cde32f805c8933091403f42d5881e0b540d083b300ae18cc6688b4e881f0ecc0d082d507720ef42078499163b18cc24b84ce8eef0a9c35244998766068416a83b9077a056c207c40f16a50b560d083b305aa12640ad8d6485ab1ddc16a83b306d2056402a84a9148e103c58e477782b20b5402a83bd0e0312a452342d58342056402b82d50eee2d6c02b8a531492109402a8b1b167a2cc438086f7166d2cf631983b302ba1342540c1f90431292602b8b3d04b22d123bbc1a10766008c00a87768eff088463b449f8b5e0b6e1878cba85ab0ecc0fac0b10142105423341a1893e0ecc05880a100aa119c20a84f709f6068416a8c010efe057c16d81f485ab015c52b8b5d07722d520d0c3b3093e02c40508467175e292420c84fb09ee10541fe815900aa007c00a81a116ae047409d82d50efe2a042548a6707722e6a540c057152e2fbc5858bd101862d9a24fc1590766015c011801f002a2a040d0849f175a2ec463283c3186e317c389849b071e13ec5a04bb180ae01541e384a1173d127e24f805517620ef42548ba6834302b405081a09503015c5408be716ba0f1c5ad4be7877e0ef45b14a8180ae2a045294bb180aa12a45334bad80ae015454b84a114c52dc60fe8cc896cb0834150465d84ba19725a5ce2508d11dfe25e84b70efd1bb6062805717fe2bcc01b82451a921bb25a3c1b91a512c9632d86bc94d711a401180151c492966354821a94872a6c2018a428f1f12d46d4478b97ca0ef45f3477789320e3c0ad8b5682b305641cf83b319a21e3a0acc159073e1e6c3bb877b877e36a23bbc159073e1e6c02a8b3914ce12b6256862882b30e7c3cd83b30162028402b81590eee1dec2618dad152e317c1e1837918ca2d1c3c547778eee1e5e25a839f16491dde02b877716722a5a3bbc159076602c405080571672317c1e18bad18c90566380878f015a015c02a8a5908921ddc24c871516722a5c6338ba1018e2cfc625825902b22fbc61b81ad0de21bdc3898d29054e109c16b8c570ce231a20acc0ad0142015c0ac81ed03e606040cf83391a4a2c2a3bbc449073e1e6c3bb87010766015c02a8023002a1dec1c984c314d61c5454b8ba1167e15e43cb8c4b089e096437b8bef02b22d5a5a3c57908d529663c7839f0f361ddc20a8a5896730e7c25e879a94b31e6c1d980571ab229623bbc3b3016202842338023002a0e3c24c839116721dda38ac057185e1c546164b3f982e0f1c60a4b3980ae15e43cb845114b312f4632478f94b2015c529878f16b60f1c5ae8633164b36a43cd478f876602c4050839f0f3611ac2b7878f097a0e7c65b879a94b329641dc83bd0766103c5b283bf077a02b40508055163a2cfc5b18b250e26050c59981f3068a0afc5a582ad0ebd2c9659c82d7164a2d1a5b3c185176129661d98a59073e30042688a569503295c1dd8a5494b301545238a59149605742518a5694b301540ea815f14b20ecc05880ad073e2a025abc01f002a13ec08b4b4384c234a25a0c2d102392cee2088ab6964b2cfc12c80c503f2015458e80ad0dba2ccc5b881ad0de2345469482a70cbe2d2c66d86710436152c5b346dd815a028467e440f816202842338b23082a2d5c5a180c50dba103c5a846dd9676152c131843100aa2c6405880a108ce0ff423585db015e02b4025801f004201ac1a886dd0b0e16245a08237047a330c5d781b309f605ec5924bb18066352403e4adf95be2ec40c38ae695bf06240c18ade834305640d081ec9c4b15e41c84e2380ae01545ba813f166138862798a4895332a641d9839f016202b454b8a819502132a709c1f9164136b61d9839f099535660ad849909a533f60ae81f299a3056c2684a6b8766132a524c0ad003e13ec0bd4a3788e6121a51aca35149628cc0c28a48946b28d451b818714d528d60c48183146932e61068540873f18cc1cf46cd802200143664cb184fe1cc2245c37908e2122a64bc3c31729294652983b514a12a06278850a8ee703fc247439f85ba2a041cf877305b20b1c05680a103e601543898c3714ce049c3af4c3780ae01541de8ba102862fba3b9c5830ee530760938b76980f345432f82170dd12a0616e858318011c5602b83bb078e) (q (ReplayFast.packedGroup 6 0x18aa010c27f0bed00562a58af4801f02c405080550766056400780150f2e022c1df803507720ef45c18b9b174e00845698b8f017a119c59183fd1756152c5bf84990ce62bea045c0551672299a03fc6a70431005600a800f0c6612d4256879a80b713b40bd404b854e376a011c18903062b8a00ac015073e1e6a00ac0150ef6003a00ac00f09460054011815901ea01540af87128047003c01180bf02b2036400a8a9f0846016c05880af015a028402581f1030201fc04c8a8901160374153832f05c204a404e8cdf095229a40708c8b02e629b2094c12901bb003c0118a9f02b2036400a842300b602b405081f3058a1d7a05fca8304b22a1a04cc0ad0142016c0f8807f1506012c13082ad0372339c045c0cd150d01fe0328067148a0654536405b9506012c1a28a871512096406682ad0372339c37c82c10df5008e5418159076602c4050846701320d145448023055a0b0416681e909ee1d6c39081030e9500560078159076604ec09e8a79002a2a4c1da8a9f004702c405680a1034100560ac813d14f204ec1d980ad0142008c00a8b6b03d9008605880a1082e29aa007c08b02b605641d980b10142015c02a8023002a02fc00780211be6312c1e38c491696015c02d8afd017a00d41fe807f0cc2017203fc0bd00ae01545c68c1f006a007c336807d00fe06040c38c091786090c0ee8c391b1a380c1568c3e8043003c1d980bf011605640ad803501ba04fc06c802100b61c5467486610d02106c0508023002a02341c781810555008606e813f018a00d41d9805703ea1c54674865f0cc21a14336865b167e008458483c7161500860fc8023002a008412283fd042a14e41c8402180ae008403e807f030e126411e824106a62eec6ec8c0281bb031401a8057076601545d083c7029a2e7c02e86610cce19b4361805b159a05a41fe80dd00fd05a602a80571702096405880a108d2176c13c80dd848a2df202dc0a1002a364a007c3b3017e05640ad808b00ae01540ae81e30c66003c09f805b173e2e345be83c917220b7c566816901ba065406d8b6c85bf015402b813f1702057401a80a100960194122807b030203ec2868e0517461a842128e0880f709140fc825919aa01ec19c866f0d421aa4702821905360a9c16f40dd80aa015c5c082590766078c5cf815d0142012c00a8169032a03745b6869519be019c0da86c3013a113c2108279173a08f4209808e82d302b405081ec81bb015402b8b8104b202c4057804b004206040ca8b6d00ce06d46c0816902ce2e1c26a82e115ba08d45ce823d0842331419c86dc80f7091403d400f82b605640458057017e18cc0ae84b5006a015406e80c700ba197c34283e3001e2e3406c82e91bfe1b721f1c057006a307c02a80571702031c0ae86f90096017432f83c91842096c0dc86e90896108438786ed082630aa1e4c3450db9003e063871703aa0964674865f0d0a336c63d800e86a7015c02a8b7d181a0364174400f80ae01543848d8d04320afc5be800f0e1a0ba41a040dd817e12d41b483c8817f056c02b81590116037405f863302ba0d4c09f878f0e2d0dae139834286a7015c02a8c97173d037604c834501b9078e05880ad014205740d0c4ab03d9037602b83b3016202b4050805508ce13ec27b81ed192204ec62280c503420f145ca8c2701ba31420d0c0c500ae01545d08c2f18ae037612c8b4681330ecc05880a10132119a05fc0bf078e0f1462e40bf98be0f0c6324099815a028427d81f08117015c04c8bdd02b2015c02a809916ea03645eb80f502b6388c056801f19d2096432f86b10d0a0ba45f080bf0302022c5738adf1c0605e45ed82e11bc9022e0ac815b0132015c05f818100aa2dd406c80f51c462f5c674865f0d0a0ba433386c304b203140508015011608f41a08276817f015c02a8b7501b203d47118bd719d2197c33086810cda031401a83b3020e120405f8bed01ba2f941ba836b00fa2b9c5e9865100d61bfc2088bea81bb015c0118015071e0ff420b807d15cd02fe02b80c50766008c00a844907861e2c1c783fd00fa106c573409982b2056c01a83b300ae01540618149017e06841a98099013606b40d78b81173e2e341e183c719d22e545d0865f0cc21994334863319b61a0432d869d0dca078c1f18481020e003c06e82191c2e1e6a1f1c05500ae2e040118015071e0e4c5be83fd0a7207e422c827304290d4e0ad81590292030c33142ab8902041a0d0c0bf02b605640a480c30142015c02a8015030206240c181a1173e2c245e781ad011608f400f80ad02f20b8402a8057173e30b462481dd19d234a432f8c550d62380c6f18c3c834305640c4818102b605240618057014201540258015078606841558b81159a2e54046808b082608f45ce8b8d03ba01ac2108ce90cbe199c37486c303ae09da155c01f030202b40ac815b078606840bc818900ae028400a82ab15e6309c046808b0826307c615806b0842093c1798bff1842096c37b42ab835a056406c8181003e056c1e181a1030606240a480c3006a015c025869915fa07746748d290cbe19845808e0315ee01a415586830dd211dc1f1852106a51a66056801f02f6028400a84f30119077602b801f04b2098412e8c3f1c0630e20d0c18303020524061805701420154025801515be2efc5b68bc9011a06b42098bcd00d6) (ReplayFast.packedGroup 6 0xee2be803a89c70cfc1808bd302c20b3201dc4fb0af600ec14484f90aca27944f589df13920f84117816109c515962bd8a150e26159450b89cf135a1bfc68c471393421c4c4fe4a15978628722b2c4f90af600ec1448a150aca1c4c4e845658e260f845b58565167d28564c4822f02c22f4a2f8c2730bc5137e1f08c7f09be17c427f8ade91f316a438b48d385fa373417c48a78b4e2d2a452c3290591228e2bd87708eeb0c8c5c3477189ea00ea38ac43f07ed08be11782fc8b8f265444389c912ce279c2288273175915962b28a1a807715f401d42c1912211cc5ac8b4f02c205b40b785c7043e368426e82c1142a13fc4b982730e2a09242d2852b8802178a082cd47007e09fc0108523190617dc63f81b70a42036c5f2403b89f600ec27c8bb1020a232446188cd1a32234a082c03b09f613e42958bb1020a1dc463d88a68ee31dc468c8c7b11411dc663d88a28817136c5ce84e0820b00ec27c852b176231ec452403b8a5613ec170818109f200ec205810513a226c45dd89fd142e2efc1ba8c8316ea13fc2e1410597c2130c37f8baf1312268443e87710eea0f8413f860f08e6368414f829d190617dc06d8105040a06dc2908be4881713e4205479d8e2223e2205cb3b13d100ee27c8bcf03020b845b6891b13a226c450e879d0f322eec4fe8a1717ae09fc1ba8615190617dc1f0840b176a06dc2918521007603e45f2c16719be19625b6cbc317c2130c37f898913420f845b68acd135e15944d54be198f6242447d8d1912252f3e4f4833313d514ae27d8bcf09f214ac5ac8bdd82c22f5e4e88bbb13fa31fc50b452b89f22f5c4f4422f9682006c017822f071e14aa5edc37519492f5e4e889b113fa285c1f08375167e15945ba4bd388e631fa5e8c01b005e0e3a160c62305812f3e27c8bcd975618ba2e3c3290f2e2b642e3850a89570f842554bc98a4a377a5e1c9b313fe2f0c2618a369787274c1ba89b287030e042a14bbf9236284c5dd8cb1142d2eee4fe847313d12ed624689e89763237445d84c311952ebe48684c311f52c862a58b2097572ebc25c8baa975f27a425e8994975b17944f34bab896e26c25afc629124b1824307860b124902a630e8323170232b4223850b01522d7a5cec16117392e8e28f85a70b192e7627f89c2972301bc03882fa971b111c64541df96b205bc0ef4b8b898212f43f541df96b2077c0b6813296eb2dd44fe4295852a0a5c0184b8785f60be403885fd170d270e4e18b8096bf072c5af4b87864632ac17d82690c91077e14783290c460aea083c107199e077a5c0c3230c952df64898c7f12112dd650d89d113620f8468e431d8a3e16cc6eb8cba85830c7414782bb058204ca1f1c50307c52db62d483e1190217ac2c5821f060217c417d816118fd2dae1f08db9043e0bdc18085ea96cf16bc2ef4b5f816607446554b5b8a0618e237ac4750de90b2630f828f05f205b40b782c88cf716a433d45eb8b52162c2f5863a96b30a3c19482f896af087c5a7c28f06520bda5a5c2730bc12d1e12282a085930aec1648132968b14c43024b4185fa0be41338236967f28745668a12967b0c3c19f452b8a5608da59dc71112192ce619a82f696470a3c17f4b1d8bee09fc4844b058a320084438498f86f60de44c7452b8a56150a580c161043e0bf257ec6110c712bee13e82f695ef0dec2464af5846e0bda579c6a10b152b9e106868495c718743234adf8c3a191c2d2858a95bb08346a34ad5841a2d9431784851bf507a61bd8da30816090c0f4436586c60d92566c51f0b66162a54cc28f063a0be2125c079049529ce03c840a94db146438f4a6b8e06246a534c161031d2996068808c94a70c0419f46e5886a1b924e1c5fd193d26fe03a82548f2f0ca4311864a8ce719cc246439782060e5a3c7c37b072d1c1623887048f170d5c2a144138826192a3bdc27f0ebf11d42fb475b83b2201a3a5c6130a0618f2396c58109a11c9605a83348e4317ac2c8446188c202e238bc615061e18ea38ac3290c46193a389c4c31b691c3e0b182ec8e1b040c6834701888209a438044ab89561642384c6210ac51c0611d802f07f51bfe26189ac8df717d424446f986d2123237ac50309b51bce13f8d388ddb140c5c446e5888217a236ec37919491b361e883a88d67040c38143898712150a350c5f3053d1a66432810313e11a562d78cba8d0b040c15046838c3a192a340c581055507c60df81f08ce717d414f4671836a1aca337c3770ec50c6e12f831a8cd3031464d4499807a1262331c1b715a9198601b8e0489c711d4271465381921bd2328c4290de504a62108128817f072c05f405b8396016a2e9c0c51c0d17460e886708a1f0a2417b44eb839613aa286c595195112b62a581f4895717c4270447780ce01a41764459888e09a405c444b8a3e164220bc4431b39104e2fe82f68823083412543e781fe387a1f1c6130c710f260a18b4286a703140fa42df99a6017a166c28905f10aae22082690b2e17520fac6cd0ca507a61bd8dfa8047008c7078bb483bb140c69541a1834226fc2d389c2834316bc2d489ba82d327bc1bd89d682b707e4130821882b314c40184129869a0ffc1f340e185fa0cda06ec55b15c902fe21f84ed0a1d02c629983ef0b3502be2e880b70ba502b6116824e8143196c3534099897613044f4408b8c16)))) (q (q (ReplayFast.packedGroup 6 0x2ebe14085f6975b0e7c315879a973b1be45ccc21f049d1c060468254893307e4686815a863706d418d40c18b2e1c0205ec0c1093101ee05e807a972b014460343dd80d60f725c3c04f19cd2df60d78c7c84bb09746af4b75878600e402f4b6d8d56199402e800504352d1e5a3834296d701246518116967f01241c74b3b87fe2fd258ec0d319fd02ae14080aa960b03f42444b01861222b257fc149027a29723e1c3090f852be65d7891a923324644c14acd87c22b32577c23f067d2b7e2dd859c942301cc5084ad583a20be2530ca6118762bfc1218c0a94c3298411f824515f12986577824118090b0605182c094a7071c0994a09946e282250cc1c701d604c2508c357006128365068b3514ae050c58f4a0d93f2299c0a48b7693f304f409f8a7893d72fa45498c4716aa33e45e5436386c60fd24efc50313f914be051852e93a709ac2ec42218442227a497c6151b7924664ad8303125523be1848340916722cc5a640e981d223ba110ca2f0442256a48bc5a10b8208d2484c109006123c6145828d00610a4e14882930061119e21c846691df24cc18a88f491c31d64152828b0061237e4ba88d992ce130c4ae48b391662e4a467c30905cd1f6e18187da916704fc54448018a062002454c6270c092296497831511dd03a6187830911d5039e07380e90c0907ce05380b503e522560fe8670912311442f2478b89ea13ec11685270b421674220878b07e90c7e18f8d7c911f27c425d881e911712ec3f247b3897213043d944bd897212f44cd4871897212f44c9486b904213144e34789911212ec3dd477b973229841de8b948e63029405183348cd70d541d642c386f60b0a304c89d041a23822bbcca1182515b644f89831bee28c2297c0a70a250b3e1878df685870de44c841df86f60de44c340a98b4e0b0a01dc4f90cd6077c01d80a9141e12e44f041e98a3e16320efc1df04fa0a240f488d90aee22420f4c4f90a5e1cc40f481df051e13d4167888710e2222c307847316090b3e1678ade8a5f07a428c81df051e0a2413e88a91196183c27a8d01119d0566297815883bf13e40ef81e90e4627920efc56d03be07a427a87310ef612e444389df0a0618223bdc9eb15aa2252398c62f03d115b627c856c8e4305cc17c456d8e62232c2b684b90e411cc6168856d0e4212e426087fc8e431c846da856c8e4313e4335856d03be27ac46f84c705a22042304c609041a18f418082f9053a05842fa84dc8cd736a42b6c4f903d115961ed84da83d302a401d8a0f0152159427a84fb03d1159605489e883bf077c01d85650e4627822b2c1df015200ec50744df87d21b5433542c39c32178411f86f883bf0b0c054847f0e4602a450b88dd09be077c48d44df88e21464451447f859227a2167c20d1bf6121415041df858a077a164c60d0c550b0e27a80a9058613ec39181e9942e27f444981e913a10b0e27a828913ca277c23a84fb0aca2722082c37b06f22622054c0a9007611fc27a80a9007604141618917141a27d423984df059e0416054803b020a13d416489f4820b02a401d8917020a11fe27c89e0820b02a401d84fb139a223c4b88a0d0f1a1e240c082e109ea27d41f0847f08e60b4c46a827f1a8e0a7c11f872102090b26054803b114a0b24508447f88e611fc26fc8d504fe1cc42b88a0a88ff0cfc180830f059a28440b08e1d0d0502a6054889105a6236410684f513f2351c48c88a514320b2616483010e950bc62628a36815313d417882c3015213ec26f877b08fe146430984750a06320c58e88c688ff146446789130c2609fc27c847f0bed137e16782f088ff11c44ef42f189ea0bc427d847f051e0b24180886b063a1d2c26f856d13ed21ae4ff89d308ea15961f0886a88ff0b4c17884f50a3215943bd847f11161bb4438447f89ea0b4c27d851905e215943bd88b3041a11fc6a381dd121122ce46786ed11511dee3bd889490d713845808da28ef7247456e88de8acb25dc4b688b311e2184c3bd44df93f619ec4ff447f919e2b7448942f189ea1464452847f02c205b452982f109f613e42b282d310d6137c1068d47053a17d45be44df919e137c4634a538d06171c285486b967e21aa2b2c9df0aca272223fc4f9114a187427a851908fe09f41448a5316760a741068b3f911621c423988a29677221c56fcadd1219294e46788a9119611cc69349cf88ea228e13f8d2683d30f840f447b581fe1bee37d829e8ee313742fa829c8e27083429ec29d0be614f237cc5190b19171e65684470d05118621f850a88bb11742304577841a0a722bac0ff0e0515961f08da31602137a23fcb4105fa00ac017847f03fd138e25b84bb0fd500ee27a84fb0075043623982a50a8603d437c403b821a1dc42ba803a858302d4233410d807613e4144810d03360a92117c3010a1d04362bb822e8077228c165871309f200ec08689f913ca273c2b2860f05822462086c4f9021a15f42e3410d8e26043415e82d1122620042638c7a821b1c4c1448473021a0a9416880f51a121fe2086c713021a0a2415282d101ea294c2718d0b0f69294e68587de89c709cc271410d85120a9407a810d1a1620323bac0b704d2046a389c03b09f21c4c3ba82cf17b91c4e27c82d30e252856223850a8e27286c449897504e62f5c0b08a5305991bfe31086488acb18a426382d11015) (q (ReplayFast.packedGroup 6 0x135426b8ab904722b6c01c8ab483a3099455d8423155a06a466e8aa9019612a455f81d103962acc5538de704c20ab40338b87028628ca66ec1c506bb12a455f434b885e0d2c55b426594662ab402881a904ca2acc0e181cd039207446888aa9154a2a9c55f80c300ce0d7466e8ab7069635d45588ab504b200e4670434b886610ac560834b157133761328ab303a22afc0e68b6d89522a921aec3d109522ada132c26515610d2e1ae80dc84cb099466e8aa503822aa406181a9067607841328cdd154a070455480c3038e2a9c03381cf157e2ab4130805103521a5c34e86e916da10bc2a28d09156d099666e8aa503822aa406181c7154e019c0e78abf155a09842248051035204ec132834b0c66342c55b842f0dd21aec5588d178bbe194a66ec0b501463374132834b15820f5c69b4cdd955a0ab41308d1719ba2aa40618d199b1a2aaa68bc68b199a2ab41568d1382b62aaa669ccd300c534460e181cd1552050c5524d0d86962ab402881a919c2019c55381c7039234320ffc1ff04750f2655681a9039e07440e28aa507922aca686c97b15650f261e48aa89a1310ac680c6d1157133fe0628a3299f3367455b4cdd838206fc5528cdd154d339e0e181cd03922aa46738aa484cb09941a5cabd1bea053c0e08aa884cb33fc0268265155207040df81c503862a945538abf156633e46748d0084cb2ab405a813b19fe050c55286331a162adc06181a9009a07345598265038e2a9c03386790d9e342426883b307aa0d2c1d34d0b87a61342684c5450a96344c55b4d0184ca18dc03381a9016a19fc36584a90b6e2adc2a28d1299ff10cc67e8abf039e37d267ec431084e10b455b8abb15720f3c64a4cf9816a028c2ed8ab10bba2aec67ac3d708d533a60628ab099cf33b45534cd5957a367455a4cd1888a0ec2667c2e302d5331666081e099872ae43688ab6998304ec0a18adf82622a9211fc257047e2b7c6a5822288b7109422d4cb1876602ec55d8df1079e2aa45198abd029e018a346c1d10d1932ae2c3823a82f30b840c08178995306bc12d86e8994b0aac2f380d4825b055c0a9812c994310ec346415f9be204be2118421084e2adc55c8ac10ab61b42096c12d025e057a64dc3d11ae1325e0aa8d108ab331ec0298ab1019a00dc030865f19b62ab412c81f91592086456082a7088e110455f8ab91c1606ec0db8559154932466f88a3318f600dc63e4c8182722a921a5c34b156931f6063806098f70ef45194279847e09e2634cc95156d0046028867f19921b7c00883ec96e301a45b84b7b9bb62a9a59bc21d0d4a336c0008b3696c3152c21886cf0d520e9c588c01100292b260668263077a12b20fbc25900a2332433e8cc303ee07f4373823d155e16d46ec846d0b0e0bbc5a0473b8002002c39d497b954a37d46944953839a24c609b892182ae28cc1df8abc923306a448c8d73155124660d585599bba2a9a2aac5590aa90ed61da8a93077a31821dac3b507722a7a479c2871c1923a6490897b0606254a3f3c7e711e60c5449847e7861e0c2447447db8f861f6c3f347c38f861f42074c0e912312b160a3814d029e2c42121c0c319e909061208243047e2b22120cac504822dea5a9c969107a040c45a4b299bf22d4a371c6e316c2100c55d46e3880a0ffc55c4457818e1b8c22b416982d2287a542c0d9170d0476024811c88af0ffc22b47c585fa072417b47c38f861f1253ec6010b2a03824b5c309061e239a4a4c91112920c0c4b547538a3e1d4a0afcd9702bd28f61f08da28047008c594409f868a027a19ec1d906791c9e2148726947701c40378d7e947328ec53e8a39047e28f253ec241048629f204fc07100de0afc17d809e94f701c40378dc0947728ec53d82451509319e017802d05312d163108b4498ab01c40398d7698a30e2c2a14c4585ea181261fc28501ee0a7a61ec5f30539307e60f88089877096410d4c3990b6040c4f4481190a203fc41348019002204261bc615062a18ea616c52d0b3930ae0e281bf13852f3e2d38bcf0e99309e29685c90b3930865cc8c76983f15c4606c2c9101d302e52982ba9813006c6b44c07818a3452602c04501212f76223843f1b312b560e58ad4964b0a0c14f4277818a095c0fd8037047e09dc592821295bf2f7468a410781b206b4083451b862a0a1c17343718b52163202dc22d05f60bdc30080f100b6168210ac52d15bd02f61228011000e1a9c336865b017a085428d83710a75300e2dd8d98963b01c41348b1c8977206425d89ee895b10c42564c01815e1754223864a97ff09a411d4ad9886e0eba192c1cf15fe144c1928ad896532af459481851669297652e814f02862e3a52eca5d028a2a1a5f6c13b02652fae0ff823497cf13540bd4be583fe11b25eecd1704ed2c5600c8bdc95ff073c09b4a4d962a2bfc5264be1824e242a5eec02d07212f5e017802d05320d6a529c0eb14a51b4621e835d0761003636883a7001a0044664485d92ee21740ec881097a710cc2dc44578842115a3d9c43f07e91e263d98788979f0ffc2ef46e58dca16fc2cd4bcb8972213a1a9c0cd084a3312118c25906a508a6118822900752f0e1a680430cb108e60268d1e840308e411a82010b352c560a4814316292efe2de859c976b03140304bb1860a0cfa5d6c4cd14191e6e106811e873f0e7c3cd860d1759) (ReplayFast.packedGroup 6 0x2abc5b88cc70a8a0a9c2ea832f0bb60ce413d8ab08383161c29686368253164c28340e18c860ae40704095955a09940948aaf03fa107c0038ab300a203ac553806701de085c06b800903822adc221843d088a2afc2778ab9158206dc26b85890cfa025469a8d5d199a331c1658e1511a107061548abb155a09940948aaf03fa107c02880eb154e019c10b80d703822b042238441157e2ae40db809d1992337c2a4854d0cc60b9425241c183fa107c0758aa7042e00542a586af16e21b4c0db81c1157e0d4421f8ab8855309940948aaf083e029c0038ab3155a03ac5538217004a10dc6a08439156e2b0455f854b036e2dc2132cce9146504a60038ab302520adc48c4129883e2ab402880eb154e019c10b809d0cfa19e433f8cdf199a1b3c36f8011158204a421e8435156e2aec2a58b1103831bbc519412981d62a9c0338217083e2ab4028809d19be19fc36f8011158219e436780071566035c0158ab9012a08ec1708663157e110c21c8ab71576152c6908a32812b2ae4560841f00ce085c028867f0dbe19e467b86cf0cfa1b9c2c38db7012a135c55f844308722adc55d854b06a216d41d3845107d1025620f802d00320fb41f58351069a0ff455b8ab507220ecc1e58a330382018a008c41f01ae00ac222844708822adc55f8ab909ae198c1a882de800f2ab402880eb154e019c076821701ae00ac18081b5000e02541328cdf0022107c2228447088219fc55b8abf15721b7c26b866306a20b8c09483ec8023099466f8007012a03ac55381b506022ab403380ef01da085c0158009055215142af8ab706362abc17482af0b0e165c55f8ab9085e135c008431b836a085c06b802d03fa0b8c5b8865d02d610a435384d5157233941fd8587044d0abe17485c90a210aa6012801f001202e41328cdf000e02540758aa7036a0c0455680ef01da035c016802b079216e41548ab908ba0ba46498aaf09aa333a154c02d000e16e46688ab7012a03ac5538067042e06d4556805101da03bc012801f001202e41e4867f0dbe09943638cdf0602035c015835108b60ba42ec8aaf0c6a1904171831b0c0a05ac15782a90a2a136222dc0510012161c1f684d50ca218142ca845a8ca3190428945b9800e02540758aa700ce085c0da8aad00a200b407680ef004a007c00480b9079219fc36f826519be0c0406b802b157e16e455c84d70cc60b8c55782e90b0e18de1f6835108a916e6553845d0a0f0fec27983f688bb01442c3859708b7225455743c987922afc217845599a22ada1e4c00919a22adc2118abb079210a455c43c988aa118c38a85bd0a210996003809501d62a9c0da8aad00a2019c07780ed042e0274132842308422adc55c855f0da1099601680ed01de001c33280eb154e06d40338217155a014404a809d004a007c004841f01720f2455f86c10d560c040158df115522ac419d827b0bb6099455b8429157211542a2865d155e165c17444558baa175c2c986410c090f26212842f156e09962af8cb115c9025600f8025001202ec06380b908762aea003c0eb154e06d41808aad01da085c00f80250056002456080070176031c05c8abb086e10e421a8ab7157e2ae42a5863709ae025437586db17a61944094c58705d22aba04ac0c7157610e455f84351572135c04a869f0a0d001e560826501d62a9c0338217036a2ab402884550cfe1b7c33e86e7005a001c55f83c90a962adc36883ad19362ae41e68abb09ae04a455a43c98c6e085c5e985870791001e22a802d1af62adc556854b00a203ac5538067042e06d433c8cf70d9e116c57f813b1242001c519445b955a152c0758aa700ce085c0da877688ab10c42168cc284cb2b04556805101d600242a284550c420f2422d841f0866099222dc5870a8a2b0455381b500ce085c33e86e70b7218dc55f8bdd001214421e4c0eb154e06d41808aad00a203b410b802b079111562a28ac101d62a9c0da8301155a014407780ed042e00ac302852d07930ba455781fd05c60f24113858915722dc4016801f004a002420f842708620fdc55d8ab708ba35c21e4c067042e035c35b8ce519be19dc0b58431085a135455b8c9d15710ba617c823a85bf0fb41708caa84cb144455f4217955a074612c8ab0839f1a3455f41c78c8e17e42cd41c1827600246788df4835306ec0db81b1154a2a9c55480eb0012054c099405f82aa33ba004ca330012099455d81c1156e02d41e383c319a900261328abb018e00242128abf079228ca004ca33039e2aa41328abb018e2ab402f80670002002455381c703922a94559814305be0ba202fc1cf1552099455d80c700be2ab40d4867504c209645598d1100c6199434e833f03c1073e1328abb018e017c55681a9037e070c5198aa71566019c1308674818f031c519405f946615140e08ab7035202d40e881cf0756372c1aa8ab9156a01ac02f41d1955a098410b8ab31a22334c67341cf8a8a070455b80b5039e07446b08ab483a300e468641cf83822adc0d483cb156a00e411c806b1a01017e01c8238800f017c00383a683832ab40e88aa5039a2acc13082651576070455480cb14660ef421181f50a962b041328abb03a22a940e08aa90196108c0e38aa700ce06a45568051039a2acc13086e90dc2073c55f8a33077a11541fe845b0bb6027434f80b5016615142eb86350a0e))) (q (ReplayFast.packedGroup 6 0x17e05280b71a1e322c193817103e100565568093156e0384559801504ce09ac5588aaf158201a40fe8b20802b017c00a81291581017e0038aa500be049c0498ab7009e085c33c8cf7026e2ab410b8cc903f22aaa09bc3a100c628ca02fc0e11566025455f801f004a002409b805f158103860038aa5155a013c10b82ad01c204dc56080150cf21aa4689413781c22ab40498ab7042e152c352812981262adc556854b0b4a025455f8011154e00b400f8025001201a40358791155e2ae421f84ed07f602e429785990e1103865568095157e00445538093156e00b400480b701c201a40358aaf157209a427683fb1582144c2cc854b0e121e42070caad000e2a9402782170cf21aa40708ac104d2331c55740e181262adc10b854b0439035e22386451a1d00560088aa7005a00ac034806b155e005455c40c78b2e2ffa00ac4410b2e08ec0bb83fa802300545608007154a024c55b8011088e0d7204ac093156e001c5b6401181262adc0038aa5002a2b040088aad055a2acc346835c80232ac40088ab3002a2b040038aa501262adc00f8025001212a455f805f888e323c3228ca11a1e0352008c05f19fe00545608aad000e2a940d9806701262adc0278217005600240638677012a038434786d709522abc1708abf002208ec2c3859715720d442b083ec818f024c55b8007154a007c0128009083e108c05c8df114661bc4554405f99fe00545608aad000e2a940d98093156e085c06b802d001202dc135826915662abc15682e300be02540b5842f0852135455f8ab907f6173c2894015955a001c55281b301262adc10b854b086200545588cff02520ab40aa8ab2802b031c0498ab708622ab40038aa50366019c02782170cfa33340948015146604be002812719c104a60498ab70862001c55281b3042e019c556854b0d49031e0498ab7000e2a9400f8025001202ec06380b9157610e41ae40e1800e2a9403381b301ae085c5c3813b009e19f436486770d1e2df418b816715520ce46714095800e2a9403381b301ae085c5c3813b009e19f436486770d1e36041718d4503022df419c81ef1551024e5568a33026e151404a82a7000e2a9401682ad01c22acc04981bb035a06cc0918abf15522a9c22183451bb62abc32e8cdb0cbe04a2070cab1146604bc09b8545042e00b467f80e1088a0ea41d9873b0ce9038610b8cff025e04dc2a28b71155e001c5528095055a2acc1538ac101c207dc0e0806706722dea070cac1005a177407041c199fe07dc13d800b14b21afa0aac26715622abc67f8b70825f05540978aba82ab00b420f86cc82a72acc6f48aae826f00b41d884371576031c0038aa5009e107c2218abf0376085c21e8ab900d61ba432f8095005a049c25083ad157a0f2c55a8b75146502560038aa5005a02542218abf09422af409b83d3075904de04a8443157e001c552841f037610dc55d80c7042e10f455c806b009e19f46668545043a2ab204ac02d07522ab451980950d1219943458ccd0766085c55880eb976a001410c4095800e2a9404a809b037606cc55f8aa701e203cc55680eb07a22aea075cab1042e00b400483b10a8a157c10e8ac10d5e17743658d950b6d02560038aa501ae04ac51983d31be9017e34886a903fa0ab410c4007805a025456081c108aa001c04a8ac1156209ac5598cff00be28cc075813b1242054c0318aa90cca0cec34e81e081d7001c04a8ac1155a03ac1348aaf198e0a9c004813681d7001c04a8ac1155a01440758aa704d62acc1348aaf05c607f45588cff00be02dc033821701ae00b435386a919ca1a3c33c822702d610a42c381548383001c04a8ac1155a09a455781fd156233fc1358ab3016e03ac55380ef01da085c2a2855f156e0c6c356821a812b0254558415589aa0fec55c4095812a2ab2094c06307660ea204ac02d012a109c2188abb19362ada04accff1466017c02880eb154e019c10b8679000e02dc0168009012a2adc2a58b610d4a0a9c498409587620ea42a283b30ce9017e00380b7014a03ac55380ef01da085c016801f004a002404981b7035606d455f8aa91566323c5608a3315622ab40948ab7095a2b241d983bf15762af4233815500be13cc192400781de03b40168095000e2adc094c5570761038664d8aba801b2ae42a286d0800f03845608025003e002404a80b90176001c5598aad01d62a9c10b854b086204a455481ab001904a605d8df118f612b451940e1804a007c0048095017202ec0038ab3155a01440758aa700ce03bc0768217005a04a4157858701c22ae415481cf079218142ca8a7d155e0a9c0fe8cc70d4e1aa467286d70cf2089c0b281c0839f04a404a82a90bae176c00480eb01da03bc0038ab3055e038455c8025003e02e405d8aa7042e035c15c8337066a0b8419c8ab104f61af43478663039d0aa600480eb01da03bc0038ab3055e038455c85450abe0aa455b40e18b26165c0708604855f04a404a8007156603bc076855513a50aa6012801f0012025405c80bb000e2acc55680eb154e085c214800d03562aa46f88c7b03ea28ca006c0670d4a003415389528253009400f8009012a02e405d800715662ab402880eb154e019c07780ed042e035c016802b0c8619143028abf036e04a455c842b1c16135c04e867d0cfe1aec66f8ccd0dbe198c17081c10476) (q (ReplayFast.packedGroup 6 0x2ae455a8269026e2b02031c0171576003c55b8a33156233fc0138063156a0ecc6b5400d802e2aec00a800f156e2ac45568259146633fc04a8ab500720f0c11c873b00d6003204ac015001e2adc5588aad04b228cc67f804d06aa025433c806b1572026c2a2873b0766325204dc00f156e01ac55c843d1ac102560078ab7012a0ea404a8017157600540078ab715622ab467f8445087a2b0455c85dd00d60eb42a280f103ee2aca04aca3315622ab400b8abb19ee009c55a800f156e0ecc1e58094804f00e41e18c7c802f005c05f800f156e049404d8ab91582003c55b84370012015c05f812d01ae37a45578589155a07f400a8ab104b2001c32e86a70d5e339436b86cb044e16d417085db08d20ff41f584d502ca009a096c09b157201ac0078ab7086e005402b8ab1155a096467f8009025a2dc40788152825b003c55b80bf024b151456c40f1802a2ac45568259146633fc0268007001233243528005054e0ab467080f11549035e5598437001206f40d78abf155235e46a1872f0a2102fe00783d1156d026e0078093817e2ada00ac093002a2aea049c09b157e2ac4556825919fe28cc02a809300be2acc0078ab700ae109c2108ac1157201cc6474015801e2adc00a8ac1085a2ae405fc3d11929005604d8abf15622ab412c8cff14660154049805f1566003c55b8057002a323a04dcab1155a096467f8a3300aa024c02f8ab3001e2adc02b8009084a10cc2158abb15822ae41358cea8127107c0078ab700ae002467e8ac101262afc212842b15762ae41e78ceb1b961714235409399fa2b040078ab7082e2ad40498abb079e156c7004093946600e404d800f156e2ac45568421078631f455c865f01261b4202ac007001202fa007c0070012015404d800f017f04cc096813880ab001c00480bf054e320409780bf02aa2acc5198ab1155a096402a8abb01ae33fc0fa83bf157a00240d68aa902ba3552091c2a7000e002409d812315bd02fe09781570276001c0048125017d055e5568a331562096467f8d18825f2ab402a8abb01ae2ac412c8a3319fe001c004800f027204cc153813b166d035e2a580d6801f015455d800f01af005c560400f81ae15145198ab1155a2a9402a8abb04b233fc00484ad08620ecc0078b7109522abc55f8439191214446f4872e81af2a945588aad04b228cc67f804d01ae2b042a584310f22332409786a481af015400b8aba80ab0e645588aad04b228cc67f80091592035c1de8423158207d42a28157155e01c413480b900aa2a940b8816700d61bf43408ab882cf013437486790472197c35480051ab6018a0abcaad14662ac412c842319fe0ef40fa854515922b041cc80d7000e07f40ab8ab304d6059c0b88aa51b1201bc0398aa7157206dc0d58351157e2aa43228c9713a602542c386b50db2089c0b283ec82e3001c00481b3037606b45538abf1552065c0b5c4e702f5059e55681fd00d2108c51983bd1562096467f804d000e002437486790cbe1aa403182190276049c05f4157955a07f4034842314660ef4558825919fe0134003800902ae1ba433c865f0d52018c10c813b055a02fa0abca33077a2ac4556825919fe001c00481b9154a055410c8cdb0cbe2fb4031415583722a941538918829f0ef463e413788920f0c3718457069a31f42d3865f0daa0fa2094ccc1155103ce351866681e304ec09840d7956e2aac2ac8a32812b096467f8007001233dc354806301d604ec6fa82a70261024e12c8cff009a151439d86e9084e156c560405f954a06e44bd401f8a4e150a00bc4490b4a10ec2f38ab119fe007c554805f014a28cc0268aad04b22aac00b8abd029e025404980630baa197c33385870d621b0c1128d17155e2acc6528d631572009455f401794662aac01b8259014a007c5548cff0bce10ec003800907ae18cc00b8129156e03c4079854500c2175432f85870d62035c1128aa5155e1bdc652806b157104a62ad8d6101ba16141b0854281e70e84078c1f904b233fc00380090436336c32f8d150276050c05fc1331549005e0038017157e00446c78aa48127156c55b854514662ac421d801f155a09645548cff0b4a11240a7809500c608c432f8667002e336c3618093157e087419c833b054e1744559405f955a2ac400f8aa919fe179c2d284490012014412c8a33155607e405f8abd029e363468a82a70cbe199c3588cdb0d86086c02f8d170a8a2acc6b1823f157e2abc01282ab157103867018aa681af055c09940938bbe09ea02fc5a504d6345c559401f81ae2af467f85e70876017c00f8aaf0cbe024c55640d781a602fe2f3843b19e9007e519843b000e002425a8095003e018a04ac3c5077e2ad455b855b1ac1024e003800919b619746638545054e34fc55282ad156609ac1a285d50b0e097202fc0d3087600240388269163a34bc02b8aa5156e017c2518abc80bf0f5c0f1402782fe2a9a012c1b11c15007e09d81331be9005e2178ab707a20d2a00ac007004e005c0148073157210a455b855b07a22bb2008caa914662ac455680090de22acc322841f0a21001e0168093156e004455380f101e6001c20f8431085e10a45608abf157213b41fd85930c0a190405f400784ca024c55b8007154a2ab404a8abf00222a9c00f8025002a06b40dc8aa91566035c5198ac100be20cc55d8ac91561) (ReplayFast.packedGroup 6 0x250449c893706f60b9451b400b8016077c4c38935130a15c419d41df866e26a41b0899303be0d721b0c9a900160d8c1f08ccb0b4a0d84571436393520cdc005899b131e1d8c2b889ba8017002c1afc9910e462612005c3370016264c4cd899707c20d7c4cc862119961694323836189fe31d21afc74d13390d763ca89a480170cdc4d4837b0f2a002c4e041a780ea069a1aac00b134d0ba66fe84ff05d109962fd836304ca361a1a5c4b913790cde1a5857106960cdc49a8985130e0cee239898b131a145c16988b70502185c2fb4337932a0d2c4d4833706760b641bd876312be0b1c61088fe866f0dec19b434b8b0a14b42e48155190a1c2219dc37b05a61d8c43f8cb9117d0cde3b1893e866b1d0400f4327935223ec56e887c864b267c16189b88637181418bc39f1a75009e013859a862b14cc3d942e98b922b2a172c4b9126d0b8e1cf810f1211048e0918a3e85bf16cc37c42b986062bbc63b42b78b4a2d2a157c08904a90ab607a8cb285570a2439042a98a5a172438442798b3616841348bea835b099c0d6418584f2061c0c28b3284f300040c18ae884d701e4000426589d210fc1b140178132005a12ec92913020c0c4ac41158e52045456784051749090e3248512823b04742a14241897232da11fc41b1b3508ee05a83f4847301c422c40258842032c0128d4c83e3028c05a846a83a307c40e8883884630ffc2c5422786460bda061c6951131017601a80c3029201720adcb8b136102f60ad80bc844b058c0f0421d907603ec3ee42178a4a150a0ffc83501f61f520fec1631a09070e0e180d683ef293c0a38b1683eb051452341f1905207460e8883f062a20aa0f1c1e3102203f407d88cc83c71ffc3d781030f8107861818d6683a30c241818830839f0a0438d41c192e6215c0ec880a8377060c47741b78fce23a20d7c3091a0506b62fe860303fd06a623a81a88357184c30d892a8353140c257419b81660c9c3ba4179828227e2013c4ed004d05ae0e580e5033605aa00ac015076a0efc1dd83b71521005600a8179078a0f0454a417998ba0f1c5464015802a317a0bbc26f0b6217820b8c303050e32ba0b3c3090e9505962388b0482bf0e345aa4015802a31920aec1030315056e0ad8a290b6628b20adc5a90b5e289a05eca2b1462169c517403d83f20144122803d00ca1a9c05e866d0cb619546988c3f0425055e03c824c82ab17246cc41538b42166c13485d6829f01a467d40f181e209045634139858a0af408c413798ce0d7a099c233040504be0ec8cb4825b145c38f4129893e21ca092c143028a2912091ca9108022a3a08ac729172d03c603a824116f209145c240eb803600ac08b40e18c42192a06bcd530c9502fe21a83f4813701ac39340979a5a274c17b409581ca05ea049c04514c901be022808c802300446e282a480c7277c50e405f93ae277424f890a80b308b41294057821e36fa02ac5bd0c91013647882a4809707641a04039805a007408a4017802e203a013c1cb08c1005e25c87fc802b0ed41e18a9680230e0c1c5849b11c1003e1468109054900362608db4801712e43824009845a1682003c113054900163e187db061e0c543e9400381b20ab424c4001955a0744002800102be000400280d500062ae4003809280070154552842d0856000a003c055154a00142118431085e37c4001cac100222afa000caad00020154552800501760294519800700122aac0fc800d0cbe19943588cdb0d3a0864153800b156208fc557800306720d1455481ad04861bdc0c0806701c1000e5198009155607e400280bb014a0004006865f19b60864153800b0d622ac411f8aaf0436015455280031bb62e540d98aa6801701545528aab03f2003432f8cdb0432000400280bb146601340a1812315521ba41a2800a801b2aac519803700aa2a9400280bb014e01746fa8143155237c4013814f19f22ad2005c06900ce002c5578aa700960862001c055154a001405d8a3300d2019c04b8aaf154e012c00140019562001405d8a33009a01545528ab30372003433c86a90d0e1ba434b865f0002029c00a8ab5155a0ab45a186a501d6003c2a28059029e358455b4015946600e400a400d801a2aaa00ac005017628cc0038009004e01746f88128801b01ac55c800100aa2a9455981b9000a02ec5198015155237c455682ad02b6017c0068cdb156a197c1ea8c9118d100565198055154a06e400280bb000e00240a1833b1a2a199434e8cc480030004556400f80aa2a940dc8005017628cc0268007001237c45548ab119da0cec5be8aa702f2090a000c055154a2acc0dc8005017628cc5a182a700aa2a9455981b9000a02ec0538a331bea050c5548df11562003455a8d9d156e0ef40b380010016362c5da400d8072009c1e182390cbe002c66d8218800b003c55b800d000a110c0d48abe800b003400b8abb001e2adc02b8aad156228cc0048005154a06e40d981bb035a2acc5538abf155237a40378c8f155e2b042ee80150276048c6a88668802b003c55b8ab1155a00340028aa503722acc00481b3154e01bc02b81bb157e323c5608017157617746f48aaf04b233fc03186670d8609e45554005802e2aec00a800f156e015c5588aad04b228cc0038009027204cc153813b00c6197c66d8cc70432087455780050a8a01c43688d610172))))) (q (q (q (ReplayFast.packedGroup 6 0x1fd202accf300a901ce2ce859f00e60c5a23ccc4f186a2fe45d486f115450f0602483c088d329fc60c83bd182d0e4e024839288cf2a0c61783bd1861118e016801d022d118605280b303d9117e444879f112d00ce01a8033000111761d7801488b70f0c1dc8b9e88b312fc407445783f200f461d41a1834226ba22ac127121d11162bd800a8713212c4cf87390fe90596425899f02ca1fd20ddc1af0376341a1c0c9250c550136152804d0c020e02026c251054a0134300838888870a2c220c5fd17fe06b4324443d88ea1bca21dc2fd0f8a025221cc21f0a3510de0ec885886770e0c19d44358742154a15cc2b9023d10c6429875b12e106ae30681aa8353184c0d441ad85de06b2001c051000501ee019807a8137014c04d4427819232a2210c2630959107e0358bc2882f0944008440588a231e2200c7c5167102865c98b7f171e2e0c533825b03f2028433043ff98c2311c2ee8c62872b01241ca40a18142086a1d8c62107610ff6302835b092a2cfa1f6c71115f10fae4a4896b11490ec60ac83b080eb36d431485ed0c1e1f4448880751061070e0e1864a87a70f4c08240e1864603821f4c4b912190f5e25c88ca87ab02cc28543d384562c4a1e8c62701cd08a6166850f02da08a405c43cb80361c021e4c4c10fad0d861458360878b0e0c01843c181ce045a1ddc28f06390ede42a81d910110ed6231845f01710806100859e87630414302433388f21812172c11305c90c5658a817a82fb03940be42e5821600c2132c4750a062b4211cc0e5022d08760ec8742820f04f408341ff9362077e199800b0e22241a044c2651b31015652982cc804b16f401280548017002c2bf808881af142c06b40278b7a015464385fd0bf2009c17c40ab819e0d1a044c9b10016022c2b789aa804b077c18a400b80160b6400582d70016009404482c90fea230c38582bf12090226165800a80b7300432440258112212c31687a8801702240058025107607fc45882dd058e1f7438588ec804b0874005c00b05ba0ea2005c0890156002c3f9884905a6230438582c71205002e11c8089001602ac1d888430ae20b1c01280ad049e087c02d87ef17461fc2012c2e50f8e00943de42e583b20dac17243b1908a1fb416982c7117a1c2c47e42e590d21c2c437423985a602ae0ad82e4801702ac16e800b043b0b244b140ab801624b404480ab1162087468340ab85a6002c3ee862d12c5002e1d482dd07520b1c0ff8089001608e427880aa847320d411c882c83ff0b4c1d440ab83fe02ac18181e10682058c0ec87e881571f1c05588a083ff22b447281ff0e050ea616489b0874f0c04070405b83b20d04180836b195a1a0c43e85a500b626b437c821f169e143c47d870b117508e645d830305020d0414f88430306340a0a3c1eb03ca322c11c817305f505161d38147028a29d453883ff14ed0e9e1d3814315262a7c1ff8a9c874f2fa459d8bf28247048c52183ff080a29021cfc64b171a19221cccbd707210d8e52e8bde811313e4005c00b05b202221b0c0eb05490d7e1918b81142a1922005c0890afe002a11cc39f047101361cf804c82b30e7c0ac4011873e00421aec39f1b650d561cf8a10863f0e7c18f433b873e23c2149c39f05250a561cf8294866f0e7c6cf4327873e20ca05cc39f017100c61cf8030820b0e7c23e400b932a2574005833701120b7442187eb01fa22ec38182c711f5002e4d78089001613ec4d48337020a00ec19388b710f6083456e8c7316ae23da193c37b0ec626ac2e48cad06520c9c45d410589f626a419d81048697169c5ce433b815a002a19bc2d301110ba618b8daa85cb18bc4d84265992a158a005c00b09e6265404489a904ca0b7427142658e0a2622082c1050f2a26b2005c0890afe002a044c08913290906296856280eb131c582400b80ea0b64005402595ba1ec2005c99500ea002c12082d309f6009445c870d108100964d782d3135211cc1fe826502c611cc56884ff1b422b8c34185a50602177c2f08d0305d6095c4588751004a0d02132c4fb104a0a042b88b2b108d090616988ad0482040c27d883484831c0c16388e480eb01d4044899f057e1e72044c723136101d603a82c9133d01d64d0800b04820b9416489c51382258c044807512090226143830318ee0784706821f02c62204425808904a5090612089a70c1a21c43144241801609941728241066e2f344de85c905d10cde1728241011627144b1807580ea0ba631184730c8e13ec27f8ad1109501d62d28b4b11020abc12a884b00ea0af40b1818f11850906239824105d20cdc4b1860f11b218a219bcc77043e1c4461389bc85d323fc0aa85c907b6136c27f8aca848311cc28b8241050e34e2120c24112090b964a082e50c5d09964d1893d04ca26d4174816309f62112132c9b90c160cdc31441df84ce08041328be48017077c2bf800a862b361418a8bbe83bf0d7c0ef89a306aa264a0efc00b0676077c1a5899b133e0f8404589990b8613fc26d85ed0c550d2e1bd8a6d138212f451b41df83be002c1a5899f011626642e18c030e5e085427f83db0602087c26d85f505cd0d2e005856f06760dec51b876306950cee0ef800b132e26e4239833b136e0f8463f8c8309fe170c4da860b0a3e346c225433b937211cc12089b50b86300c27f8564866f12e44dc41df927a) (q (ReplayFast.packedGroup 6 0x4344b440379b7e0124144863b06020be407283c50471001616582d30756017c16480bd015203a40028a29197628c2002c3ab0596017c16482d3017a02a419880e9015e001407e8c11047a0ecc14d8125188630945458275006e03cc030412585a60b2c14d897f12f21be46218277151503f6164812481530eac165805f05920b4c05e80a9049e087c07e8a2d0df2288a07ec2cb05a60eac02f80a9049e087c16480bd01fa28bc37c8a2481fb0b2c16983ab00be02a4127821f05120b2405e80fd05b60fd4164849f0df2249a1fac6f9144d0b6e51088f9123d03f6164897f063a25f2054c2c9017a02a4514898112520b6c51840a981fa0b240548a2f1456227c453898281530b2405e80a887a7127c3e78873078707641b540a985920fd40548b4b025102a64bf80a910f1017e02f83ab05960b4c1e983c307fe103c20ec95b13063084495440f81d21a544c08929184225621ffc97d124630844aa43d385a6017c1d582cb0786049607481250ad905ae44b8b4b12f10496074812507ea1a5444e898112520ae44ac405f815a05ac27c82d307860f4c02f89f287eb25f451482cf92460b3c44c43eb851229ec087810905c60c5c09943d385960b4c05683c307a6017e6df82cb05a602b40b583c3024a0eac07a84fb00bd0f4e44489f1121e0b3c4b443c387560e020fec97d10c2087449141cd9432234c0e682f882d70a2453d83ab05a20b4c1658dbf02d61d64089831702660414454416b9b7e0a240b5405f80be28a409689da80bf07f43c7805e83fb25f4096896482d705ac42e8381113e28c41b5898282d703d40b5838103fa09041e1888f0f1212ec2d78b4b11150f0e283848f02d20dec2d78885169625920b5c1ef0a9603d4279816b099a005c6d4806308f213b450d416b95aa05ac46943ab8ae600121b1c81513da1ce442f42418862247c512874312f10886164895b130624ac1108c768453076441140fd859203f448f8a250e2e25e210dc0790491084e1fa85a0824720dc3ec804b1265045626c8123027e04520fec851121e25a410e87fe83e3372c6ab859a824b225c09281df92f2247c1878a24836725fc187892682b302dc1148af4824b288c6fb897881fb149451140d98ab2207a062ca89184631046078b4d172631645e38c57018a00dc12c80d90366026a071c12517aa09141b1405d88be00f40038576807b2f540928363048a21cc4118879043a227a003c81506f21ffa002c2d30b0a0b4c16582d1000e151427b800509f607bc6df833b0512134c5d584f3007a0174398822908d6038c25281df1096258c2b2834081c707bc19d8bab09a600542ad862f13d2038c2188a1b06f20ffa071cbe917ea0f0c53c405d8a960be45448b9317c603940bd814303e20eac252403d8676134c18084c905f208e4072817b008a07c420e8c95002900165d584d3053607fc27d833103de00146118c4117c6303c544825903f200dc10d86a719b600f432d865f1606084c02e8c07047a2d340a18cbf01c62e4a003c2d305a211940038bab09a60e340ff862f014312642c98c60800f13e407e875908ca0b4c16582d1014229ec1448dbf000e0b241e9815909a218144d8855d09360052050c1ef047a1d64232854505360cc40ff840f09a2056c09a80a11512316c5f1814308b103f616582d305a213e43ac846503de090416484f101fa0a246df854b0a9a2b54268815b00c6126c4d884b917f22a8c0a184a881fb0b240ff81fd01fa1e541bb85568727116c52242418a5a11942788241051236fc24b849b092618142ae84a0848314b40ff83930936124415285fd04f22b6c64285cb04810e4e19884d102b6157c1d542019b960804017848a8677118c1c941d187160cea0dbc495115100160e883eb000a06da07ec9d51446225c2028978800b03f400245578aae250a257c8f50fca12bc43c4229816e1c920c9c28914f60be41148199032603522cbc96913e61c5c487455792ca242c442877f13b1130e05280a70bad122e2998556836f06dc1f5848b01d2130c1f54595859202f4515897d0e2e248a2c9c593141d0fa638883e88b270ddc1bc89ca87db24941f686288b1331c44d8456583b225d2276c69509d9158e18b85bb1151157e16480e88ab3049c49444c983be258c482830f138d103e00280e9099218bc07443bd98b62a241de8c568757103c544420187562b946e580b70401155e48b859a8aab028c2a9c4f10a9b05ec469454b9432353c17c4549903a20143ec88150ff62edc3dd452f80f2058c56143f18b9a0fc42cd4525944a16a451045138a66168a288c9e913a2283c0968a128a0f276c5118a29025a27c2276ca031c2227ba274c81d102a1fec53687fe89c727841ba89cc898f0ddc1bc89c883fb07f4493445b88b62c3225ec109021e0a8c1ae8604881f316c1e18c52827b103c25e8a49027a138a25ec13f097a131a271ca5114a913663718b2916a1131e59783b9166112f60a4814316320ee458d44b9974e37b4533445f88be226a25aca87189a0ef4625412595a6049457544af824e03c2256c60308f60b9415244a98a1211644008c6c88b70f1c1de8b0a88b3203422887f883fb28bc431895703fa2812207c77b08b6103c531415b82b62e2c22c44a583be1fd2251c01f06aa35da250c01503fd12666388a1a81e703cc330447d8592) (ReplayFast.packedGroup 6 0x193200dc01d0036173c2e68235042504960f78017175a203a08bc01f0afa3642086c46d04ce0cbc017823a81b328e407880d9028637dc07ec7d906061f3a079c2290f7502be057887910ea21cc4118225111902be05789db06d62592057c0af06d6219450380d90a5e2562057c83d11ea24cc4b78079015d03a629686210b9215cc04440dd949a2cb4537813f16e5031e22c87ea815f058c56b40978c86064a03ac01f0afa13e45e88527054a17f403a859d08da192203ac2a50bfa180c13c8357018e173427a821280bb0b441658ca3026a2eac267846503de283423e845908d20e4c23384b516c62fd454f818900f5013632087b30b3500f611a85cf1b6d00c628b8550805716bc5a540258b7a009432340078b7a0ed42f44005800a15e4003400d83b2216a003c02b05960b4c003800d059203a450b894d123623cc610889280570b2c1698007001a0b244bf88f5130624cc01588790872093a015c0e911ea23cc499400d8056093c10f82d30596001c006894d123631dc4ba400d8056093c10f82cb000e0b440068031129e31dc48e403185960b44015824f043e00346da8031098231dc3e44031800e0b441e4400d92ee00343ef402b85a600ac1658007000a15bc4a6891b12ea283c50982b9112500ae01582d305a200c427c801680570b4c165800505a200ac2c081ff0ade0e044e882410cde0132015c0050b0200aa01bc56510b500ae16882d302b6001c0158037000a080427b803c809b20640fe8a2a807b0b2c1698a0f000e03a40ff82d10662134c4f4837918a610541de402b85a600dc27b83ec800f00142bc80050b020b4c01b8007015a0b2c164802b09ea0abc14482551b7e066401e88d3016a0fe41688db1033e093c10f81cd1756134c1c68a1d0582013416f89bd0f3e27ba026c81d138227640a284b8807b28844ea8a1f144a2b34500402b800e36fc12a804505960a240158759007a1554046403d89ee00ae0038dbf04aa011405780ad006e0b441698463022e14dc1e84007800a15e4003803b000e13e416882d3002e00142c0803105a6001c27d82cb006e00ac2d28597007a0b0c24780f51b7d00f650f8a2503be32ea018c03716bd00ae0038037051229ec1698dbf00ae04241f583170062166a003c037000a0b441658007005615e401e402b8512025c05a81590056154c1b0403d807a001c1658289000a1704200823314f60b4c6df8759095a044c2b1403d800a160416982d109a6001c00285e71b7e118c19d80dd002a0b241c440318c4e0d92003c2d305960b4400280370b0215e4018804d09e207bc1648dbf0512073419d83611756134c5a08239008a017401e80070f61013616582d105a6001401b85810af200c41648dbf0512017c015802f0a9a02d41fd804c80bf2d0402f8094806336fc1448a7b0c4e01d4018875902260c5c199403189e630140ad81cd0c5e00c203ac2890c4e36fc53d843b046601d427e80b18eb2044c256831a80eb0a246df843b0466056c0e68a7b01620b942f4841900ea00c2062ca7917be2fec5ec8bef17d2174c1dc842080c31f942b2883c80bf02cc11b87c4809b13440ad81ef039a14240318c3518d631bc5fc8c1b1752098c035842d0dee2a8a01bc56f000900c62698bab03de0cec44980078aee038c00387f4801f1f940718878800b00c416982cb001e0b240028981146224a405e8716800b0b2c169800f059200140188037083a0b2c00282d3001e0b24074805e806f0b24074804d04410016002857d006e003c16482d3006202f40308a2b145e2d2c44f824f043e2e8a030c2cb05a600140078a7b006e018427c80571b7e04241ae80310a860da416480bd05a2165465d8301061e0aac48287cf121e0bc448a4061806e0b44169800f05920184410886703b228bc01880bd1456147c1b5889f049e030e10f858c815f08ac12740a9903222641e1886080c3003c16582c905a600c405e80370512018418081b3061e0bdc491821f03d1018600782cb05a6017e018804d8d2a165201bc2cb001e0b24169897f006225f428f898311ea18542d482890c760c0417b821f06e100c62b58004801f001416582d305a2007c2be80310662003c01b881f130224a451880e912b20a1c47781d910ca13e4026889d049e087c467404d809a087c1ef8dc71aed013614388ce8093149c10184a2801f0b2c01882d3006e03a4007895b130624ac1438df7113e093c10f82e6801f0b2c1698031006e03a4002857d0ad6007c2938c5505a2012400784f903a206dc20b805e801f012407483310a4e07c462a804d00c2095400782af1b8e02141c7815306b202d409884f502fe02a42678bab018a308c0fc8c0e8153189c25e40619bee030a026c04901d2149c02f82551b8e36dc2618d9b009a189c1e0405f9bee22641e98822809303a434a897c8063001400f83690afa0b2c16982d1006200dc4e2881f130224a4518821d10ca13d427c8a0705e227c201bc0050ad60e02018c005003e36fc0248527051204cc1b48c550afa15ac16982d1070200dc0308031070627cc23184f500bd01861b4810b194627cc279805f90d6282201bc2d3000a15ac0568381006e017c5a582d3000a15ac0568381006e04a444c405f8b5e0b3a01bc2cb05a60b44002856b003e149c1448133070231544be86110b5e00dc27a84f912de))) (q (ReplayFast.packedGroup 6 0x25e50d83b717460702049c00d09f6024a012c969004a1ffa049c2bd001a13cc16482cb129a216c4ba89fd02c6078448d405d996627a202bccb312d2214444487ff04e60cf200dc0f5003626fc02b4049901e012402e8436811f13dc006407b871a002c2328bab09a6028203ac9ef0742267a039c593064901c62be8baa80bf03ac02f40498682012412e4025921e05c44a34011905e05c441b400d80e200340d28072801b0b4c164801100e203d41688025001a1fec3ff878f1029003616482d305a200440388025059604bc2318395057a054400b84cd03de00345bb8be908aa2f840b4812d06c5009616482d30022009403882d10afa09542678bab012602a40b24011804a01c415e8005022600442bc85810016126c24b8255011a024c04b401185a20b4c164880f00e601c4089808d014a028c05384f10022175416582c905a601c415180950a1601d417c830112ea00341a0407585960af4002832f0c9901ce12a8025857a001401285790b02002c038801105a20b4c1648073071a164c2678bab18522a4c6098c4700ea0604087807b160e023c6e48097814e117203ac593180a15dc22f4073857a00942c0807102a20b2416982d1059604446028097101d0096164801105a601c416882bd0596054401280730afa1442039c4cd002e11944d880a9007601d40578073130102be6388a9f174e050c02489748153118c5b583ad00290096278807102220b2c16982c900220a8c07a82d1015210ec10f80af004a28b44ed8a23147a281a057c07102220b2c16482bd05a60b440a88c050afa02bc04bc097112502be40f87bb0fca1fec20287f48153009406a409789a2056c0f780e280e3004415e80051b7e01c41278443054901c615e800500e215e42c0800b00220b4416982c9012e164c1c684cf17562d5454984e9029204fc5f4869b1735025e27c80710b0215e46df801105a20b4c15e82c9059607bc268815b09e21524506813501de2c5424e407180e20a941458dbf00220af40028441049d01c66df8011057a001416882d305920b2c03882a50bfa0a3427c8075012e13d40f98c8b0385025e09a8017175901d63ec87bb0f9e1f943bf881c80e702bc4ac405780ae0644006880e80af20dc610882e803720f4499896f00c232d2008c2cb05a2004415e82d3059202b44ba880f129a05c448d4011802213d402b82bd00360544602801105a20b4c16482cb09e207bc00b84cd101e038c04b405d80ba01d202bc01b05a2054a00dc01109ea0af4152828d00220b4416982c9059604d4278812480230044144801b00ae36c4039811705a60a246d882c90a21025e4428899012e2222039c2c905a600446df8289003636c415e800514f6015c084831702660b8c0398510812f04b444b407394f6015c6df8109062e007c2be857906ae0fc46db8465012d006e0088dbf051210ec119801b09fa36fc1448a7b0161006e0088dbf05120af400282d105a60b2416585f90036118c03980a90a0e16f42f480bf0b3502a6097807506020be4072817b15aa19342d280a902d62d2c3b1888506f6222203acdf701e60d02039c01f0afa2cfa00dc2bd000a17e400882891b7e10ec1198c0505a2152c53d82d305920b2c172801b00e216f42c085e90dca126c24b83af0016348c0ad800f018a003421883b70cde1fea038c2c905a600f616582d1143600964ba81591125006e1c1801e80230af400282d105a60b24165803d0022006c1518111021e042408b802502a2141c0a280710c0a14d4091831700da1dbc06c874880e303d4012850708de3234017836500ea144c2d28017025e2d2c244888880370b2416982bd000a00f40128011054a13e416582d100e2161400d807312b2207c4c080af82e224a200dc28b00ea18042ce8601003501d611a846d016602dc2e780dc80e70a3414586010c0601d413c8073099a32141aa85a51c360f6203ac28b046a02cc05b80d680e30af403a800480bb0304024401185960b2415e82d305a2001401e802500ba03d406a817d180a0a8c008815100e20d842318c8d028a181409184af147203c4057814301f9048e11a846d0a1a02cc05b80dd8486193a06ac86512b2207c06a898080e301740898759057a054416582c905a60b4407a817d180a01c425782b700e501c602e81130eb20a8c01e8071062e124c30240c1801a03f202ec03d00b902be6fb81230f7605c4439405d854a180430182bd000a009413c805d0b3a006c04882d30592286c152828d057a0b4409a82cb03de180c16982c9000a224c02e84af04e637dc06e80fc80bb2f9406086488023007c2be852703e2004415183fc80230cd42be801f18aa0af4169801100b900f615e8005059604a42fe82a5057a001416982c9015e0444084803d0a210516024812f828a25e2024c34106d621d41818872807b007c2be8049167e2f441ab803c815f17f415280f505a20b4c16482cb015e1cdc38c87690ede04bc3c3417d90f221d43dd8823025e22320acc80f021b00341b540d5825e281a057c0af057a00142fc82cb0b3a166c086864d009a10fc01783d5046902be2fe82a5180a0b2c16482bd05a60b44002817d0b4a190c0a885bd015e07542e785cd0c82074c05c80d50892177c50d4153803e15f424d8b6a828b25f44b2812d12d104a600e85f9009a006c0e3859d021a) (q (ReplayFast.packedGroup 6 0x203c5358105820a022a026c951041a22ba024c6490c9a046c024804c8293093c1e58bfe82871c5c5c48433061e09fc19f83411a8e329c06481b1029103c60668425027d02c630885af0a2e047c0588550811f0e0c078401b8036023a065c0cb02a501fe0f18b3480cb050c03f400380ca000a07ec06501f903be03280ee82b30194542415380ca335a0a6c06519b1052e032835282930194709414780ca19620a1c0650ca90276032809c827f019433e401380ca004a075c0650cad00d601a80ea800f058c00382ec827b30b4509413b8392072c341412f86f219ca079c0f3007a1b7409740f385ba03cc09784f70fee19bc2b8880281e70b1c09784bf0ae2244c07989f6825f0b2409741338bfa089c0cd8621064617543268ad5023504be4ff89fd0b061112092c86510c616a4433406b86e237546e74069849214ac2c7406788c20c9a032c2c9027a01ac033873d0266019403480050e9e10440a4406b80d6019c3a2406b80d604cc03280691b5e10440a3406b800a04cc6d7814a80cf050c0918067025e1acc092406780d61e8403380c50ec22d642738796825f05343954067829a019c00284770e39019e278806700ca0014097808a80d704f43b5806b015a054c062406b8f2604cc03580691b46112c09d4133826604fa0a9c30900ce01a417541519b7608b414b82fb065a041a0a6c4f909ea019c03587831b4200f20a5c57f0ea905262bd876c828f15fc2bd87a2828b0c8c37f413f827e1e1209ec13d02871e0c09fc47500ce01ac270413d85b204ca09dc7910ace1e32099c005026613d439a41338eae019c03284f1031e1e02097c18f007904b6572813c825313440504073859201ca08bc1170115049e535808a80072f045b78b27177a000c5e24037806e203a023c04704a90496278803c82470014045411d800a236a08bcd070189044e68181831a0d042e12b81fb1bdd03f61878b3d068209d408540ed81da03f2026c5f9009904462a382b0821709fc38b8b891a8e329c21981b11c25022e045811311ad022e045811111a9022e04588bb021619bc463410b8116042c45d408b8b06022c46e4113859215c446e4111859215ec46e410f841a09cc12682a103120daa086c4eb18890316164894d058e15c416e858312761f5c4a588e7074212fc062410b8ec60de427b803c821328c41848980820f003c174410581f6216a07ec2b5026903ce1d080c481e314a42a140df90ea227c1848878807b11fc01e82d912cd00f619c80f108fe037c4f18005007a232a078c57108fd037e2bd89e0807b00f44f3808b0afe27a201ec9670a7a1d8c106888702ee022c4f480df007a2514056834b13c900f610882090a2e14e43bc877d1a0e160c4ca803d06da13ec42780f70caa1a9c54086170869037e29e8211041208343b185170ef21df413f861900421c0c1a780df0cae1ad407889450606359c19f8341056609d40c1810681e305dc44382e104462e8c05689e481df194c21386ba81d7036c0c182d51a7903a61eb88dc81530c2405440e7968e0642072cb991add001e10f800709c1038e19b825481bb1a842c640d98c2616a45ad40d78592078a06ac82f0206243a062c2a70276049c31980d5018a1a6c0a88a9717de05245ae40d5876619ac1d68ad9005a04d425c40c58c662e82060c4d50a11009e1628026817f2c0445840b99796216a05bc05300d610a433c40b184b22a02057c31f05f102a62d485eb0c7e135c0d740a7870a007a052c3cd0cd502865068ac5014205e40a58a5a81432b140fa8a4a812f22cc0fb814d0282297a04acd791c02191a031c2c900c5006e115801a812706145d9818515c22c9a047c5ff18a20412044c03915e1021e4448103104501ee0b18d0280c32eac269807302bd017e1478da680bb162450d4059851e0ca46d34057820a0c6a008c6230b9215cc008405589aa3212025c20d048d006e298801a809314cc1f8403f888e051a001c03f000500f626384e2804f0a3c60582f8804b039c08e401b8522080a008c52d0111003e2e785cd0171001e1ed8d76800b0af4003857105a20012006c9e906f62742002c00f01ea0b2402c8007001a29ec1448005001e044c08583b109262d12007cdbf001b001c2b8800f09f60b2415e82d1001e13e400380050ade00342b9807a801f0b2c16482d1057a001c007856f004a006c1458975101e00440258301000e0014310864917fe093a012c2c90079003e003856f05960b2415e82d1001e13c400b8025055a0a9200dc007057a03a4002400f85960b2415e82d1001e01244ba400f80360a92006c56b000f0b4c15e8093001e003400284f709f6001c16885810af236fc266846300160cec12a83ad08320052003c00d012613cc27b84fb0512001c6df82d100bd001e0498005001e003453d8027065a0cac003400f81260a24164800f05a236c46df80f500b1003e04982c905960b4402a81ef011e133400b800f0fca23d40308c1c801f015c00782cb012636fc07a828905a20b24127821f012e0d0418082f902c2285c0c588611746219202bc05709f6003202cc01700b9015e0498289001a023c00782d100b236ec6df80870471003e168800d0126023c27982890592133400b8dbf0a9603d416581ef00ae0c041668095197e003c65980a080af32cc02b89f081431ffc4f8810d1111) (ReplayFast.packedGroup 6 0x8d20a2c5c9028906760938237011505262be8234805700ac1194147858a3032098c00502f104be6cc823280a301440b5412d8d12051a094c66f006102fe2bf85790ade16040188233046a145c33780bf09ee07c208cc377006104160fb89cf03f9038e10a823281a307dc10681f880df01bc12740bf817e14ea037c22d027e1604018806f0af208d428c876503e101be2c0803109f600142bc84f7046a022c01e8237025d006600585810af20ce416b84d31756006427d8073071a09540d181a5033a27aa00cc58105960b5c15f800b1756134c2bc80d7023200645aa838d0836095200cc2cb01ae00c411a8379039a1c0c0e4400b857e0b5c00584f90b0200c41288c0d068a093c13382550ade00642f480d109ee02b42de85bf197a362411f808d00de007409640d18bd2169410f8579046a1be409f4019801616046068255068a13e406884f71ada0b040468019026204a2005c4f9068e002c16b8461068e0b5c64c80e280170d1c27c8581014602d40df810509ee0bec691822d0bd215bc0054105868e079c60681d509f213c4165810480170524127800b1a59018e2788062848713dc278806300da04fc23a8c8303e10906139823b912200c2088c56f0465034e309833f068218f41f3863b019209bc0d880d280430c3c30a87170042050c13f8110847315ac1194237859230e211ac2c9141d0276164809c80ff0b2403f410585920412026c2c9009904961648124824f0b2409341098592042201bc2c9006d037e16480de81ab0b2406a42338592284a03ac2c900e908ae1648608810f0b24043422985921a62006c2c900190176164805c817b0b2405e422785922d4a112c2c90e65088e164874684430b243cc421d85921e9210cc2c90f4d084e164893284070b244ba4201859226020ffc2c9139507f6164890a83f30b2444241f7859223220fac2c912c907ce16489da83e30b244e841eb859221320f2c2c910b5078e164886483c30b2441141df859222d20e9c2c9115d074616488aa839b0b2446641cb859223d20e4c2c9121d071e164888883870b2444e41c18592224a0dcc2c910f106de164889e83670b2450d41af8592246a0d0c2c91305067e1648a3083370b244ee41998592256a0cbc2c914390656164892a83270b244f9418b8592250a0c4c2c910e90616164895882ff0b24475417d8592251a0bdc2c90ecd05e616488e282e30b24439416f859224a20b6c2c9107905ae164883682d30b244334165859221b20afc2c9104d0546164882e8297058c079413f8592285a065c505019504f62fc82ba827309bc5d8413381d61ad208fc3750061046e25b803081cf076407d80e6820f13d403640fd859227c2079c4f100d9006e51d828f00362f22078cb091892091460a4015802a0f6401840e98f6e1d8c3dc40e18f561d8c3d6407f800a04e403f40d38866054a067c4f300d902fe1bc803c804f189401340b1987a14fa02fc37700bd027e5cc81e8813b16942d7813c81331144018408586f200c2038c0e1028501b6038857f00e20214038809913f601b44b680050116019c079409992260b2416389fc810b15ec4fa408381f6045a038c2c913f901b616482d913f90006012800080bf1604018405186120392018c08313560264018809d0a8a01c44d781a100da087c0f4805f00a200c4480849f12c101b6127806c80bf0b1c1d440318062014604e89b2806300c404c8071135e16bc308806d000a22c424f863b11420c0402f80be806301c404289af0b5e1844036823d023e2d9c31d8639041206f401885e100a2098405d80f100ce333410c409985b20ea2036c06d1352027406780990f36220a04cc9a901a61cfc067809f075203842bf89af013216bc2f0869502ee09d40588313199a04fa070c6110a2e008449784a71711034e4d4879b019f027c002809d118a21a41d4857f005626ba04fc3a905b2027a05dc5af0c2218ec2ef8639037a00c42f082610295027e43b806d135200143cd88b0813b11141d440998a2e16bc308854f085e2ff204bc34d0299021603689a8810715c41d440718afe0ea2036c57b0751019e24f80fc80c308b4129806d010602140a8816f02da041a01fc08b1ade0312019c03f0066369201fc03f09e61874019803d13a201843828a0e80c318744e8803d0afa2f6c4d8404980162da201fc03f0c3a2eec019803d13a2121c1bd8375141e15f44d8403f807a13ec30e81230c46246c359885a806700f430e8033007e283c3108a130ec61874019803f141e00140748623123609fc3108a130c0e120c6e8403f8c3a01c2019c62307d1002e16b803309f200cc61582d903da3264069803f001613c41af400b86461cbc2fe8c9f0af21cb42c083af001613c418a8014807f3264007803309e20c8c099839e806700cc4e18197064600cc326841304d2038416c800f0592001464c811903c617542bc858100c100ce15f82d90646003c019803b007e19242fe8c9f032a0952019c69b0592203c04c84cd06462e4461582e1000a18d419c81ed00ce04640f180bb019e025c58f8b4914ae2d8c02781b904b600cc18c86c50d8e33dc360809d18fa113c13d400f823613d408d834502be027c0f2800f0091046e16b82bf05b20b24002811b01150416062885b020a32d44fe415f800a022c0f582d7057e0b6416480050237)))) (q (q (ReplayFast.packedGroup 6 0x87c5ac8161010212ac079408180c2001409f8081011a0b1406b408d969e087c5ac816100c2001404581f1053e00f42f986730b22100c0c781e48103018403dc005033901be1f0800515e6022a036c329004d006603280610032028c05a832102ea02bc17d8603045a033c0378347003a07141fb806c8033006403d8065015a0a54030824f04aa06b404082d703da0d1a03dc01d00320194030806f815a033c12a824f011a06b4055401980ca006400281b300ca022c00c8197015a04fc03085a900de01ec11a85190b52019437c821f00d6374c0d5407b842e15a42ef836900ba07941c38397007901be032801900f6093a032c06f003702b40cb81b3003608d409f80b3051e146403240b3827e06cc059801b046a1464002808b01ea030c07940b3821a0014059410d8366006c09f8235021a0d2c119410d836604fc002801b046a018428c808b023a064c08686730ae6021208ec28f00cb184c035401b8246019400d819680cb0184056813f023a01940d2816880cb15e4056813f023a047c0a5828f054e040c5dc8685072e30fc59285f30bde010c1b4806b042e068410c8233017a1d342a88177069a01920a5c06103c6067c1cb83bb06d2085c119411f823a02b409f81a50325047614d85790167047c01e401b8af20a6c056813f01660a3c00d831d046502ce08f80610116019c0a58193032a09fc056813f023a13dc05980f3018611d41f0851518fe150c0c38dc28297047c056813f007a05cc079411f80c2022c03381030e060a7c0b780f5015a04fa08ec7030329019e0f1816902a2019c0b6410d83ee064a07ac5f304fa17bc13f806b0329039610f80dc814f37ec09f407b843e01ea049ca9b09ae2a82011c023146a0854049409d97ee2fc426b8bb2811f0d6c044407d8e0e08d203dc159046500ee01e88df007501d628d8c37043e027201dc11f090d009610180050116149c015803b004a03140d7879716b22d3c311810c804b00ac07281e5004a007c053836900ba095c0f840258056001407281e5066a149c019802500fa01d432385a50bc209cc35981c680eb0014293802b006600940e681bf02aa15f403a403b8502149c62a802b003e07945dc803d01e6023c1c5849100f600ec18181ae81cb00ac0688281049e087c17681e51772052c01e40d1815a031204ac16b020605f203ec1f303c608a413581c280eb00cc232805d1756132c5b1810300ea0254632403b8c460a4c302402b80e613e40108005007602fc101802b06060b140d740738042031201dc03d011630340e780c48057008410180c5011606cc6fb80e50381003600687628043008427c80d08043080c08384f9007a01cc07a803b08e600ac0b78021023900ae025807d0ad600aa039c0f500e6012c03e81a1033e09cc2be84fb0476066a0b9c17301b21bb40b7417381b2080207ac579009500ee0398107051e00ec17c830100fa2a6407a403b800a058408384f9007a01cc025807d0af20afc07a8dfd0a060c040bc803b0341056609f80bd03d1012e27c8005009600f207cc20306d606ca07ac74b033e37dc0d0404b81ea08d403e82030096022a07ac2bf035e08d403e8add024503260e8830f03bd026e00281de80fb01840e0404b809601f4180803a80fb13ec1068d4703fa0dec058404b867201cc1338107041a351c239828f00760d0419f80b105420a740ea80c904da0df407a80f901fe12142f7828300960bf40b08dfd1b4206c4215809b02b212c2025c21f05e6069c208403b851e041c030818105f20bdc0b0821f02e608d410680b1009637f41bd837d06e609c46d08411007610ac03e858709bd05ce08381730af20a3c17c8161020e37f40398503033d05ce14782731bee0c0417c82f702c2087c6d0804b07b608d42b58233174604fc15b8db681a30afc091803d035e15d404fc2d7181901ce083807309f60122039c061007603441ed8073017e027c11980051b6e08d407ec1c10f36022a068c4f900c211d426d84ff00662e0405f8647013f16940d9820316960702039c06109f2001401d80bf0ad6055427d823507b615cc02e807301a21502030c0fd00c2027c5ac8b4f02c205cc10f84fb09f21e5c27f81f4813f0184002808b013e041c11a851903ff11d445181ae83eb37f425581fe80c303f4030813e8167066c05981f50e2e07f207ec107032e01bc0d984fb03e2077409f822d013a0f8a061c1ab0ebd027e3c584fb0af2027c08384f9032e04fc2b58233017a147c56680c3033618440ff80fd08e60c0457d85f681fb32ec0cd409f820e027c3cb8579020e1e2c002813f011613ec2b582330a3e09bc21e81fc813f13e411c857909fe1e2c09f809f07c21d346f580fc813f1e2c09f857909f607cc2d3809e84df1d4c134c5a70365027e2b5809f0465099e0cb820300e206ba131cdb7027d046e08d8cb284c32bdc0a4425d82a201ec0bf42598e0605ba0fbc179020605a207dc1f701f607aa059c1f30b52066a02dc6830b8e016c059856081a3101c06842578eba0702129c503032d094600281f9023214ea0fcc1f70e2607e2126c573046500c61cd8030848f0e740184245877e00c211fc4c5006108561e3803083cf0e8401841cd89aa13f2036c4ef00d905d60ba806c83930fcc03641bf89ca01b20b9c17300d9016e05f805a834b0eec11c41a38ec6) (q (ReplayFast.packedGroup 6 0x6dc0158234805b08d4053802d1b0608ca016cc0307b629ca014c0070052002400f81a1033e37dc0db402b841a04c2014c74b01e5006e0f3811080330c14183801f046a002408480138a7a0824108803b187e0532006c74b00410026003801b057e00ac00980090366003406240138486001a005c4f9000d002600384f7003200b4005852d00120f6c0098020803304fc01682bf005600bc014801903ba07ca00cc21d003100a60178007035616a4014402f833600841298d2a805b00b4017403387b60046008813e805f0afc0028235011606bc56e81c0805b15ac005402b8ade002e05f800a8053018c31c400b803e002a010c0f3000d002e0038063032e002c05e8afd0465007e003801b89ee0002005c00b0b02006c005857d046a001411980ad01f9006e005857d046a001411980fd000e002c2be8235000a08cc28b86170116007c00d8184803f08f4119801d001615f411a8339044202ea00ec00709ee00040cb401b975e11d4079400b8016005e27b80068017002c00b83ad05ae08cc268815b08ca01740f38c64801715e411a82330a2e001c0058250802f0b5c00b801d005a00a40178233000a001c15f801b09ee0004313805718ce008404483690706068a00dc02d000e04d4606853308f6007411984d109ee15f41bf8001046a0d9c3138517079e04dc01080090072024407981150209005e0e483ef07b60004009c25318e900462d285af025d001e0918049000d00360cb8075035d001e05f81b3001a00440dc8123005605b401e8007072e2b9c1b4801f04690046091829b005600341138007017e341c109801b00b20232007c05102d10036006802b03c900360038123007a00ac14d839706d2007c11a810f038202b40064007800a022c09f80070a3208d428f8238800f00f4238802b001e228c06a82c5000d003e015848901720014015848d001a00ac09f800f040600140ce8221051e0ca43428c3f164a00ec0218b0f05ee058410f815d0b1a16440eb85ab0b5a025a007c13f005600f4007800503be089c0088d070425004601582270342005c0a4811a801f00ac007803d0022048c09f8033006e16a400940378e1a0662009c103054200dc184831102f62ee41cb8c3f164a03742f980430b160d3420f801319be1ae46f085ef031e198c31c403b84ea076c1a140378c7617bc5dc4033827e05a40b581eb0152033a008c03d017e00ac00d8005002205a411281e1024a057c2f880d307ce184c1b583130622032c31c4011800a02fc00d803d027e004411a808b002e009608781b6802f11c428c86130bee09f40354011800a00f42be808b0206046a007c03d017e04fc015800f0b52004400b817b02d600140e98bb9012a1a141cb8c3f0bea0a0c01b80dd00860dbc07585e30d6a042a00bc0bf0056003c09f867b002e04fc05f802b001e16a438b801106260c44002808b017e006c012816108e200ac01985f108a611341b58037020603fc1128152806f123414f85f3046100ce015822303c2021c0c782a1091a30fc59280dd00ee37841b78132804b0c0401580bf00360094043817101ca2c8a012c30104e601a410f8b2305fe019c13e8bb8802f00ac238803b000a089c1304011817e00ac007801102da1c3404d4011827e0c2433d400f82d2003c0cc870d0245003e0d0801b036e09cc03c821b043e003c0ca86b31bee08bc0bc400f851e37dc180850f05fe29a40bc400d846e045a003cc0d007a03fc00b86fa8003000405f81b2800307c4000813f017e001c3ca8bcf049a0462003c2350ad608cc2d3857d001d00060038001040600cc0128235001a1724616821f18ee0042006c23301e60032012c001017e0092003c033000a022c1408001017e001c119861708ea37440128234801f01742ef400782aa0154154400180660004007800505c2093c1a3821f060200fa000c0330246070403e8123000e041c07981c103e2079403c82370001001e01b8123006611d400381e509f2012601e83e7013d00de01b8122802300440d74037805600cc0f881c104060794683810f00f208dc11a857d00da03ca019c03301e603140108049057e0b140f78037002e133403f4049818a008403d4033800a012406280330042057a024c06f00660184062807303c207ac040813f01320124119879b046a05b42be8240813305142e4816d1bee0c0437f408188ea0f84695840b0e9a13fc0b68233074e37da037c033018a02fc01081e2806702fc0d980c501020ca4037800500c202fc0f882030382022c110807904e611d4124833f02ae087c0fd825f041630fc59180f902c2075c0194081824606bc037800500c202fc0d981f10406070411081271bee09cc6a3830d08ea040407b830b068608140c1803383b60f742704001806600142938335000101be00282bf05ae3034045870b035d01b604c875d08120da408c83e1046a007c09f406181a203140248005011604fc05f808100c201bc5a7821f01ba01b4134823280df0014045806f017e0962037c00501161c0c0fe80f307c201bc695874d0b4a13fc5658232811b1c0c0e54061810204fc04680bf036601840f880a301e611d463f818303c9028e0308005011607c4110820303ca06bc1a08343020230fc185830d04ea03cc0ff8d2b0a42148c280814c811b0184002808d01f6051a046c13f169e) (ReplayFast.packedGroup 5 0x427c84f7000a002c16e8089001b00042c18571075a0052005c0010afe160c2324009808e12740228254800f000427b8391162a04d4002861f056a023a000c0090af2007400b800701e6000406c83e300661bd2000c0010012067c0f984750a06184c31c84db190616941ed826280130074010850308ea184c00280090016003402580190026007c11a874b02ce136c26e830f0626037c0e9804d054206a425980db0021003600c801d00160084281847509ba05840068309061e0c040078189161e05c2007c00b001e160400d4011809e08345b280b1053a0504020834d050604b4095400d801a0072005c1230016008401580110012007c032801d0042004c18080250c2611d428183e318ea34ac25985a507b604fc090859b0c0204f2008c019046a002c00e80710012007c03280110041009600c8017003e066c184818a801f009411a80050042009c04580070ec608cc2b781b309f2003a013c025003e00240328021002e006411a81190336059c0c54025800a005c00f802104a6030411a81f9023204a42a082330ade119402e822b1866103422b85e48037006401280288033002400f801900ca084c005816d0036068200cc235001200bc0dc40118abe0972007c01f00120194013823d0056003c01d84750032136c56883db0332036400883e2803306f411a801f0a7a082423a85010a0608640cc81630e1e0c1400c84e107ca053a015c009003e0194013800f005a1d2c0cc4027803e00240b681a104ca084a009c00b0025006e003826501e5004e00985810035004e004801f004e019411a802b000a022c0078013033201c40bf82c501063032009c235003e014c0dd819f027200b418380130ae6091c0188018805b044c1a0400f80120194007402b8012080a013c235001200b40158027004a00be002871303bd00960028235004a1c4c0af4025846a00bc6068025006e043c0d9403780120b140644025803e08d40cf802502f100be0ec836b01ce236a013c009003e00ac0168301046a06e406f81b7038607841888313061e05c40028165004e004e0298233074a0e8c009402b838200ac0168017046a001c01781eb000a057c10680f3053a32e437a850303ba0a1414184030ee21a4c208402f805e005c11a800503f100be11a805f0bb600b40298235005e1d7421180ef0436087c3ca876301c604fa017c02d046a01e402980090eba29cc2118351031a06440da80db005e083c103820d01d600dc1a1809a806f096c06680b6805f1d7412581570a7e37ec066851d0ce100ae00b801f005608d2016c017003e08d4014800d0057066c0b481b70056017c016402b803e))) (q (ReplayFast.packedGroup 3 0x4076800505b207bc23282c70532028406380e901c203c401182f514720914530400d8ae20002005c0010ae20292004c0010936124431886050a2a13dc58a800309f21d041b482d903de03cc05f80090142000400287bf08ca0b640f782c70ae203840118be7027614ec007801110261f8424f87ca8013000427b8b15058e04d2001c0030015001e27b80bf08ca0032001c491001213e400080f3093613dc24082d9000a0b7416381ef0b0615ec318857f0ae20e44003839906b61194127834906ae028417080ad05de0bd413e87bf018e016c00180c101260a7c01a809c80231d8c40b400f90361f8c0a187cc8017) (q (ReplayFast.packedGroup 2 0x3c000808b007a1ed4008400f8002003c01e40138016000c11f800f002300240038806800700f4000c0030c660002007c0850ec5002e2c18000801315ec00040038002160c00080070af6000a003c2dd0001000e27c8003000a022400340038002000c27c84f706d21d0424d8b1518120024005800d0afe) (ReplayFast.packedGroup 1 0x160014004800d000600040038a0b0002022c0428c1f047e1dca000c0130016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21854 : (runProg 6 (evenMask 217) (s21854,get4 s21854 0) p21854).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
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
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h43 h46 h48 h54 h58 h61 h64 h84 h92 h94 h107 h110 h112 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u83 := (R u116 (R u92 (R u84 Z1005 84) 92) 116)
  have u82 := (R u116 (R u92 (R u84 Z1011 84) 92) 116)
  have u88 := (R u116 (R u92 (R u84 Z1014 84) 92) 116)
  have u68 := (R u116 (R u92 (R u84 Z1016 84) 92) 116)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s21854 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4876 u48 48) u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z856 65),Z5826,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1928,(R Z7503 u82 82),Z1928,Z1928⟩,(R u121 Z2962 121)⟩,⟨⟨Z285,Z5256,Z285,Z285⟩,⟨(R u57 Z1242 57),(R (R Z6811 u68 68) u83 83),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2136,Z3413⟩,⟨⟨Z457,Z5450,Z457,Z457⟩,⟨Z1553,Z7002,Z1553,Z1553⟩,(R u43 Z2412 43),(R (R Z3947 u48 48) u112 112)⟩,⟨⟨Z652,Z5650,Z652,Z652⟩,⟨Z1744,(R Z7220 u83 83),Z1744,Z1744⟩,(R u116 (R u84 Z2711 84) 116),Z4583⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4903,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1032,Z5858,Z1032,Z1032⟩,⟨(R u7 Z1981 7),(R Z7598 u83 83),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z3055 121)⟩,⟨⟨(R u71 Z319 71),Z5315,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z6875 u68 68),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,(R u43 Z2196 43),Z3491⟩,⟨⟨Z493,Z5498,Z493,Z493⟩,⟨Z1582,(R Z7054 u82 82),Z1582,Z1582⟩,(R u57 Z2524 57),Z4062⟩,⟨⟨(R u110 Z691 110),(R (R Z5680 u48 48) u112 112),(R u110 Z691 110),(R u110 Z691 110)⟩,⟨(R u43 Z1773 43),Z7274,(R u43 Z1773 43),(R u43 Z1773 43)⟩,(R (R Z2770 u118 118) u125 125),(R (R Z4671 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4994,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1079,(R Z6725 u68 68),Z1079,Z1079⟩,⟨(R u71 Z2019 71),(R Z7701 u88 88),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3254⟩,⟨⟨(R u7 Z337 7),Z5360,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u92 Z1426 92),Z6900,(R u92 Z1426 92),(R u92 Z1426 92)⟩,(R u43 Z2252 43),Z3548⟩,⟨⟨Z550,Z5530,Z550,Z550⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z7110,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),Z4216⟩,⟨⟨(R u71 Z736 71),Z5703,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1829,(R Z7327 u83 83),Z1829,Z1829⟩,Z2855,Z4797⟩⟩,⟨⟨⟨(R Z164 u20 20),Z5049,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u7 Z1146 7),(R Z6756 u68 68),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2069,Z7808,Z2069,Z2069⟩,Z3352⟩,⟨⟨(R u1 Z398 1),Z5415,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1447,Z6927,Z1447,Z1447⟩,(R (R (R Z2320 u46 46) u61 61) u173 173),Z3689⟩,⟨⟨Z599,Z5594,Z599,Z599⟩,⟨(R u65 Z1701 65),Z7158,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2656,(R (R Z4343 u48 48) u112 112)⟩,⟨⟨(R Z783 u48 48),(R (R Z5768 u48 48) u112 112),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1879,Z7454,Z1879,Z1879⟩,(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),Z4832⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4884 u48 48) u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z873,Z5837,Z873,Z873⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R Z7515 u82 82) u88 88),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,(R u57 Z3019 57)⟩,⟨⟨Z293,Z5275,Z293,Z293⟩,⟨(R u121 Z1268 121),(R Z6852 u68 68),(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R (R (R Z2159 u46 46) u58 58) u170 170),Z3427⟩,⟨⟨Z472,(R (R Z5457 u48 48) u112 112),Z472,Z472⟩,⟨Z1557,Z7017,Z1557,Z1557⟩,(R (R Z2448 u107 107) u112 112),Z3990⟩,⟨⟨Z663,(R (R Z5656 u48 48) u112 112),Z663,Z663⟩,⟨Z1757,Z7232,Z1757,Z1757⟩,Z2735,(R (R Z4649 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4952,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1051,Z5866,Z1051,Z1051⟩,⟨(R u7 Z1990 7),(R Z7608 u83 83),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188)⟩,⟨⟨(R u71 Z324 71),(R (R Z5320 u48 48) u112 112),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1352,Z6886,Z1352,Z1352⟩,(R u43 Z2207 43),Z3501⟩,⟨⟨(R u43 Z512 43),Z5506,(R u43 Z512 43),(R u43 Z512 43)⟩,⟨Z1592,Z7064,Z1592,Z1592⟩,(R u121 Z2541 121),Z4092⟩,⟨⟨Z705,(R (R Z5687 u48 48) u112 112),Z705,Z705⟩,⟨(R Z1813 u107 107),Z7287,(R Z1813 u107 107),(R Z1813 u107 107)⟩,Z2827,Z4739⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4999,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z6732 u68 68),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z2030,(R Z7713 u88 88),Z2030,Z2030⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u7 Z342 7),Z5371,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u92 Z1430 92),(R Z6906 u88 88),(R u92 Z1430 92),(R u92 Z1430 92)⟩,Z2262,Z3611⟩,⟨⟨Z557,Z5550,Z557,Z557⟩,⟨Z1659,(R Z7124 u88 88),Z1659,Z1659⟩,Z2629,Z4248⟩,⟨⟨(R u71 Z745 71),(R (R Z5710 u48 48) u112 112),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1839 u52 52) u164 164),Z7370,(R (R Z1839 u52 52) u164 164),(R (R Z1839 u52 52) u164 164)⟩,Z2862,(R (R Z4806 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5196,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1171 71),(R Z6761 u68 68),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2079,Z7829,Z2079,Z2079⟩,Z3359⟩,⟨⟨(R u65 Z422 65),Z5425,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z6941,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,Z2332,Z3756⟩,⟨⟨Z621,Z5615,Z621,Z621⟩,⟨Z1712,(R Z7174 u82 82),Z1712,Z1712⟩,(R u116 Z2695 116),Z4416⟩,⟨⟨Z796,(R (R Z5772 u48 48) u112 112),Z796,Z796⟩,⟨Z1894,Z7464,Z1894,Z1894⟩,(R (R (R Z2928 u88 88) u118 118) u128 128),Z4841⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4888 u48 48) u112 112),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z884,(R (R Z5842 u48 48) u112 112),Z884,Z884⟩,⟨Z1954,(R Z7538 u82 82),Z1954,Z1954⟩,(R u57 Z3029 57)⟩,⟨⟨Z298,(R (R Z5294 u48 48) u112 112),Z298,Z298⟩,⟨(R u121 Z1276 121),(R Z6858 u68 68),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u110 Z2167 110),Z3445⟩,⟨⟨Z485,Z5472,Z485,Z485⟩,⟨Z1562,Z7038,Z1562,Z1562⟩,(R (R Z2452 u107 107) u112 112),Z4012⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5661,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1761,Z7258,Z1761,Z1761⟩,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R Z4655 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4965,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1064,Z5872,Z1064,Z1064⟩,⟨(R u7 Z1996 7),(R Z7623 u83 83),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u116 (R u92 Z3106 92) 116)⟩,⟨⟨(R u71 Z329 71),Z5340,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1363 u28 28) u155 155),(R Z6890 u88 88),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,(R (R u43 Z2213 43) u171 171),Z3517⟩,⟨⟨Z540,Z5515,Z540,Z540⟩,⟨Z1601,Z7075,Z1601,Z1601⟩,(R u121 Z2548 121),Z4108⟩,⟨⟨(R u7 Z714 7),(R (R Z5691 u48 48) u112 112),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1817 u107 107),Z7300,(R Z1817 u107 107),(R Z1817 u107 107)⟩,Z2832,Z4772⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5019,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R Z1126 u88 88) u94 94) u118 118),(R Z6740 u68 68),(R (R (R Z1126 u88 88) u94 94) u118 118),(R (R (R Z1126 u88 88) u94 94) u118 118)⟩,⟨Z2042,Z7769,Z2042,Z2042⟩,Z3317⟩,⟨⟨(R u71 Z364 71),Z5393,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u92 (R u84 Z1434 84) 92),Z6912,(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,(R (R Z2293 u107 107) u112 112),Z3649⟩,⟨⟨(R u92 Z575 92),Z5575,(R u92 Z575 92),(R u92 Z575 92)⟩,⟨(R u1 Z1672 1),Z7146,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R Z2635 u52 52) u179 179),Z4265⟩,⟨⟨(R u71 Z751 71),(R (R Z5736 u48 48) u112 112),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u116 Z1850 116),Z7379,(R u116 Z1850 116),(R u116 Z1850 116)⟩,Z2872,Z4812⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5215 u48 48) u112 112),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1196,(R Z6785 u68 68),Z1196,Z1196⟩,(R u57 (R u43 Z2086 43) 57),Z3376⟩,⟨⟨(R u65 Z430 65),(R (R Z5436 u48 48) u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1485,(R Z6959 u83 83),Z1485,Z1485⟩,(R u126 (R u110 Z2380 110) 126),Z3825⟩,⟨⟨Z632,(R (R Z5632 u48 48) u112 112),Z632,Z632⟩,⟨Z1718,Z7190,Z1718,Z1718⟩,(R u116 (R u84 Z2701 84) 116),(R (R Z4485 u48 48) u112 112)⟩,⟨⟨(R Z808 u112 112),Z5786,(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1909,Z7474,Z1909,Z1909⟩,(R u57 Z2945 57),Z4845⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4896,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z938 u20 20),(R (R Z5849 u48 48) u112 112),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u110 Z1965 110),(R Z7557 u82 82),(R u110 Z1965 110),(R u110 Z1965 110)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u7 Z314 7),Z5305,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1282,(R Z6866 u68 68),Z1282,Z1282⟩,Z2177,Z3470⟩,⟨⟨Z489,(R (R Z5490 u48 48) u112 112),Z489,Z489⟩,⟨Z1577,Z7045,Z1577,Z1577⟩,(R u57 Z2512 57),Z4044⟩,⟨⟨Z683,Z5667,Z683,Z683⟩,⟨Z1765,Z7267,Z1765,Z1765⟩,Z2764,(R (R Z4665 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4978,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1073,(R (R Z6717 u68 68) u82 82),Z1073,Z1073⟩,⟨(R u71 Z2012 71),(R Z7636 u88 88),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R (R Z3232 u61 61) u64 64) u191 191)⟩,⟨⟨(R u71 Z333 71),Z5355,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1386,Z6895,Z1386,Z1386⟩,(R u43 Z2245 43),Z3524⟩,⟨⟨(R Z545 u107 107),Z5524,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1606,(R Z7090 u82 82),Z1606,Z1606⟩,Z2560,Z4192⟩,⟨⟨(R u7 Z722 7),Z5696,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1822,(R (R Z7309 u82 82) u88 88),Z1822,Z1822⟩,Z2851,Z4779⟩⟩,⟨⟨⟨Z156,(R (R Z5039 u48 48) u112 112),Z156,Z156⟩,⟨(R u7 Z1135 7),(R Z6745 u68 68),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2054 u48 48),Z7783,(R Z2054 u48 48),(R Z2054 u48 48)⟩,Z3323⟩,⟨⟨(R u1 Z389 1),(R (R Z5399 u48 48) u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u92 (R u84 Z1438 84) 92),Z6920,(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,Z2313,Z3665⟩,⟨⟨(R u92 Z584 92),Z5584,(R u92 Z584 92),(R u92 Z584 92)⟩,⟨(R u65 Z1694 65),Z7152,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u116 Z2644 116),Z4316⟩,⟨⟨Z770,Z5748,Z770,Z770⟩,⟨(R Z1866 u68 68),(R Z7419 u83 83),(R Z1866 u68 68),(R Z1866 u68 68)⟩,Z2877,Z4824⟩⟩,⟨⟨⟨Z267,Z5245,Z267,Z267⟩,⟨(R Z1205 u20 20),(R Z6789 u68 68),(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R u121 Z2115 121),Z3385⟩,⟨⟨Z450,Z5444,Z450,Z450⟩,⟨(R (R Z1496 u94 94) u125 125),Z6978,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R u126 (R u110 Z2393 110) 126),Z3895⟩,⟨⟨Z646,Z5641,Z646,Z646⟩,⟨Z1726,(R Z7203 u82 82),Z1726,Z1726⟩,(R u116 (R u84 Z2705 84) 116),(R (R Z4561 u48 48) u112 112)⟩,⟨⟨(R u1 Z814 1),(R (R Z5819 u48 48) u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1921,Z7483,Z1921,Z1921⟩,(R u121 Z2955 121),(R (R Z4852 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4878,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z859 u82 82) u83 83),Z5830,(R (R Z859 u82 82) u83 83),(R (R Z859 u82 82) u83 83)⟩,⟨Z1931,(R Z7505 u82 82),Z1931,Z1931⟩,(R u121 Z2963 121)⟩,⟨⟨Z287,Z5257,Z287,Z287⟩,⟨(R u57 Z1244 57),(R (R Z6814 u68 68) u83 83),(R u57 Z1244 57),(R u57 Z1244 57)⟩,Z2138,Z3415⟩,⟨⟨Z459,Z5451,Z459,Z459⟩,⟨Z1554,Z7005,Z1554,Z1554⟩,(R u43 Z2413 43),Z3976⟩,⟨⟨Z653,Z5652,Z653,Z653⟩,⟨Z1746,(R Z7223 u83 83),Z1746,Z1746⟩,(R u116 (R u84 Z2712 84) 116),(R (R Z4623 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4935,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1044,Z5860,Z1044,Z1044⟩,⟨(R u7 Z1984 7),(R Z7601 u83 83),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z3057 121)⟩,⟨⟨(R u71 Z320 71),Z5316,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u92 Z1317 92),(R Z6878 u68 68),(R u92 Z1317 92),(R u92 Z1317 92)⟩,(R u43 Z2198 43),Z3495⟩,⟨⟨Z499,Z5501,Z499,Z499⟩,⟨Z1583,Z7056,Z1583,Z1583⟩,(R u57 Z2525 57),Z4064⟩,⟨⟨(R u110 Z693 110),Z5681,(R u110 Z693 110),(R u110 Z693 110)⟩,⟨(R u43 Z1779 43),Z7275,(R u43 Z1779 43),(R u43 Z1779 43)⟩,(R Z2771 u125 125),Z4683⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4995 u48 48) u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1082,(R Z6726 u68 68),Z1082,Z1082⟩,⟨(R u71 Z2021 71),(R Z7704 u88 88),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3255⟩,⟨⟨(R u7 Z339 7),Z5361,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u92 Z1427 92),Z6901,(R u92 Z1427 92),(R u92 Z1427 92)⟩,Z2256,Z3550⟩,⟨⟨Z551,Z5540,Z551,Z551⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z7120 u88 88),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,(R (R (R Z2611 u82 82) u118 118) u122 122),Z4224⟩,⟨⟨(R u71 Z739 71),Z5704,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1831,(R Z7346 u88 88),Z1831,Z1831⟩,Z2856,Z4799⟩⟩,⟨⟨⟨(R Z166 u20 20),Z5052,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u7 Z1148 7),(R Z6757 u68 68),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2072,Z7814,Z2072,Z2072⟩,Z3353⟩,⟨⟨(R u65 Z415 65),Z5417,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1461,Z6928,Z1461,Z1461⟩,(R (R Z2321 u61 61) u173 173),Z3691⟩,⟨⟨Z609,Z5596,Z609,Z609⟩,⟨(R u65 Z1703 65),Z7163,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R Z2665 u83 83),Z4352⟩,⟨⟨(R Z784 u48 48),(R (R Z5769 u48 48) u112 112),(R Z784 u48 48),(R Z784 u48 48)⟩,⟨Z1883,Z7457,Z1883,Z1883⟩,(R (R (R Z2902 u54 54) u64 64) u184 184),Z4833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4885 u48 48) u112 112),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z881,(R (R Z5838 u48 48) u112 112),Z881,Z881⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R Z7518 u82 82) u88 88),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,(R u57 Z3020 57)⟩,⟨⟨Z294,(R (R Z5285 u48 48) u112 112),Z294,Z294⟩,⟨(R u121 Z1270 121),(R Z6855 u68 68),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R (R Z2160 u58 58) u170 170),Z3428⟩,⟨⟨Z476,Z5462,Z476,Z476⟩,⟨Z1558,Z7018,Z1558,Z1558⟩,(R (R Z2449 u107 107) u112 112),Z3992⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5657,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1758,Z7235,Z1758,Z1758⟩,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R Z4650 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4953,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1054,Z5868,Z1054,Z1054⟩,⟨(R u7 Z1992 7),(R Z7612 u83 83),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188)⟩,⟨⟨(R u71 Z326 71),Z5325,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1355,(R Z6887 u82 82),Z1355,Z1355⟩,(R u43 Z2208 43),Z3503⟩,⟨⟨Z514,Z5508,Z514,Z514⟩,⟨Z1594,Z7070,Z1594,Z1594⟩,(R u121 Z2542 121),(R (R Z4095 u48 48) u112 112)⟩,⟨⟨(R u7 Z707 7),(R (R Z5688 u48 48) u112 112),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1814,Z7289,Z1814,Z1814⟩,Z2828,Z4745⟩⟩,⟨⟨⟨Z88,Z5000,Z88,Z88⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z6733 u68 68),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z2031,(R Z7714 u88 88),Z2031,Z2031⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u7 Z343 7),(R (R Z5375 u48 48) u112 112),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u92 (R u84 Z1431 84) 92),Z6909,(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,(R (R Z2289 u107 107) u112 112),Z3613⟩,⟨⟨Z559,(R (R Z5567 u48 48) u112 112),Z559,Z559⟩,⟨(R u1 Z1663 1),Z7140,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2632,Z4254⟩,⟨⟨(R u71 Z746 71),Z5715,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1846,Z7373,Z1846,Z1846⟩,Z2863,Z4807⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5201 u48 48) u112 112),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1175 71),(R Z6764 u68 68),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2081 u112 112),Z7837,(R Z2081 u112 112),(R Z2081 u112 112)⟩,Z3372⟩,⟨⟨(R u65 Z424 65),Z5429,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z6942,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,Z2334,Z3822⟩,⟨⟨Z625,Z5616,Z625,Z625⟩,⟨Z1714,Z7176,Z1714,Z1714⟩,(R u116 (R u84 Z2696 84) 116),(R (R Z4443 u48 48) u112 112)⟩,⟨⟨Z798,(R (R Z5773 u48 48) u112 112),Z798,Z798⟩,⟨Z1895,Z7468,Z1895,Z1895⟩,(R u57 Z2939 57),(R (R Z4842 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4891,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z885 u20 20),(R (R Z5845 u48 48) u112 112),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1957,(R Z7542 u82 82),Z1957,Z1957⟩,(R u57 (R u43 Z3030 43) 57)⟩,⟨⟨(R u7 Z304 7),(R (R Z5296 u48 48) u112 112),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 Z1277 121),(R Z6859 u68 68),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u110 Z2169 110),Z3446⟩,⟨⟨Z486,(R (R Z5481 u48 48) u112 112),Z486,Z486⟩,⟨Z1563,Z7041,Z1563,Z1563⟩,(R Z2453 u107 107),(R (R Z4022 u48 48) u112 112)⟩,⟨⟨Z679,Z5664,Z679,Z679⟩,⟨Z1762,Z7261,Z1762,Z1762⟩,Z2757,(R (R Z4659 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4966,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1067,(R Z6713 u68 68),Z1067,Z1067⟩,⟨(R u7 Z1997 7),(R Z7624 u83 83),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u116 (R u92 Z3117 92) 116)⟩,⟨⟨(R u71 Z330 71),(R (R Z5345 u48 48) u112 112),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1364 u28 28) u155 155),Z6892,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,(R (R u43 Z2215 43) u171 171),Z3519⟩,⟨⟨(R Z541 u107 107),Z5519,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1602,Z7077,Z1602,Z1602⟩,(R u121 Z2550 121),Z4113⟩,⟨⟨(R u7 Z716 7),(R (R Z5692 u48 48) u112 112),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1818,Z7302,Z1818,Z1818⟩,Z2836,Z4774⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5036 u48 48) u112 112),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R Z1127 u82 82) u94 94) u118 118),(R Z6741 u68 68),(R (R (R Z1127 u82 82) u94 94) u118 118),(R (R (R Z1127 u82 82) u94 94) u118 118)⟩,⟨Z2046,Z7772,Z2046,Z2046⟩,Z3318⟩,⟨⟨(R u71 Z369 71),Z5395,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u92 (R u84 Z1435 84) 92),Z6913,(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,(R Z2294 u112 112),Z3651⟩,⟨⟨(R u92 Z578 92),Z5576,(R u92 Z578 92),(R u92 Z578 92)⟩,⟨(R Z1680 u161 161),Z7147,(R Z1680 u161 161),(R Z1680 u161 161)⟩,(R (R Z2637 u52 52) u179 179),Z4276⟩,⟨⟨Z754,(R (R Z5737 u48 48) u112 112),Z754,Z754⟩,⟨(R u116 Z1852 116),(R Z7404 u82 82),(R u116 Z1852 116),(R u116 Z1852 116)⟩,Z2873,Z4813⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5220,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1197,(R Z6786 u68 68),Z1197,Z1197⟩,(R u57 Z2089 57),Z3378⟩,⟨⟨(R u65 Z431 65),Z5437,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1487,(R Z6964 u83 83),Z1487,Z1487⟩,(R u126 (R u110 Z2382 110) 126),Z3854⟩,⟨⟨Z635,(R (R Z5634 u48 48) u112 112),Z635,Z635⟩,⟨Z1720,(R Z7191 u88 88),Z1720,Z1720⟩,(R u116 (R u84 Z2702 84) 116),(R (R Z4486 u48 48) u112 112)⟩,⟨⟨(R Z809 u112 112),Z5788,(R Z809 u112 112),(R Z809 u112 112)⟩,⟨Z1914,Z7475,Z1914,Z1914⟩,(R u57 Z2946 57),Z4846⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4897,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z940 u20 20),(R (R Z5850 u48 48) u112 112),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u110 Z1968 110),(R Z7561 u82 82),(R u110 Z1968 110),(R u110 Z1968 110)⟩,(R u57 (R u43 Z3034 43) 57)⟩,⟨⟨(R u7 Z315 7),Z5308,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1288,(R Z6869 u68 68),Z1288,Z1288⟩,(R u110 Z2180 110),Z3471⟩,⟨⟨Z490,(R (R Z5492 u48 48) u112 112),Z490,Z490⟩,⟨Z1579,Z7046,Z1579,Z1579⟩,(R u57 Z2515 57),Z4056⟩,⟨⟨(R u110 Z685 110),Z5668,(R u110 Z685 110),(R u110 Z685 110)⟩,⟨(R u43 Z1767 43),Z7268,(R u43 Z1767 43),(R u43 Z1767 43)⟩,(R (R Z2766 u118 118) u125 125),(R (R Z4666 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4979,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1075,(R Z6719 u68 68),Z1075,Z1075⟩,⟨(R u71 Z2013 71),(R Z7639 u88 88),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R (R (R Z3233 u61 61) u64 64) u191 191)⟩,⟨⟨Z334,(R (R Z5356 u48 48) u112 112),Z334,Z334⟩,⟨(R Z1393 u83 83),Z6896,(R Z1393 u83 83),(R Z1393 u83 83)⟩,(R u43 Z2246 43),Z3545⟩,⟨⟨Z546,(R (R Z5525 u48 48) u112 112),Z546,Z546⟩,⟨Z1614,(R Z7099 u83 83),Z1614,Z1614⟩,(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),Z4196⟩,⟨⟨(R u7 Z723 7),Z5698,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1823,(R Z7313 u82 82),Z1823,Z1823⟩,Z2852,Z4782⟩⟩,⟨⟨⟨Z159,(R (R Z5040 u48 48) u112 112),Z159,Z159⟩,⟨(R u7 Z1137 7),(R Z6749 u68 68),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2055 u48 48),Z7787,(R Z2055 u48 48),(R Z2055 u48 48)⟩,Z3325⟩,⟨⟨(R u1 Z392 1),(R (R Z5400 u48 48) u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u92 Z1439 92),(R Z6921 u88 88),(R u92 Z1439 92),(R u92 Z1439 92)⟩,(R (R (R Z2316 u46 46) u61 61) u173 173),Z3666⟩,⟨⟨(R u92 Z588 92),Z5586,(R u92 Z588 92),(R u92 Z588 92)⟩,⟨(R u65 Z1695 65),Z7153,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u116 Z2645 116),Z4330⟩,⟨⟨Z772,Z5750,Z772,Z772⟩,⟨Z1871,Z7427,Z1871,Z1871⟩,Z2878,Z4825⟩⟩,⟨⟨⟨Z268,Z5247,Z268,Z268⟩,⟨(R Z1207 u20 20),(R (R Z6794 u68 68) u82 82),(R Z1207 u20 20),(R Z1207 u20 20)⟩,(R u121 Z2117 121),Z3386⟩,⟨⟨Z452,(R (R Z5447 u48 48) u112 112),Z452,Z452⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z6983 u88 88),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R u126 (R u110 Z2394 110) 126),Z3915⟩,⟨⟨Z647,Z5642,Z647,Z647⟩,⟨Z1729,(R (R Z7204 u82 82) u88 88),Z1729,Z1729⟩,(R u116 (R u84 Z2707 84) 116),(R (R Z4562 u48 48) u112 112)⟩,⟨⟨(R u1 Z817 1),(R (R Z5820 u48 48) u112 112),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1923,Z7485,Z1923,Z1923⟩,(R u121 Z2956 121),Z4857⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4881,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z869,Z5833,Z869,Z869⟩,⟨Z1937,(R Z7508 u82 82),Z1937,Z1937⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨Z290,Z5266,Z290,Z290⟩,⟨(R u57 Z1245 57),(R (R Z6818 u68 68) u88 88),(R u57 Z1245 57),(R u57 Z1245 57)⟩,Z2151,Z3422⟩,⟨⟨Z460,Z5452,Z460,Z460⟩,⟨Z1555,Z7009,Z1555,Z1555⟩,(R u43 Z2418 43),Z3984⟩,⟨⟨Z654,Z5653,Z654,Z654⟩,⟨Z1752,(R Z7227 u88 88),Z1752,Z1752⟩,(R u116 Z2713 116),Z4643⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4940,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1046,Z5862,Z1046,Z1046⟩,⟨(R u7 Z1986 7),(R Z7604 u83 83),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u71 Z321 71),Z5317,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R Z1339 u82 82) u94 94) u122 122),Z6884,(R (R (R Z1339 u82 82) u94 94) u122 122),(R (R (R Z1339 u82 82) u94 94) u122 122)⟩,(R u43 Z2200 43),Z3498⟩,⟨⟨(R u43 Z500 43),Z5502,(R u43 Z500 43),(R u43 Z500 43)⟩,⟨Z1584,Z7060,Z1584,Z1584⟩,(R u121 Z2535 121),Z4082⟩,⟨⟨(R u110 Z696 110),Z5683,(R u110 Z696 110),(R u110 Z696 110)⟩,⟨(R u43 Z1782 43),Z7278,(R u43 Z1782 43),(R u43 Z1782 43)⟩,Z2825,Z4724⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4996,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1088,(R Z6727 u68 68),Z1088,Z1088⟩,⟨(R u71 Z2022 71),(R Z7705 u88 88),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3257⟩,⟨⟨(R u7 Z340 7),Z5362,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u92 (R u84 Z1428 84) 92),(R Z6903 u82 82),(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,Z2257,Z3609⟩,⟨⟨Z553,(R (R Z5544 u48 48) u112 112),Z553,Z553⟩,⟨(R u92 Z1638 92),(R Z7121 u88 88),(R u92 Z1638 92),(R u92 Z1638 92)⟩,Z2613,(R (R Z4227 u48 48) u112 112)⟩,⟨⟨(R u71 Z740 71),Z5705,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1833,Z7365,Z1833,Z1833⟩,Z2858,Z4800⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5054,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1149 7),(R Z6759 u68 68),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2077 u112 112),Z7823,(R Z2077 u112 112),(R Z2077 u112 112)⟩,Z3355⟩,⟨⟨(R u65 Z418 65),Z5419,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1464,Z6934,Z1464,Z1464⟩,(R u110 Z2323 110),Z3696⟩,⟨⟨Z615,Z5606,Z615,Z615⟩,⟨(R u65 Z1704 65),Z7164,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u116 Z2693 116),(R (R Z4396 u48 48) u112 112)⟩,⟨⟨Z787,(R (R Z5770 u48 48) u112 112),Z787,Z787⟩,⟨Z1888,Z7461,Z1888,Z1888⟩,(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),Z4836⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4886 u48 48) u112 112),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z882,(R (R Z5839 u48 48) u112 112),Z882,Z882⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z7532 u82 82),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,(R u57 (R u43 Z3021 43) 57)⟩,⟨⟨Z295,Z5290,Z295,Z295⟩,⟨(R u121 Z1271 121),(R Z6856 u68 68),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R (R (R Z2161 u46 46) u58 58) u170 170),Z3441⟩,⟨⟨Z478,(R (R Z5466 u48 48) u112 112),Z478,Z478⟩,⟨Z1559,Z7027,Z1559,Z1559⟩,(R (R Z2450 u107 107) u112 112),Z3998⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5658,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1759,(R Z7241 u88 88),Z1759,Z1759⟩,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R Z4651 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4954,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1058,Z5869,Z1058,Z1058⟩,⟨(R u7 Z1993 7),(R Z7613 u83 83),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u71 Z327 71),Z5328,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1358,(R Z6888 u83 83),Z1358,Z1358⟩,(R u43 Z2209 43),Z3505⟩,⟨⟨Z522,Z5509,Z522,Z522⟩,⟨Z1595,(R Z7071 u88 88),Z1595,Z1595⟩,(R u121 Z2544 121),Z4098⟩,⟨⟨(R u7 Z710 7),(R (R Z5689 u48 48) u112 112),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1815 u107 107),(R Z7293 u82 82),(R Z1815 u107 107),(R Z1815 u107 107)⟩,Z2829,Z4746⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5010,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R Z6737 u68 68) u88 88),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z2033,(R Z7723 u88 88),Z2033,Z2033⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u7 Z344 7),Z5380,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u92 Z1432 92),Z6910,(R u92 Z1432 92),(R u92 Z1432 92)⟩,(R (R Z2291 u107 107) u112 112),Z3642⟩,⟨⟨Z561,(R (R Z5570 u48 48) u112 112),Z561,Z561⟩,⟨(R u1 Z1666 1),Z7141,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2633,Z4256⟩,⟨⟨(R u71 Z748 71),(R (R Z5732 u48 48) u112 112),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u116 Z1847 116),Z7377,(R u116 Z1847 116),(R u116 Z1847 116)⟩,Z2865,Z4808⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5206,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1184,(R Z6775 u68 68),Z1184,Z1184⟩,⟨(R Z2082 u112 112),Z7843,(R Z2082 u112 112),(R Z2082 u112 112)⟩,Z3373⟩,⟨⟨(R u65 Z427 65),Z5431,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z6950 u82 82),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,Z2336,Z3823⟩,⟨⟨Z628,(R (R Z5625 u48 48) u112 112),Z628,Z628⟩,⟨Z1715,Z7181,Z1715,Z1715⟩,(R u116 Z2697 116),Z4447⟩,⟨⟨(R Z806 u112 112),Z5777,(R Z806 u112 112),(R Z806 u112 112)⟩,⟨Z1897,Z7469,Z1897,Z1897⟩,(R u57 Z2940 57),Z4843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4892,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z887 u20 20),(R (R Z5847 u48 48) u112 112),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u110 Z1961 110),(R Z7547 u82 82),(R u110 Z1961 110),(R u110 Z1961 110)⟩,(R u57 Z3031 57)⟩,⟨⟨(R u7 Z306 7),(R (R Z5297 u48 48) u112 112),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 Z1279 121),(R Z6864 u68 68),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2171,Z3447⟩,⟨⟨Z487,Z5486,Z487,Z487⟩,⟨Z1566,(R Z7042 u88 88),Z1566,Z1566⟩,Z2507,Z4030⟩,⟨⟨Z680,(R (R Z5665 u48 48) u112 112),Z680,Z680⟩,⟨Z1763,Z7265,Z1763,Z1763⟩,Z2758,(R (R Z4660 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4967,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1070,(R Z6715 u68 68),Z1070,Z1070⟩,⟨(R u71 Z2007 71),(R Z7627 u83 83),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3211⟩,⟨⟨(R u71 Z331 71),Z5350,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u92 Z1370 92),Z6893,(R u92 Z1370 92),(R u92 Z1370 92)⟩,Z2242,Z3521⟩,⟨⟨(R Z543 u107 107),Z5521,(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1604,Z7078,Z1604,Z1604⟩,(R u121 Z2551 121),Z4115⟩,⟨⟨(R u7 Z719 7),Z5693,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1819,Z7303,Z1819,Z1819⟩,Z2848,(R (R Z4777 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5037 u48 48) u112 112),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R (R (R Z1128 u82 82) u88 88) u94 94) u118 118),(R Z6743 u68 68),(R (R (R (R Z1128 u82 82) u88 88) u94 94) u118 118),(R (R (R (R Z1128 u82 82) u88 88) u94 94) u118 118)⟩,⟨(R Z2052 u48 48),Z7777,(R Z2052 u48 48),(R Z2052 u48 48)⟩,Z3319⟩,⟨⟨(R (R Z386 u68 68) u88 88),(R (R Z5397 u48 48) u112 112),(R (R Z386 u68 68) u88 88),(R (R Z386 u68 68) u88 88)⟩,⟨(R u92 Z1436 92),(R Z6918 u82 82),(R u92 Z1436 92),(R u92 Z1436 92)⟩,Z2295,Z3661⟩,⟨⟨Z579,Z5579,Z579,Z579⟩,⟨(R u65 Z1689 65),Z7148,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u116 Z2640 116),Z4303⟩,⟨⟨Z758,Z5741,Z758,Z758⟩,⟨(R u116 Z1858 116),(R Z7407 u82 82),(R u116 Z1858 116),(R u116 Z1858 116)⟩,Z2874,Z4814⟩⟩,⟨⟨⟨Z247,Z5233,Z247,Z247⟩,⟨Z1202,(R Z6787 u68 68),Z1202,Z1202⟩,(R u57 (R u43 Z2095 43) 57),Z3382⟩,⟨⟨Z440,Z5441,Z440,Z440⟩,⟨Z1490,Z6973,Z1490,Z1490⟩,(R u126 (R u110 Z2384 110) 126),Z3866⟩,⟨⟨Z641,(R (R Z5636 u48 48) u112 112),Z641,Z641⟩,⟨Z1723,Z7195,Z1723,Z1723⟩,(R u116 Z2703 116),(R (R Z4487 u48 48) u112 112)⟩,⟨⟨(R Z810 u112 112),(R (R Z5817 u48 48) u112 112),(R Z810 u112 112),(R Z810 u112 112)⟩,⟨Z1919,Z7479,Z1919,Z1919⟩,(R u57 Z2947 57),Z4847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4899,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z942 u20 20),(R (R Z5852 u48 48) u112 112),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1973 u118 118),(R (R Z7567 u83 83) u88 88),(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u121 Z3045 121)⟩,⟨⟨(R u7 Z317 7),Z5310,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z6870 u68 68),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,(R Z2186 u122 122),Z3472⟩,⟨⟨Z491,(R (R Z5493 u48 48) u112 112),Z491,Z491⟩,⟨Z1580,Z7048,Z1580,Z1580⟩,(R u57 Z2516 57),Z4059⟩,⟨⟨(R u110 Z687 110),Z5669,(R u110 Z687 110),(R u110 Z687 110)⟩,⟨(R u43 Z1770 43),Z7272,(R u43 Z1770 43),(R u43 Z1770 43)⟩,(R (R Z2767 u118 118) u125 125),(R (R Z4667 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4989,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1076,(R (R Z6720 u68 68) u88 88),Z1076,Z1076⟩,⟨(R u71 Z2016 71),Z7668,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R (R Z3234 u61 61) u64 64) u191 191)⟩,⟨⟨(R u7 Z335 7),Z5357,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u92 (R u84 Z1422 84) 92),Z6897,(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,(R u43 Z2250 43),Z3546⟩,⟨⟨Z547,Z5526,Z547,Z547⟩,⟨(R (R (R Z1627 u28 28) u30 30) u160 160),(R Z7100 u83 83),(R (R (R Z1627 u28 28) u30 30) u160 160),(R (R (R Z1627 u28 28) u30 30) u160 160)⟩,(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),Z4203⟩,⟨⟨(R u7 Z725 7),Z5700,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1825,(R Z7315 u82 82),Z1825,Z1825⟩,Z2853,Z4787⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z5041 u48 48) u112 112),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u7 Z1141 7),(R (R Z6753 u68 68) u88 88),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2057,Z7798,Z2057,Z2057⟩,Z3326⟩,⟨⟨(R u1 Z395 1),(R (R Z5401 u48 48) u112 112),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u92 (R u84 Z1440 84) 92),Z6923,(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,(R (R (R Z2318 u46 46) u61 61) u173 173),Z3668⟩,⟨⟨(R u92 Z591 92),(R (R Z5591 u48 48) u112 112),(R u92 Z591 92),(R u92 Z591 92)⟩,⟨(R u65 Z1698 65),Z7154,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u116 Z2647 116),Z4332⟩,⟨⟨Z779,Z5752,Z779,Z779⟩,⟨Z1873,(R Z7437 u88 88),Z1873,Z1873⟩,Z2888,Z4826⟩⟩,⟨⟨⟨Z269,(R (R Z5251 u48 48) u112 112),Z269,Z269⟩,⟨Z1235,(R (R (R Z6795 u68 68) u82 82) u88 88),Z1235,Z1235⟩,(R u121 Z2119 121),Z3388⟩,⟨⟨Z453,Z5448,Z453,Z453⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z6985 u88 88),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R (R u110 Z2396 110) u112 112),Z3927⟩,⟨⟨Z650,Z5645,Z650,Z650⟩,⟨Z1732,(R Z7208 u82 82),Z1732,Z1732⟩,(R u116 (R u84 Z2708 84) 116),(R (R Z4563 u48 48) u112 112)⟩,⟨⟨(R u1 Z823 1),(R (R Z5821 u48 48) u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1924,(R (R Z7489 u82 82) u83 83),Z1924,Z1924⟩,(R u121 Z2957 121),(R (R Z4861 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4883 u48 48) u112 112),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z871,Z5835,Z871,Z871⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R Z7513 u82 82) u88 88),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,Z3018⟩,⟨⟨Z292,(R (R Z5270 u48 48) u112 112),Z292,Z292⟩,⟨(R u57 Z1248 57),(R (R Z6835 u68 68) u88 88),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R (R Z2157 u46 46) u58 58) u170 170),Z3425⟩,⟨⟨Z462,Z5453,Z462,Z462⟩,⟨Z1556,Z7012,Z1556,Z1556⟩,(R Z2425 u48 48),Z3988⟩,⟨⟨Z657,Z5655,Z657,Z657⟩,⟨Z1755,Z7231,Z1755,Z1755⟩,Z2719,Z4644⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4950,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1049,Z5864,Z1049,Z1049⟩,⟨(R u7 Z1987 7),(R Z7605 u83 83),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R Z3069 u107 107)⟩,⟨⟨(R u71 Z322 71),Z5319,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1341,Z6885,Z1341,Z1341⟩,(R u43 Z2202 43),Z3500⟩,⟨⟨(R u43 Z503 43),Z5504,(R u43 Z503 43),(R u43 Z503 43)⟩,⟨Z1588,Z7063,Z1588,Z1588⟩,(R u121 Z2538 121),Z4084⟩,⟨⟨(R Z699 u94 94),Z5685,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1788,Z7283,Z1788,Z1788⟩,Z2826,Z4729⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4997,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z6731 u68 68),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2023 71),(R Z7708 u88 88),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u7 Z341 7),(R (R Z5366 u48 48) u112 112),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u92 (R u84 Z1429 84) 92),Z6905,(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,Z2258,Z3610⟩,⟨⟨Z555,Z5549,Z555,Z555⟩,⟨(R (R (R Z1656 u88 88) u94 94) u128 128),(R Z7123 u88 88),(R (R (R Z1656 u88 88) u94 94) u128 128),(R (R (R Z1656 u88 88) u94 94) u128 128)⟩,Z2626,Z4245⟩,⟨⟨(R u71 Z742 71),Z5707,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1836,Z7366,Z1836,Z1836⟩,Z2859,Z4801⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5056,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1169 71),(R Z6760 u68 68),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2078 u112 112),Z7827,(R Z2078 u112 112),(R Z2078 u112 112)⟩,Z3357⟩,⟨⟨(R u65 Z421 65),(R (R Z5424 u48 48) u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z6939,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,(R u110 Z2325 110),Z3754⟩,⟨⟨Z620,(R (R Z5610 u48 48) u112 112),Z620,Z620⟩,⟨Z1706,Z7166,Z1706,Z1706⟩,(R u116 Z2694 116),Z4413⟩,⟨⟨Z790,(R (R Z5771 u48 48) u112 112),Z790,Z790⟩,⟨Z1893,Z7463,Z1893,Z1893⟩,(R u116 Z2910 116),Z4837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4887 u48 48) u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z883,(R (R Z5841 u48 48) u112 112),Z883,Z883⟩,⟨(R u110 Z1952 110),(R Z7535 u82 82),(R u110 Z1952 110),(R u110 Z1952 110)⟩,(R u57 Z3022 57)⟩,⟨⟨Z296,(R (R Z5292 u48 48) u112 112),Z296,Z296⟩,⟨(R u121 Z1274 121),(R Z6857 u68 68),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R (R (R Z2162 u46 46) u58 58) u170 170),Z3443⟩,⟨⟨Z483,Z5471,Z483,Z483⟩,⟨Z1560,Z7037,Z1560,Z1560⟩,(R Z2451 u112 112),Z4006⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5659,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1760,(R Z7244 u88 88),Z1760,Z1760⟩,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R Z4654 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4964,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1060,Z5871,Z1060,Z1060⟩,⟨(R u7 Z1995 7),(R Z7614 u83 83),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188)⟩,⟨⟨(R u71 Z328 71),Z5338,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1359,Z6889,Z1359,Z1359⟩,(R (R u43 Z2210 43) u171 171),Z3506⟩,⟨⟨Z525,Z5511,Z525,Z525⟩,⟨Z1600,Z7074,Z1600,Z1600⟩,(R u121 Z2547 121),Z4100⟩,⟨⟨(R u7 Z713 7),(R (R Z5690 u48 48) u112 112),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1816 u107 107),Z7295,(R Z1816 u107 107),(R Z1816 u107 107)⟩,Z2830,Z4749⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5014 u48 48) u112 112),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R (R Z1124 u82 82) u88 88) u94 94) u118 118),(R Z6739 u68 68),(R (R (R (R Z1124 u82 82) u88 88) u94 94) u118 118),(R (R (R (R Z1124 u82 82) u88 88) u94 94) u118 118)⟩,⟨Z2036,(R Z7727 u88 88),Z2036,Z2036⟩,(R Z3263 u125 125)⟩,⟨⟨(R u71 Z362 71),(R (R Z5390 u48 48) u112 112),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u92 Z1433 92),Z6911,(R u92 Z1433 92),(R u92 Z1433 92)⟩,(R Z2292 u107 107),Z3645⟩,⟨⟨Z564,(R (R Z5571 u48 48) u112 112),Z564,Z564⟩,⟨(R u1 Z1668 1),Z7145,(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R (R Z2634 u52 52) u179 179),Z4263⟩,⟨⟨(R u71 Z749 71),(R (R Z5734 u48 48) u112 112),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1849,Z7378,Z1849,Z1849⟩,Z2866,Z4811⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5210,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1191,(R (R Z6782 u68 68) u88 88),Z1191,Z1191⟩,⟨Z2083,Z7850,Z2083,Z2083⟩,Z3375⟩,⟨⟨(R u65 Z428 65),Z5433,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1484,(R Z6955 u82 82),Z1484,Z1484⟩,(R Z2347 u125 125),Z3824⟩,⟨⟨Z631,Z5630,Z631,Z631⟩,⟨Z1717,Z7183,Z1717,Z1717⟩,(R u116 (R u84 Z2699 84) 116),Z4464⟩,⟨⟨(R Z807 u112 112),Z5781,(R Z807 u112 112),(R Z807 u112 112)⟩,⟨Z1903,Z7470,Z1903,Z1903⟩,(R u57 Z2941 57),Z4844⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4893,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z935,(R (R Z5848 u48 48) u112 112),Z935,Z935⟩,⟨Z1963,(R Z7548 u82 82),Z1963,Z1963⟩,(R u57 (R u43 Z3032 43) 57)⟩,⟨⟨(R u7 Z308 7),Z5301,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u121 Z1280 121),(R Z6865 u68 68),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u110 Z2175 110),Z3469⟩,⟨⟨Z488,(R (R Z5488 u48 48) u112 112),Z488,Z488⟩,⟨Z1574,Z7044,Z1574,Z1574⟩,(R u57 Z2509 57),Z4042⟩,⟨⟨(R u110 Z682 110),Z5666,(R u110 Z682 110),(R u110 Z682 110)⟩,⟨Z1764,Z7266,Z1764,Z1764⟩,Z2761,(R (R Z4662 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4977,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1072,(R Z6716 u68 68),Z1072,Z1072⟩,⟨(R u71 Z2010 71),(R Z7634 u88 88),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3231⟩,⟨⟨(R u71 Z332 71),Z5352,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u92 Z1373 92),Z6894,(R u92 Z1373 92),(R u92 Z1373 92)⟩,(R u43 Z2244 43),Z3522⟩,⟨⟨(R Z544 u107 107),Z5522,(R Z544 u107 107),(R Z544 u107 107)⟩,⟨Z1605,(R Z7088 u82 82),Z1605,Z1605⟩,Z2556,Z4116⟩,⟨⟨(R u7 Z720 7),Z5694,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1820,(R Z7308 u82 82),Z1820,Z1820⟩,Z2850,Z4778⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5038 u48 48) u112 112),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1132 7),(R Z6744 u68 68),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2053,Z7778,Z2053,Z2053⟩,Z3321⟩,⟨⟨Z387,(R (R Z5398 u48 48) u112 112),Z387,Z387⟩,⟨(R u92 (R u84 Z1437 84) 92),(R Z6919 u83 83),(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,Z2310,Z3663⟩,⟨⟨(R u92 Z582 92),Z5582,(R u92 Z582 92),(R u92 Z582 92)⟩,⟨(R u65 Z1692 65),Z7151,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u116 Z2642 116),Z4307⟩,⟨⟨Z761,Z5745,Z761,Z761⟩,⟨(R u116 Z1861 116),(R Z7416 u83 83),(R u116 Z1861 116),(R u116 Z1861 116)⟩,Z2876,(R (R Z4819 u48 48) u112 112)⟩⟩,⟨⟨⟨Z265,Z5235,Z265,Z265⟩,⟨(R Z1203 u20 20),(R Z6788 u68 68),(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R u57 (R u43 Z2097 43) 57),Z3384⟩,⟨⟨Z446,Z5443,Z446,Z446⟩,⟨(R (R Z1495 u94 94) u125 125),Z6975,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R u126 (R u110 Z2391 110) 126),Z3868⟩,⟨⟨Z644,(R (R Z5637 u48 48) u112 112),Z644,Z644⟩,⟨Z1724,Z7198,Z1724,Z1724⟩,(R u116 Z2704 116),(R (R Z4526 u48 48) u112 112)⟩,⟨⟨Z811,(R (R Z5818 u48 48) u112 112),Z811,Z811⟩,⟨Z1920,Z7480,Z1920,Z1920⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z4851⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4901,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1023,Z5855,Z1023,Z1023⟩,⟨Z1977,(R (R Z7581 u83 83) u88 88),Z1977,Z1977⟩,(R u121 Z3048 121)⟩,⟨⟨(R u71 Z318 71),Z5312,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z6874 u68 68),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,(R u43 Z2194 43),Z3489⟩,⟨⟨Z492,Z5497,Z492,Z492⟩,⟨Z1581,Z7049,Z1581,Z1581⟩,(R u57 Z2518 57),Z4060⟩,⟨⟨Z689,Z5670,Z689,Z689⟩,⟨Z1771,Z7273,Z1771,Z1771⟩,(R (R Z2769 u118 118) u125 125),(R (R Z4668 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4990,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1077,(R Z6723 u68 68),Z1077,Z1077⟩,⟨(R u71 Z2018 71),(R Z7698 u88 88),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R (R Z3235 u61 61) u64 64) u191 191)⟩,⟨⟨(R u7 Z336 7),Z5358,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u92 (R u84 Z1425 84) 92),Z6898,(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,(R u43 Z2251 43),Z3547⟩,⟨⟨Z548,Z5527,Z548,Z548⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z7102 u83 83),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),Z4205⟩,⟨⟨(R u71 Z733 71),Z5701,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1827,(R Z7325 u83 83),Z1827,Z1827⟩,Z2854,(R (R Z4792 u48 48) u112 112)⟩⟩,⟨⟨⟨Z163,Z5045,Z163,Z163⟩,⟨(R u7 Z1143 7),(R Z6755 u68 68),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2059,Z7799,Z2059,Z2059⟩,Z3351⟩,⟨⟨(R u1 Z396 1),(R (R Z5402 u48 48) u112 112),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u92 Z1443 92),Z6925,(R u92 Z1443 92),(R u92 Z1443 92)⟩,(R (R (R Z2319 u46 46) u61 61) u173 173),Z3670⟩,⟨⟨(R Z594 u68 68),Z5593,(R Z594 u68 68),(R Z594 u68 68)⟩,⟨(R u65 Z1700 65),Z7157,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2651,(R (R Z4342 u48 48) u112 112)⟩,⟨⟨(R Z780 u48 48),(R (R Z5761 u48 48) u112 112),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1876,(R Z7440 u88 88),Z1876,Z1876⟩,(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R (R Z4831 u48 48) u112 112)⟩⟩,⟨⟨⟨Z270,Z5253,Z270,Z270⟩,⟨(R u57 Z1239 57),(R (R Z6802 u68 68) u82 82),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R Z2131 u107 107),Z3390⟩,⟨⟨Z456,Z5449,Z456,Z456⟩,⟨(R Z1499 u125 125),(R Z6988 u88 88),(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2401,Z3931⟩,⟨⟨Z651,Z5648,Z651,Z651⟩,⟨Z1740,(R Z7211 u82 82),Z1740,Z1740⟩,(R u116 (R u84 Z2710 84) 116),Z4582⟩,⟨⟨(R u65 Z854 65),(R (R Z5822 u48 48) u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1925,(R (R Z7494 u82 82) u83 83),Z1925,Z1925⟩,(R u121 Z2961 121),Z4866⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21854 ok21854)
