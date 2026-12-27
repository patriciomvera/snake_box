import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s30922 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1080958477897957420) (lf 57349) (lf 57349)) (node (lf 53330676293661) (lf 100067101294636) (lf 53330676293661) (lf 53330676293661)) (node (lf 140200686117039) (lf 112163071557696) (lf 140200686117039) (lf 140200686117039)) (node (lf 1843422) (lf 6272631660065350516762) (lf 1843422) (lf 1843422))) (node (node (lf 106507) (lf 954868683447631936) (lf 106507) (lf 106507)) (node (lf 11879637129) (lf 9371765743541136310324) (lf 11879637129) (lf 11879637129)) (node (lf 8412670172895966150788) (lf 9371999941716876279880) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1144046262788145326) (lf 855777393594843178) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 1204243) (lf 16643981323) (lf 1204243) (lf 1204243)) (node (lf 16040452267) (lf 128654940913716) (lf 16040452267) (lf 16040452267)) (node (lf 43985633099844) (lf 8855464099248444571744) (lf 43985633099844) (lf 43985633099844)) (lf 140203706269886)) (node (node (lf 50031738724379) (lf 7822320292945868685340) (lf 50031738724379) (lf 50031738724379)) (node (lf 7010591510958326464662) (lf 9150593966940080570422) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16577716423) (lf 693631314334793740) (lf 16577716423) (lf 16577716423)) (lf 3195205))) (node (node (node (lf 1204359) (lf 12080021511) (lf 1204359) (lf 1204359)) (node (lf 123708011454621) (lf 109962706092076) (lf 123708011454621) (lf 123708011454621)) (node (lf 35738356162593) (lf 9150593972437638709312) (lf 35738356162593) (lf 35738356162593)) (node (lf 57731139018789) (lf 855768597501820954) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 112709673787525) (lf 1026930675532202056) (lf 112709673787525) (lf 112709673787525)) (node (lf 90068884532267569981440010) (lf 8265006135112823734324) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 40136939708425) (lf 8634103159368411021388) (lf 40136939708425) (lf 40136939708425)) (node (lf 974947) (lf 12348883024) (lf 974947) (lf 974947))) (node (node (lf 46731190509587) (lf 94568469331996) (lf 46731190509587) (lf 46731190509587)) (node (lf 132504104607919) (lf 8633913996089433210934) (lf 132504104607919) (lf 132504104607919)) (node (lf 6375989319) (lf 9371999957110039068772) (lf 6375989319) (lf 6375989319)) (lf 3244301)) (node (node (lf 8043618172539944263818) (lf 116558702215196) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 2039993) (lf 105565599039546) (lf 2039993) (lf 2039993)) (node (lf 1549304248956297288) (lf 101164465717260) (lf 1549304248956297288) (lf 1549304248956297288)) (lf 3342673))) (node (node (node (lf 4630683653) (lf 981884783653765174) (lf 4630683653) (lf 4630683653)) (node (lf 15235080355) (lf 9371900847131911159852) (lf 15235080355) (lf 15235080355)) (node (lf 14161584323) (lf 9150503904843137646664) (lf 14161584323) (lf 14161584323)) (node (lf 1925227) (lf 828755800930730020) (lf 1925227) (lf 1925227))) (node (node (lf 1187979) (lf 1008922874092453972) (lf 1187979) (lf 1187979)) (node (lf 24741897609229) (lf 7822338320538517733428) (lf 24741897609229) (lf 24741897609229)) (node (lf 57730333745161) (lf 8855446078252865290324) (lf 57730333745161) (lf 57730333745161)) (node (lf 8121147447) (lf 1071961172301643838) (lf 8121147447) (lf 8121147447))) (node (node (lf 14295670933) (lf 6863008536317934354460) (lf 14295670933) (lf 14295670933)) (node (lf 3959873587) (lf 8265042165009354391606) (lf 3959873587) (lf 3959873587)) (node (lf 101553901350691461298487368) (lf 693629116385280008) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (lf 3211543)) (node (node (lf 10537361557) (lf 8634103132980131954716) (lf 10537361557) (lf 10537361557)) (node (lf 1581243) (lf 8043735281518988918842) (lf 1581243) (lf 1581243)) (node (lf 999919527894007962) (lf 6494019607249497178132) (lf 999919527894007962) (lf 999919527894007962)) (lf 3187075))) (node (node (node (lf 1237127) (lf 954865384912748602) (lf 1237127) (lf 1237127)) (node (lf 12148056197) (lf 131952938975276) (lf 12148056197) (lf 12148056197)) (node (lf 125907840311491) (lf 8412724213885960978504) (lf 125907840311491) (lf 125907840311491)) (node (lf 62129856929871) (lf 101166210547750) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 2214731789) (lf 1026943869671735392) (lf 2214731789) (lf 2214731789)) (node (lf 1433647) (lf 119858847760436) (lf 1433647) (lf 1433647)) (node (lf 129206509478091) (lf 8412724223781565628506) (lf 129206509478091) (lf 129206509478091)) (lf 16712122552)) (node (node (lf 10134659209) (lf 8043618171436002656284) (lf 10134659209) (lf 10134659209)) (node (lf 3557064724) (lf 8412670160794827784246) (lf 3557064724) (lf 3557064724)) (node (lf 14698569923) (lf 74772696924168) (lf 14698569923) (lf 14698569923)) (lf 3162407)) (node (node (lf 6375596055) (lf 7527082324569524437036) (lf 6375596055) (lf 6375596055)) (node (lf 35738356211759) (lf 125356808634426) (lf 35738356211759) (lf 35738356211759)) (node (lf 17114587355) (lf 828753600967917590) (lf 17114587355) (lf 17114587355)) (lf 1008892087766876188)))) (node (node (node (node (lf 155655) (lf 837768495797583924) (lf 155655) (lf 155655)) (node (lf 10625756967207516225552) (lf 8043618180232095678508) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 140200551866551) (lf 8412670166292385923136) (lf 140200551866551) (lf 140200551866551)) (node (lf 1843360) (lf 738675007189975066) (lf 1843360) (lf 1843360))) (node (node (lf 1155211) (lf 12885426187) (lf 1155211) (lf 1155211)) (node (lf 828759099600830600) (lf 7822257255745224917044) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 12027628456416746422278) (lf 8265096220299510841420) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 62129856913457) (lf 93464394596394) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10134659219) (lf 17046683659) (lf 10134659219) (lf 10134659219)) (node (lf 1450033) (lf 9150639001836842729524) (lf 1450033) (lf 1450033)) (node (lf 13758972100) (lf 136354475212896) (lf 13758972100) (lf 13758972100)) (lf 3195139)) (node (node (lf 85232590957989897410068490) (lf 109961632350236) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9076653869361651826838) (lf 9150611981338590085174) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135254830104774) (lf 7453205258689818394636) (lf 135254830104774) (lf 135254830104774)) (lf 3162439))) (node (node (node (lf 1597579) (lf 1053941278180196404) (lf 1597579) (lf 1597579)) (node (lf 123708011454609) (lf 8043699245025388494892) (lf 123708011454609) (lf 123708011454609)) (node (lf 4362469408) (lf 8855464081656258527296) (lf 4362469408) (lf 4362469408)) (node (lf 57181383196708) (lf 84669375315994) (lf 57181383196708) (lf 57181383196708))) (node (node (lf 7526974222789667537028) (lf 1053952273296474184) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 102816082649251) (lf 8855301945472603127860) (lf 102816082649251) (lf 102816082649251)) (node (lf 57730333745223) (lf 139651667968076) (lf 57730333745223) (lf 57730333745223)) (node (lf 811059) (lf 882809985938522174) (lf 811059) (lf 811059))) (node (node (lf 46732801187861) (lf 9371720694350722990108) (lf 46732801187861) (lf 46732801187861)) (node (lf 132504104607917) (lf 7379562420672666271798) (lf 132504104607917) (lf 132504104607917)) (node (lf 14966972619) (lf 136355146301546) (lf 14966972619) (lf 14966972619)) (lf 3211535)) (node (node (lf 18143888236565) (lf 8412697168098940895260) (lf 18143888236565) (lf 18143888236565)) (node (lf 34088820293674) (lf 7822320309438543102010) (lf 34088820293674) (lf 34088820293674)) (node (lf 50033349713947) (lf 76971720179724) (lf 50033349713947) (lf 50033349713947)) (lf 3277145))) (node (node (node (lf 13221568645) (lf 12214255627) (lf 13221568645) (lf 13221568645)) (node (lf 1351717) (lf 8634058105779951190060) (lf 1351717) (lf 1351717)) (node (lf 15235342531) (lf 116561655005256) (lf 15235342531) (lf 15235342531)) (node (lf 60480320782378) (lf 101166076461092) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 1302667) (lf 1053958870366240852) (lf 1302667) (lf 1302667)) (node (lf 24741830492172) (lf 112162266251316) (lf 24741830492172) (lf 24741830492172)) (node (lf 110514207752328) (lf 8634103163766457532500) (lf 110514207752328) (lf 110514207752328)) (node (lf 16712130743) (lf 107758045757508) (lf 16712130743) (lf 16712130743))) (node (node (lf 1252017190627065862) (lf 7822239228152575868956) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 12148170915) (lf 8855337975369133785142) (lf 12148170915) (lf 12148170915)) (node (lf 101553901350691461298454544) (lf 765686709349597192) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3162395)) (node (node (lf 10805813389) (lf 128653330300956) (lf 10805813389) (lf 10805813389)) (node (lf 1581237) (lf 8855392020763685584954) (lf 1581237) (lf 1581237)) (node (lf 105785658228184424664121374) (lf 8781442893991406600212) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 116557561364487))) (node (node (node (lf 1188959098322862084) (lf 12482723851) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 8412526040113556504708) (lf 9372062976718496792620) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 112713432342661) (lf 9150593976835685220424) (lf 112713432342661) (lf 112713432342661)) (node (lf 13503521126143666798638) (lf 91265371340838) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 3288473609) (lf 15033524320) (lf 3288473609) (lf 3288473609)) (node (lf 7449485359) (lf 9371927873127721943092) (lf 7449485359) (lf 7449485359)) (node (lf 129207314800843) (lf 125358956118106) (lf 129207314800843) (lf 129207314800843)) (lf 69826438225983)) (node (node (lf 12416376969) (lf 8855274910680699322396) (lf 12416376969) (lf 12416376969)) (node (lf 828761849185206420) (lf 9150539923744552026166) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 48933972254741) (lf 5903624713299868942348) (lf 48933972254741) (lf 48933972254741)) (lf 3162411)) (node (node (lf 12819112095) (lf 8412526040109193527340) (lf 12819112095) (lf 12819112095)) (node (lf 69823350956063) (lf 136351925076026) (lf 69823350956063) (lf 69823350956063)) (node (lf 17114587343) (lf 792716003695263766) (lf 17114587343) (lf 17114587343)) (lf 1053928084040663068)))) (node (node (node (node (lf 548883) (lf 900818890580885556) (lf 548883) (lf 548883)) (node (lf 12953329823) (lf 8265006130714777223212) (lf 12953329823) (lf 12953329823)) (node (lf 140200551833759) (lf 9371900858127027437632) (lf 140200551833759) (lf 140200551833759)) (node (lf 15369789635) (lf 828759098794573850) (lf 15369789635) (lf 15369789635))) (node (node (lf 1155085) (lf 1116998270033264704) (lf 1155085) (lf 1155085)) (node (lf 101166882275464) (lf 102266661453876) (lf 101166882275464) (lf 101166882275464)) (node (lf 13490512067) (lf 9150539935839179931724) (lf 13490512067) (lf 13490512067)) (node (lf 62129789796400) (lf 1071953475720118320) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 10403111059) (lf 1117021359777448042) (lf 10403111059) (lf 10403111059)) (node (lf 62126769446929) (lf 7084387493895012302902) (lf 62126769446929) (lf 62126769446929)) (node (lf 13758922892) (lf 9150666047623862812768) (lf 13758922892) (lf 13758922892)) (lf 3178761)) (node (node (lf 120407060603027) (lf 9371846795140289593372) (lf 120407060603027) (lf 120407060603027)) (node (lf 12953526455) (lf 139650191573046) (lf 12953526455) (lf 12953526455)) (node (lf 135254830006422) (lf 828755799320117260) (lf 135254830006422) (lf 135254830006422)) (lf 3293511))) (node (node (node (lf 7158066364012550996100) (lf 1144013270727770164) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2885984291) (lf 9371864818334892130348) (lf 2885984291) (lf 2885984291)) (node (lf 12953460897) (lf 136352327729216) (lf 12953460897) (lf 12953460897)) (node (lf 125909249589412) (lf 747685504442744864) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 139275) (lf 1008918476045942860) (lf 139275) (lf 139275)) (node (lf 6862972516324592599178) (lf 7822320306140008218676) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 57729796874309) (lf 8412697198885266473044) (lf 57729796874309) (lf 57729796874309)) (node (lf 2023635) (lf 891817185193279550) (lf 2023635) (lf 2023635))) (node (node (lf 12147925139) (lf 7822230220953321111580) (lf 12147925139) (lf 12147925139)) (node (lf 16174686353) (lf 8265006136212335362102) (lf 16174686353) (lf 16174686353)) (node (lf 16040845519) (lf 139654620758136) (lf 16040845519) (lf 16040845519)) (lf 3326223)) (node (node (lf 144131132739452940) (lf 9150566931048665137180) (lf 144131132739452940) (lf 144131132739452940)) (node (lf 12819325083) (lf 109963645616186) (lf 12819325083) (lf 12819325083)) (node (lf 50033282596890) (lf 5903651739295679725588) (lf 50033282596890) (lf 50033282596890)) (lf 3277151))) (node (node (node (lf 11074183301) (lf 1116992772475125814) (lf 11074183301) (lf 11074183301)) (node (lf 10773132750418740527108) (lf 123156845821996) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 46734412161093) (lf 9371900862525073948744) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407411765419) (lf 828755801064947750) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1433735) (lf 1008926172627337306) (lf 1433735) (lf 1433735)) (node (lf 97318390292621) (lf 8265096207105371308084) (lf 97318390292621) (lf 97318390292621)) (node (lf 1663051) (lf 128657088397396) (lf 1663051) (lf 1663051)) (node (lf 2039929) (lf 909835982286176326) (lf 2039929) (lf 2039929))) (node (node (lf 1237139) (lf 100066027552796) (lf 1237139) (lf 1237139)) (node (lf 12282388627) (lf 8043699250522946633782) (lf 12282388627) (lf 12282388627)) (node (lf 6107586579) (lf 855758701897170952) (lf 6107586579) (lf 6107586579)) (lf 3293467)) (node (node (lf 2214846491) (lf 9150638988642703196188) (lf 2214846491) (lf 2214846491)) (node (lf 1482909) (lf 8855419042361449857082) (lf 1482909) (lf 1482909)) (node (lf 140202833862875) (lf 891794095985967124) (lf 140202833862875) (lf 140202833862875)) (lf 837755296490422279))) (node (node (node (lf 1188989885118226438) (lf 1116994971229945914) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 11745419427) (lf 7527091336166825705524) (lf 11745419427) (lf 11745419427)) (node (lf 125908377247941) (lf 8855464086054305038408) (lf 125908377247941) (lf 125908377247941)) (node (lf 140203907735759) (lf 7453277332776530870314) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 5436219409) (lf 15301640203) (lf 5436219409) (lf 5436219409)) (node (lf 4228243495) (lf 8855446060660679245876) (lf 4228243495) (lf 4228243495)) (node (lf 8634058124478226456714) (lf 131956025983066) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 69826371108926)) (node (node (lf 828750302433935496) (lf 7822284264148849655836) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 531458844581576742) (lf 119858981978166) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 48384216432660) (lf 675616915825278988) (lf 48384216432660) (lf 48384216432660)) (lf 3178801)) (node (node (lf 14966579355) (lf 9150395803058917769260) (lf 14966579355) (lf 14966579355)) (node (lf 69823216672815) (lf 7822320312737077985344) (lf 69823216672815) (lf 69823216672815)) (node (lf 53332690018385) (lf 82469278318614) (lf 53332690018385) (lf 53332690018385)) (lf 810742500255236140)))) (node (node (node (node (lf 1138821) (lf 1008905279020367879) (lf 1138821) (lf 1138821)) (node (lf 12953329821) (lf 7822320301741961707564) (lf 12953329821) (lf 12953329821)) (node (lf 9371810785588751483038) (lf 9150566950839874437184) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1053967672365564066) (lf 909828290133966874) (lf 1053967672365564066) (lf 1053967672365564066))) (node (node (lf 80999653353768227677749252) (lf 954873081494143048) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 58827831877675) (lf 7379562419573154644020) (lf 58827831877675) (lf 58827831877675)) (node (lf 1646665) (lf 8634085144969901506636) (lf 1646665) (lf 1646665)) (node (lf 16175186096) (lf 107764488405060) (lf 16175186096) (lf 16175186096))) (node (node (lf 14161240211) (lf 6715389547731715719196) (lf 14161240211) (lf 14161240211)) (node (lf 11879702701) (lf 8043618185729653817398) (lf 11879702701) (lf 11879702701)) (node (lf 7449747535) (lf 131956697071716) (lf 7449747535) (lf 7449747535)) (lf 3293449)) (node (node (lf 120409073901723) (lf 9371864809538799108124) (lf 120409073901723) (lf 120409073901723)) (node (lf 1515701) (lf 7822284280641524072506) (lf 1515701) (lf 1515701)) (node (lf 66526426865737) (lf 7453277316283856453644) (lf 66526426865737) (lf 66526426865737)) (lf 3178833))) (node (node (node (lf 4630585349) (lf 900819990092513334) (lf 4630585349) (lf 4630585349)) (node (lf 12013838499) (lf 116559775957036) (lf 12013838499) (lf 12013838499)) (node (lf 5033730115) (lf 9372062987713613070400) (lf 5033730115) (lf 5033730115)) (node (lf 62129454227529) (lf 909828290536620064) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 385055) (lf 1053954472319729740) (lf 385055) (lf 385055)) (node (lf 8633913991695749628042) (lf 109963242962996) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 57729259970569) (lf 9371927890719907987540) (lf 57729259970569) (lf 57729259970569)) (node (lf 1728691) (lf 104459510874174) (lf 1728691) (lf 1728691))) (node (node (lf 12147990677) (lf 98966515908636) (lf 12147990677) (lf 12147990677)) (node (lf 3691421747) (lf 9371810780636921724982) (lf 3691421747) (lf 3691421747)) (node (lf 62127843418185) (lf 666607517547266056) (lf 62127843418185) (lf 62127843418185)) (lf 3277077)) (node (node (lf 17594132365324) (lf 8855446047466539712540) (lf 17594132365324) (lf 17594132365324)) (node (lf 105015911276699) (lf 9371846811632964010042) (lf 105015911276699) (lf 105015911276699)) (node (lf 122060489244874) (lf 828750302298767380) (lf 122060489244874) (lf 122060489244874)) (lf 3162479))) (node (node (node (lf 188423) (lf 900822189115768890) (lf 188423) (lf 188423)) (node (lf 15369281699) (lf 125355869110316) (lf 15369281699) (lf 15369281699)) (node (lf 97926090784102505085681668) (lf 8634058121173113978952) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 129207784521898) (lf 882806693175001126) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 1695919) (lf 1053962168901124186) (lf 1695919) (lf 1695919)) (node (lf 97318390243469) (lf 8855392017465150701620) (lf 97318390243469) (lf 97318390243469)) (node (lf 99739700883462732043010058) (lf 9150639019429028773972) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8121139288) (lf 111057654382666) (lf 8121139288) (lf 8121139288))) (node (node (lf 10671546515) (lf 9371765730346996776988) (lf 10671546515) (lf 10671546515)) (node (lf 1482805) (lf 8633995060882726027318) (lf 1482805) (lf 1482805)) (node (lf 14295916691) (lf 882780300735184904) (lf 14295916691) (lf 14295916691)) (lf 3244321)) (node (node (lf 2080595991) (lf 6715425585324827770924) (lf 2080595991) (lf 2080595991)) (node (lf 35738356244535) (lf 8634085135074296856634) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101321375) (lf 1071938082557329428) (lf 15101321375) (lf 15101321375)) (lf 900805696709787676))) (node (node (node (lf 13490069641) (lf 900825487650652224) (lf 13490069641) (lf 13490069641)) (node (lf 11879637157) (lf 8412535051706494795828) (lf 11879637157) (lf 11879637157)) (node (lf 8412670172896167502018) (lf 131954818023496) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1144046262788374734) (lf 909828291207708714) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 10805715081) (lf 15704342539) (lf 10805715081) (lf 10805715081)) (node (lf 12819243183) (lf 8634103146174271488052) (lf 12819243183) (lf 12819243183)) (node (lf 44535388921925) (lf 9150666044325327929434) (lf 44535388921925) (lf 44535388921925)) (lf 140203773386943)) (node (node (lf 101165808402568) (lf 105563585773596) (lf 101165808402568) (lf 101165808402568)) (node (lf 101717107957911) (lf 9371927874227233570870) (lf 101717107957911) (lf 101717107957911)) (node (lf 117112082825364) (lf 6272586616372495335436) (lf 117112082825364) (lf 117112082825364)) (lf 3244351)) (node (node (lf 1318945) (lf 7527091331768779194412) (lf 1318945) (lf 1318945)) (node (lf 140200686117051) (lf 109964048269376) (lf 140200686117051) (lf 140200686117051)) (node (lf 53332622901328) (lf 7010483408616565243930) (lf 53332622901328) (lf 53332622901328)) (lf 954857688331354156))))) (node (node (node (node (node (lf 90117) (lf 1116987274916986924) (lf 90117) (lf 90117)) (node (lf 10625612834976808796176) (lf 8633895976193365557292) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 140200686117023) (lf 8633995066380284166208) (lf 140200686117023) (lf 140200686117023)) (node (lf 15101313184) (lf 6493992588950267789338) (lf 15101313184) (lf 15101313184))) (node (node (lf 221195) (lf 981890281211904064) (lf 221195) (lf 221195)) (node (lf 12416589989) (lf 7084387492795500675124) (lf 12416589989) (lf 12416589989)) (node (lf 8412670172896167501956) (lf 9150666034429723279432) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1144045712696787118) (lf 8781505956480817807402) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 1543675923) (lf 16644137080) (lf 1543675923) (lf 1543675923)) (node (lf 12819226791) (lf 131953475846196) (lf 12819226791) (lf 12819226791)) (node (lf 42336164282380) (lf 9150612004428334268512) (lf 42336164282380) (lf 42336164282380)) (lf 1148553160883421374)) (node (node (lf 85231410240267290920763402) (lf 8043681221830785957916) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9076653869361651925158) (lf 9371954895824997842998) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14966907031) (lf 693631315408535564) (lf 14966907031) (lf 14966907031)) (lf 3227973))) (node (node (node (lf 1597575) (lf 12080701492) (lf 1597575) (lf 1597575)) (node (lf 12953329809) (lf 8633977040986658373676) (lf 12953329809) (lf 12953329809)) (node (lf 4362584112) (lf 9371954901322555981888) (lf 4362584112) (lf 4362584112)) (node (lf 57181383442500) (lf 882790196339834906) (lf 57181383442500) (lf 57181383442500))) (node (node (lf 112711552868493) (lf 13422878792) (lf 112711552868493) (lf 112711552868493)) (node (lf 129204361732267) (lf 8412580087702768582708) (lf 129204361732267) (lf 129204361732267)) (node (lf 48933703852103) (lf 9150611993433217990732) (lf 48933703852103) (lf 48933703852103)) (node (lf 974931) (lf 122058139484248) (lf 974931) (lf 974931))) (node (node (lf 46732801122323) (lf 8633850931400998748188) (lf 46732801122323) (lf 46732801122323)) (node (lf 12953460909) (lf 8855274924974350483510) (lf 12953460909) (lf 12953460909)) (node (lf 7449731143) (lf 9372026978707803340900) (lf 7449731143) (lf 7449731143)) (lf 3260685)) (node (node (lf 8043618171440365453450) (lf 8855392004271011168284) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1531963) (lf 8855301948771138011194) (lf 1531963) (lf 1531963)) (node (lf 12691900407449987481672) (lf 101164465848332) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 3178841))) (node (node (node (lf 9463472261) (lf 1008906381418037302) (lf 9463472261) (lf 9463472261)) (node (lf 12013887651) (lf 8265123224305089069100) (lf 12013887651) (lf 12013887651)) (node (lf 15235326147) (lf 8043735289215570313288) (lf 15235326147) (lf 15235326147)) (node (lf 61030076604459) (lf 765702103586127908) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1302673) (lf 1026937272601968724) (lf 1302673) (lf 1302673)) (node (lf 26941055082509) (lf 8043699249423435006004) (lf 26941055082509) (lf 26941055082509)) (node (lf 110514274869385) (lf 9150593983432754987092) (lf 110514274869385) (lf 110514274869385)) (node (lf 8523800631) (lf 891820484265033796) (lf 8523800631) (lf 8523800631))) (node (node (lf 7822230220957683957892) (lf 7084369465202851627036) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3691405347) (lf 8412616117599299239990) (lf 3691405347) (lf 3691405347)) (node (lf 101553310987325458780586000) (lf 828750301493461000) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3227927)) (node (node (lf 10537361549) (lf 8855464061865049227292) (lf 10537361549) (lf 10537361549)) (node (lf 1532085) (lf 8265096210403906191418) (lf 1532085) (lf 1532085)) (node (lf 1826911) (lf 765693306419363860) (lf 1826911) (lf 1826911)) (lf 3219847))) (node (node (node (lf 1368199) (lf 981886982677020730) (lf 1368199) (lf 1368199)) (node (lf 15369412773) (lf 136350985551916) (lf 15369412773) (lf 15369412773)) (node (lf 125908377182403) (lf 123158724870216) (lf 125908377182403) (lf 125908377182403)) (node (lf 62129856929839) (lf 999900283486847014) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 3288473613) (lf 15033171975) (lf 3288473613) (lf 3288473613)) (node (lf 3288719403) (lf 8634058110177997701172) (lf 3288719403) (lf 3288719403)) (node (lf 120410282221763) (lf 123159932829786) (lf 120410282221763) (lf 120410282221763)) (lf 2039992)) (node (node (lf 12416376981) (lf 8264979100320919928860) (lf 12416376981) (lf 12416376981)) (node (lf 12148170917) (lf 116560447045686) (lf 12148170917) (lf 12148170917)) (node (lf 14698569875) (lf 74773770665992) (lf 14698569875) (lf 14698569875)) (lf 3227943)) (node (node (lf 6375858207) (lf 7822230229749414133804) (lf 6375858207) (lf 6375858207)) (node (lf 35738356211743) (lf 9150611983537613340730) (lf 35738356211743) (lf 35738356211743)) (node (lf 14967070879) (lf 828755799991205910) (lf 14967070879) (lf 14967070879)) (lf 1026906486276390940)))) (node (node (node (node (lf 155659) (lf 837768496066019380) (lf 155659) (lf 155659)) (node (lf 10625756967207516209168) (lf 7379562415175108132908) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 140200551866543) (lf 116561118134336) (lf 140200551866543) (lf 140200551866543)) (node (lf 1859683) (lf 828753601236353050) (lf 1859683) (lf 1859683))) (node (node (lf 1269899) (lf 12886040640) (lf 1269899) (lf 1269899)) (node (lf 101166882275492) (lf 8043618184630142189620) (lf 101166882275492) (lf 101166882275492)) (node (lf 1468216364308684806) (lf 8412670172889455689804) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 62129856716849) (lf 93465468403754) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10403094675) (lf 17046790270) (lf 10403094675) (lf 10403094675)) (node (lf 35737416622125) (lf 9371999930721760002100) (lf 35737416622125) (lf 35737416622125)) (node (lf 112713499443340) (lf 139653010145376) (lf 112713499443340) (lf 112713499443340)) (lf 3252619)) (node (node (lf 87421711769747) (lf 8633977032190565351452) (lf 87421711769747) (lf 87421711769747)) (node (lf 9076653868811560468630) (lf 9371972910223507357750) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122059885166742) (lf 738667310608580620) (lf 122059885166742) (lf 122059885166742)) (lf 3211591))) (node (node (node (lf 1335443) (lf 1080962875944468532) (lf 1335443) (lf 1335443)) (node (lf 8265006124671624773776) (lf 112161729380396) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 12953575601) (lf 9150611986836148224064) (lf 12953575601) (lf 12953575601)) (node (lf 125909316706469) (lf 84669375381530) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 7527046280383705464964) (lf 1117002667811340360) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 129204361715875) (lf 9150449850652492824628) (lf 129204361715875) (lf 129204361715875)) (node (lf 48933166964745) (lf 9150666036628746534988) (lf 48933166964745) (lf 48933166964745)) (node (lf 679987) (lf 882809986475393086) (lf 679987) (lf 679987))) (node (node (lf 10182836931262867980292) (lf 6862999529118679597084) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 132503030833297) (lf 7527136373262611120182) (lf 132503030833297) (lf 132503030833297)) (node (lf 16040714443) (lf 139653681234026) (lf 16040714443) (lf 16040714443)) (lf 3244303)) (node (node (lf 18143888236557) (lf 119857237147676) (lf 18143888236557) (lf 18143888236557)) (node (lf 34088820293658) (lf 8043681238323460374586) (lf 34088820293658) (lf 34088820293658)) (node (lf 51683154083914) (lf 999876089399148556) (lf 51683154083914) (lf 51683154083914)) (lf 3342681))) (node (node (node (lf 10000375941) (lf 12214951990) (lf 10000375941) (lf 10000375941)) (node (lf 29140078338083) (lf 8855419034664868462636) (lf 29140078338083) (lf 29140078338083)) (node (lf 14161633475) (lf 8634031099575349706824) (lf 14161633475) (lf 14161633475)) (node (lf 58830449360938) (lf 7231979450987862016036) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 1433739) (lf 1080980468130512980) (lf 1433739) (lf 1433739)) (node (lf 26391299260428) (lf 8633995059783214399540) (lf 26391299260428) (lf 26391299260428)) (node (lf 110514207752328) (lf 8855464092651374805076) (lf 110514207752328) (lf 110514207752328)) (node (lf 2089207) (lf 107759119499332) (lf 2089207) (lf 2089207))) (node (node (lf 1252030384766599174) (lf 8043600157037493141532) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 12148170899) (lf 9150485880549023481910) (lf 12148170899) (lf 12148170899)) (node (lf 1728595) (lf 101164197412872) (lf 1728595) (lf 1728595)) (lf 3195163)) (node (node (lf 10537312397) (lf 131951865233436) (lf 10537312397) (lf 10537312397)) (node (lf 1581229) (lf 9150539925943575281722) (lf 1581229) (lf 1581229)) (node (lf 12913288357932668928030) (lf 855785094202769428) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 774704907143184412))) (node (node (node (lf 9740205138888510980100) (lf 12483387450) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1368103) (lf 6863008549512073887796) (lf 1368103) (lf 1368103)) (node (lf 125908377215173) (lf 9371954905720602493000) (lf 125908377215173) (lf 125908377215173)) (node (lf 140203907735787) (lf 91266445148198) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 5435957257) (lf 1053965467436007520) (lf 5435957257) (lf 5435957257)) (node (lf 3154468903) (lf 8412724202890844700724) (lf 3154468903) (lf 3154468903)) (node (lf 129207314768067) (lf 8634103167064992415834) (lf 129207314768067) (lf 129207314768067)) (lf 69826908110942)) (node (node (lf 10805747849) (lf 9150422815860589019164) (lf 10805747849) (lf 10805747849)) (node (lf 1499191) (lf 9371900852629469298742) (lf 1499191) (lf 1499191)) (node (lf 48384216547396) (lf 7010429357724455305228) (lf 48384216547396) (lf 48384216547396)) (lf 3195179)) (node (node (lf 14966595743) (lf 98967589650476) (lf 14966595743) (lf 14966595743)) (node (lf 34638576148527) (lf 139650460008506) (lf 34638576148527) (lf 34638576148527)) (node (lf 17114587295) (lf 101165136936982) (lf 17114587295) (lf 17114587295)) (lf 1080949681804935196)))) (node (node (node (node (lf 548899) (lf 900818890849321012) (lf 548899) (lf 548899)) (node (lf 15100813471) (lf 105564659515436) (lf 15100813471) (lf 15100813471)) (node (lf 7084410014100092207262) (lf 8265123235300205346880) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15369789603) (lf 792718202718519322) (lf 15369789603) (lf 15369789603))) (node (node (lf 24740957921293) (lf 1144019866924613643) (lf 24740957921293) (lf 24740957921293)) (node (lf 101166882259080) (lf 8855274923874838855732) (lf 101166882259080) (lf 101166882259080)) (node (lf 13893181639) (lf 9371900864724097204300) (lf 13893181639) (lf 13893181639)) (node (lf 62129789599792) (lf 104465953390654) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 12013723795) (lf 1144050653854679160) (lf 12013723795) (lf 12013723795)) (node (lf 11215908654132681342992) (lf 7379535399074901999670) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5436465227) (lf 9372026976508780085344) (lf 5436465227) (lf 5436465227)) (lf 3211529)) (node (node (lf 120409073885339) (lf 7822338307344378200092) (lf 120409073885339) (lf 120409073885339)) (node (lf 12953526455) (lf 9372026953419035902006) (lf 12953526455) (lf 12953526455)) (node (lf 1108007568218308758) (lf 7453250294686092181516) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3342663))) (node (node (node (lf 872488965) (lf 837769595577647158) (lf 872488965) (lf 872488965)) (node (lf 2886000675) (lf 8043735273822407524396) (lf 2886000675) (lf 2886000675)) (node (lf 869299194036617376) (lf 139650862661696) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 125909249589412) (lf 828755800662294560) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 139271) (lf 1026932874555457612) (lf 139271) (lf 139271)) (node (lf 8633859947400709554314) (lf 8043681235024925491252) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535120437257) (lf 119860995244116) (lf 44535120437257) (lf 44535120437257)) (node (lf 2023603) (lf 891817185730150462) (lf 2023603) (lf 2023603))) (node (node (lf 14295408787) (lf 8043591149838238384156) (lf 14295408787) (lf 14295408787)) (node (lf 132504104607889) (lf 8412580088802280210486) (lf 132504104607889) (lf 132504104607889)) (node (lf 53331750412365) (lf 9372063010803357253738) (lf 53331750412365) (lf 53331750412365)) (lf 3178773)) (node (node (lf 17594132414484) (lf 8412724189696705167388) (lf 17594132414484) (lf 17594132414484)) (node (lf 12550824107) (lf 8633977048683239768122) (lf 12550824107) (lf 12550824107)) (node (lf 122610245066955) (lf 828747003763834900) (lf 122610245066955) (lf 122610245066955)) (lf 3318163))) (node (node (node (lf 13221666949) (lf 1144014370239397942) (lf 13221666949) (lf 13221666949)) (node (lf 10773348923200854310916) (lf 8634085127377715462188) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 55530505183301) (lf 8265123239698251857992) (lf 55530505183301) (lf 55530505183301)) (node (lf 130857656139978) (lf 828759099599880230) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 1695879) (lf 1026940571136852058) (lf 1695879) (lf 1695879)) (node (lf 11611234469) (lf 8412670159695316156468) (lf 11611234469) (lf 11611234469)) (node (lf 50033081294923) (lf 131955623329876) (lf 50033081294923) (lf 50033081294923)) (node (lf 66528440295513) (lf 108857557385286) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 12282224791) (lf 8633895967397272535068) (lf 12282224791) (lf 12282224791)) (node (lf 12550824099) (lf 8265060179407863906358) (lf 12550824099) (lf 12550824099)) (node (lf 1745107) (lf 7305793433487435923464) (lf 1745107) (lf 1745107)) (lf 3326235)) (node (node (lf 2214846487) (lf 9371999917527620468764) (lf 2214846487) (lf 2214846487)) (node (lf 1417373) (lf 9150566947541339553850) (lf 1417373) (lf 1417373)) (node (lf 123710025195679) (lf 909808494495481876) (lf 123710025195679) (lf 123710025195679)) (lf 837755301926486044))) (node (node (node (lf 1122437) (lf 1116994971498381370) (lf 1122437) (lf 1122437)) (node (lf 12282290339) (lf 7822239241346715402292) (lf 12282290339) (lf 12282290339)) (node (lf 117111747289221) (lf 9150611991234194735176) (lf 117111747289221) (lf 117111747289221)) (node (lf 140203907735727) (lf 792726998811541546) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 9731940489) (lf 15301959780) (lf 9731940489) (lf 9731940489)) (node (lf 7449600047) (lf 9150593965840568942644) (lf 7449600047) (lf 7449600047)) (node (lf 8634058123378647646346) (lf 136354072559706) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 140204310388959)) (node (node (lf 87970997764232) (lf 8043645193033766928412) (lf 87970997764232) (lf 87970997764232)) (node (lf 531458844581576726) (lf 8634058111277509328950) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 14295908548) (lf 5903651734897633214476) (lf 14295908548) (lf 14295908548)) (lf 3244337)) (node (node (lf 12819095703) (lf 9371756731943835041836) (lf 12819095703) (lf 12819095703)) (node (lf 96114251522628260181950494) (lf 8043681241621995257920) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 53332690018337) (lf 82470352125974) (lf 53332690018337) (lf 53332690018337)) (lf 819749699509993516)))) (node (node (node (node (lf 1204357) (lf 1008905279020367883) (lf 1204357) (lf 1204357)) (node (lf 15100813469) (lf 8043681230626878980140) (lf 15100813469) (lf 15100813469)) (node (lf 9371810785588483047582) (lf 9371927879724791709760) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1876069) (lf 101165405175834) (lf 1876069) (lf 1876069))) (node (node (lf 81000833945388945089052676) (lf 1008916274136809479) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 90067113590792198824411146) (lf 7527136372163099492404) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535120453701) (lf 9150593979034708475980) (lf 44535120453701) (lf 44535120453701)) (node (lf 16175186096) (lf 108864000032838) (lf 16175186096) (lf 16175186096))) (node (node (lf 7748434236364146507923) (lf 7379472334386467536924) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132503030849709) (lf 8264979114614571089974) (lf 132503030849709) (lf 132503030849709)) (node (lf 5302214727) (lf 136354743648356) (lf 5302214727) (lf 5302214727)) (lf 3326217)) (node (node (lf 120409073868947) (lf 8043735265026314502172) (lf 120409073868947) (lf 120409073868947)) (node (lf 16711622837) (lf 8043645209526441345082) (lf 16711622837) (lf 16711622837)) (node (lf 66526963769417) (lf 792710507210866700) (lf 66526963769417) (lf 66526963769417)) (lf 3211601))) (node (node (node (lf 1409392645) (lf 900819990360948790) (lf 1409392645) (lf 1409392645)) (node (lf 15235063971) (lf 8634031084182186917932) (lf 15235063971) (lf 15235063971)) (node (lf 5033746499) (lf 7822338331533634011208) (lf 5033746499) (lf 5033746499)) (node (lf 66527500738633) (lf 101165807894560) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 647199) (lf 1080976070084001868) (lf 647199) (lf 647199)) (node (lf 1417261) (lf 8855337974269622157364) (lf 1417261) (lf 1417261)) (node (lf 57730333810761) (lf 8412724220483030745172) (lf 57730333810761) (lf 57730333810761)) (node (lf 135255098540210) (lf 104460584615998) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 14295474325) (lf 8633886960198017777692) (lf 14295474325) (lf 14295474325)) (node (lf 3959857203) (lf 7527172402059630149686) (lf 3959857203) (lf 3959857203)) (node (lf 62128917192781) (lf 675614716802023432) (lf 62128917192781) (lf 62128917192781)) (lf 3293461)) (node (node (lf 88521223397525) (lf 9150593952646429409308) (lf 88521223397525) (lf 88521223397525)) (node (lf 105015911211163) (lf 8412634134196832010298) (lf 105015911211163) (lf 105015911211163)) (node (lf 122060489244826) (lf 7010483405318030360596) (lf 122060489244826) (lf 122060489244826)) (lf 3285391))) (node (node (node (lf 319495) (lf 900822189384204346) (lf 319495) (lf 319495)) (node (lf 125905692565667) (lf 8634103141776224976940) (lf 125905692565667) (lf 125905692565667)) (node (lf 97926681115943860034904068) (lf 8855419050058031251528) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1071985919098699946) (lf 891813892429758502) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 7600842271574581133446) (lf 1117012563684425818) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11879686285) (lf 9150539922645040398388) (lf 11879686285) (lf 11879686285)) (node (lf 99740291179273090748661770) (lf 9150666041026793046100) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8121024600) (lf 6980042832) (lf 8121024600) (lf 8121024600))) (node (node (lf 12282159251) (lf 7084387479601361141788) (lf 12282159251) (lf 12282159251)) (node (lf 3557179428) (lf 9371864823832450269238) (lf 3557179428) (lf 3557179428)) (node (lf 1794259) (lf 891787498379329544) (lf 1794259) (lf 1794259)) (lf 3277089)) (node (node (lf 4228112411) (lf 6862999537914772619308) (lf 4228112411) (lf 4228112411)) (node (lf 35738356244527) (lf 8855446063959214129210) (lf 35738356244527) (lf 35738356244527)) (node (lf 140202833862863) (lf 6051225692985136201750) (lf 140202833862863) (lf 140202833862863)) (lf 918820095219302428))) (node (node (node (lf 13490069641) (lf 900825487919087680) (lf 13490069641) (lf 13490069641)) (node (lf 12416508069) (lf 100067638165556) (lf 12416508069) (lf 12416508069)) (node (lf 7822338331541218279556) (lf 136352864600136) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1144046262788374702) (lf 101166478983210) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 11879456905) (lf 15704612970) (lf 11879456905) (lf 11879456905)) (node (lf 16040468655) (lf 8855464075059188760628) (lf 16040468655) (lf 16040468655)) (node (lf 44535388921869) (lf 9372063002007264231514) (lf 44535388921869) (lf 44535388921869)) (lf 140204243271902)) (node (node (lf 101165808386184) (lf 8855301932278463594524) (lf 101165808386184) (lf 101165808386184)) (node (lf 105015777091751) (lf 8412724203990356328502) (lf 105015777091751) (lf 105015777091751)) (node (lf 14295793812) (lf 6493947545257412608012) (lf 14295793812) (lf 14295793812)) (lf 3309887)) (node (node (lf 35736342749213) (lf 7822239236948668891180) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115691372719) (lf 8855337980866691924032) (lf 106115691372719) (lf 106115691372719)) (node (lf 53332622901280) (lf 7453205266386399789082) (lf 53332622901280) (lf 53332622901280)) (lf 981879286095626284))))) (node (node (node (node (node (lf 155653) (lf 1144008872681259052) (lf 155653) (lf 155653)) (node (lf 10625756950164884652048) (lf 9371765739143089799212) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 105015911309487) (lf 9150503900445091135552) (lf 105015911309487) (lf 105015911309487)) (node (lf 15101313184) (lf 828752501724708890) (lf 15101313184) (lf 15101313184))) (node (node (lf 352267) (lf 1008911876090232839) (lf 352267) (lf 352267)) (node (lf 11879620745) (lf 7379535397975390371892) (lf 11879620745) (lf 11879620745)) (node (lf 1630279) (lf 9372026963314640552008) (lf 1630279) (lf 1630279)) (node (lf 1974385) (lf 882798992432857130) (lf 1974385) (lf 1974385))) (node (node (lf 1812111379) (lf 17046683655) (lf 1812111379) (lf 1812111379)) (node (lf 16040452263) (lf 136351522422836) (lf 16040452263) (lf 16040452263)) (node (lf 43985633050636) (lf 9371972933313251541088) (lf 43985633050636) (lf 43985633050636)) (lf 3162371)) (node (node (lf 85232590831888008332066826) (lf 8265042150715703230492) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9076653869361651925142) (lf 125356540198966) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16577716375) (lf 828750301761896460) (lf 16577716375) (lf 16577716375)) (lf 3260741))) (node (node (node (lf 1204363) (lf 12080021515) (lf 1204363) (lf 1204363)) (node (lf 15100813457) (lf 9150485875051465343020) (lf 15100813457) (lf 15100813457)) (node (lf 4362584096) (lf 125357211287616) (lf 4362584096) (lf 4362584096)) (node (lf 57181383442468) (lf 909811794104107034) (lf 57181383442468) (lf 57181383442468))) (node (node (lf 112710479093893) (lf 13422362635) (lf 112710479093893) (lf 112710479093893)) (node (lf 129204227498147) (lf 105565196386356) (lf 129204227498147) (lf 129204227498147)) (node (lf 57729796874311) (lf 131955086458956) (lf 57729796874311) (lf 57729796874311)) (node (lf 974899) (lf 12348883032) (lf 974899) (lf 974899))) (node (node (lf 29139004465157) (lf 8855211860285916020764) (lf 29139004465157) (lf 29139004465157)) (node (lf 11879686289) (lf 9150422830154240180278) (lf 11879686289) (lf 11879686289)) (node (lf 7449862223) (lf 9372063007504822370404) (lf 7449862223) (lf 7449862223)) (lf 3326221)) (node (node (lf 8043618172539877081226) (lf 9371900838335818137628) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 34638576050203) (lf 9150449853951027707962) (lf 34638576050203) (lf 34638576050203)) (node (lf 1794139) (lf 7231979437793722482700) (lf 1794139) (lf 1794139)) (lf 3211609))) (node (node (node (lf 10000343173) (lf 1026920779927552054) (lf 10000343173) (lf 10000343173)) (node (lf 15235113123) (lf 8412697176895033917484) (lf 15235113123) (lf 15235113123)) (node (lf 13624729795) (lf 8265096218100487585864) (lf 13624729795) (lf 13624729795)) (node (lf 60480320979018) (lf 792723701350400036) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 1433745) (lf 14227767307) (lf 1433745) (lf 1433745)) (node (lf 26391299309604) (lf 8265060178308352278580) (lf 26391299309604) (lf 26391299309604)) (node (lf 13490503876) (lf 9371954912317672259668) (lf 13490503876) (lf 13490503876)) (node (lf 17114800375) (lf 891820485338775620) (lf 17114800375) (lf 17114800375))) (node (node (lf 1237015) (lf 7379517370382741323804) (lf 1237015) (lf 1237015)) (node (lf 12282405043) (lf 109963377180726) (lf 12282405043) (lf 12282405043)) (node (lf 101553901283135817486237712) (lf 738665111585325064) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3277079)) (node (node (lf 88521223348365) (lf 9150611967044938924060) (lf 88521223348365) (lf 88521223348365)) (node (lf 1532077) (lf 8412670162993851039802) (lf 1532077) (lf 1532077)) (node (lf 69825498701915) (lf 7453277320681902964756) (lf 69825498701915) (lf 69825498701915)) (lf 100064886702087))) (node (node (node (lf 1630343) (lf 1008908580441292858) (lf 1630343) (lf 1630343)) (node (lf 15369281669) (lf 139649520484396) (lf 15369281669) (lf 15369281669)) (node (lf 117111747322053) (lf 8634085142770878251080) (lf 117111747322053) (lf 117111747322053)) (node (lf 69826572574767) (lf 101166210678822) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 5435957261) (lf 15033491552) (lf 5435957261) (lf 5435957261)) (node (lf 3288719399) (lf 8855419039062914973748) (lf 3288719399) (lf 3288719399)) (node (lf 129206375243971) (lf 8855446081551400173658) (lf 129206375243971) (lf 129206375243971)) (lf 2089087)) (node (node (lf 10805764233) (lf 8412553052910864777244) (lf 10805764233) (lf 10805764233)) (node (lf 12148170901) (lf 8634031089679745056822) (lf 12148170901) (lf 12148170901)) (node (lf 1744981) (lf 999873890375893000) (lf 1744981) (lf 1744981)) (lf 3260711)) (node (node (lf 10805829787) (lf 8043591158634331406380) (lf 10805829787) (lf 10805829787)) (node (lf 69823350956087) (lf 9371972912422530613306) (lf 69823350956087) (lf 69823350956087)) (node (lf 140202699612367) (lf 765694405930991638) (lf 140202699612367) (lf 140202699612367)) (lf 10469212171)))) (node (node (node (node (lf 548875) (lf 864790093561856052) (lf 548875) (lf 548875)) (node (lf 10805829789) (lf 7822284272944942678060) (lf 10805829789) (lf 10805829789)) (node (lf 140200551866527) (lf 8855392024062220468288) (lf 140200551866527) (lf 140200551866527)) (node (lf 7181475939) (lf 828755800259641370) (lf 7181475939) (lf 7181475939))) (node (node (lf 1400971) (lf 1053947875249963072) (lf 1400971) (lf 1400971)) (node (lf 96768164659336) (lf 8264979113515059462196) (lf 96768164659336) (lf 96768164659336)) (node (lf 1468216364241534982) (lf 116561923440716) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 62129454063665) (lf 1071950177185234986) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12013707411) (lf 1080992560946429963) (lf 12013707411) (lf 12013707411)) (node (lf 62126769446959) (lf 9372026952319524274228) (lf 62126769446959) (lf 62126769446959)) (node (lf 13758972044) (lf 9150639026026098540640) (lf 13758972044) (lf 13758972044)) (lf 3260675)) (node (node (lf 120407194837147) (lf 8855337961075482624028) (lf 120407194837147) (lf 120407194837147)) (node (lf 12416639157) (lf 131953610063926) (lf 12416639157) (lf 12416639157)) (node (lf 135254830104726) (lf 738667311682322444) (lf 135254830104726) (lf 135254830104726)) (lf 3227975))) (node (node (node (lf 1597587) (lf 1116991672963498036) (lf 1597587) (lf 1597587)) (node (lf 1335331) (lf 8633995055385167888428) (lf 1335331) (lf 1335331)) (node (lf 12953575585) (lf 9371972915721065496640) (lf 12953575585) (lf 12953575585)) (node (lf 15369781444) (lf 1071941381092212762) (lf 15369781444) (lf 15369781444))) (node (node (lf 7527046286980976582794) (lf 1117002668079775816) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 129205167055019) (lf 9371810779537410097204) (lf 129205167055019) (lf 129205167055019)) (node (lf 57729259986953) (lf 9372062994310682837068) (lf 57729259986953) (lf 57729259986953)) (node (lf 64877763379250) (lf 882809987549134910) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 10182981046450943836164) (lf 7379508363183486566428) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12953460881) (lf 7822284278442500816950) (lf 12953460881) (lf 12953460881)) (node (lf 14966972615) (lf 136355548954736) (lf 14966972615) (lf 14966972615)) (lf 3260687)) (node (node (lf 15944730714125) (lf 8634058096983858167836) (lf 15944730714125) (lf 15944730714125)) (node (lf 34088820228122) (lf 8265042167208377647162) (lf 34088820228122) (lf 34088820228122)) (node (lf 51683154083866) (lf 1071933684510818316) (lf 51683154083866) (lf 51683154083866)) (lf 3162463))) (node (node (node (lf 11074117765) (lf 1053942377691824182) (lf 11074117765) (lf 11074117765)) (node (lf 55528894275619) (lf 9150566939844758159404) (lf 55528894275619) (lf 55528894275619)) (node (lf 15235375299) (lf 8855392028460266979400) (lf 15235375299) (lf 15235375299)) (node (lf 131407411962059) (lf 855774095059959844) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1695883) (lf 1117009265149542484) (lf 1695883) (lf 1695883)) (node (lf 97318390292645) (lf 8855355988668131672116) (lf 97318390292645) (lf 97318390292645)) (node (lf 13490503816) (lf 9150611997831264501844) (lf 13490503816) (lf 13490503816)) (node (lf 17114783927) (lf 107759119564868) (lf 17114783927) (lf 17114783927))) (node (node (lf 1252030385236402182) (lf 8264961085922410414108) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 12550856883) (lf 9371846809433940754486) (lf 12550856883) (lf 12550856883)) (node (lf 6107603027) (lf 7231979435594699227144) (lf 6107603027) (lf 6107603027)) (lf 3244315)) (node (node (lf 720662262378037388) (lf 136349911810076) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1581213) (lf 9371900854828492554298) (lf 1581213) (lf 1581213)) (node (lf 15101321435) (lf 101165002588180) (lf 15101321435) (lf 15101321435)) (lf 810733704162213916))) (node (node (node (lf 9740205138888510980100) (lf 1053944576715079738) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 10846928735012479320070) (lf 7084369478396991160372) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 117111478853765) (lf 125357748158536) (lf 117111478853765) (lf 117111478853765)) (node (lf 132507192090831) (lf 1071947978161979430) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 3288604689) (lf 1117015862219309152) (lf 3288604689) (lf 3288604689)) (node (lf 4228243499) (lf 123157382692916) (lf 4228243499) (lf 4228243499)) (node (lf 8043708269824413548682) (lf 8855464095949909688410) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 69826908110910)) (node (node (lf 12416458901) (lf 9371783744745506291740) (lf 12416458901) (lf 12416458901)) (node (lf 34638307581975) (lf 8265123229802647207990) (lf 34638307581975) (lf 34638307581975)) (node (lf 48384216547348) (lf 7453151215494289850380) (lf 48384216547348) (lf 48384216547348)) (lf 3244331)) (node (node (lf 10671579287) (lf 8633886968994110799916) (lf 10671579287) (lf 10671579287)) (node (lf 34638576148511) (lf 9150666026733141884986) (lf 34638576148511) (lf 34638576148511)) (node (lf 9371954918371161129118) (lf 855766398478565398) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 1116978478823964700)))) (node (node (node (node (lf 77978150488493595035746308) (lf 918833289358835764) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 123708011454623) (lf 8633941012189639344172) (lf 123708011454623) (lf 123708011454623)) (node (lf 9371810785588751548590) (lf 8412697187890150195264) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 15772442819) (lf 855785094605422618) (lf 15772442819) (lf 15772442819))) (node (node (lf 42333143932933) (lf 1144019867797536832) (lf 42333143932933) (lf 42333143932933)) (node (lf 1400875) (lf 9150422829054728552500) (lf 1400875) (lf 1400875)) (node (lf 13893165251) (lf 9150566957436944203852) (lf 13893165251) (lf 13893165251)) (node (lf 62129386946608) (lf 104465953521726) (lf 62129386946608) (lf 62129386946608))) (node (node (lf 14161207443) (lf 1144050654123114616) (lf 14161207443) (lf 14161207443)) (node (lf 11216124826914795126800) (lf 7527109351664846848054) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 5436465223) (lf 9372063005305799114848) (lf 5436465223) (lf 5436465223)) (lf 3227913)) (node (node (lf 102815008776339) (lf 8412634117704157593628) (lf 102815008776339) (lf 102815008776339)) (node (lf 136902151184567) (lf 9372062982216054931510) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332287332425) (lf 765688908372852748) (lf 53332287332425) (lf 53332287332425)) (lf 3162443))) (node (node (node (lf 1409359877) (lf 864791193073483830) (lf 1409359877) (lf 1409359877)) (node (lf 11208532131) (lf 8265096202707324796972) (lf 11208532131) (lf 11208532131)) (node (lf 1597507) (lf 9150639008433912496192) (lf 1597507) (lf 1597507)) (node (lf 15369535652) (lf 855785095008075808) (lf 15369535652) (lf 15369535652))) (node (node (lf 253969) (lf 13690830859) (lf 253969) (lf 253969)) (node (lf 8633913991695816810634) (lf 8265042163909842763828) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 57730333745221) (lf 8855419056655101018196) (lf 57730333745221) (lf 57730333745221)) (node (lf 1859795) (lf 891817186803892286) (lf 1859795) (lf 1859795))) (node (node (lf 117108525670547) (lf 8264952078723155656732) (lf 117108525670547) (lf 117108525670547)) (node (lf 8855301943827497320592) (lf 105565330604086) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 62128917192783) (lf 9372063014101892137072) (lf 62128917192783) (lf 62128917192783)) (lf 3195157)) (node (node (lf 17594132414476) (lf 123155772080156) (lf 17594132414476) (lf 17594132414476)) (node (lf 12550758555) (lf 8855337977568157040698) (lf 12550758555) (lf 12550758555)) (node (lf 122610245066907) (lf 7010456383720266088468) (lf 122610245066907) (lf 122610245066907)) (lf 3342687))) (node (node (node (lf 13221798021) (lf 864793392096739386) (lf 13221798021) (lf 13221798021)) (node (lf 11611185315) (lf 9150593961442522431532) (lf 11611185315) (lf 11611185315)) (node (lf 55531042054213) (lf 8412697192288196706376) (lf 55531042054213) (lf 55531042054213)) (node (lf 130857656139946) (lf 792724799788285990) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 1433759) (lf 14630469643) (lf 1433759) (lf 1433759)) (node (lf 11611234445) (lf 116560312827956) (lf 11611234445) (lf 11611234445)) (node (lf 50032947060803) (lf 136353669906516) (lf 50032947060803) (lf 50032947060803)) (node (lf 66528373178456) (lf 108858631127110) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 1302679) (lf 8855256896282189807644) (lf 1302679) (lf 1302679)) (node (lf 12550824083) (lf 8412634131997808754742) (lf 12550824083) (lf 12550824083)) (node (lf 14698586323) (lf 882780299124572168) (lf 14698586323) (lf 14698586323)) (lf 3178785)) (node (node (lf 4228128799) (lf 9150666010240467468316) (lf 4228128799) (lf 4228128799)) (node (lf 864793395117523100) (lf 8412724206189379584058) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 15101321423) (lf 81369766690836) (lf 15101321423) (lf 15101321423)) (lf 864776899690758172))) (node (node (node (lf 13490004101) (lf 1144016569262653498) (lf 13490004101) (lf 13490004101)) (node (lf 12282355879) (lf 8043600170231632674868) (lf 12282355879) (lf 12282355879)) (node (lf 125907840311429) (lf 9371972920119112007752) (lf 125907840311429) (lf 125907840311429)) (node (lf 140203773485263) (lf 792726999885283370) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10805715085) (lf 1080989262411497479) (lf 10805715085) (lf 10805715085)) (node (lf 11879702699) (lf 9371954894725486215220) (lf 11879702699) (lf 11879702699)) (node (lf 8634058124478159274122) (lf 139652607492186) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 140204310388927)) (node (node (lf 101165808402580) (lf 8265006121918684200988) (lf 101165808402580) (lf 101165808402580)) (node (lf 531454995955236886) (lf 8855419040162426601526) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 14295908500) (lf 6051225687487578062860) (lf 14295908500) (lf 14295908500)) (lf 3260721)) (node (node (lf 14966579351) (lf 6863008545114027376684) (lf 14966579351) (lf 14966579351)) (node (lf 106115691405495) (lf 8265042170506912530496) (lf 106115691405495) (lf 106115691405495)) (node (lf 53332689952801) (lf 1071939182068957206) (lf 53332689952801) (lf 53332689952801)) (lf 900814492802809900)))) (node (node (node (node (lf 1335429) (lf 1008905281906409524) (lf 1335429) (lf 1335429)) (node (lf 106113677893777) (lf 8265042159511796252716) (lf 106113677893777) (lf 106113677893777)) (node (lf 9371806279240076607646) (lf 8412724209487914467392) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 57731139264581) (lf 101165405241370) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 81000834017446539126980612) (lf 1008916276754251848) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90068884478223274941366282) (lf 7822284277342989189172) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48933166964805) (lf 9371954907919625748556) (lf 48933166964805) (lf 48933166964805)) (node (lf 16175186096) (lf 111063023157322) (lf 16175186096) (lf 16175186096))) (node (node (lf 1220629) (lf 8043555121041219354652) (lf 1220629) (lf 1220629)) (node (lf 12953460911) (lf 8412553067204515938358) (lf 12953460911) (lf 12953460911)) (node (lf 6375989323) (lf 139653278580836) (lf 6375989323) (lf 6375989323)) (lf 3178765)) (node (node (lf 6862900449933387776138) (lf 8265096193911231774748) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1581241) (lf 8265006138411358617658) (lf 1581241) (lf 1581241)) (node (lf 1549291054346960968) (lf 855785093665898508) (lf 1549291054346960968) (lf 1549291054346960968)) (lf 3244369))) (node (node (node (lf 2483134469) (lf 918834388870463542) (lf 2483134469) (lf 2483134469)) (node (lf 11476983971) (lf 8855392013067104190508) (lf 11476983971) (lf 11476983971)) (node (lf 13356277955) (lf 8265060189303468556360) (lf 13356277955) (lf 13356277955)) (node (lf 66528037642313) (lf 999900283084193824) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 647215) (lf 1117004867103031372) (lf 647215) (lf 647215)) (node (lf 26941055131685) (lf 9150485879449511854132) (lf 26941055131685) (lf 26941055131685)) (node (lf 48933703852041) (lf 123159530176596) (lf 48933703852041) (lf 48933703852041)) (node (lf 2023543) (lf 104460584681534) (lf 2023543) (lf 2023543))) (node (node (lf 12147925125) (lf 9150395794262824747036) (lf 12147925125) (lf 12147925125)) (node (lf 3557187619) (lf 7822320307239519846454) (lf 3557187619) (lf 3557187619)) (node (lf 53331750395921) (lf 5903651732698609958920) (lf 53331750395921) (lf 53331750395921)) (lf 3326229)) (node (node (lf 88521223397517) (lf 9371954881531346681884) (lf 88521223397517) (lf 88521223397517)) (node (lf 102816351084699) (lf 8855355991966666555450) (lf 102816351084699) (lf 102816351084699)) (node (lf 122060489179290) (lf 7453205263087864905748) (lf 122060489179290) (lf 122060489179290)) (lf 3309935))) (node (node (node (lf 581639) (lf 918836587893719098) (lf 581639) (lf 581639)) (node (lf 11611185285) (lf 9150611975841031946284) (lf 11611185285) (lf 11611185285)) (node (lf 125907571876035) (lf 9150566955237920948296) (lf 125907571876035) (lf 125907571876035)) (node (lf 1957999) (lf 909828290939273254) (lf 1957999) (lf 1957999))) (node (node (lf 1187857) (lf 1144034161448697946) (lf 1187857) (lf 1187857)) (node (lf 11611185293) (lf 9371900851529957670964) (lf 11611185293) (lf 11611185293)) (node (lf 113813212455107) (lf 9372026969911710318676) (lf 113813212455107) (lf 113813212455107)) (lf 2040054)) (node (node (lf 12282224791) (lf 7379535384781250838556) (lf 12282224791) (lf 12282224791)) (node (lf 3557179412) (lf 8043735279319965663286) (lf 3557179412) (lf 3557179412)) (node (lf 1728707) (lf 891787498916200456) (lf 1728707) (lf 1728707)) (lf 3326241)) (node (node (lf 6375596059) (lf 7084360466799689891884) (lf 6375596059) (lf 6375596059)) (node (lf 35738356244511) (lf 9150593969139103825978) (lf 35738356244511) (lf 35738356244511)) (node (lf 140202833862815) (lf 828747003898052630) (lf 140202833862815) (lf 140202833862815)) (lf 954848892238331932))) (node (node (node (lf 1646729) (lf 918839886428602432) (lf 1646729) (lf 1646729)) (node (lf 11208532105) (lf 8855256909476329340980) (lf 11208532105) (lf 11208532105)) (node (lf 8412634141899923931268) (lf 139651399532616) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1080995317913600174) (lf 101166479114282) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 11879587985) (lf 16107266160) (lf 11879587985) (lf 11879587985)) (node (lf 11745452199) (lf 9150611980239078457396) (lf 11745452199) (lf 11745452199)) (node (lf 42336231399437) (lf 125359358771296) (lf 42336231399437) (lf 42336231399437)) (lf 140204243271870)) (node (node (lf 1269787) (lf 9150449837458353291292) (lf 1269787) (lf 1269787)) (node (lf 105015642841239) (lf 123157516910646) (lf 105015642841239) (lf 105015642841239)) (node (lf 14967005383) (lf 828747003226963980) (lf 14967005383) (lf 14967005383)) (lf 3350935)) (node (node (lf 35736342732817) (lf 8043600165833586163756) (lf 35736342732817) (lf 35736342732817)) (node (lf 106115691372703) (lf 9150485886046581620800) (lf 106115691372703) (lf 106115691372703)) (node (lf 53332622835744) (lf 720660608680460314) (lf 53332622835744) (lf 53332622835744)) (lf 1008900883859898412))))) (node (node (node (node (node (lf 548869) (lf 819754097556504628) (lf 548869) (lf 548869)) (node (lf 87046201075363972919820304) (lf 7379535393577343860780) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 105015911309471) (lf 8265096213702441074752) (lf 105015911309471) (lf 105015911309471)) (node (lf 15101313184) (lf 7010501423015074758682) (lf 15101313184) (lf 15101313184))) (node (node (lf 614411) (lf 1008911878976176192) (lf 614411) (lf 614411)) (node (lf 12416491657) (lf 7527109350565335220276) (lf 12416491657) (lf 12416491657)) (node (lf 12027628456416746422278) (lf 9372062992111659581512) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 62129856913489) (lf 909820590197129258) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1812127763) (lf 17046757502) (lf 1812127763) (lf 1812127763)) (node (lf 16040583343) (lf 139650057355316) (lf 16040583343) (lf 16040583343)) (node (lf 112713566560397) (lf 131956428636256) (lf 112713566560397) (lf 112713566560397)) (lf 3187075)) (node (node (lf 85232590957988797898440714) (lf 8412616103305648078876) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 9076626847213796245654) (lf 8855464076158700388406) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16577519767) (lf 7010483400919983849484) (lf 16577519767) (lf 16577519767)) (lf 3342661))) (node (node (node (lf 1335435) (lf 12080734260) (lf 1335435) (lf 1335435)) (node (lf 15101075617) (lf 9371846803936382615596) (lf 15101075617) (lf 15101075617)) (node (lf 35738289045536) (lf 8634103152771341254720) (lf 35738289045536) (lf 35738289045536)) (node (lf 55531914428452) (lf 84668301574170) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 6346382602072256233604) (lf 13422911560) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 129205167038635) (lf 8633941016587685855284) (lf 129205167038635) (lf 129205167038635)) (node (lf 44535120453641) (lf 136353133035596) (lf 44535120453641) (lf 44535120453641)) (node (lf 811091) (lf 7305793463174249873470) (lf 811091) (lf 811091))) (node (node (lf 46731190509573) (lf 9150359765465805717532) (lf 46731190509573) (lf 46731190509573)) (node (lf 16174686381) (lf 9371783759039157452854) (lf 16174686381) (lf 16174686381)) (node (lf 13893198023) (lf 131957099724906) (lf 13893198023) (lf 13893198023)) (lf 3162383)) (node (node (lf 1286173) (lf 8265123215508996046876) (lf 1286173) (lf 1286173)) (node (lf 32439015923739) (lf 9371810782835944980538) (lf 32439015923739) (lf 32439015923739)) (node (lf 52232909840411) (lf 855760900920426508) (lf 52232909840411) (lf 52232909840411)) (lf 3227993))) (node (node (node (lf 11074084997) (lf 12214919222) (lf 11074084997) (lf 11074084997)) (node (lf 8338730055520019054755) (lf 119858310889516) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161600707) (lf 8412670170690432434248) (lf 14161600707) (lf 14161600707)) (node (lf 60480320978986) (lf 855785095276511268) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 1695889) (lf 14228217940) (lf 1695889) (lf 1695889)) (node (lf 26391299309580) (lf 8412634130898297126964) (lf 26391299309580) (lf 26391299309580)) (node (lf 110514207752328) (lf 125358553464916) (lf 110514207752328) (lf 110514207752328)) (node (lf 2040055) (lf 909834883848290372) (lf 2040055) (lf 2040055))) (node (node (lf 10256632915856606773254) (lf 7527091322972686172188) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12550840499) (lf 8633977046484216512566) (lf 12550840499) (lf 12550840499)) (node (lf 101553901350691461298487312) (lf 828753600028393480) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3326231)) (node (node (lf 10805813397) (lf 9371972895929856196636) (lf 10805813397) (lf 10805813397)) (node (lf 1532061) (lf 116560715481146) (lf 1532061) (lf 1532061)) (node (lf 12913153249393756454942) (lf 792714904183635988) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 102263909990407))) (node (node (node (lf 1122313) (lf 1026922978950807610) (lf 1122313) (lf 1122313)) (node (lf 125905692565637) (lf 9371999926323713490988) (lf 125905692565637) (lf 125905692565637)) (node (lf 125907840344261) (lf 8855446071655795523656) (lf 125907840344261) (lf 125907840344261)) (node (lf 69826438324303) (lf 1071957877524906022) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 2214731785) (lf 15033171979) (lf 2214731785) (lf 2214731785)) (node (lf 4228259887) (lf 9150566944242804670516) (lf 4228259887) (lf 4228259887)) (node (lf 129207314784459) (lf 9150593986731289870426) (lf 129207314784459) (lf 129207314784459)) (lf 69826975227967)) (node (node (lf 12416458903) (lf 102265050841116) (lf 12416458903) (lf 12416458903)) (node (lf 12148056213) (lf 8855392018564662329398) (lf 12148056213) (lf 12148056213)) (node (lf 48933972369429) (lf 74773770731528) (lf 48933972369429) (lf 48933972369429)) (lf 3309863)) (node (node (lf 10805829783) (lf 8264952087519248678956) (lf 10805829783) (lf 10805829783)) (node (lf 69823350956079) (lf 131953878499386) (lf 69823350956079) (lf 69823350956079)) (node (lf 140202699612319) (lf 765694407004733462) (lf 140202699612319) (lf 140202699612319)) (lf 10470121500)))) (node (node (node (node (lf 286739) (lf 864790093830291508) (lf 286739) (lf 286739)) (node (lf 123705863954589) (lf 8043645201829859950636) (lf 123705863954589) (lf 123705863954589)) (node (lf 140200551833775) (lf 9150539929242110165056) (lf 140200551833775) (lf 140200551833775)) (node (lf 15772459235) (lf 765696604954247194) (lf 15772459235) (lf 15772459235))) (node (node (lf 1663115) (lf 1116998269764829248) (lf 1663115) (lf 1663115)) (node (lf 101166211170440) (lf 8412553066105004310580) (lf 101166211170440) (lf 101166211170440)) (node (lf 113812943986883) (lf 8634031101774372962380) (lf 113812943986883) (lf 113812943986883)) (node (lf 62129789796432) (lf 855780692129726512) (lf 62129789796432) (lf 62129789796432))) (node (node (lf 14161191059) (lf 1080992562758418538) (lf 14161191059) (lf 14161191059)) (node (lf 62126769446957) (lf 9372062981116543303732) (lf 62126769446957) (lf 62126769446957)) (node (lf 112713499443340) (lf 9371999954911015813216) (lf 112713499443340) (lf 112713499443340)) (lf 3318163)) (node (node (lf 102814874558611) (lf 9150485866255372320796) (lf 102814874558611) (lf 102814874558611)) (node (lf 12416639157) (lf 136351656640566) (lf 12416639157) (lf 12416639157)) (node (lf 135254024700054) (lf 828753600296828940) (lf 135254024700054) (lf 135254024700054)) (lf 3260743))) (node (node (node (lf 1597603) (lf 1144013269854748679) (lf 1597603) (lf 1597603)) (node (lf 2617548835) (lf 9150503889449974857772) (lf 2617548835) (lf 2617548835)) (node (lf 106115691323553) (lf 131954281152576) (lf 106115691323553) (lf 106115691323553)) (node (lf 15369781412) (lf 828753601639006240) (lf 15369781412) (lf 15369781412))) (node (node (lf 7527046286980775231620) (lf 1144024265575612488) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 129205167022243) (lf 7527172400960118521908) (lf 129205167022243) (lf 129205167022243)) (node (lf 48933703852101) (lf 8265123246295321624660) (lf 48933703852101) (lf 48933703852101)) (node (lf 2023651) (lf 8781532989073698357310) (lf 2023651) (lf 2023651))) (node (node (lf 10537312403) (lf 7527082315773431414812) (lf 10537312403) (lf 10537312403)) (node (lf 16174817457) (lf 8043645207327418089526) (lf 16174817457) (lf 16174817457)) (node (lf 16040714439) (lf 139654083887216) (lf 16040714439) (lf 16040714439)) (lf 3293455)) (node (node (lf 18143888187405) (lf 8855419025868775440412) (lf 18143888187405) (lf 18143888187405)) (node (lf 32438948806682) (lf 8412616119798322495546) (lf 32438948806682) (lf 32438948806682)) (node (lf 51683154018330) (lf 675621313871790100) (lf 51683154018330) (lf 51683154018330)) (lf 3244383))) (node (node (node (lf 13221601413) (lf 1116992772206690358) (lf 13221601413) (lf 13221601413)) (node (lf 55528894341157) (lf 8412724198492798189612) (lf 55528894341157) (lf 55528894341157)) (node (lf 1613893) (lf 9150539933640156676168) (lf 1613893) (lf 1613893)) (node (lf 131407411962027) (lf 90165859713060) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1302663) (lf 1144030862913814612) (lf 1302663) (lf 1302663)) (node (lf 11879686315) (lf 9371864822732938641460) (lf 11879686315) (lf 11879686315)) (node (lf 13490487432) (lf 9371972926716181774420) (lf 13490487432) (lf 13490487432)) (node (lf 2023607) (lf 999906876395864132) (lf 2023607) (lf 2023607))) (node (node (lf 12282159251) (lf 8412535038512355262492) (lf 12282159251) (lf 12282159251)) (node (lf 12282388643) (lf 7822338321638029361206) (lf 12282388643) (lf 12282388643)) (node (lf 6107586627) (lf 7305766411889671651336) (lf 6107586627) (lf 6107586627)) (lf 3277083)) (node (node (lf 1302559) (lf 139648446742556) (lf 1302559) (lf 1302559)) (node (lf 1482925) (lf 119859250413626) (lf 1482925) (lf 1482925)) (node (lf 123710025195727) (lf 855765298966937620) (lf 123710025195727) (lf 123710025195727)) (lf 819740903416971292))) (node (node (node (lf 1188989884648439812) (lf 1080966174479351866) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1324083581831888902) (lf 7379517383576880857140) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 125907571875973) (lf 8634103157169387765832) (lf 125907571875973) (lf 125907571875973)) (node (lf 132507192090799) (lf 828759099868315690) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 5436088337) (lf 1144037459983581280) (lf 5436088337) (lf 5436088337)) (node (lf 7449468971) (lf 8634085131775761973300) (lf 7449468971) (lf 7449468971)) (node (lf 8634004080183119200394) (lf 9150612001129799385178) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 69826907979838)) (node (node (lf 12416458889) (lf 7379562406379015110684) (lf 12416458889) (lf 12416458889)) (node (lf 279253416822489110) (lf 8412697182392592056374) (lf 279253416822489110) (lf 279253416822489110)) (node (lf 46734747664404) (lf 5682272791614206427148) (lf 46734747664404) (lf 46734747664404)) (lf 3309867)) (node (node (lf 12819095707) (lf 8855247897879028072492) (lf 12819095707) (lf 12819095707)) (node (lf 69823216705591) (lf 9372062984415078187066) (lf 69823216705591) (lf 69823216705591)) (node (lf 1843297) (lf 855766399552307222) (lf 1843297) (lf 1843297)) (lf 1144000076588236828)))) (node (node (node (node (lf 1106053) (lf 981883684142137396) (lf 1106053) (lf 1106053)) (node (lf 10805813393) (lf 9150449846254446313516) (lf 10805813393) (lf 10805813393)) (node (lf 9371810785588751548574) (lf 119859653066816) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 15772442787) (lf 891813891624452122) (lf 15772442787) (lf 15772442787))) (node (node (lf 42334217805837) (lf 954873081225707592) (lf 42334217805837) (lf 42334217805837)) (node (lf 32438613270563) (lf 9371783757939645825076) (lf 32438613270563) (lf 32438613270563)) (node (lf 927851487757353094) (lf 123158993305676) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1974510) (lf 1071961177267748926) (lf 1974510) (lf 1974510))) (node (node (lf 12013756563) (lf 6641602571436743295004) (lf 12013756563) (lf 12013756563)) (node (lf 11216124835161333678096) (lf 7822257256844736544822) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 6376005711) (lf 128658162139236) (lf 6376005711) (lf 6376005711)) (lf 3260681)) (node (node (lf 120407194820755) (lf 112160655638556) (lf 120407194820755) (lf 120407194820755)) (node (lf 1515703) (lf 7379562422871689527354) (lf 1515703) (lf 1515703)) (node (lf 66526963769429) (lf 765688909446594572) (lf 66526963769429) (lf 66526963769429)) (lf 3195211))) (node (node (node (lf 2483101701) (lf 864791193341919286) (lf 2483101701) (lf 2483101701)) (node (lf 11476967587) (lf 8412670155297269645356) (lf 11476967587) (lf 11476967587)) (node (lf 4765294659) (lf 9150666030031676768320) (lf 4765294659) (lf 4765294659)) (node (lf 66528037642341) (lf 891813892027105312) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 647185) (lf 13691347020) (lf 647185) (lf 647185)) (node (lf 8633913990596238000266) (lf 8412616116499787612212) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 48933166948361) (lf 9150566961834990714964) (lf 48933166948361) (lf 48933166948361)) (node (lf 1859763) (lf 8781541996272953114686) (lf 1859763) (lf 1859763))) (node (node (lf 10537312389) (lf 8412526031313100505116) (lf 10537312389) (lf 10537312389)) (node (lf 1466419) (lf 9150449851752004452406) (lf 1466419) (lf 1466419)) (node (lf 53331750395977) (lf 630578720528236552) (lf 53331750395977) (lf 53331750395977)) (lf 3227925)) (node (node (lf 15944663597068) (lf 8634085118581622439964) (lf 15944663597068) (lf 15944663597068)) (node (lf 105015911276715) (lf 9150485882748046737466) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610245001371) (lf 693635712381304852) (lf 122610245001371) (lf 122610245001371)) (lf 3228009))) (node (node (node (lf 73735) (lf 864793392365174842) (lf 73735) (lf 73735)) (node (lf 12148056227) (lf 9371954890327439704108) (lf 12148056227) (lf 12148056227)) (node (lf 55531042086981) (lf 119860189937736) (lf 55531042086981) (lf 55531042086981)) (node (lf 130857655943338) (lf 855785095410728998) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 1695903) (lf 14630871130) (lf 1695903) (lf 1695903)) (node (lf 11879686309) (lf 8634031088580233429044) (lf 11879686309) (lf 11879686309)) (node (lf 58829979623499) (lf 139652204838996) (lf 58829979623499) (lf 58829979623499)) (node (lf 8121139304) (lf 108858631192646) (lf 8121139304) (lf 8121139304))) (node (node (lf 1499287) (lf 9150404801462079504412) (lf 1499287) (lf 1499287)) (node (lf 6863008549520194945170) (lf 112162400469046) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14295916739) (lf 882780299661443080) (lf 14295916739) (lf 14295916739)) (lf 3211553)) (node (node (lf 6375612447) (lf 9372062967922403770396) (lf 6375612447) (lf 6375612447)) (node (lf 1564735) (lf 123157785346106) (lf 1564735) (lf 1564735)) (node (lf 17114603743) (lf 81370840498196) (lf 17114603743) (lf 17114603743)) (lf 900805696441352220))) (node (node (node (lf 1187977) (lf 900825483422728199) (lf 1187977) (lf 1187977)) (node (lf 819750800901554310) (lf 8264961099116549947444) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 125908377182341) (lf 128656283091016) (lf 125908377182341) (lf 125908377182341)) (node (lf 140203773485231) (lf 855785095679164458) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 11879456909) (lf 1080989262411497483) (lf 11879456909) (lf 11879456909)) (node (lf 11879702695) (lf 125356405981236) (lf 11879702695) (lf 11879702695)) (node (lf 1679437) (lf 9150639022727563657306) (lf 1679437) (lf 1679437)) (lf 140204310257855)) (node (node (lf 101165137297544) (lf 8412580074508629049372) (lf 101165137297544) (lf 101165137297544)) (node (lf 531458844581478422) (lf 9150566945342316298294) (lf 531458844581478422) (lf 531458844581478422)) (node (lf 117112082825364) (lf 6125012663782550487052) (lf 117112082825364) (lf 117112082825364)) (lf 3309873)) (node (node (lf 14966841503) (lf 7379517379178834346028) (lf 14966841503) (lf 14966841503)) (node (lf 106115691405487) (lf 8412616123096857378880) (lf 106115691405487) (lf 106115691405487)) (node (lf 53332287299617) (lf 828750302701420570) (lf 53332287299617) (lf 53332287299617)) (lf 918828891312324652)))) (node (node (node (node (lf 1597573) (lf 1026919680415924276) (lf 1597573) (lf 1597573)) (node (lf 123705863938193) (lf 8412616112101741101100) (lf 123705863938193) (lf 123705863938193)) (node (lf 1581121) (lf 123158187999296) (lf 1581121) (lf 1581121)) (node (lf 57731139264549) (lf 101165405372442) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 81000834017453136398098442) (lf 1008916277022687304) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 90068884532267570048622602) (lf 8043645206227906461748) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 57729259987013) (lf 125358016593996) (lf 57729259987013) (lf 57729259987013)) (node (lf 1974448) (lf 111063023288394) (lf 1974448) (lf 1974448))) (node (node (lf 29139004465171) (lf 8412490002516081475612) (lf 29139004465171) (lf 29139004465171)) (node (lf 16174686383) (lf 102266795671606) (lf 16174686383) (lf 16174686383)) (node (lf 7449731147) (lf 9150639028225121796196) (lf 7449731147) (lf 7449731147)) (lf 3195149)) (node (node (lf 8043492070650799079562) (lf 8412670146501176623132) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 16711688377) (lf 8412580091001303466042) (lf 16711688377) (lf 16711688377)) (node (lf 1549304248486494280) (lf 101164465651724) (lf 1549304248486494280) (lf 1549304248486494280)) (lf 3260753))) (node (node (node (lf 4630618117) (lf 954863185889493046) (lf 4630618117) (lf 4630618117)) (node (lf 12013854883) (lf 9150539918246993887276) (lf 12013854883) (lf 12013854883)) (node (lf 13624713411) (lf 112163608428616) (lf 13624713411) (lf 13624713411)) (node (lf 13282196226605860028488) (lf 828753601907441700) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 81605370723245044590002182) (lf 981901276328181844) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26941055131661) (lf 9371846808334429126708) (lf 26941055131661) (lf 26941055131661)) (node (lf 57729796874249) (lf 8634085149367948017748) (lf 57729796874249) (lf 57729796874249)) (node (lf 8523817079) (lf 1071961172301512766) (lf 8523817079) (lf 8523817079))) (node (node (lf 14295408773) (lf 9371756723147742019612) (lf 14295408773) (lf 14295408773)) (node (lf 3557187603) (lf 8043681236124437119030) (lf 3557187603) (lf 3557187603)) (node (lf 62128917192777) (lf 828747002958528520) (lf 62128917192777) (lf 62128917192777)) (lf 3162391)) (node (node (lf 86322065875085) (lf 125354795368476) (lf 86322065875085) (lf 86322065875085)) (node (lf 855786745484361882) (lf 9150503897146556252218) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 120410617757850) (lf 828753600833699860) (lf 120410617757850) (lf 120410617757850)) (lf 3252619))) (node (node (node (lf 1122439) (lf 954865384644313146) (lf 1122439) (lf 1122439)) (node (lf 15369347237) (lf 9371972904725949218860) (lf 15369347237) (lf 15369347237)) (node (lf 117111747289283) (lf 9371927884122838220872) (lf 117111747289283) (lf 117111747289283)) (node (lf 69826572574827) (lf 101166210482214) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1140957193) (lf 1026943867054456843) (lf 1140957193) (lf 1140957193)) (node (lf 792728653582860428) (lf 8412697181293080428596) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 120410416455883) (lf 9372062998708729348180) (lf 120410416455883) (lf 120410416455883)) (lf 16712122552)) (node (node (lf 10805764245) (lf 7822257242551085383708) (lf 10805764245) (lf 10805764245)) (node (lf 29140413874196) (lf 8265096208204882935862) (lf 29140413874196) (lf 29140413874196)) (node (lf 1728659) (lf 891787499989942280) (lf 1728659) (lf 1728659)) (lf 3227941)) (node (node (lf 4228112407) (lf 7379508371979579588652) (lf 4228112407) (lf 4228112407)) (node (lf 69823350956091) (lf 9371954898024021098554) (lf 69823350956091) (lf 69823350956091)) (node (lf 14967070927) (lf 693636811892932630) (lf 14967070927) (lf 14967070927)) (lf 981870490002604060))) (node (node (node (lf 1138699) (lf 954868683179196480) (lf 1138699) (lf 1138699)) (node (lf 12416589991) (lf 9150404814656219037748) (lf 12416589991) (lf 12416589991)) (node (lf 8412670170696942895236) (lf 9150639012831959007304) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9372026984762365821102) (lf 7231979454286396899370) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 792721505079361672) (lf 16643981319) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 12819226795) (lf 9371972909123995729972) (lf 12819226795) (lf 12819226795)) (node (lf 44535388872717) (lf 8634103170363527299168) (lf 44535388872717) (lf 44535388872717)) (lf 140204243140798)) (node (node (lf 50029859676187) (lf 9371810766343270563868) (lf 50029859676187) (lf 50029859676187)) (node (lf 100617327796375) (lf 8855446061760190873654) (lf 100617327796375) (lf 100617327796375)) (node (lf 14967005335) (lf 7010456379322219577356) (lf 14967005335) (lf 14967005335)) (lf 3178821)) (node (node (lf 53328528777233) (lf 8412535047308448284716) (lf 53328528777233) (lf 53328528777233)) (node (lf 140200686117047) (lf 9371846814931498893376) (lf 140200686117047) (lf 140200686117047)) (node (lf 53332220182560) (lf 6125057707475405668378) (lf 53332220182560) (lf 53332220182560)) (lf 11543863340))))))
set_option maxRecDepth 524288 in
private def p30922 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5226dec2510ebe1db2490c1a7014d1f0e02681c91b791e36367838a87130724053438187021acc1c4407180ae01c23b3c0810f19016e02d87668aa30384490454f8a9e1542136c05b04d90a6e042829a8f8303ac7d847bf8a2e3e923dec0811f35051e0e981468f77074c7d7473181021cc2037c05700dd01ae02b806a8307020c0c1409d8102027214ec0850539061604181848313020c0c440998102026226dc08709b5121e02e8486891b0174246448b80ba122a0a4c0590291052e02c814a829b01640a644d9810e136204dc0810135027e040809e8f7314ec28042a1810a0a8214fc085053d061e04181868f6f1efc3db47a78f7e1e9a3afc7bf0ebd1cde3df87368f6b1f047d547b38f821ee23cac7c10f291df63be87b48f571df43d547a18efa1e823c3c77d0f0d1ec63d987bc8f531eec3d847818f761ea23adc7bb0eb51c363e18780802b1c3400a4fb780b63eda7bbc10700b23dda7e3c1d11f8d1b8636386e09e5302347944f25811a3c92793c08d1e4d0b4e04682d289db023c27640af811202ba055c089015513be04784ee89e7023c279427780c609da15cc08d05710ac604682b08567023415942b5811a0ad2779c08d1de50ade04682b68153022405440a78112029a056c08901593bb60458eec833f022c0cf419d811606720d1c08b03453b7e0318ede9f8f020c08281a9030501c62fb84bd00e13f1630a80309b7b03d404482dd014d36266c481ab035235b26c4cd89035a36f27e1c2e701da108418941c585760712034c05700d11dee2f687798ab616fa3b1c7b30ef509b617881db074a09b41f987630f7e1de23a4c7c10e91051e08181469f8300b42404fbf83ce036a7dec02f09013bd60a7811a8ed71dac150472d811a3bd2137c05b04dd02fe39680be8f1b1e3404e431d863a036a7ddc31f01b51ce63dd8738840710841014fb98f121c427dbc2eb04d91e5e3e187969f6b023417a80da89e3023c2784fb38656036a27ac08f09e93ec6259854280e301c47bf82088e6300cc04e47278e6202fa036c0bf0e4e1f04388806c9f5f015c0a44efd8bea3bf27d6c7150f390e9e1d386ac9f571c9c05f47678ece09ba3b9c7150ee53ea60738fa780ae01c27d2c5f50a913e8e02b814c9ed302fc7b482089edf1d0c3a64709802a02fc7b787088edf1ecc3b74fa183e60e0a7cfc2fb0d051e0e3df87828f271df43c9478d8f1a02fa394c729017d3dc61d280bf1ee2060a77ec0bf0a923bf43934f9d85f61a5a7cdc05701be02640358f998e2a1c8214dc3a505353e5e17c84189f2b33a426b8c9e9f27021414d4f9187be108a7c7c7430eb13e363d0877d0e493df604480f705b23df27c5c2270c111cbe39780be9f130cec1ae4f8783de10727c2c34107de0eaa0e2c0f503891cd639a87c30e253e0e19d83aa8e5703cc3954f8186760d6a3b5c0bf1ede1daa3b4c7c10ed13dfe3ac87158f7e1c523bbc0590eed349e3448d268e3f1f0c38f4f5d9eba0c527bec04d014d3dee3e1876a9eb3016c7ac492183a206ac05f809b0f1b1c9c3e0871c8e57022402180a68e17248449c824f137d1c1e39580be891302fc393872b0e0e1c2c388878d091201b27bcc7bf0f193d66119826e8eef1ddc05f47438f7e1d0a3bbc72d1e2e051a387c70f0eed12260038488838b02240e28f588e7f1f0439f4f6780b23d9a7adc0bf1eb61c423a7c7bb0e9d3dde0ec81469eeb0c0c1c3474b8f861d2a3c4c7c10f113dce05f872b0e161e342434f718e963dbe3e187289edb10bc20c4f6b8eaa08127b4cf5b0ea9068604581a09ecf041c3b2c0bf0e561c2c3a181488e8b1d143dd87649ecb1d5c7b1c7c30e693d7e0468f5e9e23023c7884f618c1a19123b3c767017e1c3c3974f5f85fe0ad20d2c08b034909b6119826c834b04440d24f5d817e1dc47adc7c10e4d3d6602580a69eaf030c062841c9eab1afc3764f538116069220bc6bf0dad105620b80d508293d46367839302ae0d3c1c24f4f8c7a1b527a6c4650ae53d2e11f82410d753d2603e82909e8f01dc0bc4f4582ae0e1a7a1c18103653d0635f86ee9e7f0c242114f3d8d921b7279dcf1300613ce62a685ac9e6f1b0c3774f358aa604ec2ba4f33823a0d72798c20108493cbe03e84cc9e5b1b1437e432186660c8406d4f2b805600b430c4f29848a0c041594f2785fe0ac2792c2fd05651c1623885088aa315342a88459002a1dfc3e087049e47139c2844f218d860f941b84f1f803600b423d42d3846e0b4c1584efb888a3bea78ec08f0a4e111427a4f1b993e2ef66528637194d2eee5dd8bbf0c6e2ef26aecf1b1ac212946ae4f1b9e36358c2548d5a8ec30c543b087c10ee13c6e25d84a31abd125e03284969e33001c00280010a2a128c24381490f1e3c5e3dd87449e2b033406980309e2708e411d86ba8b17162c0328527092d3c4629484f49e1f1b1c36e4f0d8a62036a785c6af0d6a1632784c5130a8d1eb63e087ac9e0f285c1e28ba49e0b03541154f0388623c0607e83349dff150c3c48efd8f821e6277dc08f0a4e13b22c8c5910d62162a77cc2630c693bde26b85aa9deb0c0415a4ef3847a0ac2778c4d70c913bbe26b85b09ddb04640cf4eeb8d821b62774c5570ab200c2773c6d91dcb1a941ad4ee3861e1a52770c34107b20ea276fc23d05fa09da76ec30f0589326e29c853f1935) (ReplayFast.packedGroup 6 0x350c1d088730d82058c0b481670f8e023c044807f004e022c1ab880b067216a46b98dfd1bf636c469e859b0b2e00ec06f885b00de218438887e5111211943da886309a621722d4c08f011236246c28d69025221843f2855310c61aec2d4860b0d5936160d6835c9a87350c37088729a87215c41980c90196104c04780890116361486b817f1a86156c2e083e50bc221d26c2c1a710ae20cc06480cb08260304044808b02be08ac812887507ca38546ce81ad1b9505fe04490d71a860f640bf88629a8736740d58e3482ff435c0bf87c7011e022403f83e107ca21d481288650402361471c81ad0b4e36e471e81610b06350c71d8e3701be166c21d851b1ee5435e0458df71c2a08041ec83e510ca409443a50d59b9a38740d68da0a1a7013c05550d185320ea2867c243048a1aea866c3d30151432e07b82d10155432607e90c783d2036a862c0fd218707ac06d42cd85ea0b34860c237056142fe31d863718f142f62ae858108921aea85dc491006142e603090b89b9318343134dc5861e108a6e0cdc51b92190c6e050b980ca16421bbc52f0df50dbe1b786a506ed42de2248496a16b00cc27d809aa1673eb42a250b18a9a3bda7f7c0411fdd42be04682ff01b542b62b4859c8e6b12dc2b4873500d542ae08b83b91ea6178420a47358e6a04b2854c1171ea51d9602c8764846708cc7c94fcb820606b40c1c1d91f961d340c150a780aa00c284cc23105823e4a484c2e304620af414e44838a4e120a480c0f701550e7e1cf86e291f3042c0ce48f188ce18b2473c5550ae5120e2228496875b0eb448086c7075a1b74480447988f2007c24148d5809e141c45ac43f08f516be19c835a875b16bc1d690988fcb15542ba43ad875a242435f86d90fca22d485388f90106021c2cb88e711e2413c46a48f189ce40e23f2c7e511e2021c04084570a05429e3f2905911e122962aa85788fcb1f9445250a584c60da2851c15721431b3c2c9509f8d9e0e12462c32f0d311f963f288e70b5e0eb448486bf0db2165c83288c49113154c2bb482584c60a4a3f2c8a5111220943f2506588d615ea412c21b1049222645290651049212603e817a904b16bc1d689090d7e01f40bd8173073a0e641cb814511122094424909b86720f941b950658106020483248a5875a242435f88a521361b6284ec6b50c5e18b402a844108f5426e2d785992133231484bc5530ae942561a28368a127170c7a0509188e218ca830c6cf02ae0e122d7c11d010602040db87e50b5e4182847c60f0ca516be0418085075e0cec2d7508d89ce16e2845c44f0ae5422636781570b19421e235862ca10b184c018508380fa133a840c6bf0db141fe17f8418a0fb15b435186d8a0f71a8431150798c26184401850778aaa16e283ac19320e7156c2dd4fb38bae181218dc31b1f6541c68368604a0df19cc06d43ad875a40bc473506d843e083c06d506b83f21812834c3070cf9419e09481b6a0cb07e40da50578d961bfa82ac44f0a1121a61eb8424875b0eb4444905720aa21a2831c60f0c5d415e0418085075e415c19d87e50b5f0f4441243ad810602141d688690792417441243ad875a23541fcc6cb07f2178437f43ad875a1f9404180870b62020c04286ab075e415c43483c111110eb63658083010e16bc2e186ff07ae0eb2830c3c710d10eb60418085078e0eb4434505f8cd61a5a82ec33b075d416e11b82b2a0b3021c0429050a0af020c0409052a0ab020c04083c70fca414e10081b4a0a31834325504f8a9a16c27c3c2ff07763e1a28fc0870a3e1ed2826c08901ea036a825c04f0151412627884f5087e1442823c71f0f1541162438fb900d5410e02180a8a083177c81fc55b0b7140f60f6811103393bb62da8eeca0771b2c37e4347822e0d1c0ce50398ab617342dc5037821607940dd819ca06b039401f84ff013940ce0ce81a1023216e27e2c6171f8940c636686faa05f175c30044478892111c35d4f71810a0bb47b8476b810a0bb41d2876aa05b3f2423d502b8aa615ca215c42b066940a633886faa04f145c3da4f5980c207cc06d42eb85d63d62812c6cb0bae1bfa811cf990135408633a86fa9ed71cfc7b5501f8c1e18b280ec66b0cad406e1e384189f7f01847df501985de1c1a80bc1f7082540561d282ed0e921da4809800f0541404e1d281db03053c360fb8f0ca023154c7a6500f8bee150a806c66d01b51d5e38f8756a0173f2423f4f0d860e3c32804c60f0cb1401e7d38fad0a85401625e85f71f4e3dfc10250038e920612800c4ff01353ffe388873f1fa93ff62fb82049ff7052400acf1700293fe619d83a89fef0dac7bb4fcd9f9a3e9a7fac02f08f93fce1a083aa9f1f001c24347618be608147c7814884df0b94344876104dd3fc63da8f6a9fdf15a40964fed8a5a3fae2618fde92430aec4904f6f82923dbc0c24fdb9fb6104a7f4c6590c1e185c1344f9b9f363e9a7f3c3a303053f9678982689fc71c540354fe18a5e3f7e21e84969f5f03a425e8fae9fbb105420986cb1fb70c1c37d4fd9886e121a7ebc6cb0df53f560ec810702913f4e29780da9fa31e642a14fcf8df20c1c20d4fb79f6e1d147bb406981321c8438a80689f9b1c4439f87ba9f971d0c0a44fc98886110435d4fb183ba1ed27d7c68b0a3215127d5c413082a0c1c7d2c6cb0bae1bea7cdc7110e7e)) (q (ReplayFast.packedGroup 6 0xfb61a083ed075606040bf88d687db05fc1f6818111ad0fb60b3839d0f8e1f24049816987ae05a21f5cf0b0cb105a63e38341075e186c0b380cb01120064013808b04ee05a41e4826881271b042f7808f011201fc046808b0db2166c04987f52012230c450817f0aa6234c7a681811166025c6be409386820a648688e0d1bc6364473c83ed07d6024c0d58f670a2614742fe47f5834e022404588c9115205fc2a988371e9a22e46be47c98b2e1f243f9c12920f91f262cb8eeb0f911f1e3f987f5079a1f2c36087f90ff61ff46ba81810f8d1fee2cb86d88feb1fcc1ce81670fea0f343e547f582fe1fec0c083410d823e141d5880507ae1b643fa90250ff91fd62f787f500fa425c0bc811d03f206ca6bac3411f0a0eac40283d7204935ae19c835c922b1ec439748b9812e22e20b4c915058205a470349159ade35dc1b68d7e91bb18343124851811e022c2e885bc87430224046808b0302025c1d08d7b057a35e241bc8370fd116a62cb907c82ff023c045817e87430224046808b1aea380415f8e0282ff15542df41699bfe0db46ed416791ba36240bf8d6b02d2032406584130b5221440b383a10fd9214637087ed06820eac0c088db011e022c2ad87d50b8224542e18f368b531f3c42886e302cf059c0b185a89b1305fc0b488dd1e1e21441ec889091bb05fc46cc39f1205217614c83ae8feb1ff42cd87f4906f060446c47d5811e022c2ad85e10b811f1e04787fb20721ff22d4c089011616a43e347c98792201a0bfce3d1ad605a40a2817f0faa21043ef8341106e1f241eb8dca90af089c7d947c99c7a210484b885707de237481288d1117e36243e4885c9b13022404683a51b2a06b46e148578112215c2d48227117e361e6e781ad1b4d16a62d48dbb035a361a42bc089011638846da8d7f117e06bc1138df8906f05a442086c1068205146dc88828fab03240bf90971ad605a406580890116362420987d50f9e20dc0c08857204a214c1ef8db51afe06bc6fc81671c29215e06480c1045643623eac8571b620f641f787d51b3936c60a288870d820d0471b48578d820d040a28e37030221740b388569b1303240bf90971ad605a40658d89044e180c7d985c3083a36cc6d88dfb0fdd36c6044808b030236c446783ef0f8f1f1c6fc4db38f9e20fc6d8c1811e7136260bf90971ad605a40a28089011636c40b38d891b6638e486a4db3828a425c0b38d891b660f2471d4db3868206041d587c9811605940b39097011e022403f83d707de0fac1f688570b2e166c3e488cf0d961bfc2c18d3f1c3235f46d98e17006a037c035851b1eb536263e787e10fba165c6fe83d71b1136c60bf90971ad605a46d890d98f9e38e40c0885c9b63425c0a2839d1b612176044808b10ba36da6d8cdfd07ae0f2471d8db1030202240458df71afa06bc6d94e3b81161f84460881d030204a46d94dfd8682372e3608372910f0d04443485d9bfa06bc6c0417f819238f46b58169019604740b1815f02fe0f5c20e8fb310ba372c0a08e3b0f9e201c86bc1811f0538ee1a08e3b110e1f326e5c11d1b9638e41a08e77110e1f8273bc597110e1f726e5cdcb1a7a20fa6e5c341110e34f43ee488783020eaa42ec11d10821f7c71d8817028222fc42e417f823a38f40b4817f108239dc1a083c906ba205a0bfc11d1ad605a40bf87cf0302372c3f988870792201c19d81b706be0b041d7488782fe05a408e88870282435a6e5c3cf21ad1f56812889482ff05140b48d6b02c61f540c08dcb02be0474443814102fd372e012816302d20d046b5811d00320f2c1e481430aa615cc1ae808b011a38340448d7d0032009c3f8809705822054702847104d11f561a0811d1b961f541e4835d0f9905fe1a08e3d02fe0d7440750d79f12201a443ce3d1cee057c0b1811d1ad605a444387cf107e20dc0c0854d036616b410085c30c06210a443c14506821b044438e379b721f52443ce3d02fe22042a68e37110e15b273bc15f02c635ac42087df02fe220a723c5c50b5938f6047808b0ef136c63ee85971b113616019806b1f321cc26b5c169028a36146b58db10192032c1e684129c770d041ae48bf917e165c46848c99192165c4754db1879a36c271cc83f0b2e210a443c8810b2e221a6d8cd891e6a36c46e588810b2e221c10d8e37a04a180c44a8e358b8637ee1f78f409b971b041a08db987b20dca6d8cf35106e20fc2cb88430436409430188530b8636861ef8f409b3b36742cb888107b220fa6cec88707b2210a6c4c08d0116387473d83a51d2535ae0648d8502d2032c1e983cd07a2104c6b54d858112022c0b38163039935ae04780890032023437188511122200c1ec8e771b3a0a6416089111fd2391a419c3d9084905a60b487d31ad604e440588331ae70ce47994d6b82d21f4c79a88611066022404581cd02ce086c43286e310e635a62cb8eea9a87023c044850c9a7b15342b6485d8112022c70e8da1035638ea42bc089011643520b4c1691a861b84439883310ba0f2440583391e66022404590d502f601f442d859910ad21760b48d430dc221cc044808b044e057c43290d50b2e215e84b886082d305a41d0887282d30e64405883306720514360839d02d20dca3e3cdb5035e35fa2d4c1a9035635aa0b4c8570192032c209802510660f9443a902510ca080436583e307c2) (ReplayFast.packedGroup 6 0x9241b0514d82520d728a5c12906c120466ae8810a293097c31a5147931e18dc4c651458b2a165c4c751438b2a165c63951418a7e1a5289fc25f0c5d44f609485708faf35743eb48979aba225a89dc53f0bfd44e610081b2a26f0c0434c513580fa05ca899c23d05fa0ae2898c6c50dfd44be0858142a25b080461b512b83ca08aa894c3270d3d449e355835ca24b0c0433f51238d7e1b0454051218b2a165c55e4db181d636c23b0c1d70ec13dc60ed8f70a00b03ac802476b83b61daa038c0eb00e1001e0758006a23f156c844511d81ce0812855c1f721553b0e01e8ec29c0b12b47024e359c6a385288dc523091540060729000a1930be48644183820e060a14dc2ed05351efe07787be8f7b00cc3de50e98a2643a2872c1f121c944660f89068a1c303dc8704f6f80763dba88bc30504ed3f3e0fb8fce8e63037c39845b583e216d2776c1f11dd93ca63278f289de70bf47795115809a09a2889c53122230c0406d510f849e0b220c9c19321d944362e68600a2170ffc6ba44898912000c0069044871303d41c451098d720e1a883c53103ee1be42f651058d96156c2f08588a2071784839510180a2050a5f0c63717c143fe31b8d16a1fb115c6e44d879b0e388287dc6390c7a346a87cc4a71c2943de55b8c470252261a87ac6cf0b060e1a879cc7d08a632a2878ccd508ae329a877c6390c6e31ea034c03300d116d608c85b4a08703cc82150ed8aaa16ea47cc1f111f143ae2cb86d4a1d310e427c84d89e4b08f4792406981be01a2873c6cb0b1140c620c90310825439629485b70bd9438e30a84e50ca519ee11a82768cf319e406c867aa1c30b4486fc04f014d43760de80a8a1b7047444450d9823a425a86ac50d08f541a62db819e9c13074c8344d5d9c123572834c0ed0ec9413e0e99047820605227f4c1e102913f8e3f2847a9f830c3c2144f6f835e038404d4f67825a1cdc3a64ed78c5a3b4e35a85789c0b12947024ec589363562761c2c3013939e62e3877d0e8d39de393877d0b8d38ee14c8ee09c73019403086b50d5e164a71bc3c7033d38662e190b89c13019402f8e091c31385670a8ec309823b1270ac4b71c2938d625084ad09563b32719c24f06c1382625584ad094e3b6a6aecd5d00ca38226aec06500be35746af806500be38666ae8d6700ca017c6ae84a31ac5385e6af849d1ab1385625c8ed69c1f1a941ae4e099c1212f425f8ed69c133b4c2608ed49c0f1e3c7bc8f170e0e002c0a44e05893e3552701c6b50d5e163a2a8c0830aa1380635f86ea9bff139c329422f845e016a6fec43b09b137ee0ec8f669bf315342b54de3849e18a236fc6f907151b26823809a872b1b241ca86de8ee71dcc18a4dcb81a6033c03280611b9617b26edc06500c2154c2c74dcb8ab6163a6e1c3e51e6d36ee184828c9b73040c3b242e58d8a1b7a003c7170f1e129c243800700d5016e172805a9b6b1ad435c82469b6710dc24e84869b63150c6cecfe30f39364678a84969b1314bc24b4d7f8a0e35ee21f84ec883b030c06285e1083935de08281ad030935d636686fc8b6b16d47a94d6f8aba113435d49158b6e3bea477c4df208123ae0ec810703523dba46cc9150cd1234e46486ba919f41a47d248c98a56193422684ee8fbf425c7d9815f0fbd1b7636286dc9187154c45fc6cf0d7522e63068622916b1b3c2c648b38d4615b2454c6cd07fe1bfa428c55b0b72120c2c9484d88a618ec31148438c6e20fe31286a10dad20ee0f490ae903b1afc36a48178c5e18b402a88b48feb025c28247ef8b8a16aa3f4c45d08de00c23edc39900fa05da3e7c01b1f811f1e1f284248f8b394472e86431ccd005600a886a8b83166c36c436d80fa0a4a00ac01511b10a5e1eb86fc828f0d041f790d0824f0b0c6c841218a721a3a049c08f011616f203fc4510ad500561ce8167011e1f1c04983cd06da1f3c42185c1002a40e44204015907e1f14044807f011a022c0c0904f1a8620f404b84d51af235bc0db81b5052e049c0908015028d17060bf88410302023c0448019011a022c7068d7d05320b044268e0507923fa21b6c167073a1f1c04983cd0b8205fc3ed836d11a20f240bf88171f120474113817486db0224046808b03020d047068d7d1bba0afc1608e111c0a0eac1b682791c151f7e2a985d70fbb1b2c2c647db87921f341a08f8106ba20dc124811d0fc615d435a862e8b831f1c049839d079a17043ed82990682022404683af0fba36440d582271c651f761a08299075e060486883ef11de1f5446847db8f8e024c047808d1f1623ac80488e1106e0f2440e47c980fa05e22e0c08f01121f843ee85c10a1a1f6a2e0c3410b821fa414c90d107ae0fbc3f788510fbe153477b8ef10b86197438045c1811e023480487e3106e1fd20b4c4570c45024e1e687c70126059c1ce81690b821f243f188370f9a0504775859b02ee01f43ec4837849e3e023e4c7c90feb0f243e647c98d823e2436c811d0b3641943ec45c1879a05a46b487dc87db0cbc34f4169879a1f3a049c7c7073a059c3e48093107e05fc42081810aa605a4044808d0116360470782bf0582384c7048431050a05e20b4c59b10763d3441e8097036e06d408e81f902e9024e3e481a70bde1f1c1ce81670682024c1f68eeb0b8222fc0c081691ced1706047808b0faa156c4678e350b81))) (q (q (ReplayFast.packedGroup 6 0x27c62aa85730fca10fc029847c924f184c12c862e8e171c2c04a89270aaa27762388572938b383c36c49279b7a1c2a12dc61304b618ba385c09503260f142aa85bb0e1627c44e289270aaa27745058a1693bb15542dd860102fa481452a824f0aaa2772493c9271417093c8458dc8938b025438586011856064c4e285550b7605f49028d0293e305f426889f10c0224f457e8aab15e62c2410081b3036a04741608579089e37224f3c09720a527766e4920706c11c2e1e2809513ba279c5058095032615547a68a490ae6113c3858dc89493261c562859b0c0226ca505c5551e9a292461285550ae6113c45c8dc90c76093c5054a498aaa16ec0be84d1149215cc3f2844f023a22e46e49139036618ec12781f90c0e2872524c6010aaa16ec0be8a49036e44e41b0835d149e1aa4160864a958b1c2c7734a3b8d7a1b624f3c095235615542b987e5087e014c797847c93bb02540c98939078a02542aa85bb09a227744f38f4d153228ec3008aa094772a8c31d8f610cba47b42cd919e93cf279c8f986010aaa15cc7a68a3a93cf15542dd817d240927760be84d10c02279c9028a9b241227724f3c9e7158a482604b8503036e481e227811d0af148165249138a3cb04743f250e7971633ae6b58a49823a15d2205c937239629e204ac40b012a33424d6c3e50845025604a91f7081613448f24023a37a008a3d8c34d077d102e04a89ad1e3a1ec427a844b21cd008e27a843f0046023c380840b081a036c34e80f70a21274e6b48a788f631b2c81447918f621e424d6c095240602546758a4909a2274c1e389b722c626b24e9c3c713a5480e1e291fa8c3b187435651f588ae15aa719c59508aa15aa675ca49012a0f148fb91fb09a20f1c4f489b3138e458c4d44b0b8b2e2b8e1278ee694cf165c6294a49812a47dc8fa8095078a2b8c09484d114ce2c2c3008e331492458c5294b0b8c0233aa533cd211c66299a571c4d115c62c2c8b191fb15dd33ae675916319fd48060d68502a3fb165c5bd51f5812a47dc1e291f5012a47f490091fb8c0a46f427a91fb2091480609492011c6613445289163148d48062688ce922c633f28fed1fd012a2b5c78e8d25237a13d42259184a3fb069c1e291f50252025426891bf0d2e197429584f5003e45dc8fe90490c0a47fe07a80a6a3fb04a432286a70ada165c67e51a99f3a46a28fdc01f071147d626889e923e947e68de84f0a3eb025426891f523ef45dc8de84f4a3eb2b7c57f916323e7180457551f18d560d7a04ac0950d96440c8f7c3b10dfd47b638086fb0d620ec42dd51eb9dd629ea8f4c59715d9421631a862f08ea42128f3c6bf0b8147964f48cc6a3c7113c84151c78cba17ec37491c70d35478610084289f3b3e7434f51df8b3247762cb8984a3b709243174095a3ae02528ecc6c7090616228ebc4df1f3f1a5c7cf869ea3ab46b457651cd849e452a8dfc36106ba1aac352856f0c421b5a87ec129213341f42cb8fbb9ad62dea324c649231932862cc8eea991f0cc47dd4ad789a227a251dc44f156a27b631d88b8932f35ac599491f8df619743224095878e02544d08dbd078a025448f8a3b191e025c56b8cc9049e2be4165491f9b7a02541e284d1123e134451c8cc7049e3d8432e8c8d012e4734165491f93d22b4a04ac3c7012a27246de83c5078e025448f84d113da265a48fc4d113d2247a52dc2270c0528b612785ae93db26fc22b90510a060b0487e40959b7a0f1404a89ed235604a451690991c663282516c129145a296c22b8d6b140615bc89bc54b214527b62688dbd13d902566de8095078a44dc09491d5012e419c0be85bb089646fa8eace33193d44de26889e914b1426604b91b720cd41ae8e28d04812b02546ded177237d27a67b086498cba1a5a04ac3c50782134432483a313d22b2422b8f6105de140c87e8097012a08c46de909893d32a8c56389e9012e46dc82981b520d62baa324d0510c922b1c4f4865d012e47341634af986121a7a565c52b01b50ace89b82b28593025c16449ed93da2be4565845723a7025c28151d193da2b2c04b81b4a39f0ce48dd51cd86121a628e5c2010f8d47260949126a38f0c2421351c5825216a28e1ceeb150147062268618a37f13bc8dec52b0d2d46ee124835aa37345dc27751b782fa41ca8dac563033616ea8d9c40923631b3437f5127a24e15ba8d7c2010a6e17fa8d6c597210146ae222852709dd2c2657e9051161146a62958682a34f2d741f28cb8a34b17148d1c3e51e8146860489052a33f2ab440e8aaaa33b057c2c8519b8d961aea8ccd0370c0522ae6ae88aa90f3357443c519783de10628cac11d1f11034e2cb86da8047008c069519383f210928c8c55d0061463e0ab8590a31b1b0c1f286eca3171b0436b5189841a036a069c0d309e9461e22684f4a30b1b1c2c4518382523e228c0c52b060246028bbc44d22ed44de17a9136a3030ae401784f4a2ff165c2cc8c64a2fb165c2cc8c66a2f707b4088819ea2f309243195177887e18b28bac6370d2145ce31b86daa2e3383c36b516f8a5635bc27a516d840206e28b5c54d0add45a613b828ea2cf101c1c2516595320f94537476781ca1d9a8b1c54d0fdd4586018835522bf157c35d515d82a2164a8adc63b082d456610085faa2af119c3195155825215b28a9c1291ad545460f280daa29f) (ReplayFast.packedGroup 6 0x4a3e5798f8117b94a3622584eca5172b9c7c08bd29a1f343c2cd924ca51301fc5125287860e1a0a942c52d092d34ce6998a68a5071b0c84d515d97de0f645ca4c2b8d5e1ad48ae8c2aa5030f7c212527f8c1e423c32c823724e530ae78a8c2b006149f66c4869aa4f7158c0c8927b224216fa93dc5b90b7613bc0c88f14831b06342dd524d967a2d042cb8b4a95b72f2c7c08ada974b49345d2527987be2c4a93bc59b175149d660783df179534ce699829917dd457e367915ea4e7196433782b0a4e328742cb8a18a4df0d241a58030a4db343436c5263869e498a067c06301a2033a52aca2514aa165451f526b82a205c2934c0c5018e1a0a933c5d90c09499623d843d2145498e1a880309d7b3a2c75e83a51c554986351856a974b2e941f78b36a4a70e0c1c381f3083108360c5812f041a0732928c6cf0abe0d4435d52419dd200c409a8574984349046104d21a4a64944690525f82ae42242c8855d092d2efe5df8bcaa4bb1bc467985c51a112efe5df8451176d496e643845119bd3d163678f44a4b32fbc82e8b0ea4af055c1c04b8197022da292ac597162d2fc65f88bfd181e16546104bf197e216642cb8bf4a4a7321c66f85951a2949462cc859718d5493e10d8606891301742444b2d97320fbc596524d87ca0f7c592524b82ba4282924cbcb17a62efc5ee807f176d462610b9188a48f07a420c524586760ce458d52438c1e44fa920cc051832303c03f8bfca47f044c2c740cf80c2033c20c8380a47b158c2dd523b8b322b7291cc417160d2b365668537157548de3b48754a46b15842774843849e210a824c21b02ae0e5c3e444dd8a1a412426e8f10a467183442652318d7e1b045c9522f8c6e2c0a20dc0c50186106a916ca63049e2c12915c6010c12176c8364c4188ae3102914c21b1f65489e3cb879a9883115462052258aa633aa911ceeb21022e2a910c44f0a01487e7998574a43b1194284521b8f421d72901c24f06c20d6c08e86a9240615e290cc25704c200c290bc3390d861ab2845c6cf211536ee1b8842304d636ea90acf8d0a85484e2cb8ee71bf2188436d52118db21a84312520f8bd21bea906c3310d35482e2e186eea41314ec2ff520587ae3712901c44f0c4d47ee3068646942b119450a51f98bd2124c2c84fd380ca3f4a8fbc24f06b511f67e4847c87370e6c17251f38b1a163c29685eca3df14e428051ed860240ea8ecc55d233547462688508a38f157435d51bd89a241528cfcf630f151a4e1878692a30b1fa4316515b8cbe46328a7c30f0d2144de124844f0c6944c62cb85faa24314a4277491f8b86247a873c6710d2d422e1cb8f44a0eb0e740bd407f8a9a165403f478d82ae1e32829c65f0d1d3d3600e802f08f5391e2a68e469daf099431a4e398bc241d2707c59b197936f63608b349a4b1b045b140a5814a11d42884d21998a166c6284b81970216545a54bf197e2301a568cad1157a2bcc2ca8ada95a32b44890859b15612b4655a859915a12fc62cd8bf09a1f2d7c2cc8b409a1b1afc3608b90993314ec29f8aae990318f45824c2b819e17b471c4c278c7a2ae2601c55323350d4e1a9835500612c260968f6504092bbe19b835c954f197c7004a5386a6184c35d4a15827615ea4e8c6131b21272608e914e936f1aa41ad493b8cbe191435086ec924704a489c440b861e47820dbc04b014d02562e286ee80470254011840a8327093c86c8360804718041e08095036e0f142aa89d10b7605f40c9802309a236f44918aa712762bbc10091d0924715542dd817d136e27244e08923049e16bc79e895293a306dc04a85550b760ec489891d6939327242aa8c2723ca2854127835f0d52422c31349c9a3ca44e20dbc3c1078a134404a80230aaa064c2dd817d13a226dc3f2811d139244e40db8c03012e28524dbcc99136e482452949d1812a15542dd89d10d9647ba56bc4710c5927460118095078215540c98f4d09be2b5c58485550b7605f46158c810fca047468689d1227230d2686c59b18ed32068408d28985734cc6908c810c76166c36d4b098aaa3d346878d0d19fe456c6324ad78aaa11c41e285790a22012c05380c501ee282e341869a8e17184c31640238046102c04a44c5849e291a205d1bd081613d2011c0950aaa008c26291ab2309131604a80230aaa3d348ec40238e16480c38580231415102e21f844b0ae5008e385840b098a47dc26880231a352b165bb8c1907ca33ea4f4cb77145a2932262cad709891fbe02580f7014d13161e0840b0e163c7426891f719de34946818c2b0b8a370c3f791371711102e38591f9098a1c2c04a84d12406102c8d991f713d2008e7b0865d004527a657591eb0b36404455b440b878e0f04262870b24063c7426891f713d22b7c57f8aa315d61fbc89b840a898b0f0438591f915ae1312524c13b1dad131638584c5078e0f1404a91f720222922505c4f3087e112c2b98094898b2b5c38591f9078a025478e84d123f613148fb81a714161194288872b0991282e67e8fd70cba191435085c118d9131604a91fb1e3a13448fb8a0b158a11942624ac5958a1914700860b1c1e30748c68b089c1f1afc2e285c118a92c265bd8afd869a230a562cc6d19fa30942cd8201238d282e6168a5f1a0a080421485532022439c63a834d1186166c3058ee7057a192a385c3c10e15)) (q (ReplayFast.packedGroup 6 0x139c2df52cd8ba216ea965c15702f11dce074877300d53ef602a8fbd04d14b262898544a58f015413452c387324b0a962c63724214b0e13189271df218bc1b4844300a604c401852b78d6a16ec2df844d22414ad636586fb0bc24ab629484eca51f1ae4359858ca5172f541f78b7a87fb08441fe8432a30313ac2dc51258726086421950b980aa4a5281fc5f90d0e1baa809c5e1207d2486809892105353db60f48f6c80db015c0364817806a04140d480e7030a205c0354db383c2411a290c5211b65386628a8db285fb023417e80da9477146c21d8486922704140e88184920f0ad415882450ca523962f981d72239223e08891188e6b00d439a4437886e127443fc56908b1213e3289124908f183c32a48358cd61a62363c66b0ca901863638a3b00c223944278597108e203443f86cf212e35cc41a48478d9e1b2c85c85c3120e370c423484f80c2223c36589132172170c3678dc3109d28ee0308a3b111e386478786cf0d96213c6e18912911f1b1c447515f87b23e0a837c4d10ca541b632884eea08b3dfc0354f3389423b2a411cf33212d018603086cf0d62208c675884680c3018402f904500c2017c01080170432050c1ce8176a08b0e740bc4ec38cd6423a194c3290d31001e28a80069d4719448c04e9d81c63b0a703c0591c0d39ee259803900d5391e00384a71e2e1eec0088005208937ee0418dfa808f011c79d4c2b84920a5416f4adb8c5a249c3f44a4980a611ea46ac5dd0c0922be338906e91570bec86244038806100406d489780fa21e60ab817690b345fc625859b197d19fe2e28f368b130314063867e83170f441e983c7079a1a5c32e818b10f222ac6ae88af10b21afc1ef86ec831716240c5869f06623e7434b8d43112e175429586050392143244bd06d24ce036a287c089011e143a431c08b011e16fa41cc4830a111dee0ad858f250a163213dc38504f60e2a106d26322bd062e2c4818b08e229220c5c18b1156357444b9081115d062e2c492c1124e062c31686b50d6e1844106886300623c54141c08b011e03243bd8092841b062c31686110d6e1ad449388390b124b042888089006204bc956862d0222184435786b5050614220c5c5892582249c230820d0d6a1adc0c58863252a00c404585be90c704bc0c892ac831708342c48461078e4b040c58025019203344e8886283170834315858908c2421409786af0d6e1ad40a891f30316046a431c5ed1855214e0a7838685073c747888592841b0f1c4938839056e0f34317820d0116023c3bc8282905b42243e1c6b9213d0a0e124882d04920a0c06680c90bda032c20c808f01161f0c1cb8e931cf63a8c74e8e1d074a169c43147c3a1023bac429428395a23e0493b420d8b124b044938461006218bc1e38839041a158c0c885bf11aa137c7ce92b4841b04bc1248adb041a1f0c34f8285050649aa106c12f02a24b0c2af820d23e534ce182869895b7157c0be811722be1aec35e92b71a66420456d928f1c8e4a2a961c6b10d66046a699c6d91a6520e62c4860f15ae20e2960c4751dad20e62c483c7079a249c307862d0c5e11d4124927f11aa138496092b510720e5c06752b5811e4a5410680db23120cc495a52c1863e4afe337869a831f0d4c018812f031e157c956458987a6162295ec0f301554ace30884630c594ac694a85bea53718d4317861108f520b64168f8110e54a5e23b8ed6a4b3184c12c8273069e091a929c38104f218bc924c6b70d5e0e122c4cf350b121a7a517c387070a09d420c48178e961c4a2c4c5890c6a0a0c13c831f065e18b435786b7078e494c2c48ed70c6a0a0c142831f065e18b43088249078e4a5c3858817145e04bc78a86830d2d205e95b8816945f086c0bd481790724acc40b92491a1a28ba699cd3324b149962e186028b131624656c21b0c11205e6568ee72385162634f8589078e4a6c18f909d102e09949589264a57707dc20c4817863e0cbc31786b70d5e40b40248053072e055c84f924702e1162634f8f1f213a0f1c197833125360c7c2c4824904ca18ac12c92b708f6205c1ab80291f921af441c92490b7216fc82081f101b5492692486d9145d162694d831f213a18bc35786110d2e36249588588a57310f493152b795a216bc5c052498db2492241cc8111aba16bc41c52b580ee03fa687c15502f12e066878b808ecf00f43b352b39c7a49ec01852b18d2e14c4341515da2ba30e2957c6130c5d4ab60a8811aa5570d347a251c78d9e471a44ec29920b9225e44b8d5d0b2e2272954c66f0ca94a9e14c82c49c9317348394da39c92368c1608e7c9c830af42114c218b9a180a5dfc6a50ddd28be6108bbf25164a3c1ef8a2e824f39bc0938e40a52b023c94a4c2b8d6a1abc30990a30b26059c61549f587ca0f7c4fa52a587be0eaa951d263117d48f60c8923c917f156c45f52a185ea0bec32a529b878e4a5e94b9062995b32b494d529fa4d21a625dfcbcb177e37e45e9529d80aa18b294dccdf1bf233ea800c03f20014a6611b82b6a52f183c40b927e9ea707bc7a95295887e00c293bd277175a16645e152778b2e49da924ccdf249234522a8c4fb0aa14a4e0a4800b0f694a2630786550cb219b492dd17709d932b692d8caca493321c656807f19f528be51785c524921bbc35290d11a5128be5178a4d251228fa948c6430539) (ReplayFast.packedGroup 6 0x37c6c2486f8096050a321c4f910de190c3cd879709b521ee029814290df13e4964486d81d612f46ce85488a8b3e342a2486b8eca381c00884869097084c301483d87be0f9458d482b8bda0a0c06d4825822e0672409c3e524f120165b58bcd07b230423f8d21906d11f362538ec48c4f096483141cd8c4e07342eb860703f240941eb87cd084a222a313c7f111ae01f49ac88e90c4e231c2a685971dd615b4425811d10f1189e31393690fe11fe61008f428fe3229c6a186272686235c0478029004a00640138d9111f622dc26b87f10a0212ec2528ed08fe3235c313934311f6135c04784b5093e3b423f5ceeb09761fd20e6c1cd0c4e4d0c0668f9e8f9b0fb40e647cb819a032c34146278c4e222c00c8027100a1f2c1ac8269039a0e7419787ea8f97189c9ac88f30c761f2c43d83c910251f2e3138805039a0064013807d0f9609a4407839d065e0a4a3e5c6270792222a313d35911e6201446b88251056189c3fc87f10f9a484c3e58cad0ff9189e415882526b223cc4138ae3049e0d6c1b086a90c4e15a4463482b900a1ffc47988250326209a414c35b06c21aa408e8627089e2222412c3c310d60f0c0e6841f1af223ec40288f3104a197441e91fa904b1a5c0e64805900a0f3c4134805839a0224046832705be0f1412488019f0221aa3f5c29300fa4dba3f3c6c10b8107360e693708f9b4d643d8c129237d191630f86ac839b235c06580c1011e02240469343105219140e684f70f62243c40084d70f9a21b49a787eb1b260f4441587e7058639c41e683348fcf19143d893431052073446b890f09ae1f347c0886e8f9b2004465808f0112009400c83c3078e20ac0a187eb012e35b23d8c8d7039a191441480cb01820234045937909ae20941e083350f9a1ec49ab83d7127620146e288948f9b235c9a184f707860f1c3e688c71096454c3f347cd8fe2203c18787cc904b235c32281cd26f2135c435882506121ffc14c92a71de2192c12486870c1648843184825904a20f614c87fe904b235c26b808f011a3bc43448e70839b4d0c47d88fd0c8a1ffc0e688b7104a0f044354825a6b218f46cc824911ae0e8c14c8015254e0c2434486470c161aa431690d1075e119c1eb8181224a1f620e6d3590c7a19143ff80cb01820cd4445830f039a209414c92a71dc209246cc8e6f1079366631a8467114d0736413842903f220a4044808b039a4d0c06680cb011e009400c808d028619f446387e7025237022b7c1290add19164149343079e4dfc12f913f0c6a182c1e983c5089e119c47d88b711ae135c32285010d0e20ac465886f23061faa414d36926fd1f360478089105220543e684d7012e36629bfc8a726b218f447e537d84920e3c84a48258786216c03e839910494dee1ec90d09cdf0e3c046888b26f24dec187937d053239ba9bec3c310d54dee1e787fea6f34d0c47d536fa6de23ca9bbc5c325f94dd61248ee69c7b025c09481b891af38f446b48bba6aa1ad4431486d90024d3c43688baa6e323cc9b893589af34d64047808d203a195c485865d0d7e35e29b9c29910d935e6376886b07be222a436c08f0112023404580971b2635e426b818110d9143e238850e839b073408e83c706ba0cec43553718c6e23f29b7d3590c76229a9b6c5c311514dae227902aa6d311ac8154283819a0a0a9b3c29923f535b60948d6ca6cb0c9c34c536387fe4092902d20520494d861c6834520c14d7e1cb8292a5e34bc437e4e15895a38529aec4670a1d4d6e8e7862ea6b33c3c4815357811a022c20487b0a6ab023c0468658a6a706ac102535187960f0400a534f9002243c14c886ea69b119c9a5c5110c6a3df434f5349805e00b41ab534782664d160a881769da711c47699090a68702340479008a68317847eb533f867e047c1ae533d850205c299dc3cb00294ce69178af6a66f124c2c7414b8206052a99ac50720954cce21e84808f231e442454fb980de3ee451d5331988a04a44c2532f9dfe28ea364c0e5147613ec364532d84ee0a22995c1df208d39ee0758e7aa65313ec6d852678426499a993c129131d340e66691431a054c8e2cc932290f30e5c43c532598c2450c62353238b3632ea6ddc3390d860f942d782491b754c8610c9074a63f19cc34c4897872e225a98ec14502ed4c6e1248f80a63318dc6635317863e09d4148531591561a5a21bc041086d112e22585b309e94c4e2df88f90b714c46127883e9feb00747fa420d841a00c2455c53111554c3e36585eb0dfd4c3603e828ca617156c946433d867a0d72984c9eb15220a6458053078bea081a982c05701d20b8c05f53038c6e26fa1fec3fd07fe35d42198223115d4c062a992ff8d9e055c2c74b098206074c58452bd80864af297ec55321114bee2cb8df8a5f3425c0298572a5ef042c08785baa5eb30cc5d083ef16694bce06f806a8e4f07540778726a5e319e433e85310dfd4bbe18082b8a5db100c37f52eb88a6188a974c63711711d5e43081291015082e07081af1ede1d5c10547758eb61dd2973c03301314b9686782b0a5c714a42db8d7aa5c314a46bd4f27a19e3c9a96fc2e71ed14b7638b87810b3941168228208a5b702140418d78a5b300bc01683571f914b5e0fc8608a5ab1e1c3924ffd81de3ff2969ccfd198e165c68d500f8946403a968c43f22411e463c88668a59f)))) (q (q (q (ReplayFast.packedGroup 6 0x3512979c03325e53db617c8f6c909f14ac42749138352244a17ec06305f949be0dd926ea5b7020496d527b8aa64be20d2c1ed0349011e02f8046a3db006c93d4401880247b24e8c61113a139e673c9046a223194c32c852f22214ee606280fd276f090414853b581ea412a86ec0f521b93cee0288f3aa6a703849a953b385ee4312973c2bf25cd4ec6180865120b544263589108a75f119c28452078dae1a843528623240e0d729d6c141212d213636a86a1109941de2f09105235641da89dc59b2275214681e8850a0530ccc34f45e58bca40a2236c13f08da15da9d5c2750cf94ea60c085aca74f40947228fa4a74b09648df53a3860a0a429d0c44f0fe94ac635c834d069e0674958539f825206ca9cec47908fe013c2864cfb99f606044eb539b9a5a197c6945399982204a44bf42cb812e0b2a9cbc60f11e2062a9cac6590ca60c043405315a62a1a7a2c5c555212e173481c843f0b164e4e0af8606a7230cec1af43f587ea0d3483041398272212288fc5e1223d4e3e2f0855b21194e367a09081271717cc21252d58d322f9a90fc03f08b24b5404d49b7936e189273ace750d6a4b3a84dc33b243d23ae36183e506721bbc1ae85c521364a0447592a4a71311542b853879f8a19629c2c6390c6e321a723c5151c8d4e0e0e98204a7031adc1a8834f23094dfe201930f115d4de62338634a17722d4851815b2175049e04882bf024d405e1819016a4c3498436c53718cd6442a9b7c0f910754d662ce87a30f4e1e243ac8487017602dc1024fdb9fb61bfa9a7cefb098d4c7e1ec83ef17fd4bd625b88e591ca3dfc7034f659ffa3d947f74735820a1cd2964c1e904560314209529381820324115519184e63d12087c10f23213d1e1118f4687f70e5c13a83fb24ad1fc61cc81410aea1ae42ab85590fe14a4624886cf0aa611b42619263268e3d147a58030a4f3042c0cf526f821607940cf404b809602a292ec63b0db543ee335903a972b2e945ca50a7a14e43ec92e863b1a31497687d8d2ca4ab00bc15882b70602438a910c6171ce947ee1dd85b4a37f41e431851678a761a3a806c66b0df93b5e18f931e95b72b6c49390790fd23b5a0a9c153069a459a337c66f20190e3e1a2838f027a0da28ddc345071e3d12721c6bf1c8633d2751c2df078a3a8c28651638b321b6a195c32b0d3d430e11286069c8740bc6714d9ba05e3392565c08f00c60c145654d97811e14a48614d8d9c86366c6c682bd1b2d1dc632a84f48e3b1c7438887710e624bcc29c8314a21f0cec127889d0532443c0d6835ea2bb154c4ee512588ca15ea878c65d108d43be39b812ca18f0ce48dd9062a17f0abc3f4901e854f0a9c32c4e7589ce1962722c307218d390e7218e7505823912721c2c3057e390a813c0ef204d429e63690bf21de320a7fbc6790d0214ac32c45cb8bea172a253c4a718593f4e17d8fd29b4f14540e984a31b4e00344354da78946369a6a2c52b05f635126d3c1d31b550dfe28a8da6847f08fc1bf82769fb3183c3194f8d88420822792c65125dd3bf67fb82769de33de451d4ed18b7613d2762c6f30d753a061e28f25077d1bd637a864f0d7535960eb8d649ce3146417987069cdf150c27b8efb1c9b16942e34e0781ce01aa6e0c2ef252136ae70384869b4f126c7ec4d9da19e0ae26ccc4990905122e3a387930915364e075806c9b0b03f47df4d798a2610e426d4d6d860a14bc33e4d658a2e3bf26a4c79d0f321d0c9494d4580be03ec06d4d3b810a0bb43834d379f92429a616c0eb00d53076078868d0a91112e294844a97cb16dc78e4b9f8e223e9a598cf79091524ee198869e82bb24ec0ae83050a5e120c24b802f089209dc32c84110d0527d62a9858c927705740f981e900fa05e413f869e905b30742cb8c088ed74bd45f583d917211d9e5c58c2d07b22f92234c46916660fbc5cf446987ca0f7c58e4281a5ea0f941ef8b1e848319ec149415d84821dac182828108d2007413b838d02ba0d1484f4469860a090422284830a5e4c3c341828107861904787849909a2073c06180c90cba018c937882d222e19ec11683c912760f441e78369014e04740aa807d02f20a4c0fc81eb03ca084c1849073099e3bec22784f708d21d9c4fa8e4d1d020b046d349f593ea29a65d2915c93eb27d42b8880493eb27d42b88b2c93eb3bac1ef883d162e458c58c476793ea1d9a50bcba5142e0f7c41e83e524a9285e596859716620fbc5ce49f588524bd23b3c767084e23f66088c230b2e30e23b3d25d1a1a1bb2234c46911fa1d9c4fa84268ecf29a452b8597148111a62348d611a8a35446a48d651a7634dc176851700b21d9a49dc399050120b622280c924de05741c7909e8ed7120c80885531df6239c2f184c30b761a7c0f281ed04fe05e2234c057111636ac6d48da71b2a3604075876a8503090424184450192018c41681f50bc615f42c08efb0d3e09fc14084cf08d2243c49d482d905a1a7a508c5971542165c0948974941b303c4be8129155523f65068a110b2e285a416c27f11fa057441648fd850214bc13f83050192018c88b801d005605540bc88fd2312050a49dcf4b222d243e931909e91fb05540bb476b8a2e1daa120c3050a5e4c3c34186590d6e090413b815d11f70e5c84f48d7805e09043178480919743c468d48b78a2a17dc25185489117) (ReplayFast.packedGroup 6 0x1d464e791c518222f349eb91591f1234d46908379823a225a19ec3cb078a0f3c1e981ff0ef2156c2dd829b0bc6177c8509097026604fc6e58573023a4a541bc90cf1e260cf45568f89174d0cf61e783d3078a0cf449f8f8912d90cf61e783c5067a2bd454b8a81040220ca19ec3c5067a49141ae433d840206e404893ca8537156c0ff85bb0ef23c3c1e583c507a642841e782bb05360cf43a88dcb06f21dbc53f909b16491dbe2e18dc286f34c042c187e50ab615cc029843f10c6498c95185e321424f249e7861720220de451747519e0e2aac213d1950fc90cf62ad85bb1e1e0f2c1e983cf05760cf49e68f06867b0f2c1e283cf07a63c3c85085c3067a2fa41ef86f1139a197410085fd084e0c24345869d17d90cf66618af317ba460c4dd429b8ab607fc2dd85e30bbe170c1e583d310c60f3c35f829b067a1d44700865d0eee20743b7903f0d2e3034554897b025215c49c8844f0492188431a8c288eef0f2c14d87510bf20cf23a8c29b0ab607fc2dd85c30ef20f2c1e28863079e1d4454188551e8233ac1eb8b110fca15cc980843f00a6160c93188fc8edf0f141e58e010cba215435f881d207e324c5d14751a3ca0cf414d855b03fe16ec3bc83cb078a0f4c85083cf0ea2166c6e587e50ae610fc0298f890ab616ec2ef85c30ef2218c54c93c920223d0427783ef0c2e4a8c5364751867a0a6c35f855b03fe16ec2f185df0b860f2c43183cf1f12203440e903f1c022aa432e8c92867f465484b433d87960f3c14d8aa1078a2e7419d83d312ea0cf48a68c06867b2e743f2811d1f122a8214dc55b03fe16ec2e183cb078a0f4c85083cf05364f0414d855b03fe16ec2f185c30ef20f2c1e283d321420f3c6d0855b10c6202449582011e8217ec1eb83e50b2e29ac3bb8a89260204cc09f902b088a4ac401882ed9e961e3214dc55b03fe16ec2f185df0b860f2c1e283d32142218c1e78f41082e0f7c7008dcb0cba324c14d8bdb0cbe18dc5ec924317a90a6e2ad8863079e0f2c1e283d3214207fc2dd90811b96177c20b85e30b863c3c700865d19263d041f483df07ca1afc3bc84d10576479c3fd82ed105611145e385830b863d041eb855b0b4a1f9408e835d067a1aa419b833f0d7606243a8876f0536192c44988fd87163d2c9e448939642185c9e4482b87be0f942ad858f105623f4808857326d24c042278bbb0f722c8a176c3df07ca07fc787855b07a60f141e582ed0b1e224c47ec157142d224e3f29301023a44e44a0482b87be2ea4980881285db0f7c3bc84830ab60f3c1e583c507a642842dd8dcb0bbe178c5e3936917c220ac96a41ff878a0f4c0be93410b8623e458781ff05da2efc84087e5178e165c5eb4777a78224ac8ac85970fca2a22176cb0f07960f141e990a103fe4d042e188f9079e1ddc17693c12102165c3f28a9c8eef25d484085970fca25c2176c3cb078a0f4c9a088f9161e07fc17686bf0fca1b642fcc59718150bb65ce833b229a1f9460341ff87a60f149a088f91e1e0f2c85083cf03fe2a5c5ef87e5179107fe58783c507a64d042f1819d020216dc47c85c3207a05f478783cb21420f3c61c8aad20ba3e0c1768893184625fc3f28c1111fa4e649cf8eeb1b5e17e46e981d503fe1dda61ccb0f07960f141e990a1268223e42e183cf18722bd449f91590b2e1f9456e4c3987960f141e990a11f0209240be905d052a0cec9a088f90fca273c1e9914d27ae06d4214809106120b7a587c3d3078a4d0447c817d1e1e0f2c85083cf254a275c68a8b0f187208043f2939f19bd4a961e283d3268223e42e1817d1e1e0f2c1e782bb0fca4a945ee8f0712d62a544918bcaa54b4f345dfc3df177e4a929e6ca0d1f122aaa9a0c3d3078a40f42ad858ca337275c5878bef2306337a8afc93d210224fa5cad15f164a2e547c1515fa3363e148af8c38a3372fbc78391cb12d546168408eeb164d44b61ec8ff2a16f0f7c1ec8958a143178488186cb0dfe11349e645ff88a214dc2ca85710bfe06bc2824d35a50220142124c9d8d6e28ba61bc6b706a246125f6d12d186e34d49408bec86f31b3c89091ab1ade0de42c74c9386361a624ccc201250119f664e8999238a324a30ccaeb126e0804551444d8d9e156c2f0934122061bfc8cd840f082216e4295903d089a2324326819d214200ac85b8619269a19f29ebccc5040226929eaccc51b862d7a5e4c96d179a47145f74969979225a40948a928eef144c3bb53d38ab6178488186cb207a16329e8d07f22660e029e7c55b212e4c042419312a79b07bc7ed53cb90560b7a178c2f105da3942415c319064a20aa9e4c55b10c6425c8cc93bd00c301846ed512d9a2244b44ea53c7919216e29e2c1a925014f0e3f9895aa337156c2f091030d961bfc8cd81ef10494f065468aa11b422bd2835c977025230223b3cccf20d6271a234c4690ecd372e0308dcaa33339242e6919890a3178488186cb10a13676335934092cb0f7c7c14745951e2f145ea8965238a2f8a1d4c6b30d723672175cff307523f543a282ea86ef17a41bb53bf822e068a9dec133027e00c29a9c1d126a5205e0e888169e8f0e747a352f580724bd26d3c0ef1b4d3e8e0e98fa2916f03bc45b47cd894a1f32982c085260903a60748fa6a3db00ac8f64dfd8a3637f26bcc4f91af14dbe02f936ea77717bc7214d45811e)) (q (ReplayFast.packedGroup 6 0x40ac6ed8c9d05f90346068818307960f1484b811d1f122e8218cce430dad0b5e9428e0283070f3c1e583c5150603447878aab101e20343ef8aad2056060c55482d7101e20343ef8aad24f618042e18f4107de29b417ed3012572230a16bd09705ae057c30442d78d5e154c2c685d90baa099e18d869e8307105c31e863715324da455140d181a218020b7d07904ce18d2068c5d703fe0f4c1e783c5079618240fc816f0796034430481f90bae07fc1e983cf0576060c7878f0712fa2aac60c8c0f03024e7a0c1c3cb078a0f3c1e985c30306256c5888a8322a62e620c1c2d703063d0216bc82b1e81060e59683ef230629b2068c39701a105be4bf8ba7155a306c9cc8f4281a30f2c1e285d90bae018c0ab8609044a17542e181ff01a2106482680db1b2e4924286808d1106220443e86590a9a3bdc44640d18bb218242eb85d5044a060c0ab81771e7a0f2c1e280630d9e07fc2e183d305760c642c78075217a0cdc13a838107ae25e406883ab0302306c7a08c1881a33c1c7a08ba6819f0f4c1e783c507960aec93386010c1240bc2ea822510aa3cf403180cf01a205bc7838a8304664f0c5cc42338196055c93d909720564c040b6843d046505be1e583c524ce40bc42a806302dd034606d81cd1122207444a406382ae1b3c031806501a2163c20c86b90f19033e42a80cf02df0e5c93386010c1240bc2ea822510aa0f2c1e281ff07a6068416b818302ae1b3c0bb816f05fa0e162c783198f860c0c88442fd8196055c79e836b078a07fc1e981a1079601d400f8445087a124422491110a124f44054827506320e0416f830704be1a748538e6b1c5637cc7db8e8a80eb055c1678075250905be112816e85af055c367822524f6425c8158ddb260205b421e82cf02df106406d808d039a3af2067c85502ae1b3c30482250c0217548179267079e0f141e5816f023a05b4067818324f640ac980843d059e106406d838515de202a167c0cb0467498c419418387960f140b680cf07a60f3c0c18f6d083241fc1818f4506a221bc88082de830705b40ab83d3079e492492b925105fa050c437910100324ecc16f416f90aa055c79e836b03fe0f1481786090c02170c1e9926703420f3c1e582bb212e05bc47e8233059e19740c18df11c4e3ae47ea8fcb07ce1d046d48f7b05aa0b74744896d1c9d0b3e47e82cf1c022a540948bca859f38044b5418387a60f1415d86e7059e0b6c16b92db128214641f48105030637b46f28d7101ca06b43e88f7083073f540c18fcb0e82361c6ca8d8b1ef60f9c4b6c2311f250fa67108ddf1b020fa41f3810301ca1d924a0cdf51b5a3f2c71646e787a60f3c1e283cb0d3a25a44a08e8f1d221b9c34386d517d12506345868d1c5a3afc6fa881d24ea060c0948a9484673db420c907f05c20c0c183869d12d208cc7138e130d1638b2119c105046637c47448fb71cd108ce1198de90d1637d2119c08303b23f543a08f7b128214643b280f11caa08cc73949419d1a08cc736416f82ae36dc6d78dd5010607647ea87431e2e05bc7b684191b8e0b8418380f11bf614646ec416f82ae36bc02c8dcf128234e40b78dcc92831c5c07580071ce237446ec80651bae073425f88ab01d2371a42ac3c503fe0f4c1e783cb05763c3c42a493d91fa370c495ca6b128204a458b48fd952e25b40948bcc91d72a04449c95902522daa42ad2671f56182430085c3205e068442a88931e0e42045d3489391262c9c8408b249127370c7758bee90ab215444983d91dd638846e18cfa912721540fc889316f22a044ac81811c4238740d9816d0252425c4024893a1020f7c4ab8b770302388242ac8551672420459b485590aa05b484b889307de3bac5068dce9127306c5568c11273234f242ace1d1d2620ac1f7818118351dd61e283cb050109760a1817684ab095412e8030862703b41898775041120ae85b882b12fd20f678f887a90671b3c7ba890e90570fbc4a14809a32618223bbc1f924c9109e31e86da867b15348aa41ffa21a07fa14dd199212d07fe1e583c507a642842ad83cf03fe1b3c14d833d0eee109c404882b213633ac4a0482b85023cc2404c9391e620f941ef8a6a884f0f2c1e283cf03fe1b3c14d8aa50ab6109c6758b108eef0f140ff86cf05361ddc1e78aec8eef156c2138ceb16350cf61e583c5079e0f4c14d90a1067a2bd42138bde867b07fc36783cb078a0f4c85083cf0ab60a6c3b5833d127e3cc4556433d867a33ac59c433d9e6233ac4ac429b83fe1b3c35e8f0f07960f141e983cf05760cf4850829b0eee202441e882b106520f64be896b11d6255a419c8330b2e49b2419d38d12e12026850880910561bbc2e1907302fa2e547c1926d0b2e2e62415cba5142e49b2404cf3113322e9450b91848eef1ddc4048f31174a285c8404809927a457c2cb89308eef2aac840859715390cf61e78aed03fe1b3c1e283d3248a0cf44b1914d17850cf60ff86cf078a49141e9833d0ea345344da433d83fe1b3c1e583cf1e1e0f141e990a10d7a0a6c603883d27aa170c839817d1f050a6e14d8af5137a3314922914c8537466c14d897f155a4714608429b85361fec4d2429b840249b42128597100907fe78783cb078a0f4c850855b079e07fc2dd85c305360cf48cd90a10ea22bd449f8aad15ba080489847518ea226f45ef91831989) (ReplayFast.packedGroup 6 0x1f496541a382ae23ea030c26700c2068c7c44061802e0f140308bd685fb119c80f4061878a01840d18267138a165c5e34061878a0f2c5d083c507a6259c13381a3138a0804133859b00c22024184842880c30f3c00b806105fa3cc2404c3c5011a02240e6885b05be4da412489b710cd0bf61eb85530ae6425c1e28267027e33ac58f42ed90262ee2133c3cf078a2a4400b83cf15da07fc1e78ae10346099c7a1820107960f3c552413f827e154c367930105fa10f435b82ed27791f5e980929120551d162a9930125fa14b47ef857284cf0f3c1e98938836b07a498741a39056202c1e283d303fe068c00b86d1079e43640da8ad10e8a099c1cb8e1d03022b820d1c1a3023200b43eb4267836a0f3c40880170da24364568826707a624b484086db101224fa419d3bf034207bc830482b86f2202e0da8267079e29ea3ebc1a101ae07c424b924a8fa7498c018861711851f4631d884c836b047484b83cb036a302c1e581ff07a606d409489730a9a005c1e78a110fa61f5c12487d10c691f5e7c087448fa706d4133811d002e07fc1e983cb0fa61594094906b12ea25cc4a1854d1c66225c4b747d3823a425c1e58c0b036b1d14133811d002e07fc0da90970fae04a43e9889716bd1f4e3e98181112e2d723ebc1b504ce04741e9889712a106d61e9880b036a04a43eb9081139d1f5e0da812910161b6c1e987d704ce20244c4480d87a62622404c3d30c7618f44e581cd07a625444df8157227e0e5c193924912761a6420888ae836b047484b83d3134207fc08e909719661d14404811d212e1d1400b81ff07a606d44068caf03022672406c01707a604a44da41b5802e0f4c0ff874504ce25947c183d7036a04a44a689a7137a1b3c2a686ff0b8616b20dac74503fe005c08e909707a63e0c1eb896504ce0f145af8cc5261e06840da81f90842055c1cb9257267a3842405c80b023a425c1e98017266216643a282670da22e040ab81b503f20e5c0ba41b583fe005c1e98caf133a06040da809108520f4c00b899d03fe32bc0c083091f0230ac82e480b823a425c0ff83d30e8a165c2cd8981188620260c087d3a3c23e0482e830904920a543c6d1a105bd1d5e1eb90fa8e8b047484b8757078a0f3c0ff878d15162a242a687450fa3113c2b54745879e0f141e980170da21d141e283cf0f1a2a240ff8a8b0a9a005c54687d11c662a123e8c3c5079e0f4c133837912551e363c683c503fe0f4c09489610a9a005c4b183cf04ce24ac3ab811d0da2225c4ae83d3079e0f142b58e33089e1d168a487448f1b0f145e34757878a0f3c1e9801704ce047484b892b112e49da133c01707a60f3c1e2875704ce3bac2cb896302522a32133c3c507a61d5c08e8267212e257a133c3cb078a0f3c1e987570f1a1b041b5811d002e07fc84b885f178621845e082011dd649dc36b826702aa44d4964930f127a171447e42678eae0dac1e983cf078a0f2c13385c30b8a3f7482b88fc84cf0f2c1e283cf07a61d5c3c6836b127a1b2c7ed85e90bfa0f4c1e783c504ce25a434684288f1b04744ad8a830252425c5cc4775a12e302a3b7c4671fb11d5e00b83cb07a6034408e83cf1dd6425c50883cb181508ce2e28f4081a30f641a080758d8208cc1b8401781a201d400b83d910111b9e29584ec87d34a040fc876f0c050f9e0c08f8485d710943bb8da080c736842e1806284670bac1b9401780ea0f141e58017019e3c3c06883cf04660fa41f385d98c02170c8d143e99ad62a521f3cd6b152d0e16344842284670f1406883cb002e033c03a83d3079e047484b88fd02db0f943b7816c80eb03441c2860303f210940ff83c5002e0f2c1e783d301a23c3c03a80cf04650e1606883cf002e0f141e583d303fe3c3c03a8b25019e2c9c2e18f4104670f143ba8b2680eb033c03a83df00c6170c1198da112ae2ddc0c0896484673d0453f416da326180a067c6cb0bae1bfc7d981e91fb501d603a811d212e23aa03acf89150100861ec8886802f44a400b86cf019e17bc0ff83d3078a0f2c9338157034200842b290970fbe40ac6ed8601260210f42ea84970c12126480884c3046608940b6859d0096106406d83810f461e04013808d039a1cfc38b80751b064bcc6a040759dfa37bc1d28de6804340bc933801701a20f4c1e783c50796008494081f90bb1018e031860280433cf403a811d019e0f4c01089d7112e1b9a010c3cb078a499c03a811d079e07fc1e981a102ae005c1c28181072e05d40bb83e7251e008470f4385997204a4574407587960f1493383d3079e17641e583c524ce0e1430083cf07a607fc00b85d700ea07e419b83e906ba24fa373c9a50b32264203ac3cb078a499c1e983cf00ea17661cb85d882df05bc31645d98bb20d441f34075802e0344031c1f92501008611283cb078a499c2eb80630baa055c79e81cd01b60f9c01086b700ea10f4248862d214d0fa67c48f4315d10e161cb83e6802f3cf41e983cf078a005c3e988731016073420b88750dae1f7c352875706b9005e1cb801684bb00b400f814283071adc35a8ef480431b3c1c2401781a20f4c1e783c50796499c0ab83e90306005c1f38351251e17642ea81f901b609d44349256802f005c010805f04b917660ab8175259601140a143e9844a18221f3d0611e8a0c0c81784188307055c367927b0fbe))) (q (q (ReplayFast.packedGroup 6 0x22e4559844f079e286c1878299058e414404884d10a1516d685381190d8e1b142da8a23190631fc46e824917fa2aac5a586d311721f7437a8abd142e2ba62b4835c942f153450b856c8deb1b342a686f495570d041ec90d1002e2892511cbf914461b6c817917c953b2a7437d4a238d8a046436385b515562a845118ae922e63e945684ae98a9a45cc2cb8fa507a24d844c2840f08224ea42e1903094472a8432e914f14462c0445c91bd1ec12a865508ae3a0f61b5a511c6cd068a45bc51190551171288e1e78a229557462c5a24aa1a2e215a48b94a9d8b864ea22dacc7117ee429c54e8c730cba16d436d4a9da29e005c50f46c58d8e04645d78bb5176e2ecc974844f153a19743624a9da3a23d82363cc57214e1b1a453cbfb0c6e2ff2363c11918da2ec43638c7b114e2fe2548cbf122e5229e2a688a715212a5e2cb8c629523438c36686fb0b8616ac268939d0a11229e02f865d0cee19d463c88a7229e28841e78ab90676484c8a68c631312175c8384a17942e2af41278a5307a6289250bc6cd0de91f76366854d06762af437ac6fb07a2170c9d4898e8da719748a78691144a0c241e98ea3131e02441e7818120ce2af2363cb45231631ea362c6f522e51ac617f89070d8a3c9a08ccf0f02310e9e80e8a170d8d046608c8c3e834b0d0436086ac8233315c0d28c6d0232312463d83a718ed046682f81188cb70c9c41a45b5a2863e9463041a582322ebc5db8bab1752115c0d28bb309ae37e42da8f60834b2eac5d4866b0dea37e208ccf0f187e312408c81a4874f183426b854d08ae15ac45c8eef20a21b4c1d345b58cba1bd20d2cc6d18f2115c63b92e918f50466624865b034a05f43ee86b10b6a04647a986fe8fbb315c79c85c30fb9196e787865a8deb3e9493b465b987e196c62446c58d624a3424590208cb7196c8538bb10a9611e463684571c4615ac62b8c7b0b2e060463192291311196e61f865b18ae312463c854d09a231b422b87b918c60c942d5465b9e1e1b1461f847918ae429c6368c4908ae3a145488e2317620e9475686f90cb6182c31146c58dea2a5c3628f2d219e19dc00b82b0952f30fc00b8c57214e11e454b8c6d153a2ea40c08e231c4a13e47144a9d88ae388c0c08bb0952f429c6368c4908ae18a45108989049e2a561e88ab895233b3c76385a71c451bd617f80170562241c12186f4951b017c967819b211a139c1dd93870cae3c34050c0a10a192a266278c4118e52a0e02f8561230200c253fcae3143929de35d8a6b80be3f12529d327189d28be2e886fa942f185495648c58cd62312508c3d720c1283602f93a493bb117c2b949d7877606824e2c17d225926f628a848693771ae42bc48a384c6418a032c3d91c823b8202fc05f1aba228a02fc06500be13324dbc1d70409269e235901e934b1aec1de92e4933b0cbc85347cd8f9a358c7998ed493332184760497f8ca6196418092e487530bfc1d447cda1f21f346af497d86820cec53b497b84924de24baca5322c125c636584290b1d25b61a881a292d719cc81d496988224c3a4b1d37f080640ea398c4fb0e61257e67f829917a9256e284904290d7022c8a845b390c62952006c86b001a36aa245c5b30a524a3220cc48b0291032606483c30831255e367858f1c061ae410649419dd215e2106d1c7041924f602e85231ee5248e9de857691fb069c88c45618ac6158401848fb83d208aa475c5190d16152244ac0fd085e0cd2448c60f2729223611280fe910f2c348e28cdc854b185c152865491073b7c32a48819c6e0efa43ecef31ebe0e0a43ac52b20d921c6046911290d3020c7d8482583de0ee441242d785ae3c2a431c5990b2e28722e7c04909010a0e8538ea4844305f4110816b00be059414180cb05fe0c1c43188690d6a173a434c17d04420a0c17f83070ca9218e30a84eb0cb5173e35b861710e90a0e07c81e9050610b4115428381f207a402f828326de036c04788630d6a1962141c4e90b9d088607c805f02fa21a44388221011e391414185bb0d6a1952141c17d10d2017c07c8221011e13ac2d982830d6e185c02f817d02ca071c43ac11b00e600c2141c17d00be03e4434822110e2023c7228654844321c40f485bd0b7e1ad432d83071c8a1be41418221203521c606684e90b7a16fc78686b50cb521a607c805f011a4dbc27485bd0b7e3c3435a86528b9f173c2de4867810a0b8c3834861a73634c242fc69f0a1a03dc42a416f82de096c3f448558a1a437c284484d8c124c5430048238a5635ea19fc6cd0ba21bfa192c5c30c0107fe4ee86b5212104fe1a88ef4802f3c3c1e98061139a005c0308f0f109a0f1409f8bdd23060cfc661413f80c207fc7878325109a0f145e9833b229a04fa192cf0f00c20f14192818117d10c96426813f1246215209fc855040201840ff8f0f078a04fc65b8bcb03020f141e981ff00c23c3c1e588551796208c1cb883302ae0dac00b82bb250210946fb8ddd19be0f741ed81b5045603e407a814d01ba0c9469f8d7d1c361cfc70880330e39208e8968b68827f213419f83c51e1e018443988710aa6215442690970ae6208c19c8b25027e0f5c79848239046213242ac3cb00c23c3c618484d9e1e0184415c3cf160920460f881a0901715340c08f390ada17cc7a1480986760de41ae44298d9610f41bb849684cf) (ReplayFast.packedGroup 6 0x1ac41d3440d8d8a0e7c63c81190d8a0f2463687dd157a0f041e58bb7081a43649c847dd82321b141e48c6d0c6e1b5c35086c10c461f7422783ff22160e4c32e9175061215cc2bd843302be1f0a3eec637144a29ba362cf0f114e2de43628119214e1f74366834d172b4bf4980844725091f765ca85530fb92e5655e918b14dd2de64538ab718e6429c08c8b69a1b245c2453c3c30d8b3c3c3628bf702322ff445393ad153228962a992068d8b1b7436281190b7a2da43a28a2496d32d7c36285bd02322da45bc8bb5172a4f4c62d4b9582320604896874516912de62a98637240e1b5c3508623089e2224473811d02822ad454287f915652da68a385530dae462c90386a1128a24b4312814126f92d7e3628baf130e2d7c5a1912d02fa06048818c5496bf1d1408c4a2597fa31a44c78f31176e2ff41ec8b4a92df031478249638bd2036a4a0c5dd0dfd1f762ba9207023a35ac5a547038e5a3d7c38146c59e6a0462206c40d157916f63ef81188b670bec9d1440d849e289208cc11907821032271d0e712c50c76196831c881b3124787840d09c62fd45fe86c5153216f48e2896e89c73c3c271450ba2de142a271c40d02321b1427187dd15a22a5c1e3898f239a0f142d9405f80be2502438c05f10e121ae02f886a92af017c4ab456180be1582106c05f0419248e02f892292eb017c4ba47d780be1f5a3e9c05f0fa52ce602f8f3a84ab017c12a4b3780be4ef20b7c05f02dd213602f884c859f017c1674b2580be30da590c05f274d2c7e02f93149637017c6474b1180be4e1a3f8c05f0fe12c3e02f90be961b017c8df4b0b80be4e02579c05f1b2d043e02f810e95df017c85d466f80be19ba4b1c05f12c52b6e02f8d369577017c85c490f80be243a558c05f20f12aae02f9160863b017c18e43fd80be0ff2550c05f25d9100e02f8402953b017c96148af80be22ba455c05f11552a5602f8ada831f017c0c74a9180be462253fc05f2529299e02f92a294a7017c9204a2380be498a50cc05f24310d4e02f8352942f017c84247e980be1fa241dc05f1075263602f8fb491bb017c862489980be42ba428c05f21910c6e02f831a8f63017c82646f580be3c32190c05f0641036e02f80da8063017c01845ab80be3ba2271c6c5081a04642d58c69157a1bd41e3898f14a6080489c817d1ad6138a37ac119151215c46fc8a531c7231722d5c119081a0f1c77585ab0b86285c63145aba3662d12206c6dd0b56046437a88ad00be103237ac6f524521b144c487b115711bd602f85ab02322284206c5d7204a3e9420690c3115d16ae6248f0f0b55138e0dc80910bf615c42b68d3d0b86113c2a591b30a162cfc27384df09c63b42362c3c30231187630a91d88b5740bc2d5861d17f62a445fe461d8b7a40bc08c861d19061b1463446c788124182362c98f04023f041e28a248c3b16f481781190c3a263463391c507862aea30ec5ab205e187408c45ab97ee31cc2de8987205e31848e28ab7040231c47e085aa8c3b18dc8b98aa123162b445c0840926c116f61e381188ab7017c915418d8ba24b3491a85bc8233046442883cd0232214408c855b0d961784809818d0906428c7ed45ada06616f22d5c3cf143d0cce22b907b21d506961e58a0682333c3c02f85ab023216b40d28ba91132311c50c90e712c60ccc34e865d0cd64d9c62541a580be16b408c85ab034a1b1481785b3067a439c3638597228a3174456818112c60ccc34e866b0c3a31fa363c05f205e439c629889f130a258c0c083330d3a19ac632861d90ba0f2419d8ad0867b49dc5db41a598ae1b1408c85ad067a0f2437a85ab023216b419e86c50792153436388dd034a15341a086c10daa18746fc48dd923620dc49641a5834a4ea433585c311b91bd66398a25157a294c12793908d8f43dc69e46c5879a046219ecbab079a257419e860d87922a120d2c1a526da4ea20d2cb4518ee18340d245ad8796046662485ab02322ec481780170dea1b145f887dd0b5a299c62e45ad8d9615343638c69131e202c9d48a530b862af437d866b0b591b1e2a686cb0b2e1b1c4c2866b15391b1662b8c6d17f2288c634898f1016294c3628abc94473bac6318a2314fe170c8ac92130d8a24b253fc8dd144231dc32e9366944719ac46e85c3142f45644c448dd8df61b345a246f5802e40bc1e886f518aa31745598a1b1616314a37ac3d11762005c81786f515a216cc41b87dda286318237acc6d07a21bd455e883714491bd654a921314fd0ae615c92ef0da70bfc37e45ada1ce15341e886c7131e06042d685c3225a497c5a546c7a1ce15342cb917f130a18349d481a50b86497c5c046c597f215346fc844f07a226240c085b109a2142c8d08c628b6b2154053801f1e2116ae78785b50b5631346238c4f07922ac431b83cb262228622d5d0a70b6a31b436285ab07922af41e58a25049e0f3452993908b5704642da8c6d0d8a0f242d58c5b0a9a1b1c5a488a90b860f349d4898c8d8f40bc36345ab8b562acc1e59311143516ae2a686d307fe22a488585c30cba16ac34884d106120f2c1c984330a12143402783888da70f2c8c589f714de093c6f192c50ad24e42363c6c121d6319a362cbb5176e1b143608b1307fe409493b91728d8b43ac8178bac8b6b312408c86c70d8a16d462a8c5b18ba2fcc62c86371542)) (q (ReplayFast.packedGroup 6 0x4acc94b8a230b7925d60a98975213a055c84492ff05ae286c9424a6f98c6262462491c51571287e2cc8e0e943710f43164a17a242008a4c5c96f24d2262c3414923a566073431686b50c26248a508c1cd0c6a18bc23b8ab0940f07344e2c0311562118431649918c6a118450b48fba4a60cc447d42d78c220b5a4bac15307da1b3c0e6899108c211d4511892721160e5c018827520c2157c4e290a325761a5c29892870c1e25d24e2cd890d2d26460ab86cf02a618d4316901f0d6a1adc308908b04f609e493e90a30d3614c4943498f818e262e06b822a92831b34208894085db1a5c8d4885e82a7054c35882ec92bb2bb4528883717ad241e31d8cfc914319746ba489d9f2a345a0a9c2ed02a621760e6885b92d2439c33fcb1b0d3d1016795925082a7054c42d8cfd080a21742cd867f18d921760a990811a3916f633f889c880b16f40a9c85d10b60bb4450834d072e073436781570cfe225c955906102a609cc79790830926124402984050902043c9069269151a47ca450c2ed072e217403e931710b61f0e03e8397039a1b3c0ab867f112e4b2c923936112da1f0c2c7849321062a4443d485d8c76217463e489d8d9e2e5242ec63b18c618ec84085970e8a312218dc31b0d3d216e1f682ec9027241c32b48098aaa4c4a3edc1811ddd1f6620780da880b101420380da88e70e0c1c384051eb1117e23985750ae6117c59b44738aae16ac59b84730af51ac60e6884c87d32ce42bc42ed8da2429c1c086d1214e0fa41768211872207340ab807d07f63d1c96582110d610bb631b82ed19a619fe2a981cd072e01f49808f3525fa4d1c23692cb09261244018896f11ba09cc14842ed8c6e0bb46834645871a07340ab807d071e19fc322849112ad1bbe454853122150fa636883e9214e0e068178157072e01f49658227044a084c363827507024aac7cb82908d8f0734358c0db09263cba33fc39700fa19141c781cd0cfe00c409887da86a30d4442943e999fa1ac436890a71e6a0fa2358ccfd0d620f043588c25072e0d3437786c71a391bbe508938c8d6326fc67e86d1214e34645f0880915ee0f3c52c83c90816309233fc1cd00fa0e3c322814f006119161398257051d0e3e130838e8bcb288c10645bd8da2347496990808a9b0c3c7c843ef8a764ddc2fe43e985da331a194c9c31996471457d42ed86f216a214dc11900ea321c5a58bb7034a0bb414d8c6906520bac3ec432980ea2d2c5db81a505da263c1e48abd0bca313a14dc98f176e0464643832907ce0a6c62e41b3a12e04740d94329931e313c1e4915315790bb61e681a485d70fbc33f41a580ea06946348119190e2ff45db8b4b07de1b0c04a86ef18ba170c4e29072834b01d408c8c87176e2ff41f48b4a80eb0bac17685bd00ea153419481a50c8a1b141f383c9156628b41e58a1a8c8b0fbc63082330d8a31520d2cbaf07920692306c6c101290ca635882eb05da16f403a860d175e0c94700865d06520f24503454d8a9a0bac1768987079224b41e58a2d123518361f786c12416180203ac5bd05da0bac2a689890c1a0d041f780748c1b2ea48a9860c8b7b0bb4175811918ea0f2455f83cb145a289a0d9d2d703650bb61758b4316260f2453783cb0b790bae2a6811905da1914175885b1026420442e8bf90d822274905842504023e140be818121da314a44ec6c1130a10942f986ee90bb2e5c4ae8f311759216e08c8bb913222ffc42d8f3118d5216e5ff885d13210bae08c82ed169a2c4c4a28b2905d63cc45a046458a9a0464176864510b6204c5f88425113a0804631489da3ba2602409c11905da2fe421281f91025216e42d86450a9a04645dc899117fe348442ed12d02fa06047248c5e90b7191408c82ed169a49341928f408c8b3bac08c9081169915361e68f350a9a0464176864510ba216c44e8bf11dd52276360889d188a1bbc2e185c5225a46dc621489d952e3baa42dc11905da153442d86448c07482c301485d82320bb42a6864510b60cf4775485b8436204e84986028c8b04645dc80d117fd153608c8b4d16862c4c79a881307a229bc10d8c2106762cf435f8b3f0a9a105c3228f809027493484047d998ba1b161f78f370b863fcc0be90ec8d63103463d45e586824532206d0a7082e04645a6918b023231d49c28c8485db0bb459482ed263e2e5a176c2ed07b2204c5a643aba19e0ada190c34d03ea07c4740838a834719ac358900c8233068c1e08119034610342f283ab26e222a41e583c9079a1b1419087d90bc22acc8878c588fb322a42f08a1a8643216c1908baa8d8b10340d187d90642260a2f2c119034610345d883ab26e222a42e183cb0bca06049d486ab1442217463b45e5881a068c1e5910b0cba4dc41e6891b26ce262a1d5cbb102321b141d585e50fbb2ae42f3ca2d1441179653785bd906e27da1d5c3cb03450e9e33586cb0aa643ec37d8f27074d06965428a2d034904665d788a10346103408c86c5156e0f2c50f83cd130e0eac62a8555064233ac5a143218d9a22a41c985e50bce0c841fe43ab867610340c0889d0fba0eaa0d1cbf916be16f463686c5078a2de455c8c631e620f5c510824f145a0d6c5a2833703452de61e3898896bf2fe400b8b5f0d8a04645038ab91f02093c5104a07950a064c50348a7889e436a3eec75718dd1b169d681188d63) (q (ReplayFast.packedGroup 6 0x1b620dac1b51a1d055629782ed039a1a7c8738155163528de5b08cc9146e38ec604495d82a625745038a1b0b2e28b451c41558d9606d42f581552106163489a855f10f52c963608a7a964347d45c24b1388ce420a09ac6b5026a2ac2585c6b706920d2c3f4862c957b054c5be452f85da1a5c7cf852f1e5d1f9e1cc87e6953b26cc65d8b7b22a62baa537cccf0b2e3412510ccd70b2e342a50dd1e915a9281e5be859716c522fe45f85108bf317e460f48bf809a286a406c2ed02a61fc603e839d065e19ee14982911a6619ea2e9c5d3163504e61cc81388fd72e0c2cb8b6a8d37085434d47e780fa05040bd877b82ee079c11545dd80a200c21bdc3390d820cf61ad861f101a1ab2176c33d079e0bb419e8c7714422c4c1e18bb11c760f245fc42ed8c7a0bb419e81cd06f61fc4669437b8c7a0bb419e86d1214e0dec652859908a249821bdc63d02a62e34131863508e2328466942ed867a177419e815305da1b441bd42ed867a0f3c1e882ed0ef60cf2176c33d039a0bb43eec2630c5e1adc54e43e9a4c23492176c3e905da18ec66389bf14b2327c2288c9f23a6134481c889c87d30bb41f4833d0bbb098c31786b7039a2a721f4c63b198e26fc64f85ff120d0bb61f481cd05da1a5c34f867106622c6c2ee8b210c090fa61f4833d039a4b044938a0706962a721f4c63b02a62e143f38906867b0cf41f487dd1626489445f47dd8fba0fa455c47dd8fd60f4c1f48153067a1f744918b448fbb0fa40a987dc8fd744a43f5498995224202491cceb0d6a4d6a406c54b19d51fae1f4833d02a62d1463b8a2113120ce43ee87eb187e0d7408e87e518ae248c26b844f23a51fae0a983e9101a1f721f4c33d039a18ec1f488bf15ee4a5c959892714a644a449c89eb0fd62b2404b8abd096a12ec28247eb8c7629bc57b43e9867a3cd431e83e902a62e3431d8d19067a1fac89f86b519d51fae31e83e91396054c5c6863b1a320cf45308b0b096a248c3f5847119492c2e31e83e915df054c57745c182a648945c243e9867a17041f492b3039a249c2bc4a6f88e24d2a406d15d0679170631d8153170a1b042e086b1120d0cf619e8b0b14de22fc624880d22a62c4a585c33d0c7618f45378d191606334c12f85990c6a113c89e83d3139529be894833c8fbb2d143ee8c6c867b29bc55c833d078e29bc0a98b451892454c4c44a6f8c7a29bc2cc859b19a61ac465e4a6f82a629bc8f54aef9dd62e32537c33d078e29ba19ec33d15722c4c5d88339189245344c483cd18ee28845948bf8850f1abc143433d867a18f457785990d62334a55ec15323d529be775815315790cf60a986d116162c949388ad117020cf442c8a6f16520f345f84b2986724dea592cb0b1dd62c4e0a98b449617287c577c15315de47ac0a98af99dd62d8c773913724c12bbe31d815315b73bac5c2444199a611046834abd96c61fcc4a84325864a2a9a404c8090fc90b2e57c82ca9523370c1f2938a939317444e44a11a05e48c24e4c8250dfd262e0a992310db1243e70a8e051aa612c46ad48c3826622d23bdc1cd0fe1191691e88b488ef04a48f8915487033bac5bd437b878601d2143c6b50ba24f1c5174211908e402433a84ec82a708440a9837b08ee0e04143846b2022452477c877b20ee18b458084090c8a182c984864a90bb00c455891c68c8b2c0456484d715c111de143864502a60a1c23b82108f8715fc1c5437b82a60a1c3e1828706b2084423b8152851b0a4c1bd828c8ef707343bd815b15291dee36681cd0c6a0964592827a88ef07341cb815700fa225c0bc91f9210611bc22e890f059e214454885bd10f618ac9284287850e154c0a9898b08ee07342318a2311861dec55842878422262c14385d70852463a143c85d1316113c108911f050d217642e82109317054c3168635039a184445a86b50ef519ce20786731ae922fe6138b028f8711ac83289c90c6915662b986350aae156445a45ed828a05e22f2c5610b7111068e289ca87031b3c0e6860f20c6407c54b913f124e22d455d8adb08820d344bf421182ae0e5c3678153039a084413282590bca0e0403e889702f2043c4ab858d266e12440f58a230bda22fc31584ce8bcb054c108825904ca055c0e682d712ae18b421e85e4850f0a1c31e8c6318ae4bec6244287850e316c63392fb18990a1e6838cd319e2166c6fc421182ae0e5c143898b070201f410885bd051e05e413a8f01078a1f0a4c5c15702a625d616b862e916b249c13280308af316ac4ba428782a60a1c2bc81cd152a157c54b815b116a17547cf4975966e15d247dc4310c091a6e2e9860487d3006c23b83e9142115e63a2897487d34acc0e6862d0d6a1abc1f44135826a15e22dec07d26bd0a1e47d81530b7a0fb40e68a95005a006c493828716161b3c0ad855f078e262c54b91ed15de163c8f9849301aa07dc341838b04fe1a6a54bc60f24a1262e0e68b0b152a056c84f802d00360b3c2af892725762bba47dc5bd02a6073454a801b124e2c2c47d860f041923ee47d85bd02a607341f68b0b072e422c133827913161a6a47dc1530b7a0fb41cb807d039a2a540a7829311f6099a546c1cd0fd22ac43164a858cda35ea429c46b12450a1e0e68b0b08ce23c49bc86af152a133c143827d10a5286e0538f7d253d1dee367877a8b7b054c0e683ed12ea) (ReplayFast.packedGroup 6 0x25949e28f8885db2c2c5ca82ed161e2c2c02d8b3f17072c2c10d8fb317052cfe8178b3e972f16643f9438986d204f428883890c112e565848b8380b62de668686d6967f105c36b86a5167d2d2e8178b0a967f2564540914d16d52c3e9d68b0e9653092441f4b0b85da016c36d8a07275a2c2a589d1fd16c12c2e176805b16162c3e176805b16d229ea585ca070db516d629d8ee28b1740442c5902a89bb18248868601044a16d426e4b098bae212c36585d707863f6a57cc39921492b6658d869c94fb098c1cc807d0ea20a4c1e780c101960cd22f6c5ed0d75295632f812092c73c4401145eb8bd6258a51ac11918a1275e131937893970bdc13b440781de2c221fec39307f90c862038320881b1b4420640758da201d2475c0f111d5272606f92e68b97145c2e54853846a214a406c0ef10191f9e07787e692f3039c72345ed8d6617b2486c1ef13ad225617c889486ef1b2c1bb4901823231d21d4c3b707511c76072871c8c87144c32148d780b2352244ec08d161d049e184812690c7075c81345cb83ae172a429c01d11ad203628a900e8fcf075c98347b98cce2952356ce991d36126c7504667a4e2218c2cd8a348bdb1ae44e492cc8903014c24045e98da2100e8c58b808193032c064434380b6105a194d18b16f50bb602d918a81a3016c36d4061a07617a4201405b85da073402d80610ea20d0c194406180b6054c03085ed01a2281c57c8a7a8bdb0bb43dc805b80c2016c249c63706e7054c5c2406180c2034679a93ad06510186775806101a2016c31b81558da24b4a068c0d100c2016c194863702aa0bb499c807d079a124c6128dbb1a39096e1cc884881a30184360805b0c6e1b440688139a5a61b62068c05b00c243fc0aa863705da124c68e865f231a0f24612406185da214c176807d027220340308eeb143635ac08e932106e6302c06885ed19a103460e6825b227e4524068861108de063c5e345ed878e28e45948bc686e704e440680610b2e307c06883c717ad04e6406805b05da0ca41e6821b02aa073424981391ad6047489a8151152904e65808aa522b62c1a02dc15515e2055402d81391a0e35a479a8cd286df334c2cb8d0682730ca402d82ed02a601f41cc813902820f243f393b902f504e60aa805b1a0e35a4669405b80b60554578405b80b60ca410d8fb305da055409c807d185e34bc6dd8b028687086c797924f0b062a5409791348273016c1e6832880b70bb402d821b0271016e1e48155101a1194617839905da055403e849302a628443568d2f07ca1f1c4d6918d03fa07ec02d81f90bd9016e1b9836f1a4e199c1a1805a8927233c24991f9099a05947d9480d85da1ee60e6875184c62c2c1cc836902622a52356c90d20b223da0c8c1911c9115c616c8900888326cc4cf8d69129d0ca6220815505da018499c885302a63cbc841846f065229ec552816d0926233c583432980fa0ca223bd23f0d75119698189ca888311dc31b844105da05540a986d110a6420c87f89bf170a113c2328d6b19d63c6c2a5855519d222749008eee88ef0184220815505da2bc403e8f8b0672054c0aa82ed10a62844675854b0b5e1ab430f87df10191106030815505da054c23b8b631ad6047403e8f2f16be302c6dd844119ad11de030815505da054c03e8f2f210611dc4a88d6b023a124c5af88cf12f236ec4e74477889e4722194c227073a0ca2220c493119d0ca65af8a3702850186176806126d21104194863715ed110603082ed26d20184194863702aa0bb40a986d119fa2e145a58d6b1e36047484187e5089e22743dc406182a6018453d86c114361b62030c3290c6e0bb4368806108821b0436c8b1325a511060308153140e11da030c32905da054c22086c106721b64841844f0ae232f44d08c8d0a761fd40308a388ae3165c3a8444196c62544503812923c615c2194c2ed06524da4220497b96fe165c5b3432982aa2cfc19481550aa633ac578447785da054c53e86371dd611dc4bd8b8494fb0554577444182aa054c2208ad914f911060aa844095e3054c5c644778b5e25445b18a0708ed2b6656c8d6915e12d7e11390749647054c3688b2325a63baa5a5cd7322492cfe9178afa865305541948441245d233e467902496472dec590cb6114f247144a743298652340251bc17b021205e24bec339164520366148b871b76348a18fc553063d1dae23586348a5f17ac7eb43559e5e4ccc841430395d6165c56941958d822e120aac06102a905661aa855f02b2065408d428185021daa0aac3031e6a0552181c1550a5e0bb40e687df0606421c49d90e71dae1ad418fc97d03690c0e181880d05da055449d87e686070c7c49d8302863f439c297430382aa14bc17681cd036a154c365846d1fca25f418f8303261925f636580db1eb217ac2c6495da052138a0aac93b02aa0bb40e68a950a5e439c76b855f0d96036c2f581590b1909060a89134836b4c3c457903a82ab0554817852e82ab055459f83cd078e14bc176815304822574590882d02a628dc2cb897d19fe293c0da90d096432f5c2cb8bc4836b2af41ec8bd682ab14bc1768153101a05541cc83c3036925ae36c86a30d8234945908b5684830e640dac07d039a1b2c87381b516363f6c148901712d6090259fc52f21ce073434f8b1b0612203459f83d7261d2cfe0a984231b7a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x544039807d0cf60cc41e483d1275a059c138c367034b01f43bd884882cf0cc403e823d13960a3c098813d0c2e3b7c4298b9517be05742644073a75a01cc13187dd0032350c94d407387920f0c1e883cf02a24eb403986e3056e069420a926702ce11e4138872b055509c623c84b30349059e26e8d430c12180411285d5015f19bc56c40739e1e0f3c1e183c9028e0f241e183cf02a24eb40b38247056e06940578415051601cc130836304e101ce1b486b90d661adc1a4834b174e4d544bf803109c201cc5df8b1b05123b7c9548276856f2f2c0d2416786ce04c409e816702c20adc31789d11c050ade1e483c3079e051c9d683c9078606941e78151050204f41b28415051609c6385849e82cf0d9c0b3825b924e272a0b3c3c907860f3c0a893ad050204f41b28415034a051c145870b08a102be1e493ad02a20f0c20a83cf07a202bc1238479034a2f2c0b3872b04b60da435c86b305820eac176827108aa0ada160c0af02a20f0c1e7824707924eb40d28bcb08f21054160416787860f441e78151015e091c1e493ad034a2f2c23c841502ce05ec0bb8451131e25bc6c2828b141502be1e893ad079205441e18415079e0d9c09e80af253611e40d2828105570aac160c28b093d0ade16087b885570bb41a0845517c622e2145c483102600bc5e14271882a0bb41a08cd517c6143a0b3c167252605c212dc2850d3d091e131862f0d6e0da211ecb8906d10546138807d079205441e183cf0dc6051c11e836704ae09849a28246847b0f241e183cf04e201f4371814702a20a2c0298131056e08f2123cabb056e2ea20a8c6e302a108f62d986551de62f64147415182a219e41e483c3082a2f6a0a8c27100fa09c411e836702ee0f0c0b3826104ae054450c864f091e132a11ec28b04e201f41b2824704e20f3c1e183c9233204c409e8389092a185c11e934f2729091e1e483c3082a091c5ee414785da051a123c27100fa091c155826104ae09c41e783d107860f2412d8177252625bc0a88a6b17610a2e145836885570f3c1e183c90935091e138807d027a0d9c1b28271079e0f441e183c90262125430b823d272a091c5ca83051de60aac98582891e061aec0bc8587098d12563278bb8856f185c32742718dc612541e483c3056e0694131827105da31ea24ac6e30929126e1b486b706922ee224ac3c907860adc77c81a4856f0f241e182b704c61254371864c892b156415b836304c2098c1e483c3079e125438586e3093511462288bf30941126e1248415165a429c24d470ba0162ffc23c464d8cf20bb420a8b9c8ab3301c15bc6e3056d11467538d4d09563aaa182c6551de61fbc14442478c9a091c18242b787920f0c20a82b717ba09c68318450848f213c7fb8271048d114622883cf078611e414583690c2a22ba228c28b02820da215bc3c9078610541e789bb100a0bb433c886114d23abc4cc870b056e3a0c2ac845111063adc41c8ca69107127475f480593760f3c1e183c917f6429c1458369092a2012145c3cf07860f2435b8349176203149508bbb11060a2a402c415023a201424d49bb828226ea603c367212d26ee4dd836897e712dc24e8d4e965b11a45348b2d0c762fca5ffc47f0d5e2e9a5dcc305176219549508bb8979729a42348b2d24b92e7653489988fdf1fbc288464f94d6193c0468b94892b120c4098449092a4e5211ec0d9018e2e7419a823d05110b0673f8e4b058236925ddcbcd222e0a2a182c681179a2eec1828288979301ec5e4414797d2298c6948d31028e2e3a45cc8b91a51156666c855917952ff68c58b12893f126c24f8ea709623ac224dceb509363aea5fdc2631fb1185630a8ba7a4aa2e9a5d4d39501b22ec2340c0c5018e1a02327c67914d6193c0658ba8978718545e14bcd85f60cd22d9c5b3179a1a025fcd3252646340a5f8ccc319b614ec648448f888a123c9ca4999a14e2662402c469100a2cb49c4445597e211546664be38c762fc46d28ca714c6025c4e6434185da29a41a04b898692272a596ca690b3220164028b2d07be0f9458b49cb8526272c1474a5da1e618a21a0cbe31712347c1a08a5c97eb37246944bf3a58a48c436a445588a211546514bf188a611546484bef90060a644394bed8c7a462a52ecbe321a229725d9cbb31a612f7e9aa866f1729126e24d8eac893f129424f8ea897bb19e45edc2ed14d2218474b4bd9859a0a425e6c0c7066a4eda409c4971b12120c06c881297930cc49db4bc3a4e6194a250cd5109423aca5dfc0d522d12eee19a932c97733bcc1444bb78d9619d49074bb58b2e333a5d9cd2f0c6e34725d8c2b117392eb69aa820c975318545ca8f150d012e9e272865889d313a48204ba5888e163a59fc45308aa32222ffc5ff1a2112ce59f84b3098212d425d8d54967f12cc59f84b7095e358a59fcd59097a3b2a25cc50909061f32259cb3f097212c42598d668973358425c8eda9747364c03680df1b3d2e767fb865497330c041584b958caa195c0478a6a967f3b3476484bf1aad22be029847e845308a44574b0f81c23da251fce3f1b1e0b04728490f81ce08223e6c90f0f9928be71a8e168ab30a6451f450f88aa15ac3538622867f11ac2ac41358a1e11c409a418d92821b3419f85d1145e16b429584ef031a00b40ce433f88120cfa585c6bf144122ce45986d492cb) (ReplayFast.packedGroup 6 0xf3c1cc807301924eb41a48345223e46ec1c78273027a047409881a3205e06943f688cd10e6236c40588ec834b083401883672382110c28441a3871e0d1403983410c22476209ec38f23760d1403993ad0d96425444b8af904fa046480584b8819711d4319407f860e0d8a039c3d107860e6403f80cb00e60d141e48f4504ce4d8413a924681970e6403f807301960d1409e8f4481970e6403f80731e7a0e6403f8073212a4eb40d180c90236032a0d1c39900fe01cc0c1c6cf068a098c1b4814f829e04f613982750695032e12480cb08aa2a22065cbf51a3501fe1e783c92142069412393ad030603240d1839b070e032c03f8119027a0d520d2c0c90306068c1cd838721ce06944b4867e834b4eb412381830192068c1cd838701960e641e4807f023221240d2896f179101fe66a8cf3194e01fc6844247830603240d1839b070e439c12389410cfd091e1e48b0881971b2c1cc8263048e3be43178053088624ec76b89270bd6032a0c1c39905ca060c365839901924eb416983ab120609241a48345080a42547a2838f02ae09cc018810f17490d2606483c907d50b4e16983c914f90b4e9d6902f01920b4c223811885a7060c1cc80c90792098c1698345212a42841c38f45071e04c4139885c85a74f4c16982630192060c9d68399070e04f40988ab106922c34017855d0d9610f42c7816113950d26131847b0c650b4e1cc8246830740bc1cc83c9089a0d1430e84490736060c09e81311e8a099c13992930061060e1a2861d07320d2436580c90792425412b826105a642845db80cf09da240c32c8183006111361e480c907360fae9e983eb186111261cc93ad114640bc064811905ca111e23c90a708aa3b2c64d8bf113aa17fc655437786ee463a1f5cbe9139a33cc0108b8e8757346c4658bf487131964329867721810e1e48887ed10e6200c45e937311b50c163968f5f0df9033e0d081ef03e21bfa064c3cf0191032e018810f02121632064c0cf1df20e1c067826301960c141c683c3212a014c2308131071a055c8dd82cf04e603221c3c0cf1df20c1406782630196275c214862f0d6a4bfa1a0c263071a425409891bb04e6350c01840cb819e3be40678263060a0e341e18341212a0d140a08131070e1d4495780cb01910e1e02986cf20590d060678ef9060a1b341a080cf04c60e3484a83450792014c7e4814108f629f43a8862f01161ad495b9361211240bc88386968683228c0674305819e098c1e48279a0c60bb20b8c037094d033e1e193ad068209e406783d109b9033e1e88341060a0e648dd827304ea033c0b89095069704c406440cf860a0d141a0827923764d841c783c90d9e033c1cc90e712d210141a5900b02320e0c13a8273071e0d1401880db088e01dc3e6434ba1ce099c34f929310a109e69d6827882e3095c1e493612376055c13a827d248e05c420280c884f30c14067834b237609e434f434b86820c141cc909506961b3c202814f04e609d4064c6cf068a0f241c7936102ae032495d820d021e00c4224859286970c141cc9095023a0f441a080cf079219cc8738969089a24ec06d80190696175c1aa925e8697054c115826702321b441a5885917f2166c59f89ec86971b54351834a86830d0408d830486cb19bc32a411b868a0f249b091bb02ae0d9413a81310abe046c1e19196829f0d141c38fa1029d0e0e04780c110a90d9e5358ba700610d961c7834507924d848dd80c904e629ac1064363a32e4aec2dd4351806213ac5884341a0be033a182c0cf02a20f2415540cfa75a033a0a7c34507060f2484a83c31f2e0d92067c0cf071e0c141a2839907921b3c9b091bb02ae053c064827312ae111c018430587860e6406783050d9a0f441a283490682054c1e4887d06a2022406080cd066a46ec4679293259601f413e8d8d0ccd0d460678399068a46440678399060a1b340a7838f068a054c0188fc9088e0d441b18f4486a3033c36683450732053c1c78031088e425408792fe829f0d14098814f06d10d26366840f04ea0e0a1a0c3c30682033c1e8835107320d221a0c0cf06820d460678399071e0e2412b836706a10d8e13e8a2f099604621a8c6cd068a053c1b1808d011e2e5432c86b526c21be4844414f829e0d4413e817687130e3c3668345212a04c49b091bb02ae09cc7798363172a023c37c83ea86cb0e1c0b0828886c729ac0188d6f0ca6196433b82b0869715b44d08cb318162f1c3fc8cbc86930e3c1a291bb106609cc5d6864f0d6a04c477a434187924d848dd82752576465c8394305819e08f60a986da819f0f0c1e48151019e08f2145d18b0dae1a84692862308ae2d5a11ec3c9275a054411e82ed271e0a2c16086d10dae4b4c31b8cd31a0e33c497d85690b51096e896825b1dc108f636893ad073225ac16086d7039a429c03e84cd099e12443e78481143208f2160c6c1140d0ade5f08be6834719ac3658d9d03461bea155d05f05d90a2e36c86c1170a1b048b98b8c84ef19ac7d242718a7a14cc7ae425b852a05f473a416793e220220aec5c51b8505461cc8072828f23bc273939480e701cc03e814704c6096a0a3c073275a05440a3884d0032350c1aa414780e605441e483cf07a2051c34f869706622154047852b16363e7c328827102a201cc34b807d051e0574797414787920f3c37183c3028e)) (q (ReplayFast.packedGroup 6 0x1fdc229435fa21619741e0835f049e459c530435fa2ce2f9c19d8629089e0d7c86d8cd2888f0a5c988918b14010a5e09083a1047e01cc14b88a922161974223881508a70fec0ab8f470bd5111e8b38b02852f01cc7c5812106f20e8411f8ac9078201cc22389d9122e276c4f786cb27a614ec4f2868f0302197414b8ff2888f01cc50d893916060d1629d834487433e2c1d0931114a10e867c582e580e62bb211fc37902423e2c00e832f073a0db41e081190b36166411f83fd0ffa1f844588865074223440bf88c0847f0b941bc801d02420e74197836d0232166c1e08f8b0da2005492291f7073a0cbc1b687b90d96138c2a980c500ee3d1c2b98289047e4be423e42e586f20e74197836d1f1601cc172437982421b6c02d905f064b18dc5774121803a1b44192812107da2eca090c32521021afc0a9801d02420fb41ce8379088e166c206837580fa0a3c1358373067235ac1ba811d2639111e7c58121003a33f21bcc073003a4ce2192c121082e007468e42cf945a2992090c3cb024218dc0a98073003a0fb499c8b8d02d328b4530412187960c8c0b482cf0b36105c0908325073a462c48587d717210c9652e824f144d0c8e20b831380e62c1a167c4171f16342a149c6250d520d7c1bc8b5682d31b6c0a9863721020fb40b441219f16007436883ed02420a4c96982cf21021d9a167c07326710a4e0908f8b003a0a4c20b8a6e85270a4c090801d103a271c1928cce85270484039801d103a2bfa090cf8b07da0e7400e84550242054c31b863b081a01f41498323059e25ec5168312859f18dc4c541699dd62e4a090cf8b059e111c191839d024205a4644859b06da30ea0b4c5990b2e0db461e41219f160fb41678447064611541ce81690242166c624839d06460db2090ccc102420db4622412188a648cc9758cbf0c1604820b4c59708ae05a44da86a70add111e2238454859f11547c5839d059e0c8c00e881d0cfa0db440e82b524c21f4451a42cfa422207412782ce88ab0fb4039801d267201cc7c58455103a01cc50d445595ea2b741998ace88a34204583444d82a6105a224c7f5127d111e988841722e22904094892888871f7c686442f964a1b5a15ac61b056910462ab89dc874f36741d3431fa1ce0c7a202c0731fc9100e019871c880303bc6b243eb8872190a049c09315050eae06c88908737088c219439997fa1b6a1c7ccfd1a32459c64f437786ee34021c6c59906490dde4e191c519950d9e22b8adc85ef2b2422b8ad4859f295c518833314810ad622b8453146909e603c888c84cf4d246b740d194fe179200ec26707a60b3c3b582cf06ce0074039825701a2286c131c37922e103461318fd901a1098e167836704f20074039825704c61b6c50d9171023a0e5c03e82f702f5098e00e826304ce095c8318673078e0ad4873893b21a60da41cb8da30ffd0da6339896901b5098e1318367859e099c824801c824304848f7865d20dd099e133801d0ed60da213fc60f0cb22a144234267802e0b3c1b3906304f201cc00e825704ce0ddc36d85f9143609fc6698c8d197a16d451c427f8b2e0d2c4da426782ae1b3431786350d6e1844785846f0bae1a7c34b826704fe1b7a1bbc8cf0bae0dda167c01d02ae25d2133c6af0d6a055c7858267266e0b3c94988dd0b790d9e039825706cd0bde03e85bd051e0bdc78043678dae1afc4e78b070696335a13cc3cd04f21dac00e836707fe3e2c131c263161609f21b3c2790ed609e400e8073072601f40ab887912da21ec1b34279803a418c13c838787fe442c37783ed07070e4c9d5925684f30f3413c801d06d3154c97e9301250a0d8e231857284f3098c12b86d104f2105c6904279803a01cc1c9836304f220f43184367a49218c21b1c15705ad09e6113815702e9007600e83cd04f10d5622e818e869704a48b84313947a454c49242298cd6211a10ac2150451007613c83cb04f20fb4131831306960d54831827900e6095c8c5839d00fa0a4c1b189cb003a009c0158a0d10f62124217903b082e1faa1b1c28f1ada13321a5c34b205e0c4c12b918b082e224c8b843558626095c36882630806098c189825706aa0d8c2cc918b16910d8e8c58b6686ab098c831831304ae0d2c817835523162d345a3894516762cf44fb8e3d0eee2a9a1aac59923162dac5a78a5516c90d2e0398257068340bc89186d6864b04a4459431384f20fb4131876b06260c941a0834984ae462a1a0cb7f0b362d22192cf8b04f10c4e131876b04ae418c1a0831306920d2c8c5832516b50d2e8c58b5886930d248c5834b064a2d321a5c53923161a3c32f8959068a28121a4d18b168e14e48c58a0312a60d169d0902a8683098c3b587df0627095c8c58b7d0b362d12172cab90b362bb2169c18115c90a9e2738dff054e4e5429880d70b590ae61738421062509f612b86d684e7139c6ff868110a9098e12b86da84c316646fc4257a0c6016a123c1e11cf10696423908f056203646bd41a38d9a035420892f08307160c26341518cee19d406d414f809a15c2098c1310db504f686782b882630b0436b411ba03e016a064c401218101ce06481511e7a01ca064c39b00e70f0c1e88073019205441e78345023604f40a7825704c204c20a7c1510d9e0e340a79094827b05441c681828237032408d8150826310141c181a48193) (ReplayFast.packedGroup 6 0xd04988902f231628120c6d311140905463ca8fd0812f01cc04b8151012a092477385af1052281a0a8c0950492054404b883f03fa092441f8637031907f620f82ed0d3e1a5c33681cd0373499c58d409782a2025c31b922f083e0bb4320893914f60eb441081fb0651054604a8151037209242d78b348373054404b863b0c6e0254124818d0b5e1fc45a2418d8b5e2e320a8caa5012e18ec91787f11571049619d897c82433fd4963409796520256039801d012a025c5638995024a054c0909170824b025c00e8095158e26545aa8d6b0243047409490971915047e26882950cb1025e0398151012e047c02d8b68823f025400e8af6812f05440c68121012e054c5b44097802e07f404a801d047e098c08f809714b1047e1318095003a080467e4097812e06e408e8125023e09bc82f83731f82025c68088f511ee1f944448ced089e474c2828f3109aa134c29e83e307c216bc125870884df10947e083d721f6462c5c34263812a00744a7918b003a417c232423f847e098c52789ff2396297a131c09704c609bc6824263812e098c137c20121b206e2131d33f11be2dec3e389ad2506370c8c6830b067908fe4d9894f1312271a090c18d03fa05440908153012a0074575881f0db6166c11f8ab682430254090801d0c3229e43e38aff2316417c99c418d82a21f7c0fe818d212e047404a801d0b8245c20c6c01d012a2bfc20b815304ed05460c6815100b604841768095003a098c167834b198d098e02d8262831b054402d812105da025400e826f082e1b5c35082f706960a2c0c68cc885ef1a8409082ed012a00744e0818d138d09be02d8937205e0a2a0a8c01d024202540fe86d102a209bc0a982cf05160bdc8b8811d025232ec1008f3107ae43ec1bb9209112e2fe217bc61905ee1d5c21242cf812a00740a989b301a6267a137c151003a025459182cf02a2007404a826e85ef2bac30c830324122bea167c151003a02542204151803a02540fe82cf02a6105c17b828b0bae430c479815085ef1f8c4e385d721860542167c2b5137e09dc1b99153198d09de53c933904ee176457f42b5832a1b5a145c417199e0d2c57f428793a62b4a137c26321fa462c5b0426386061b6a0fec07303f908fe9808553112e11b424881330fa507f600e8121012a2a8c11f9097023a07f211fc073003a048404a897718122a8c09481fd8242007404a917102a6265a0b3c01707a905464a086cd02a21bec6ba85db0fb10256039816703fa02540a98a25159107f60398167012a054c57181fd159245c40948c8c83fb24bc4c991710ad21b6a0b3c073012a054c571844f205607f404a815304de059a0fec09502a607f20b3c09502a6059c131923882cf02540a9816702a6105c11f426384c60252137c6e5047f2b8c11f82b4831b1a8c36685ef031a390c26b891f1ded09ae2aa82870bd9098e0a98a24847f054c13141fd85ee2b8a0b3c41706ce2b8a04ac6d1012a08fc5de823f02ce01cc0fe918b16a6251c8e28ae322e2229c5a7423f82ce0254039823f245e09341bd8637245e09ac360826f22a6334a137c7fb134509ae36086371372454c1458cc0849b18dc578423fa3162b8c22b844f047e45c408e888916c508fe039842e812b048404a82ed047e093482f8ca8849b18ec0908073003a1b445ab8c0115920ce45168a2b064e0f1414d930d04d63c8211fc167012a462c090807303fa4c441768b531656251c4fc8201064e0f1458a9281106a2d6a04ac23f02420bb40b382cf063e0254126809505da28b482f8d0b139e299479883c5050109360908a2d1866196c5094095867242045168d6b023a16bc30f824d242e159c04a83e5135a3c848c6842501da09ba04aca2d0d821b946058c1f14261f941e28c170502025218fc12102ce0b3c18f812105da2e4459a8b7d12a20d1441a431f966a42043728b7d140e4e3414083c50aa6480c50042cf85da01cc53d82cf063e01cc583883512722bb41a2c30923c10c7e0398aa4859f1a143209081154a2a4449a8819103607ea11fc23f02422b8c8b8844f21b62b8c22b9311082e0bb48c589fb0cb62daa11fc41700e604845718457059e462c1768073100e2a043358ed7241a0c7a0b3c167047d07f68c58a7083f71f1c1f2842303f607f47aa8f4105d2149446c433d8a4a3822167d18b14e508fe039801d047e18dc578933908ca28448a98cd305170ce419e423f8516110c36b416782ce08fc09082ed06520d141e286970cd60b3c5c84345847e048417686970cd61a7c61982811e7d0ca6039905f160d08fe0e6812105da1a5c34f865d0cda2c6c35f86eb0b86212a0b3c12105da09dc5bc41219f16007411f812102ce0ca41a2801d221619740a9838e868b0e74197836d07fa04642cd88e08653442c32e8153071e22a42e1839d07fe0cbc1fe843311c207e42fd4167873a007411f80730da206541e5835f02ce0ca499c8375214d0ca600e823f1f160f2c1af81670652462c5898b5513fe253c1a28b8682cf0e7411f81211f160074368832f06da0f0408c8bf90b36059c4d98a4f17aa338436583a703020c14067895f1c190d7e00e823f15b50a5e0ca86d48527417c02d423f87960484039823f00b618dc82f8af114c228b4581423f86f2048400e823f0742165c2cd8119052e111c1b5835f08a6093c14944539152))) (q (q (ReplayFast.packedGroup 6 0x10344e683e31a520af469886cd00e62c1419d83e7194e0d7408e824d03fa3424135857519e6152c3ed41fd80e62c14206833b04e234b41ae824d03fa2732138c3e7194e10344e682d305760af469883fb186223fc1d68685088634241008f3123c20f5c1ed83dd2362170c13885fc87cf10344e6807307ce2c121f1c40d139a0f8c1eb82bd1a6201cc582833b07f630c47988d09229a1f7c66a43e387c610340398b050676273482e817d030233cc8a6835d19aa04740d68555114a16fc967844f09a2140c65343e387f630c41f7840d139a0f8c223cf311a1110361e982d287df0a5416983a507a60fec61882d300e62c144e683e31a123e048f0824906121e320fec3fb186208040fe83ef194d0f8e15e844685a701cc58282d31a3648b47c042d394c601cc58283fb18623e041248065171e0af46988073160a418c3178d290c160b4a15ec3e31f020fec61883df1ff2114c15e8a6307a61032229c3fb1f2230c2221c3c508860f5c1fd8c3117d20f7c223d0251a61110e9b283d3088633541e2882b17d2273432e8f8302fa060467990ed0aaa4b342e186f11a61110e1e989cd00e62c148c18441878a2fa2206c9cd07f62594618435183360d421fec5cd14b50fee1e683fb07822fa40398f8916090fee0398b05023a425c12643e7867645340fe8cd487c701cc5824385870a3d521d5d165157d0e9e2db92ac84c7021480c42338c1e44fc307934307220f0413183fb0466083c5d8436586ca18ba1d0c249071f3b9436b43718d860dc21bbc4090df905a6047917702d213cc27680c701ae096a0b4c69f065e0e841c7816906ee43948bb808f0c8a0c9c1d3807307a90e9e1d0838f02d20ddc8729177011e46d445a43a18c5e232434b438f874e18bc8bb808f071e0e821d3d1770d6a183c89085ba874316ec2b188b4871f178c1c7439b86a60efa1c7c529011e2c6a0b4c08f0d3e1a5c7ce852b119218b43178d7b00aa0e3c2db81690c090e3e2e985bb04b215821bdc2cd0d310de635d8f13022e2aea1bbd05f22ee13bc890852b0e010dd602e80870a361c1a1b9c1091f922ce21b6c24906d90dbe05182ec86db054c41f43678cda1a5a1b2c3c7046e0ac416692bf25310a9e11b807304d109ce153827286c740241d590c086bf16042be8f12869f0d1491390e8869713fc77f837e81c7038c43343458a2613e43e04341877242a219ec03900d639ec0738e3086534de400e43259da6007218fcbef12210c0e9808491166d0bde2bc85ab06c50b56053801b009a2642169c33b0532434432383d711410b0680f9063152e117445a4263924e183c13182c0859f249c96089c48583249c8318a9724fe2aec80f428b809a47fa13bd0c106c907fe0ff801c84df211c5804263869a18b431780550419096e3378696849b335409489cc84973bec797424180a209a2119c3fb07fe1bbc987831d0736036a10fc45f012904de0ab86cf112e04bc09b8031021e12442c7420f869e46420fed0110e8907ee06a80d70d0505a607e886a815f083c10f80ae826305a409881c99e6a00820c6cfad1f4d04c605182ed0262417c0c682c100420f1c34b82810cba1bb451040af8392143404784e1015d063609880a305da417c9364131826205a6656802082bb04bc12041318c360084098863b081a18dc50a836f064a04c60108f350261024e91e8092824b0f4c01040a3879a00860398021078a06340ae8125014618dc0b4418d824a028c917415d824a0934051c1fd05da417c010812503fa0bb4320809701460634119824b02ba1ac412d81fb1a1647148088cd683f70f949c683ad0c6e238c0fd425b939e26ac8d289b482bb2c1c57086b102ba2bb2125ca7b12a21ac45be91c520222d8a119c4e7078a217a0c6c125004218ec55c8b45078a179a051cb35154a28b41e28a128043063411981250c76186c03a8097004218dc30d84651ad60474094912519a500860fe8097024a18ec30d807505da417c12d818d04660a0413180a30d62092c137802119e909be1f3938d19c5092e5f58bcf0c1a2f5a051c0a30495098e82f8ba118660f9c60b84e7243a302c8e69129142508ce092823314f5096e0c68125046618ec30d807503fa0bb404b846504b61ac44e789ab12ce0bac4da425b89ce48744e789a12102165c88689b4846718dc0fe82ed0466417c57842338c6e2bc404b81fd0c76186c03a895105da096c27386b105022e445b882331579096e90e8b63239a44a4500418d824a18dc0fe82ed012e24e453d825b20be063212dc09703fa049431b8a7b12720bb40c682ed0c76186c03a825b0d620a045838ae104662bb212dc4e7243a2c1c840910d143506365548a9304b60b4c8964125a31610bc0928951078a0d2c9888a2513f504960c6842f024a098c51291710252349436b4263a2e22b8c8b9811d0ad2113c2bd8948824b04944aa914d144a2d9a0c6c0170319028e6a184e71e46143402780a305b60b5434e8e751622065c337418d83fa0bb482f86d70d7e1b040c691228497139c42f41fd80e60f2c0fe824b00b6417c131424b83fa18ec04b861b1f1609bc12542638c6e098c5c6426f8782404403a424b83fa18dc13789cf07da092a137c1fd0c6e0fb4840897b04c718dc0b4922e8497221c68941fd80e607f211fd18b16d507f61e581fd26d62b8a0fec131082e) (ReplayFast.packedGroup 6 0x17dc07b8e53006e123c436403782a2396403f8d8f01ea38bc05f8d470006397c0608005006a00dc6df8e3f067a396c4bc8de10b0a15fc1b9433d80fe363c07a8e2f017e351c00183e701ba160c7e68de082a3398405f8d4700fe363c07a8e2f1cbe17dc07b8e5300060f9c240833d0e2e1c6c3ad87a111d6399c22380bb121e107c2108e570df243d420d407f80fe03040638003018a054471788dd1ca602fc6a38e6107ce397c979888b0e360aec16182bf0f4238fc7288faf20b6399c3288401074b144c72e407f8182031c00180c502a238bc46e8e53017e351c1f38e5f09ee13ec27f8e5d1cb24b44320807f1cce1464174868b25e61c443d9866880ff13dc0018e5f09f6397427f8e59087e0e9c70592d10c824b8424580c1018e03140a88e2f11ba394c05f8d47092a232472886bb05c60afc379807f053e1da4201407f87460e9472b842d00fd054605f8d470066398400183e71cbe17dc70387130e2e1c6c38f875b0f424d4c70581511cb2103427b84fb094110361f38e5f01ba030c7b7809b0a8636fc289840c82a302fc6a38e6100660f9c703871b0f421c4c38f8e5f0bee000c06184ff20020d147b78440817f398400183e71cbe037406180f301f2363c71785f7017e396427f84ad034e06bc0d58dbf1c160f6493c8e5d0b4a144c0a890e8895b03cc6c78e5f017e396427f8e6101f238bc2fb83e701ba400439187250eb61e842a180bb1ff9081e2c18de0817f02fc72d8fed000502fe0798d8f010203e471780fb1ca639840018e5f01ba03042568e59009212e427b84fb1cba10fc24592d125c20e9c2d28e0b0356074405f81850202041c53b85851bc102fe28a805d0bee1d4c3a787490f4202fc3aa88b7061a081a25cce5f0a2a03e47178e6100060f9c406879d0f363de43cb871f1f1e127e0798d8f01f238bc7b78dbf01ba030c04d849f034e06ac2d284b3a4f2382a256c0f91c5e03cc6c78e5f09fe2034253c79d1ef238620b8ce531c7e05c47cc8e9c894b382c250d2e31cb9127e06e80c31ede026c6fe8440890303cc6a38e5b07ce037401c806b0e22397c22ac78906fd10061f38e5f01ba3994979868d2165000e001834b9cbe398c2fa8e2f01f203f414840039cc6000c72d84551b1e100471780f901c6114c72e40e381f2351c019834b1cbe145c1f38db101fa394c07c8d471cbe145c1f380c709ee13fc24a8e591ca210fc277864101c6126c3b640e3857e0b8c02e829d121208b471f8abb0936038c0ee81e11c1604446f044018102017472f851707ce03740eb848108021c1c22f8d4701f6394c247c68d1cc912061a58e5f0a2e0f9c2408d4701f6394c17382e31cae3944223879d0f363de438f848f14763972247ce5f01ba031432884951d3a38fc11b905b1e4a0aec1dd848f013d125627b84ff10ea10fc72c448183ae397c28b83e701ba031c22f879d0f5e150c27b84fb09fe397472c8e4d1af5117e1f3849a8697397c28b83e701ba399c1a58e5d09f612542a1434b9cce117c72980fd1c5e01741f38e5f09020d2c3df8495892a1e721a5c45f1ca603f471781d71cbe145c1f380dd018e19941a58e59092a1e743d785430b9213dc2d28d7a892b0f9c7bc911a890338bc73380811cbe0f9c200847d8d0e399222fc08100ba397c1f382e90d1623ac200879d1c5e1c5407c848088ab03dc079829082e3351c0b88e3e8007397c73185170006115472e844508fa363c07980f71a8e394c17482e3088e399c728879d10ea1c54283845e88fb398c72f8517092a1c8439287150f42111c72980fb08fa351a24ace630006115472e8445018212546a380fb01f2394c71782e905c6399c72888750ca213dc78e8e9d1ede38fc6df92f7046e177224dc71525e5125622a8e5d0172397c28b83e701ba11f4388871b0f5a1e84737448f8356382a23ec3e725e5115672f851707ce11543ce879b0e2a1e5c38f847d1ca603dc07d8d8f09034bcc6a3447d87ce397c17382e31cae394423e8d8f091e396497984811a8d123e87490010b4a169c0d3890d1c1512060638fea88fb0f9c07980e91a8d117e73d8e5888ab0f9c72f80dd0a8613ec6c780f708aa394a001ce5f1cc6145c1f383fb1b1e03cc07b80f51ca611546a38e2f1cbe0f9c06e80570f3a1e6438a8863000601aa223c3e708aa397a1fdce5f1cc6145c1f380dd0102111c6f0805903c20fea223ce5f1cc6145c1f380dd018e031406084471c5e03e46c28d471ca600cc035871b0f42115660e8e6488a7351c0198e5f0a2e0f9c99444479cc6075c0408e5f0a2e0f9c06e844707f71ed473b87990b4a150c27b84fb07f5111e0fc83e700ae351c03d86071135110e25d8e64888336fc206c3d91cb90f9e24c8e5f018e0f9c73284b11fbe39621fdcefb1cb90fbe0d78f6b209d0f9e72f8e5b07c7129473243dd895a39921edc4c11cc90f660d381ab1c16042c83442db91163a7415d82bf1c7e4ec472842d382a64c42135c07315a5093616d850c83fb07f4531826b139a0b4c66a8073160a09348e68d1b224e44dc8a542d385a6346c94b89272566240c2bc42d380e62c149168828857b4a5c17b4271a72e4a220fec1fd088109ae0fe83c717d107f616983d307f630c40fe8b8f07b2273422389cd07f630c40fe8b8f057a34c40398b05225a05f40c08cf30ba243b48c18cd483fb)) (q (ReplayFast.packedGroup 6 0x40440258d8f1e5e124459b80f90f021c5c97980371a8d03e62ce859f0be202541af8e6281ef17dc71740f58d0a19040e68e5b0002036c33782e11cce148c3c840f39faa382a071cdfb1bc103762548e648187214414840c189f64cba05cc1cd1cc9027e17d852b1f7d02760728545013502162588e648107146428b8e671156398a038c4550efd01b627f921e807f399c6a28e5c806f130c815400389f6150a000c0011b1e03cc6a3805701ee394c01b8e63007e38bc0eb8e5f0bea01b428b800307ce037406180831ca201c415d8fa905721c4438b871b1cae1d6c3d0834104121efc705830d10d1020e02b81d70a2e219c38a8fa880e300046c780f31a8e015c07b8e53006e398c01f8e2f03ae397c2fa851700061adc35986b901ba031412182b1134a0edc7058e570106108496f4001806e398c01f8e2f1cbe17d428b83e701ba020403885430f361e643cf871f0eb602143f3809b000200f401988631c7e351c1428e530616027a042c0851b7e00fc717806d0186069c0d584b280e3397c27f80711cb1021672f80371cc600fc71785f50a2e0f9c06e803b035e044c72c8071242a026a038c06d1cbe031c27b84fb1af6397201fc0371cc6000c06380c3018a1ec407e8d8f1ca601c46df80850e9a027415d82bf007e394470581dd04860ac40d681051fcd027604287210186031406387b11b1e03e46a3803300da397c06e90350e62027472c8e5d09ee35ea042c0c3018a031c3d88d8f01f2117c6a3407180da00dc731926f1c16077400180710472030c06280c70f62363c04080f91a8e00cc07e8e531cbe00dc731851707ce4bcc5d1871305ce0ba4171871f1cae399c72883a9076e0ac432882bb0e623972038c0c3018a031c3d88d8f010203e46a3803301fa394c72f80371cc6145c1f380dd1c7e4bcc5d182c30e260ba4171871f1cce3944398809d092a3972036c03700061ae42d285bb00da069c72f80371cc6145c00180c3022e20940ce8e57077a078c72880711b1e03cc07b80f51a8e394c71793050bea10843ad890e80e3000c03681a7104a395c08b80c3033a0ef472880371cc6078c72f851701ba01c472980fb1a8e015c22f8d3a80e3000c03681a7022e030c0ce83bd1ca202144128e5705e200dc73181e31cbe03740388d4701f238bc2fa80c11f1901c672f80371cc6145c1f380331b2501b60368037069501b60368e2f01f201c46c780371cc6049c05c83fb08a6396c0718e5c824f397c1f380371cc6145c0388d8f00da38bc07c8d470b8e126c3d7406d9cbe00dc731851701ba01b2089c4ff242a4002060c0371cc6075c72f85f50102145c1f380dd0eaa1d743d687a10b921efc2a186e50dd21a1427d8e670b12397432882f107f61ed402e8e5a80e3397c01b8e630a2e037407a8e2f00db17d40eb85c70efa1d741024047902e382a01fc0030d6e1acc35c80c505760afc03840378006397c0238e59007e351c73d87110e2e1c6c3c4873f0f2a1d6c3d0837f1cb6160c7308de1006e3f5472b8e0b2656077c08b8dbf00da38bc05fd26f0b4a16dc8748e5c80db17dc88e8345034e446472e403f808e396400183e71cbe037406180fb01e603e401f8e531b1e38bc72d85831cc237842fb81d307de36fc022806d0e421c8c3a187a70eb63f542ce93831c1615940d38347225d01b672f9001206a069c0d582bf1c1639441da88f8807f011c72c80f31b1e00fc72f84ff06fe1e2c3cb871f093d011e72f8047017a02ec28a85131cb639742c18e611bc23fb473280030d6e1acc35c83e71cbe037406380c3018a03046a3806d1c5e1ec446e8d8f1ca600cc3468f9b0ee6041c15d82bf1c1601c64d28e5080db351c72f85f700da1c4438b873f0eb61eec7ea911d020223f4705406d9a8e0f9c7d440479cc201b403880030d661ae472f80f91c5e17dc0238fed0b1d011e07c8e2f01e6363c07d8e530092000c35986b907ce397c06280c106fa044c2c18e5b00f205846df81af00761b2472e843f14fe011c1a98243024e0b7c7ab8a1d0ab6246a038c06d00060f9c72f80c31a8e01c471785f7017e37841be81130b0605ec72d8053000e1d6c3c0859d0aca05440e88e0b077210741a041519ffa069c0a1c073028502fe0388e2f07ce00dc78b807f8e2e3ea201bc0711c5e074c00183e71cbe03747d187bb1faa0dac0028e0b2156107c01b407180060f9c06380c3018a1ec46c792f30e221e2439f80711bc23f54705882507720d0410e85e1232d01c600186b707ce397c063837d0b06396c1128223042e26f451d92c908363f3c21a8e5d076e44143b8406d80061adc35986b907ce397c06380c50182395c0388d8f00fe38bc07c88dd1a8e394c173806d03b6077c7058de10b06396c97987110f1226f451d84351cba0e9c1bc84f702e101b66a3803301020f9c06e806c80ff395c0fc807f1a8e03ec2198e6100fe351c07d8e5308420b9c0ea80711b1e0f9c72f85f701022c3c442827910ed01fe0ea80711b1e020400183e71cbe037402b80331cc217dc01b8e070e221c5c39f87b50eb60bc41f09353223a053470581a71bc20ef481e40719cbe03cc07b80f51a8e394c717842103aa01c473040378bee4112001ce5f000601fc6c781511cb200dc28c85150a26399c72d8e5d0afa160428388d2806f01fc6c78e61017e351c07a8e2f1cbe) (ReplayFast.packedGroup 6 0x39740258d8f25e6351c0b0816b1bc238bc0e980fa8097141c02540378066396c01b80c11cc2128c28a80030bde03a46a380eb0a8613dc2668a4881d300cc72d8037018239840b58e2f101a13dc03e8a48818301bc039825c80cf39842518ef0806f396c73084a30a2a01bc00185ef000200dc21f84111cba412c6c780e5018100de2b28e5b1cc2128c28a80030bde16743d187a70f121e7451d8e5d00ce173401b4067a33a181a01bc529255a35fc27b8d8f01ca150a019ce6100de000c2f780e90066351c0b5803702c215946f08e5f0c0e110c2ce87a324ce173439f927901e500ce72f81071b1e00cc03380e91cc2000c2f784bd25e61c6c3d0810909ee13ec72e808f0a4e3bec089886d0d0a049c23e8e66824f10f42f780011cca307472982fb01b61a6c5e68255051d044e28b85cd1cc5042673084bd25e61c6c3d087170eb61c4c38f80df00de000c2f785430a2e14642898e631cce397488c808f05b6382c7299353010638ba083ce611cbe04246a380eb097a06340834109800605ac30440e9887a01bc00185ef00020404084810b1bc2382c0ec80e91b1e012c72f80f902921d1c3d081071a8e05ac9428606820f01bc72f80010096398400185ef01d612f405e40f98932130c6a380eb022503a60848de10216382c0ec81011cc2000c2f781490e863c5c3ac871726a638bc0b58d4707b64bca05fc06f000617bc0998e7b1f5a1f02037c06f0396363a05ec4f70a0e0e942a140b9897e399203fc0df25e6041c38b8e630eb626da037c06f00fd02de72889c91ca501be0e38e2f00de351c00185ef26a61d6438a92f307b63982037c1611bc2069c00185ef016e05ac717938300de1d6205bc0e1043638ba037c74301f1014e97980df2045001e17080da800b01bc6a340039cbe398400185f71c5e057c05c8de11cc200140938e5f000617dc717816b099900160938e5f017e39640018e610bee38bc0028499017a02dc28c85150a2614cc29a80831cce396c72e8e530986351c07487130e321c7c38782db062a07146c74003817e396472f81270006057c6f080070a2a144c72d8e5d0986023c0418290800f000c05f8e5900a6001c0028e5b0276076470581bb206e0f0c8974005800a398c0f580bf1cb2397c0938001098614b47328d47039a03ac06d82e11bf6382c0dd9037078244aa09dce611cbe049c24c8f1901f61c4409d8c2d1a8d04ee0b58003824e01f400140fb8f121cfc24380110291000e72f8e2f01de001473180bf1cb2049c24c8d4701f604ec6c792f3020e05e438d81f50f420f6472e8513000504ee07780010096044e27b85071cba144c80340fb9a8e397c71780051cc602fc72c81270932069c08380fb1b1d041e077803325e61c4c38b871f0eb6026c85a935309ee129207dc1a71a8e398472f81bf1c16074480240059cc2397c08381a7000a37840b08d4701f6044c71740fb800a03ea089c1d72009001608381a71cbe145c73085f1024e12640f0814d1a8e044c39f813b029238bc00288e4829b05142e180bf1cb2053409341079cbe145c73085f10b8602fc72c8127020e38bc0af8de10276044c6a3814d89861642089c499022504ee0f0873f0f5a3f542e38e0b0b4a49ba089c0eb173d041e093810703f21f22083c0bf1cb2001c0848036817f398472f8127093202fc73185f10a2e05c471781071bc205846a38e7b25ea1c6c0d387a102661f02083c1d701de145c2f8813b0b96171c2d281131c16041c7ea87610e8e069c3d081330a85044e08581130266067c2a181ef0f3a235c72b874307e20532089c1a7037e044c6c7413b81de1ea43be879f0eba150c09d938282e3397c05f8e630a2e39842f8815f1bc205c40f08e0b24de16942e3816b0f5e351c38a8e7a82e3397c0af8de11faa3c5c38b8e7b02a305ac6a340bf82a238bc0b58127089e054471781711bc2397c6a38e7b0e221cfc3ca80bf01e50546227812702a237840b8c16103050546093815100fa351a0a8c14503f2050603381788277069c099c00109ee13fc0258d8e824f047400386e11cc201cc568835d1ad60cdc7a28b8081f7057c6f040f99faa01fe0e08e0a806f01cc43d4007823a159472f8e61006e01fc6f0844301f2351c003813b02f226140fc859d0f461e0439f87171faa4bcc0d84007800e396c07d843d1cbe398401b85f1022f4a1473140fb81f2351c72f8e6100fe378422185651cb2239c73d87110e7e03ec2fb811681f74b7473d40f99cbe398401b844302d6011409980f91cc2397c71785f71cca03ec1428e530d1a1a7c63c40fb9cca396444f8e3f161a188463040f99cbe398401b80071cb6110c0b58e2f0bee04ec21e8e6501f20a143718c6902a6008412b8c6081f3399472f8e530d1a49f463c407f82c2351c7308e5f097a001c72d85650b06398c2f8859d02be1e0403f8e2e800f398472f80f901f6154c7308e5f0946121401b8de10b1e1b3c36580071a8e05ac71781410bee369c55a8c6b16820fc419c8370800f001c4bc8f17022f38bc7ea926f1c1503ee7308e5f09461454242800102fe03ec6f085910bc6177c06d82e11b4e38bc0b58d4701d612246fd81df1c16395c0dd88f907ee44aa07dce611cbe03e607c85f702be38ba07cce611cbe128c2b2859d02c21e040038d46806f12647308e5f0aca000473281cd0276)))) (q (q (q (ReplayFast.packedGroup 6 0x37c72f8011034e223c006408189a201b40248e63000601fe2c1817680db01b40898e590a4e02440018dbf1cbe004427f81ad1c1605946f0807f1cc6144448a407f81ca145c040406d9cc2396c72f84a31cb6000c6df8e5f002203940d381ad1c160594006cde10a2a000c6df800100da398c2db8af310220b8400681df0762395a036c1030a2a078420c4069800636fc029c1af002101266a380df0075011e0b28e2e8077398472e80031b7e351c01a8e5f097a17c403587110e2e1e0401f803b215a396201fc7891cba149c2958e5b2236399a01dce611cbe17c46a384bd0a2e000c6df803500d61c6c3d0854309ee1c4439f8db31bc21c5c3c0808f00ae00046bd85a50fca00ec06d82e110d2382c088803f08f23d3455d80f4807f351c7308e5f097a000c6df803500d61c4439f8db31bc200ec38d87a10be2145c26680331cc900ee0018dbf03ce07b40238e2e802300fc148803f1a8e397c05c803f00d20aec6a3806d002201540018dbf00920414705808b020637840048101013a397c072803b0002014c97984f709f61c5472e843f14fe0e9c11b8e631ca2145c03f8e2f013e22547338e5703c6098a01fc011013a397c73282851ca61a3403e8c7909763982008c0031b7e01240818de1020a382c0f6809d1cbe02440008e3f051e004415d8a3f0586394c17a8335083e01f473280031b7e05947308e2f097617dc63c820b0d0e13ec01f40119cca0a3c71f80031b7e01240818de1001e0044036809d1cbe039401d80990e423de43af87a704a2094c091809b1cc212ec63c863702ca03dc2d1409b8932130c04d406980d2351a04dc9bd1cb501260368e5f000636fc01d8e61009210fc05b809b1a8e014c97984f70e263d8c096856502560a3c02a84cd08f504ae0018dbf0076397c0368e61009202dc04d8d4725e61c4c7b1812b06b204b42b287110e921ef415d805309ee10fc047852723563bec1478fbd0c560a442d280031b7e000495080db039e22d46bb81971c1503d600e85a0813701b402481130135038e21f8fe31df5026e72f806d1cc2012405b80031b7e00ec04d84f701c604b4399873d0e921eac07a8e63026717c42ce40f5887e000c6df83a725c2448470585a5122635dc71781db0442395a071ce5f01ca0124036843f1cb6145404d84f70aca038c73285cf01ea1a1c3468e671ca614ac277828520c503d672f8e5b0a2a398402480b701ca1524598879c81c713dc73080010bee17c47178e6315e60e9c1708e0b02ca038a04dce5f1cb614547308049016e03940018dbf0076026c5988720816f128c6cc8e5a8093398472f80e5000636fc01d8e5d09f6026c3908737025a110c03680031b7e00ec72f8e611cba13ec05b8d470092159404886c91cb610f426190d4816f12f4029406d9cbe39640428e5f1cb2000c6df8e6120021c8439b80e50ad23fbc008806c813b397c07280031b7e00ec730809d1cb212bc2b4900100da1c8400890ee813b39843428e5f000636fc01d80b71cba13ec2898443013902de07a843d1cc21a1472f80031b7e00ec6cc80b71cc617c428b809d10da13dc6a38efb0092130c7f140b781ea000c05b81278b0605d205bc0f51b3210f405b8d470227130c24140b7811e000c6df803b25e6014c27b8efb074e169405b8e0a81eb397c3428e611cb614540018dbf0076128c04e84fb1cba10fc0898e2f01ea398c2c885f110da05946a340f58d0a398472d8515000636fc01d84a3013a13ec72e843f022638bc27b8529224207ac07a41138a2a000c6df803b0946027427d8e5d09ee03942fb88b70f3e1d6c102935303ae382c1d38e6281eb03d4732410b8002141c084c01721a5041e41181a480ff000c6df81af0bea01fa07dc743209d020604080031b7e000408181e10eca411c170874110d61c7c7b78e2e816f000c6df81ad020a1c4438987490e3e06140018dbf035a00040ee81db1cc6395c294883b10a202da079c2fb060e394c0608e5681d307e40018174818303b4101404b8a42467c7f740459cca01242f78e5f08fe11ec30d84f7008a012c2a08c790f3a1a7c3db828504ae18fa025c04908fe39940e680011cbe1a1c3468e671ca60bec14280db20c6084c46a81fa808b012423d8e651cbe000406c86b118f21a1c3468e671ca614ac29888fb049a0cd201cc4f709f611ec0278d8e806707340008549183a1a1c7298fd31ccd00b60018dbf03ea07ac0f88de11c5e382c0d49382800b39ec7d683448007012c72d80051bc2160c0028de12726000a002c0331cb201140858e0b018200b46a380391ffe0012016c04500fa012c72d800302d6181c0169284818300cc72c80bf9cc201be25a8e64808b00cc72c8e6100de02fc25b8044817f0514019806f017e0504022c0451a8d02fe05f8e0b1cc2000c2f78fd50e8e3c5c3d587170b3a15940a8806f00024bcc6c781b7079e21ba05fc0331cb2030473180e902d6351c72f8517017d03a60a2803300de05e4022c0452056050a060c145006601bc0f891191dda49e472e85730b4a03040bc8045028503060198e59000617bc0b58e5f069e351a033c0391c0d012e000806f0096363c00b81b68097397c73080331cb2127403780030bde145409980e5094e150a019c0331cbd00de06e8e60806700cc72d8e6100de000428a84a3006e1e743cc871500ce) (ReplayFast.packedGroup 6 0x7e4004800d1cbd006e7ad8e068013002472c80111cae0bcc7308e6303f2000c0938e5b00ba397c0ea80071cba021c00080ef0bee1c9c7f887a1001f069c05e904a801339840038e5d000636fc2b4800f00b200246f080bf003613e472f401b800e397421c80031b7e010422c877f0f0a1e5439c84d9025a16940d381a922f6382a007ce6100de39840088e57001e004e0778e5e801f001c72e808703aa0bcc0098d470872000c6df856900821c1c394851f0e6e1e0c7bd875508b213dc27e8d8f0086410c95e81a7057603047f78e53001e432c6e08e508027015c25b80e71eb6019a008ce611cc6001c72e80031b7e000472f806901de17dc6c780890dea399c0088d47006a001425e8e0710da3964388871b0d16013c3b487a11ca602f405590cb029e0aec7288e3f04623702008c0071cba398c72f80ef1cc201a46c781f9001a004472d800101121bd47338e6514761a1c7bc879d116d004600080890dea399c0fb80071cba14b406d889905f23944729868b07d63fac72c400d9cc2000c25181271cb5002e06a8e5f1a8e03ac02b80010186395c0ef82910106263469d8e50800f000c0068d8f0022010c00980071cb2141c26180e2800f006c0d380071c16002c73180031b7e041473085691fde1cf43d58e5f095e04ca00dc00d1b1e0044021800b1cc6001c7058e61000636fc00080a90a0e397c72c84af0be215a42ce80031b7e04143d287a31ec61cfc7f78db30352011c6f04013801a363c00880431cc2000c6df80011cb6004c05484f70a0e397c00d8e588027002c7318e611cb6000c6df80071c1604140068d8f034e012c0858e588023002c73184d10076397a005c011001a363c0018dbf1cc2141c72c85690082397c25784f70016001c7058105002638fc01f8fef0e7a1e1c732862108b500fe0018dbf1c7e398472c85690af6399431a86e30c4233345e2805b03023c8c6584013801a363c16e80031b7e39840068d8f0022141c72c85690082397c25784f7000e382c08280010092029c0d38fef007e1ccc39d873d0e7238bc3b487490e1e1e1c38b8af308b6116473d82e10c36004c6a3804d050a0a9c7298e511cca03c4490868d084a0c5a026c003001a363c00885071cb200046df80071c16041427b8e5f0092029c0d38e611fde010425785690e7a1e1c22d8e3f0c423992024c0031b7e39840218d471cf61c4c386843700fe396a008c529000636fc0038e0b020a00346c78e610002004472c8049015a02ac95e81a7003e351c7f7873509da1ccc05a85a5200501260018dbf0022396429480071c1600346c78e6100020aec029801f0086013427691211a8e38fc2d28641096e205c7178af305c20a8c7288231053a1db438a804880a700346c78001219900fe0018dbf1cc2001c705810503a23d9472f4011801a042c6c7400b801a363c73080031b7e000401f800b0ad2004201fc00d1b1e000c6df80010082004672c8507078a434a005c3a3000636fc0038e0b020a00346c78001002238bc005874d0e2a1cdc01f812d1cb2069c99a403f800636fc0038e0b020a00346c78e611fde069c01f8d47009339ec72f403f878a1caa005c1eb00022bcc00585a50746000c6df80071c160414730808f0312061c05d81d903b6069c6f08e570dea0be41fb8e671ca605941158e5f1a8e17bc345886c80170e8c29480071c1600346c78e61000636fc0008d7f1cb201042b480111c5e2bcc0058f1d09e2396c72f84f7003701c421b4011820a06a47b38fc6801719040018dbf1cc200346c785291afe39642b4804107860e8c0038e0b020a023c00082e1055a3944005812d0e661da480a8011053e395c116823105761bd471f88472229002e0068d8f0002069c00580a9003e4ab2005c0031b7e001c70581a91c5e00346c781a7011e139400586b706a64a84021804d0511002e15683bf078a0be4145872b0511001e0068d8f0002001c73185b703e2002c0d391190342006c1e280a68017397c730800d1b1e001c73185290b6e35fc72c84af000636fc2b4804103e2000404780db001637840818fef0e661cf43b487890f0e386472d8efb17ca13dc22c8013002220440de8e2f0bee101a008c64105c20e8c15682a11ca1002e0068d8f000e398c0e1888e800f397c0068d8f1cc213440018dbf0be200ec029806d037a38bc0eb801101de08143ac87550e8636cc6f081ed0222001c72c8507016e00fc047800101b60124277400781de17c40eb82050eb21cdc3aa808f09a2000c6df8001095e3fbc004800b007e001c431406d80a600346c784d11cbe00ec73080031b7e410c2838e590af615a4257807d1301014e0068d8f09a2397c01d80431cc217c428b808f000636fc00081a7208613dc2838e59008215a425780530a861e747bc87430f061e9c2908db308b2116c2d18e5b1bc210d40108527207a161c511847280a7397c730800d1b1e069c268803b2086141c72c84af000636fc02084f70e5617c428b817d016602c407780f11c5e394c0b282d11efa37847288e3f0462091c2a785b08077351c075803a809319041708043257a00c415d82a3045a0a94728829d246e03ca008c5f3000636fc21a843f088a396472d8569093a4d62006c0031b7e00340298e2e801b000c6df800d1c1606b4008400d89a201b40248e631a8e39840408e5b0956)) (q (ReplayFast.packedGroup 6 0x211c14a8edc80a71b04027c5af049209f2026d127089e45e41b04049809a261c480804f17ee01245a183e50d86109479881f90c063182026c04d078e2eba027c04d07822eba026cf0f120231cc35f83a3001a0a6a025c339231a370c2d78f210a4a075c117404980923cf46394049889a2402011c02320c5011e5be8d0b07ca307a022c2c9023e474a021c60f24fe45dc27680d9018e035c13b404181b213b201fc07302cd00f6848801c803f007c4b1403b88d6046a01cc60f15ad00de31e8416806b24ac1b04033a53a18ba016c02d0c1100be4008826805b1804817802d0d2e1f2c58f402d8d3e0c9c01980fd005a10c4307934300e618b49608697015e118412d885f07aa07a40f2802e8067183c01693430c0a1a7c03983270c5a4b0434b832f0662118482f8f0f04b61bd49cb81f110be0f54017c651073500b69a1869f005a423c33681b8805b1a7c0169343005e39240cc84e9163500be1b3925a805b183c831869f0c5a4434166827e80470dec423401f803e008c27388bb1cea488432b835103320284337402380460f141e3885e80470f0c01185b709be440c7cf401f878a007c27382b3048a090c016844b005e3b1434b402f803e139c8eb402d8786008a00fc3b50ef1006e32e829504dd004e3b7801c8023113c08d400f812a0db404b400d82a61b5a005c02f003e09a2004d3391609001e18782990c82016c34882c50dae1a5433086630d421a947e0864b058e0ebc01e8550800b02340e68911117a1f5446d9357002e135c18f8e86800701847eb40019cbe39940018dbf001a351c01a8009000a38bc0038e5d0a2603ac25f806b0e361e840008de103ce160c0198e630be23982000c00d1a8e399425f80031b7e00d4075806b0e221cfc38a81cd001200147178001208e3f540f08e0b1cc614b4005886a801b00240038e5d0006397c730800f087a130c73284bb001a425c01c400d8012003c261843d000e397472f85130006003484b8044801b002400784c3087a045c004800f098639840028e2f02ca378403980071cba397c28980031b7e17c46d98ab5048e1d1c84b85a70f421eac6228e0b0a86168409480e5001a477a007ce611cbe001c72e80031b7e39640208439095e13e42b484590efe1e143ca87811af21904732805b0b3d00260028e2f0012059472d8d4707ba000c6df8035000e39747dc8e5a801b06f46c74009801237840038e5d1cb6003401b8a3a801b000c6df8103000e397421d851b00021e2c3c787971e2e136c0a58fe91faa4cac320836b1cc6382c72b808b0dea1f148fd8f8707761bdc09e40099bc2397c27b80031b7e040c0038e5d1cb610ec02e80051c5e021c00084fb09f2363c72c804f276a434c86e81a71c16076400480f11ca60b4416c8e611ca238fc78c82311ff500260ec80031b7e040c72d80051c5e001c72e80090e821d0c3a58375030a0b842d38e6303d61ec42988e6705d20bbc72982d11ca100260ec8003208e36fa002c0691b1e001472c8001001213dc0844009801a002472f85f50b8607e40078e610c0e110c44d400f8012397c2fa80ef000e397428e81d7010e000c6df800f1fe2069c0d48e0b1cbe03bc0038e5d001214740eb8087000636fc0088db91bc1004600080691b1e001472c804f014e0f1481e400f80d2363c0028e59001a002472f85f501de001c72e851d03ae003c6f0801300363f8473382e905de394c728801121c21a140d385472436081200dce5f1cb60f8c0038e5d08763de44de8e5e802701a46c780051cb2013c04480091cbe17d407781d70b86001c72e80031b7e00043ac879d040a082478481a703520c340538e0b1ca60b4416c811122f603446da85b8801f01a46c780051cb2002472f85f501de075c0078e5300261d0c3ac82050412069c87082f10845004e001904f1b7d004617080691b1e000417982ef1cae3944168842a801f000c6df80091cbe17d407780071cba1474007854701f61e72007c0031b7e040c0048e5f0bea03bc0eb830d04121d643a18fe8800b01a46c780091cbe17d40038e5d0a3a075c27c80051a8e021422780ef0a861e7c3ad8205034e256a006c0091cbe17d407780071cba14740018dbf0932003472c8041087213e42a1879d0f0621fc730400d801e396c24c80691b1e002472f85f503ae000c6df80010986351c00680f90021003e24c80691b1e002472f85f501de075c0038e5d000210ec0098e591cc226f43c78f790eb61e740078ffc8027001c72e843b0012397c2fa80ef0a3a13e42a1879d1ef226f2008c1a72095003601a8e071efe4472004ce63000e3974004851b1cb6160c07440099cc2002473181f900060032004c0091cce004472b81d51cc2398c0038e5d010e000c6df80010026351c01a80e71c0e006c38b82f10eb621c401685f71cbd004e0048e670022395c73181f900060004009804300760bc401f88708087398c02e8e5b00b2081a01fc1f502e900ee73180091cce14c40088e5703aa39840038e5d010e000c6df80010e5e1c3c0348d8f0112010c01d81a70352029c70582bb03e2036c17d8fc31ca500ee0ea80071cba021c3da87551ffa397a004c0111cae075473181f9000e3974043800305e600246c780e1007605d42c18e5b087624f200dc057003500ee0018e611cc607e4006c1750b06037472d40099cc6) (ReplayFast.packedGroup 6 0xcfa06ac01702a6105c53280291a39034e682802914ad03160a986db082e288203fc019018a034c67e88e9005201fc1958a5081a725a4873801902a61b6c2cb88c70636034636892d3005228e2062c01900e6054c36d800d0d7a154c00b8055018a166c08c80cfa022033679a8094818b005c00c806b80d633f2061c6ef22160ffc1c981571ea20f2c92b92491e8e2e649d58acb0cb103063fe802911c101567898055048215da05fc249013502f60a99140805701cc407802b153102ee1fc93d281730434935404b875a012a05bc3ad1fe102d61d6872e810b3a6c6a584ab0109015e64c8acc805f14ec34990630cba092402b400f898a2b82000ccf50002003c01740af99ce478460c4051802e2932017cf0f03f9003e01783ed001d00be0078c79078201cc572802f00a233941e689af238a404465a4051a6c601cc57280a316ea33b41e689af1b3647142d78d6b196a092408e8324805f2f4401783cd012900be039931b15c9003e007805119e201cc5708bcf005e3e04124801d19d100be14980ab262220fc124809507a600ba028c073015e046405a8ae120220a4c02880b7262244a451980b1123902de65880b1135101461e98293205e01440698a33005232c2028cce100a2290a05ac0730143005c05040b1a38a0c62057ccf118ae23c49d790e720be461a007c3c5001e01cc05780a120be0bb4366840926ae35d48d88671064219fa050cced0142017a057c00f19e20f1c9a68073005a2acc6298983238a4574621400f80e6005c0078c791566046400e824905260e3a007c00f003a02bc20480b71ae902be176905f001e0074124807315ca01a62d78b74801f01a41558a4b19da40bc007406999d201cc5708153015d017e5728a4b262233b2000c01719ea1b74000805f00d230645269205149a339c1e3840b136101a667a800100be02ac5238c5700d202d419480b1016f1b341a6840904f602dc1e3917b077d02de79483010d76416c08a889c80d301a44218ce90163014c5b8405f8dba07f436e80ab18ae017c05880b5908633a2058ca45141218dc017833b15c60d7436d8569202228ca017ca29005e2b8a02fc05f065207f202fc24900be29345e98c19061e4a9c05a8cf6800333d405586dd0002317408c83c117560cec1e68983229a310c7c0824903fd00061e083cd0001017e194824904b202dc1c74001816200045e989b100be02e205ac2590c1e02d480f40b986761dac8a68cb680bf236c124825904ca4e4408e8129196e11ac02f4001816233d4194824904b2000405bc05b0236183c05ac38908ce041a000ccf50d0a16bc05a86cd0dde0ffc88583910466033c1828e951cfa4eac70f826d000102d67c085af163102c60588ce88167462c5b740b1878202c4526883717a502c631b80afa622291a056c25f065102ae0398ae081534eec36b40a5803a029409a803c814f096417b40a182a604c204ed1570039008e3358022811f48ec55f401fa2ee007a045c6c10c761b5a02cc63b22c5011e0e4809d011e022c0238457197a335c4c48b62808f011c66b8a2124c1011e1d680a301422df402382e50846016421240a19a1a26243fd8b62813b008479a808b014630cc051809d1815027e1e38020813b028c8d68c1e811f008479a808f011604c46548131235a3232047c131192d022e092808b005204c4515408b86de01ac014807313d6022c51c83330c6e417c530408ba44a2802035c02914a100be2278457205628ca014c029001e4dac098815315c5003e0078f35005301ac0a9802f262201cc5768417005101ae045807300d63b9c5168a068117093c039806b805e286c228402f8c361b44028802f049e4c4402d905f1dce165c0438193005f01cc017805b0c6e417c581402f8db601cc01789391e6a286a028c07315da014416980a280a301cc5768051262218dc6834051855601cc1698aec805f069c010815326222b8c227902b00e6054c50d86da8053034c56e40278dae02242d79338804b195437386588033216c0e6808f0052009400c8027011600141b58d9102ae0e5c6f58e1f1d3e3a6c7bb843b0a361d1c3c9848c800b00ac9ae802b1e1e4d0c9ab808f00e6001400e8249005d00ae028802b0c69014612c889700d610241ff86cd00e6014408792ff09222ce409781668137054c1c7406b80d61adc366815704f501ae316802b813e11bc22e809b00d6184c533802a80d711bc22e8a230d9a1fa40ad855f0716163413a85ea805700ac04e816f0d9a11bc22e8a230c261aec04d806b24b244cc3e18702813b00ac237845d1446026c04e806b0142068c44040a18d9a0aa4978409f8136027403586cd018a4bc204ec93b0369026e237845d1446102404d9251041a49640b7806b1ebd026e20783ff07ae3c3c235846f08ce1b3435a8ab10c1e18ac0ad801d0b1a170c2f085eb00f60a341848423181e306461a90b11809020e04186cb1542000c33b85ea8133157c23b409794f204a44a7409180b60e3a046c073160502262498af0810f334c98c8cd480ab015420240859be63a940b18dd68107031c0668675000502061b1801280ff439c1b4407189ee473c00e406fa566294a025c3e5135a1094188804a80db16548d7401f803e285a035d343058101a6366837680cf0e5c107406187260fd202ec2c322d90166076804a80af))) (q (q (ReplayFast.packedGroup 6 0x8468e905f06d6008468e807315ee006436890a7202201de8e78094807f1b0436b8649135a0f9401f836b0042346203ac07314f1019604b8b60807f1a247aa402f9e1e00bc0fe805b0dae1b040028b44805f00bc0fe803f009300140fe402f83fa001403981fd005e2d1402480532252277a024c1fd00e600bc0158b45031600b40328b450c1e00f41248ad700a624b41658aae805f01cc30781fd18f200bc5a2804915ae01fc0388c3e8093012463c807503fa01cc5a280192316095c124841f0b5e0eac6e2407583fa01cc5a283490492097c2d789de80731f7c00c402f968a01240fe8c7900e600e400e825f005e431c4ef402f83fa01cc0298aed005e2aba01cc1fd00e600e4032c6c100ea1b62024c04903fa01cc5a286c10dae1b6408d806508e201d40298f8b153101d60298ad080cb2d1436086d704ae092408d844f0c1e01940298aaf008a24b2032cb45079a014c54c404983fa01cc5a2860f227e014c4ef403f8092027c03a4033928604a453640198032002c019902f00e6001482f803f00c3008454e403f8da200fc0308465238a021a030c021056900fe0108286806700cc0058003007d00ce313860f0d964d0c0309009006645dc55540618c1e1b2c9a180330c5a2aac1d98fc8800f09940034027943e3baa00cc0051695002e1e38005205e011c00581950db240bc002804702aa002e005800516964e3c002800b07a62d2c9a1860f003a0e2427588b50bc248f2005c3d30da240bc00280470016065409c400b800a2d2c9a1860f00e6002c365901f20c64b648608847042219d44788fdf013222d2005c00516961b2c33b800b0da6211a005c00300e600141e986d1205e002c0238019032a022404382b70db2009c2cb882d00ca293a00cc0470731002e002905f1695000e00b800b00ee000c37783ff221600641c1400390ae002c030800300f2119c03d84ce80f3002c03080bb0d960f0403b8003018e030c382805b01921b6a001c00b00c20f0400a80bb00ee0f34365800300f202e43828083089e0314064c05b0bd1031602d83e90da9020e030800b079a0f0400a8082817314ac061408385aa144203cc46711e21adc16a850a80ef002c11983c1001601dc12b807300c20f343079157007a1b5c3608d25164a25441c68b4480ef002c12c800b00c201dc30a93430abe22d203bc00b2686183c36580730d760d5c041839d044601dc05c4061a05e002c03c801d00b601cc124838f00c101e605d800b003a0f0406486cb00e6183c1c482110466099a005c3cd000a002c03980a300f202541248195010b1fc4013407980160f0404283cb002a01cc041901100f2088c1ce832d02f628dc43780fe810b016c1c380a30569002e1e583c1010a031400580151f4a175c10a8604818b1b4400580a3214e0ad2042c0c5010a1b444ce40858016028c14b81190da22fe42cd8553120e15cc84b842912e204740a2816302c20212062c00b0146065436b86d100b620d4853400b8dde054c08c86d100e6002c06580c5088a3f7c28440cb8dde054c3688497018b04641c883ed1d363a8425182828017054c04a800b02420e4424b86ac818701cc13384f481770f3405d40c1873a22d403e8a3680bb01741b040b786ca09c205ac41502d249fa046c00516f101fe03f8417205e2c1a03fc6d1190200ec55c406180c22bb40028b250db2166c50d89a71571018602d8005085d015e1e980558056457487391b9202600ac02a802d00320bb48ae8f0f21ce46e49b48057039a22b446d891111da22f426b85371db1015e3658ed71276439c0da85eb01b607cc4fa405580320f0400a895c8057183c31688c51d8645dc33582290c1e4d0c36590fb003214bc95a82ff082611d41578aaa800f032c00e40058056001c002902b089e425c08e87df001a1a943508153082e01cc1ae862315fd00ae00380050fbe054c20b915d26d207fc039824901b2001c00287df002e054c20b802b071e27ca015c153000e0014815844f0fbe01fc20b809b16062b3c79a8539089100160028007002e154c0a986db001a1af420b890b14ca342c014859b1a3a31f40ff90651e260c0a002c00500fe0ffc9878061018500160398007002e01fc0a986db00aa4574002808d16062bb42cd805700563b8c4ef408d82a6001c02a83a103fd01560398007002e154c0a986db001a1af402a808d0232166c0608f3500ce087a046c007002e01cc2a9800d0d7a01540674007802e054c36d841701a22884068807f02a61b6c20b8007011a34bc66b8a651086166468e8c7d0c1e02fc04e408d81a202d2003c07f01a2054c20b85ef018a003435280071a5e30cc4828cd714ca34ac6e2914f1f823b8c8a6866303aa146407780b6800f01fc003808c816b054c191400781a2054c20b80c506d603540398aad105e2c046e2914f1f823b8c003866303aa146407783f30ec602d206ac0d102a6105c03989f281a301cc0a986db01a240bc50d800502ae0b5c8ed838e81a301cc00681530db61a94350902f0da24b4c50d80d115d2188a062c07f00c203141ff930f018503167c580c481a72ed4069407f81aa054c20b807f005a34740a9841700e648e4988801714c90356817807f82a61b6c03f80c501aa07fc12480d70b3601cc04d8aec81af01fc06a80c502a6105c06b40d981362afa06bcc7d1216) (ReplayFast.packedGroup 6 0x4740518eeb1f122c72007c3cd07920f2c00580a3005e02541248121001e16642d7902b16c1003e00180a324450036051838080170f240518af680033c3c006801f03fa0f4c0398001001618ec523931115c1002e007800d0036007c67a81fd0016015c0028b6e801f006c00681fd003e33d4005805719d200341e98073001e16bc570401f8036008c0fe800d0dca01241768041003e0aec0148ce8803f007c02081fd0046012417686e5003600340148a44808300341e98a47001a0f445708837009200341e883c7163228b4545401b803607f401180a0803707f4039801b008233b4572801f1496017c127815300d1010602081fd003601cc02580170152010a025c1fd009601049888017148d012e02081fd0036008c60a804b19ea000400b8a45061e02cc05e902f19c1012e020841703f901060fe8153003618dc5b7807315be008c60a863d0096000200dc01b0046305a00dc053049207f40208051017e3e0400d8b1880a707f40068257014a0064046405180e6001453a404183fa183c0039343001a010467a800b014a0964037800c808307f4039804100a62b92020c3e503fa00341e9807300a637144f2403b8c1e00941b290c100820d8a009c60f002623c4040901f04b2041a018c60f2012009421f901e8053183c05b4023879a003200fc3d30019006e1e3800d9e1e07f400280ab001a027c00d8053165d006e04f800d05da183c055801f0036008c4a58b5d0fe61664017914b04920272011c0ab003e00640258cf48037006c04f802d015617bc7218098803f020c039801b0bde390c00f8adf005a01e4572401f80ee457404a82490136457404a8249003600b4034803b071d006e787801b001a007c6098c190162008c60a8029002e283a011c00d00e62a7c4b991c5181600ac4d38096803f338c039801b0046021c4d88ae717a6014400f860f006232dc0948d6b16ee2a5c02a802f0c5a23c444e827e80ab32dc46d806d059e3252018c01b00a2007c015860f010e008c5e989b1001a3cc457e8ac4803f006c0288087136208040118bd311b601cc573800d078a293421280af00ba04740948927196e4acc00f8055252e325456285ab0062279c0be813e80a3021c6778051010e008c5e9808900e6064c573408980e62b9c4d88cb7078a4734526408780ee02c40448023003600ac67a808712c247145e089a723ce00ba043c01b016200ac67a860f0172269c017859b1dd60f1456b801b15fa021a05cc01b016200ac67a86bf011202e43fd899a817300ac8e28005234e3cc200fc01f0e0902c600680a08113003404480a1800a0bb2044c0731266080400d8005013e29d401587c719e9008e039801b011224cc5738201014201dc1d18023250233d2050c201001a0bb494080010b3608f2044d31b03fa025403b808926f2006404bc02f23ce33d203bc005013d006e039807719c6006c57289af17a23c3c67c91c5196a3e041248095014202268ca8ed281070014010401b801a01dc039801b173625cc54f833b1f12453408e8774803701dc671808312c2006c1ef80170112247200dc07719c6020c0008f0f003626c2041c201010633d4000913b0dba102c028408384024a042058017141101de787800d00e602c403b808316ea33e404b8b02810700340398083153e30645978c13238a00fc4918c0a810702e404183e501863cc467340c3801a01cc01f91cb00a62bb2041cb6d0816020a05cc00101722db45bb8201227502e6000800d018602e401f8cef19ce18e429f8695061e0f1452640c380e62fb457340bb8c7a1b5a05cccf50172248c00c40b999ce08041e28fc1149902c603b800d00e624cc4a58f0f1362025e029803e80ef001403b8f3d136102260068dc512e501de002807701120f1479e8a4c8113003479e8c190816339a03bc0051e7a33e2021c9e500522b7a00dc59b084d003602181fd000633d435f800d0035010e1ca801b873e07f400d80770086097c04a404380ee000c67a8043082e18f408d8467005d01e636b803b8c7a00ea00dc0430112006c03b800319ea1afc03980b1005e025c02d811b04ae183c227846708ba0924012829500f20b142d7868d12661fd456140b18c7a3d3c2cc918b16b90226039801b13ca27f448e91531465006e03b807326d200bc00d89331246252a00dc077000633d4021801b13fa457431e809516a2092429c82c920a61a3c14a90f116e5006e021863d00ee000c67a8073124627948ae80951586092429c82c920a6006c3474077808600840398adf16de26a419c914d196201dc8088bed005d01de039807715bd010e0218089013f008467440978006105c67a4089808602241cf8cef07960e7c4f44043873e010c1f68cf8808702240018cf50d7e025c04a824901320f2c02185af010f00b44a5884116da27f40438b50808700b41e580950492000c67a86bf07824cec021805b0b5e2d748758b6c8133013c5ba409781120fb45ba89af012e046c2388467196a32840174097924602c465a408980e60fb45724087810e166c19f802e810f021c40e803b807600ba043c5370fea004440e4083878a27f203fd37911e2119c30788be80f3252c4fe82c916a100de01b802e807f0dac010803f12ee01e4605807322a62a8a03cd22500e62a8a01fc03f06d60bb403c918a80f701cc57f407986d6)) (q (ReplayFast.packedGroup 6 0x2c0088257049200240098ee70022054c0058257049200247c08b1713f6099412c811b089e001c02d860f039a1b445c082fd08ba063c01140138016004412b82490236113c0048f8106b60d8435581290ad6002c008825704ca096408d8153039a001c368859717022f5c1aa894c80230014010800a800f007420b8011001600940038233079a007c0168009002600bc2cc863d0fe62552009c00b023600940038233001a4d0c22e804a8023002c00d801c800f007420b800b004a007400f80130436183c0038011124e057454640138026007c004800b04ae09240a9802d229616bc4aa40138016095c1248153004a183c00e86bf003e0024039863d005e0bf4009801900620a54013804d058a013c1878032804f095c1248153145601c48a589188033006400580250c1e001c493863d005e010c54640198026002c12b824902a6002403980348027002c012860f000e249c31e802f151a00b400c8191002500961a1801d801600740028024804300241d0800c803b00ac01780190012002c0148027003e4dd47ec801d089e0984000401d8c1e00b4010801c8057002c014832904923b9c00440298016007c2cc802f203e113c00c892708ba4d0c3078007004e00240c791c9139d009e0058009003200140068249004e16bc59340278016001400682491f020022012c00d04920244004401f8012006400f800b000a00348e78b6a804725240228b4e803f007c1a14021878e09ca00fc00b0c1e00b4004801b003e00bc19482fd203e0924227802113f62d3c0228f8112920f1c58b402180160ca4124809b0011007e35f800501762d9a00dc0090d7e013a006c329003d002e00c80470016333c0108c0900362d840b6800c80433e2c006401b808e002c00c844d199d00360058019008e00f4667400b801632b400d400b8036011c368800b001a16a483e88e1004e2fe2006c00b008e4264004400b80160014023800c80170014005811d008e006c0048051162601f4010932102e620b40a292828037006403980470036008c84080288047008c00d907c80470024094801b023a08f4023894f001600fc03e8b5e8037002402385990b2e00bc03e801b023a04a4011889716be00fc4a7402380fa011c010889702f62dec1ce803e80371664017800923c6449a008c02f0b324202004c02b210200ac35f8011008e09ac0048073103e165c4268aec80131b4400486d680230044056825f00450046008844d00550046039802515da004400d8095049200ec307802b203e113c8d68038804b004400d8095049200ec9a1860f00561afc00c8073005a2c0c36b863d023600bc2278a9508ba00e4025803700860004012824b22d60ab4847811d0cba38042e190c302b21b1a021c19b1c9100de35f80730dae046c2278b0306c6010c26885010d0e0a047aa401b807600ac008801900e6006c17e8037160500ee1a1802b80320c4a008c01900e6015c1e9802b1062014c008800500aa023c19482fd203e2a5422e8191078e00ea02ac07323850046039801900ae00ac56e801100a601cc00c802b011e41245c1405380e600640158add00ae01cc0298aec805701cc0158b0307a601544f183cd18160c3c20b8153135a29ca02ac057003200ac02a834300e62c0c20b801387a618f401783c70025015602a8057005600642e683430c1e001c0498259028e007202bc02b00320f340238073154601ec581800514f20f941c28416805732b41e68019008e00ac135807b00ab01cc8ea402b87a6001401540538b2e004201ac5af1f0200d2028c019008e034a020d0110029004636d801124c1006e03f801a80570bb4307802b003623c4020404b844e0302023c083000a32b4023404393c22a6c543854d159d010683183c7016900e65608931008a278a004c073001100a63b38afe80430014021803903f201040218213044a089c010803f108a2ccc176802913fe096c7e08b868053010c1138041004200fc0fc8b3300521092021c041008601260058017202202542a9846d054e0924010804906b209a411d8239032a300c0258085007d012e005901117160d0c1b08659023a1f941254049804201d40059011012a0924360803f07920212021c041004201cc0308287008200640108767007b1afc01e40418432001410d80471e6a00640fc83c708d21094599882d1dd500f60aa86d880530f14234402780ce04da011c005003d0056005801f004600541769343014d0056005801f2056118c12f83c1212e00544614023803e0994005401f8016095c36d800b003e183c01e8257082e00bc2cc8019047d007e5a5800b04ae023200dc02f001600b400d8a1f003249b200dc00b07da003e1769343124e0af2005c00f001600bc31d808b00b2006420b8b6a801f0724005cb85001600fc79a800b005e01cc007803f129e29e45cb8b60801f00640078c0b0b32488a007c3c7003200342cc8a1f199e018c5e2400d8032488a005c0030146488c006801b0146003c005802f0b361f9408e858b1f75006e006802f00360ff450f401b9dd60f2405183cd16c2019483e400d8792028c1e6802f00363e2c50f800d164200bc00d8f8b004d006e051801b079a002c84b811d078235ac000894f163a06040d9401b879a002c01790970002028c00183c10036166c5eb8d0513664a2c86b401b8782) (q (ReplayFast.packedGroup 2 0x3cd4003400187820014003801526a2000419f8041002e01cc93d860124ce175418e83cd012a09a411a839d1e910006003801500024da400340018006011c00b8073000e01ac0048a8f00f629e417586c5000100260038041008e002458e8f8104920332004d225000f005c005800706d600248e7800c800f) (ReplayFast.packedGroup 0 0x1e1e07f40018007000200140244001800a000400780068007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30922 : (runProg 6 (evenMask 217) (s30922,get4 s30922 0) p30922).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [2, 4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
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
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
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
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h28 h30 h46 h51 h54 h58 h61 h64 h76 h84 h94 h104 h107 h108 h115 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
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
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s30922 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4244,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z774,(R (R Z5217 u51 51) u115 115),Z774,Z774⟩,⟨Z1588,(R (R Z5603 u51 51) u115 115),Z1588,Z1588⟩,⟨(R (R (R (R Z2501 u104 104) u108 108) u110 110) u128 128),Z7308,(R (R (R (R Z2501 u104 104) u108 108) u110 110) u128 128),(R (R (R (R Z2501 u104 104) u108 108) u110 110) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4432,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1002 84),Z5326,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1763,Z5704,Z1763,Z1763⟩,⟨(R Z2876 u115 115),(R Z7656 u108 108),(R Z2876 u115 115),(R Z2876 u115 115)⟩⟩,⟨⟨Z387,(R (R Z4703 u51 51) u115 115),Z387,Z387⟩,⟨(R u71 Z1171 71),(R (R Z5408 u51 51) u115 115),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z5840,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z609,Z4992,Z609,Z609⟩,⟨Z1388,Z5492,Z1388,Z1388⟩,⟨(R u107 Z2232 107),(R Z6928 u108 108),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4293 u51 51) u115 115),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z800,(R (R Z5253 u51 51) u115 115),Z800,Z800⟩,⟨Z1614,Z5636,Z1614,Z1614⟩,⟨Z2576,(R Z7366 u108 108),Z2576,Z2576⟩⟩,⟨⟨Z286,Z4492,Z286,Z286⟩,⟨Z1049,Z5345,Z1049,Z1049⟩,⟨Z1822,Z5739,Z1822,Z1822⟩,⟨(R u57 Z2939 57),(R (R (R Z7761 u28 28) u104 104) u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z447,(R (R Z4932 u51 51) u115 115),Z447,Z447⟩,⟨Z1217,Z5427,Z1217,Z1217⟩,⟨(R u7 Z1995 7),Z5859,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3375⟩,⟨⟨Z649,(R (R Z5016 u51 51) u115 115),Z649,Z649⟩,⟨(R u84 (R u76 Z1440 76) 84),(R (R Z5516 u51 51) u115 115),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R (R Z2267 u12 12) u43 43),(R (R Z6997 u28 28) u108 108),(R (R Z2267 u12 12) u43 43),(R (R Z2267 u12 12) u43 43)⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4340,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z853 65),Z5276,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1694 65),Z5661,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2719,(R Z7502 u28 28),Z2719,Z2719⟩⟩,⟨⟨(R u71 Z318 71),Z4564,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1082,Z5363,Z1082,Z1082⟩,⟨Z1838,Z5771,Z1838,Z1838⟩,⟨(R u57 Z3022 57),(R Z7796 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z482 76),Z4952,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u57 Z1248 57),Z5447,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2051,(R Z6777 u116 116),Z2051,Z2051⟩,Z3424⟩,⟨⟨(R u94 Z684 94),Z5043,(R u94 Z684 94),(R u94 Z684 94)⟩,⟨(R u126 (R u94 Z1530 94) 126),Z5543,(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,⟨(R Z2347 u125 125),Z7107,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3866⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4384,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z904 84),(R (R Z5304 u51 51) u115 115),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1744,Z5687,Z1744,Z1744⟩,⟨Z2828,(R (R Z7593 u28 28) u108 108),Z2828,Z2828⟩⟩,⟨⟨(R u7 Z336 7),Z4652,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1129,(R (R Z5392 u51 51) u115 115),Z1129,Z1129⟩,⟨Z1900,Z5817,Z1900,Z1900⟩,(R (R (R Z3120 u108 108) u122 122) u128 128)⟩,⟨⟨(R u76 Z574 76),Z4971,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5467,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u121 Z2126 121),(R (R Z6874 u104 104) u108 108),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3498⟩,⟨⟨(R u7 Z723 7),Z5197,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1558,(R (R Z5572 u51 51) u115 115),Z1558,Z1558⟩,⟨(R u107 Z2439 107),(R Z7217 u28 28),(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z4096⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4258,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z783 u12 12),Z5227,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1592,Z5611,Z1592,Z1592⟩,⟨(R (R (R (R Z2506 u104 104) u108 108) u110 110) u128 128),(R Z7316 u108 108),(R (R (R (R Z2506 u104 104) u108 108) u110 110) u128 128),(R (R (R (R Z2506 u104 104) u108 108) u110 110) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4451 u51 51) u115 115),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1017 84),Z5330,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1788 u51 51),Z5710,(R Z1788 u51 51),(R Z1788 u51 51)⟩,⟨Z2885,(R (R Z7678 u104 104) u108 108),Z2885,Z2885⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4707 u51 51) u115 115),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1182,Z5413,Z1182,Z1182⟩,⟨(R (R (R Z1971 u104 104) u110 110) u118 118),(R (R Z5845 u51 51) u115 115),(R (R (R Z1971 u104 104) u110 110) u118 118),(R (R (R Z1971 u104 104) u110 110) u118 118)⟩,Z3319⟩,⟨⟨Z625,(R (R Z4997 u51 51) u115 115),Z625,Z625⟩,⟨Z1392,Z5497,Z1392,Z1392⟩,⟨(R (R u107 Z2236 107) u108 108),Z6940,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4300,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z804,Z5260,Z804,Z804⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z5640,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R Z7390 u104 104) u116 116),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z295,Z4500,Z295,Z295⟩,⟨Z1060,Z5349,Z1060,Z1060⟩,⟨Z1826,(R (R Z5746 u51 51) u115 115),Z1826,Z1826⟩,⟨(R u57 Z2946 57),(R Z7771 u104 104),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z459,Z4936,Z459,Z459⟩,⟨Z1223,Z5431,Z1223,Z1223⟩,⟨(R u71 Z2018 71),(R (R Z5864 u51 51) u115 115),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3384⟩,⟨⟨Z653,Z5030,Z653,Z653⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5522,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2313,(R (R Z7027 u104 104) u108 108),Z2313,Z2313⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4351 u51 51) u115 115),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z864,Z5288,Z864,Z864⟩,⟨(R u65 Z1701 65),(R (R Z5667 u51 51) u115 115),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R Z7529 u28 28) u116 116),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z324 71),Z4576,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R Z5368 u51 51) u115 115),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R (R Z1867 u104 104) u116 116),Z5775,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u121 Z3048 121),(R (R Z7808 u104 104) u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),Z4956,(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨(R u121 Z1270 121),Z5451,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2055,(R Z6825 u108 108),Z2055,Z2055⟩,Z3441⟩,⟨⟨(R u94 Z692 94),(R (R Z5047 u51 51) u115 115),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R u126 (R u94 Z1539 94) 126),Z5548,(R u126 (R u94 Z1539 94) 126),(R u126 (R u94 Z1539 94) 126)⟩,⟨Z2425,Z7127,Z2425,Z2425⟩,Z3934⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z4403 u51 51) u115 115),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z915,Z5312,Z915,Z915⟩,⟨Z1751,Z5691,Z1751,Z1751⟩,⟨(R Z2848 u51 51),(R (R Z7623 u104 104) u108 108),(R Z2848 u51 51),(R Z2848 u51 51)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4656 u51 51) u115 115),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1139 7),Z5396,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1911,(R (R Z5823 u51 51) u115 115),Z1911,Z1911⟩,Z3231⟩,⟨⟨(R u76 Z580 76),Z4976,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R Z1338 u122 122),Z5471,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2151,Z6886,Z2151,Z2151⟩,Z3517⟩,⟨⟨(R u71 Z739 71),Z5202,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1563,(R (R Z5579 u51 51) u115 115),Z1563,Z1563⟩,⟨(R u107 Z2444 107),(R Z7244 u108 108),(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4266,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u76 Z790 76),Z5240,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1598,Z5616,Z1598,Z1598⟩,⟨(R u121 Z2541 121),(R Z7343 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z247,Z4464,Z247,Z247⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z5335 u51 51) u115 115),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u107 Z1793 107),Z5715,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z7729 u108 108),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u65 Z424 65),Z4716,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1202,Z5418,Z1202,Z1202⟩,⟨(R (R (R Z1976 u104 104) u110 110) u118 118),Z5850,(R (R (R Z1976 u104 104) u110 110) u118 118),(R (R (R Z1976 u104 104) u110 110) u118 118)⟩,Z3351⟩,⟨⟨Z632,Z5001,Z632,Z632⟩,⟨(R u84 Z1425 84),(R (R Z5502 u51 51) u115 115),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R u107 Z2240 107) u108 108),(R Z6972 u28 28),(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4312,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u1 Z817 1),Z5267,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u94 Z1646 94),(R (R Z5645 u51 51) u115 115),(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z7418 u104 104),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z302 7),Z4528,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1070,Z5353,Z1070,Z1070⟩,⟨Z1830,Z5762,Z1830,Z1830⟩,⟨(R u121 Z2956 121),(R Z7777 u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z469 76),Z4942,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u84 Z1227 84),Z5436,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u71 Z2023 71),(R (R Z5868 u51 51) u115 115),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3390⟩,⟨⟨(R (R Z673 u30 30) u142 142),Z5034,(R (R Z673 u30 30) u142 142),(R (R Z673 u30 30) u142 142)⟩,⟨(R u94 Z1476 94),(R (R Z5527 u51 51) u115 115),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z7053,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4364,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z885 u20 20),(R (R Z5293 u51 51) u115 115),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1723,Z5671,Z1723,Z1723⟩,⟨Z2761,(R Z7568 u28 28),Z2761,Z2761⟩⟩,⟨⟨(R u71 Z328 71),Z4624,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1105,Z5375,Z1105,Z1105⟩,⟨Z1871,(R (R Z5779 u51 51) u115 115),Z1871,Z1871⟩,⟨Z3071,(R Z7819 u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u107 (R u76 Z523 76) 107),(R (R Z4961 u51 51) u115 115),(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,⟨(R u121 Z1277 121),Z5456,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2102 57),(R Z6852 u108 108),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3447⟩,⟨⟨(R u7 Z707 7),Z5052,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 (R u94 Z1545 94) 126),Z5563,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨Z2430,(R Z7154 u108 108),Z2430,Z2430⟩,Z4065⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z4414,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u84 Z944 84),Z5316,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1755,Z5695,Z1755,Z1755⟩,⟨Z2859,Z7637,Z2859,Z2859⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4675 u51 51) u115 115),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1146 7),Z5400,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1921,(R (R Z5829 u51 51) u115 115),Z1921,Z1921⟩,(R (R (R Z3235 u61 61) u64 64) u191 191)⟩,⟨⟨(R u76 Z593 76),Z4981,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R (R Z1363 u28 28) u155 155),(R (R Z5483 u51 51) u115 115),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z6913 u108 108),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3545⟩,⟨⟨(R u71 Z746 71),Z5206,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1571,Z5588,Z1571,Z1571⟩,⟨Z2459,(R (R Z7283 u104 104) u108 108),Z2459,Z2459⟩,Z4192⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4285,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u76 Z796 76),Z5248,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1603,Z5630,Z1603,Z1603⟩,⟨(R Z2556 u115 115),(R Z7356 u28 28),(R Z2556 u115 115),(R Z2556 u115 115)⟩⟩,⟨⟨Z268,Z4476,Z268,Z268⟩,⟨Z1032,Z5340,Z1032,Z1032⟩,⟨Z1818,Z5734,Z1818,Z1818⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R Z7746 u28 28) u116 116),(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z431 65),Z4922,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1209 84),Z5423,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u7 Z1987 7),(R (R Z5854 u51 51) u115 115),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3357⟩,⟨⟨Z641,Z5011,Z641,Z641⟩,⟨(R u84 (R u76 Z1434 76) 84),Z5511,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨Z2256,Z6986,Z2256,Z2256⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4322,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z845 65),(R (R Z5272 u51 51) u115 115),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1666 1),Z5652,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2678,(R Z7447 u28 28),Z2678,Z2678⟩⟩,⟨⟨(R u7 Z314 7),Z4540,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1075,(R (R Z5358 u51 51) u115 115),Z1075,Z1075⟩,⟨Z1834,Z5767,Z1834,Z1834⟩,⟨(R u121 Z2963 121),(R (R Z7787 u104 104) u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z478 76),(R (R Z4947 u51 51) u115 115),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u57 Z1239 57),Z5442,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2042,(R Z6744 u108 108),Z2042,Z2042⟩,Z3417⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5039,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1485,Z5531,Z1485,Z1485⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7072 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3818⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4374,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z894 84),(R (R Z5298 u51 51) u115 115),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1734,Z5683,Z1734,Z1734⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7589 u28 28),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z332 71),Z4636,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1114,Z5379,Z1114,Z1114⟩,⟨Z1893,Z5784,Z1893,Z1893⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R Z7835 u104 104) u116 116),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u107 Z532 107),Z4965,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1288,Z5460,Z1288,Z1288⟩,⟨(R u121 Z2119 121),(R Z6861 u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3471⟩,⟨⟨(R u7 Z716 7),Z5193,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1554,Z5568,Z1554,Z1554⟩,⟨(R u107 Z2434 107),(R Z7169 u108 108),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z4076⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4422,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u84 Z997 84),Z5321,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1759,(R (R Z5699 u51 51) u115 115),Z1759,Z1759⟩,⟨(R Z2872 u115 115),(R Z7646 u28 28),(R Z2872 u115 115),(R Z2872 u115 115)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4695 u51 51) u115 115),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1163 71),Z5404,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1925,Z5835,Z1925,Z1925⟩,Z3257⟩,⟨⟨(R (R u76 Z597 76) u108 108),(R (R Z4986 u51 51) u115 115),(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,⟨Z1370,Z5487,Z1370,Z1370⟩,⟨(R (R Z2187 u110 110) u122 122),Z6920,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3609⟩,⟨⟨Z758,Z5211,Z758,Z758⟩,⟨Z1583,(R (R Z5593 u51 51) u115 115),Z1583,Z1583⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),Z7298,(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,Z4216⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4248,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z779 u12 12),Z5218,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1589,Z5604,Z1589,Z1589⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),Z7309,(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4440,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1007 84),Z5327,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1764,Z5705,Z1764,Z1764⟩,⟨(R Z2877 u115 115),Z7659,(R Z2877 u115 115),(R Z2877 u115 115)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4704 u51 51) u115 115),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1172 71),(R (R Z5409 u51 51) u115 115),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z5841,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,(R Z3263 u125 125)⟩,⟨⟨Z620,Z4994,Z620,Z620⟩,⟨Z1389,Z5493,Z1389,Z1389⟩,⟨(R u107 Z2233 107),(R Z6930 u116 116),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4294 u51 51) u115 115),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u76 Z801 76),Z5254,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z5637,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z7375 u116 116),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z289,(R (R Z4494 u51 51) u115 115),Z289,Z289⟩,⟨Z1053,Z5346,Z1053,Z1053⟩,⟨Z1823,Z5741,Z1823,Z1823⟩,⟨(R u57 Z2940 57),(R (R Z7763 u28 28) u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z450,Z4933,Z450,Z450⟩,⟨(R u84 Z1219 84),Z5428,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u7 Z1996 7),Z5861,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3376⟩,⟨⟨Z650,Z5018,Z650,Z650⟩,⟨Z1447,Z5518,Z1447,Z1447⟩,⟨(R Z2268 u12 12),(R (R Z6999 u28 28) u116 116),(R Z2268 u12 12),(R Z2268 u12 12)⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4344,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z854 65),Z5285,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1695 65),Z5664,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2735,(R Z7510 u116 116),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z320 71),Z4568,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1088,Z5365,Z1088,Z1088⟩,⟨Z1848,Z5772,Z1848,Z1848⟩,⟨(R u57 Z3031 57),(R Z7799 u108 108),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z491,Z4953,Z491,Z491⟩,⟨(R u57 Z1250 57),Z5448,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2052,(R Z6783 u28 28),Z2052,Z2052⟩,Z3425⟩,⟨⟨(R u94 Z686 94),Z5044,(R u94 Z686 94),(R u94 Z686 94)⟩,⟨(R u126 (R u94 Z1533 94) 126),Z5544,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨Z2401,(R Z7114 u108 108),Z2401,Z2401⟩,Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4392,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z905 84),(R (R Z5305 u51 51) u115 115),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1746,(R (R Z5688 u51 51) u115 115),Z1746,Z1746⟩,⟨Z2829,(R Z7594 u28 28),Z2829,Z2829⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4653 u51 51) u115 115),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1132 7),Z5393,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1902,(R (R Z5818 u51 51) u115 115),Z1902,Z1902⟩,(R (R (R (R Z3123 u108 108) u116 116) u122 122) u128 128)⟩,⟨⟨(R u76 Z575 76),Z4972,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u94 Z1319 94),(R (R Z5468 u51 51) u115 115),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨(R u121 Z2128 121),(R (R Z6876 u104 104) u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3501⟩,⟨⟨(R u7 Z725 7),Z5198,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1559,Z5575,Z1559,Z1559⟩,⟨(R u107 Z2440 107),(R Z7228 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4260,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z784 u12 12),Z5235,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1594,(R (R Z5612 u51 51) u115 115),Z1594,Z1594⟩,⟨Z2507,(R Z7322 u28 28),Z2507,Z2507⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4452 u51 51) u115 115),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5332,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R (R Z1790 u43 43) u51 51),Z5711,(R (R Z1790 u43 43) u51 51),(R (R Z1790 u43 43) u51 51)⟩,⟨Z2888,(R (R Z7683 u108 108) u116 116),Z2888,Z2888⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4708 u51 51) u115 115),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1184,Z5414,Z1184,Z1184⟩,⟨(R (R Z1973 u104 104) u118 118),(R (R Z5846 u51 51) u115 115),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,Z3322⟩,⟨⟨Z626,Z4998,Z626,Z626⟩,⟨Z1393,Z5498,Z1393,Z1393⟩,⟨(R (R u107 Z2237 107) u108 108),(R Z6955 u108 108),(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4304,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z808,(R (R Z5263 u51 51) u115 115),Z808,Z808⟩,⟨(R u94 Z1634 94),Z5641,(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨Z2596,(R (R Z7393 u108 108) u116 116),Z2596,Z2596⟩⟩,⟨⟨Z296,Z4506,Z296,Z296⟩,⟨Z1062,Z5350,Z1062,Z1062⟩,⟨Z1827,Z5750,Z1827,Z1827⟩,⟨(R u57 Z2947 57),(R Z7772 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z461 u12 12),Z4938,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1224,Z5432,Z1224,Z1224⟩,⟨(R u71 Z2019 71),(R (R Z5865 u51 51) u115 115),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3385⟩,⟨⟨Z654,(R (R Z5031 u51 51) u115 115),Z654,Z654⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5524,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z7031 u108 108),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4352 u51 51) u115 115),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z869,Z5289,Z869,Z869⟩,⟨(R u65 Z1703 65),Z5668,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z7531,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z325 71),Z4580,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5369,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R (R Z1868 u108 108) u116 116),Z5776,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R (R Z7810 u104 104) u116 116),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R (R Z517 u12 12) u43 43),Z4958,(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨(R u121 Z1271 121),Z5452,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2083,(R (R Z6846 u28 28) u116 116),Z2083,Z2083⟩,Z3443⟩,⟨⟨(R u94 Z695 94),(R (R Z5048 u51 51) u115 115),(R u94 Z695 94),(R u94 Z695 94)⟩,⟨(R u126 (R u94 Z1541 94) 126),Z5549,(R u126 (R u94 Z1541 94) 126),(R u126 (R u94 Z1541 94) 126)⟩,⟨(R Z2426 u43 43),(R Z7128 u28 28),(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z4056⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4404 u51 51) u115 115),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z917,Z5313,Z917,Z917⟩,⟨Z1752,Z5692,Z1752,Z1752⟩,⟨Z2853,(R (R Z7628 u108 108) u116 116),Z2853,Z2853⟩⟩,⟨⟨(R u7 Z341 7),Z4660,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1141 7),Z5397,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1914,Z5824,Z1914,Z1914⟩,(R (R (R Z3232 u61 61) u64 64) u191 191)⟩,⟨⟨(R u76 Z583 76),Z4977,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1341,Z5472,Z1341,Z1341⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6892,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3519⟩,⟨⟨(R u71 Z740 71),(R (R Z5203 u51 51) u115 115),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1564,(R (R Z5580 u51 51) u115 115),Z1564,Z1564⟩,⟨(R u107 Z2446 107),(R (R Z7255 u28 28) u116 116),(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4268,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u76 Z791 76),(R (R Z5242 u51 51) u115 115),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1600,Z5625,Z1600,Z1600⟩,⟨(R u121 Z2542 121),(R Z7349 u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z261,Z4467,Z261,Z261⟩,⟨(R (R u84 Z1022 84) u116 116),Z5337,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u107 Z1796 107),Z5716,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R Z7737 u28 28) u108 108),(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u65 Z427 65),Z4730,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1203 u20 20),Z5419,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u7 Z1981 7),Z5851,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3352⟩,⟨⟨Z635,Z5002,Z635,Z635⟩,⟨(R u76 Z1426 76),Z5507,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u107 Z2241 107),Z6976,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4316,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u1 Z823 1),Z5269,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1657 u128 128),(R (R Z5646 u51 51) u115 115),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z7424 u28 28),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z303 7),Z4532,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1072,Z5355,Z1072,Z1072⟩,⟨Z1831,(R (R Z5763 u51 51) u115 115),Z1831,Z1831⟩,⟨(R u121 Z2957 121),(R Z7778 u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z470 76),Z4944,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1228,Z5437,Z1228,Z1228⟩,⟨Z2032,Z5871,Z2032,Z2032⟩,Z3412⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5036,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u94 Z1478 94),Z5528,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2332,(R Z7058 u28 28),Z2332,Z2332⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4368,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z887 u20 20),Z5294,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1724,Z5680,Z1724,Z1724⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7578 u28 28),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z329 71),Z4628,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u94 Z1107 94),Z5376,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z1873,(R (R Z5780 u51 51) u115 115),Z1873,Z1873⟩,⟨Z3079,(R (R Z7823 u104 104) u108 108),Z3079,Z3079⟩⟩,⟨⟨(R u76 Z525 76),Z4962,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u121 Z1279 121),Z5457,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6856,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3449⟩,⟨⟨(R u7 Z710 7),Z5053,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 (R u94 Z1546 94) 126),Z5564,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨Z2431,(R Z7159 u108 108),Z2431,Z2431⟩,Z4068⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z4416,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R u84 Z945 84),Z5317,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1756,Z5696,Z1756,Z1756⟩,⟨Z2860,(R Z7639 u108 108),Z2860,Z2860⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4676 u51 51) u115 115),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1149 7),Z5401,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1922,(R (R Z5830 u51 51) u115 115),Z1922,Z1922⟩,Z3254⟩,⟨⟨(R (R u76 Z594 76) u108 108),Z4983,(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,⟨(R (R Z1364 u28 28) u155 155),Z5484,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),Z6917,(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,Z3547⟩,⟨⟨(R u71 Z748 71),Z5207,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1579,Z5590,Z1579,Z1579⟩,⟨Z2461,(R (R Z7288 u108 108) u116 116),Z2461,Z2461⟩,Z4196⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4287,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u76 Z797 76),Z5250,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1604,Z5631,Z1604,Z1604⟩,⟨Z2560,(R (R Z7357 u28 28) u104 104),Z2560,Z2560⟩⟩,⟨⟨Z269,Z4485,Z269,Z269⟩,⟨Z1044,Z5341,Z1044,Z1044⟩,⟨Z1819,Z5736,Z1819,Z1819⟩,⟨(R (R (R Z2927 u104 104) u116 116) u118 118),(R (R Z7752 u28 28) u116 116),(R (R (R Z2927 u104 104) u116 116) u118 118),(R (R (R Z2927 u104 104) u116 116) u118 118)⟩⟩,⟨⟨Z436,Z4925,Z436,Z436⟩,⟨Z1212,Z5424,Z1212,Z1212⟩,⟨(R u7 Z1990 7),(R (R Z5855 u51 51) u115 115),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3359⟩,⟨⟨Z644,Z5013,Z644,Z644⟩,⟨(R u84 Z1435 84),Z5513,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2259,(R Z6990 u116 116),Z2259,Z2259⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4324,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z847 65),Z5273,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u1 Z1672 1),Z5653,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2680,(R (R Z7449 u28 28) u108 108),Z2680,Z2680⟩⟩,⟨⟨(R u7 Z315 7),Z4544,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1076,Z5360,Z1076,Z1076⟩,⟨Z1835,Z5768,Z1835,Z1835⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z7789 u104 104) u116 116),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u76 Z479 76),Z4948,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u57 Z1242 57),Z5443,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2044,(R Z6760 u108 108),Z2044,Z2044⟩,Z3418⟩,⟨⟨Z679,Z5040,Z679,Z679⟩,⟨Z1487,Z5536,Z1487,Z1487⟩,⟨(R (R Z2344 u110 110) u125 125),Z7073,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4376,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z897,Z5299,Z897,Z897⟩,⟨Z1738,Z5684,Z1738,Z1738⟩,⟨(R Z2771 u125 125),(R Z7590 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z333 71),Z4644,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u94 Z1116 94),Z5380,(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨Z1894,Z5786,Z1894,Z1894⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R Z7844 u104 104) u108 108) u116 116),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u107 Z535 107),Z4966,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5463,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6864 u104 104),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3472⟩,⟨⟨(R u7 Z719 7),Z5194,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1555,Z5569,Z1555,Z1555⟩,⟨Z2435,Z7174,Z2435,Z2435⟩,Z4080⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4424,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z998 84),(R (R Z5322 u51 51) u115 115),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1760,(R (R Z5700 u51 51) u115 115),Z1760,Z1760⟩,⟨(R Z2873 u115 115),(R (R Z7648 u28 28) u108 108),(R Z2873 u115 115),(R Z2873 u115 115)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4696 u51 51) u115 115),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1165 71),Z5405,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1928,Z5837,Z1928,Z1928⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R (R u76 Z598 76) u108 108),Z4988,(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,⟨Z1372,Z5488,Z1372,Z1372⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),Z6921,(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,Z3611⟩,⟨⟨Z761,Z5212,Z761,Z761⟩,⟨Z1584,Z5595,Z1584,Z1584⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z7301,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,Z4224⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4252,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z780 u12 12),Z5221,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1590,Z5606,Z1590,Z1590⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),(R Z7310 u28 28),(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4441,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1008 84),Z5328,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1765,Z5706,Z1765,Z1765⟩,⟨Z2878,(R Z7665 u116 116),Z2878,Z2878⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4705 u51 51) u115 115),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1174 71),(R (R Z5410 u51 51) u115 115),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z5842,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,Z3317⟩,⟨⟨Z621,Z4995,Z621,Z621⟩,⟨Z1390,(R (R Z5494 u51 51) u115 115),Z1390,Z1390⟩,⟨(R u107 Z2234 107),(R Z6936 u28 28),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4295 u51 51) u115 115),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u76 Z802 76),Z5256,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R Z5638 u51 51) u115 115),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z7386 u116 116),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z291,(R (R Z4495 u51 51) u115 115),Z291,Z291⟩,⟨Z1056,(R (R Z5347 u51 51) u115 115),Z1056,Z1056⟩,⟨Z1824,(R (R Z5744 u51 51) u115 115),Z1824,Z1824⟩,⟨(R u57 Z2941 57),(R (R (R Z7764 u28 28) u108 108) u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z457,Z4934,Z457,Z457⟩,⟨(R u84 Z1220 84),Z5429,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u7 Z1997 7),Z5862,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3380⟩,⟨⟨Z651,Z5020,Z651,Z651⟩,⟨Z1461,Z5519,Z1461,Z1461⟩,⟨Z2295,Z7001,Z2295,Z2295⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4348,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z856 65),Z5286,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1698 65),Z5665,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z7520 u116 116),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4571 u51 51) u115 115),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5366,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),Z5773,(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,⟨(R u121 Z3045 121),(R Z7801 u116 116),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z493,Z4954,Z493,Z493⟩,⟨(R u121 Z1265 121),(R (R Z5449 u51 51) u115 115),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2053,(R Z6802 u108 108),Z2053,Z2053⟩,Z3427⟩,⟨⟨Z689,Z5045,Z689,Z689⟩,⟨(R u126 (R u94 Z1535 94) 126),Z5545,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨Z2404,Z7122,Z2404,Z2404⟩,Z3914⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4396,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z906 84),(R (R Z5306 u51 51) u115 115),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1749,Z5689,Z1749,Z1749⟩,⟨Z2834,(R (R Z7595 u28 28) u116 116),Z2834,Z2834⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4654 u51 51) u115 115),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1135 7),Z5394,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1903,Z5820,Z1903,Z1903⟩,Z3211⟩,⟨⟨(R u76 Z577 76),Z4973,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u94 Z1320 94),Z5469,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2136,(R Z6878 u108 108),Z2136,Z2136⟩,Z3503⟩,⟨⟨(R u71 Z733 71),Z5200,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1560,Z5576,Z1560,Z1560⟩,⟨Z2441,(R Z7234 u108 108),Z2441,Z2441⟩,(R (R Z4103 u51 51) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4262,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u76 Z785 76),Z5237,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1595,Z5614,Z1595,Z1595⟩,⟨(R u57 Z2512 57),(R Z7333 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4456,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5333,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R (R Z1791 u43 43) u51 51),(R (R Z5712 u51 51) u115 115),(R (R Z1791 u43 43) u51 51),(R (R Z1791 u43 43) u51 51)⟩,⟨Z2897,(R Z7684 u108 108),Z2897,Z2897⟩⟩,⟨⟨(R u65 Z421 65),Z4711,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1191,Z5416,Z1191,Z1191⟩,⟨(R (R (R Z1974 u104 104) u110 110) u118 118),Z5848,(R (R (R Z1974 u104 104) u110 110) u118 118),(R (R (R Z1974 u104 104) u110 110) u118 118)⟩,Z3323⟩,⟨⟨Z629,Z4999,Z629,Z629⟩,⟨(R u84 Z1422 84),(R (R Z5500 u51 51) u115 115),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R u107 Z2238 107) u108 108),(R Z6957 u116 116),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4308,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z811,Z5264,Z811,Z811⟩,⟨(R u94 Z1635 94),Z5642,(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),(R Z7394 u108 108),(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩⟩,⟨⟨Z297,Z4508,Z297,Z297⟩,⟨Z1064,Z5351,Z1064,Z1064⟩,⟨Z1828,Z5752,Z1828,Z1828⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z7774 u116 116),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R Z462 u12 12),Z4940,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u84 Z1225 84),Z5433,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u71 Z2021 71),(R (R Z5866 u51 51) u115 115),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3386⟩,⟨⟨Z657,Z5032,Z657,Z657⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z5525,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z7033 u108 108),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4356,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z873,Z5290,Z873,Z873⟩,⟨(R u65 Z1704 65),Z5669,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2757,(R Z7535 u108 108),Z2757,Z2757⟩⟩,⟨⟨(R u71 Z326 71),Z4584,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1103,Z5370,Z1103,Z1103⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),Z5777,(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,⟨(R u121 Z3057 121),(R (R Z7813 u108 108) u116 116),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R (R Z518 u12 12) u43 43),Z4959,(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨(R u121 Z1274 121),Z5453,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2089 57),Z6848,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3445⟩,⟨⟨(R Z700 u110 110),(R (R Z5049 u51 51) u115 115),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u126 (R u94 Z1542 94) 126),Z5550,(R u126 (R u94 Z1542 94) 126),(R u126 (R u94 Z1542 94) 126)⟩,⟨(R u107 Z2428 107),(R (R Z7133 u28 28) u108 108),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z4060⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4408,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z938 u20 20),Z5314,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1753,(R (R Z5693 u51 51) u115 115),Z1753,Z1753⟩,⟨Z2854,(R Z7629 u108 108),Z2854,Z2854⟩⟩,⟨⟨(R u7 Z342 7),Z4668,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1143 7),(R (R Z5398 u51 51) u115 115),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1919,Z5825,Z1919,Z1919⟩,(R (R (R Z3233 u61 61) u64 64) u191 191)⟩,⟨⟨(R u76 Z584 76),Z4978,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1358,Z5481,Z1358,Z1358⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6895,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3521⟩,⟨⟨(R u71 Z742 71),Z5204,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1565,Z5584,Z1565,Z1565⟩,⟨Z2451,(R Z7261 u108 108),Z2451,Z2451⟩,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4272,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z794,Z5243,Z794,Z794⟩,⟨Z1601,Z5626,Z1601,Z1601⟩,⟨(R u121 Z2550 121),(R Z7353 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z265,Z4468,Z265,Z265⟩,⟨Z1023,Z5338,Z1023,Z1023⟩,⟨(R u107 Z1802 107),Z5730,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R Z7739 u28 28) u116 116),(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u65 Z428 65),Z4732,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1205 u20 20),Z5420,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u7 Z1984 7),Z5852,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3353⟩,⟨⟨Z637,Z5006,Z637,Z637⟩,⟨Z1427,Z5508,Z1427,Z1427⟩,⟨Z2253,(R Z6978 u108 108),Z2253,Z2253⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4318,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z840 65),Z5270,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1659,Z5648,Z1659,Z1659⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),(R Z7444 u28 28),(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4535 u51 51) u115 115),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1073,Z5356,Z1073,Z1073⟩,⟨Z1832,Z5765,Z1832,Z1832⟩,⟨(R u121 Z2961 121),(R Z7780 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z473,Z4945,Z473,Z473⟩,⟨Z1232,(R (R Z5438 u51 51) u115 115),Z1232,Z1232⟩,⟨Z2038,Z5872,Z2038,Z2038⟩,Z3413⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R (R Z5037 u51 51) u115 115),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u94 Z1481 94),Z5529,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2334,Z7059,Z2334,Z2334⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4370,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z891 84),Z5296,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1726,Z5681,Z1726,Z1726⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7584 u108 108),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4631 u51 51) u115 115),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u94 Z1110 94),(R (R Z5377 u51 51) u115 115),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z1876,(R (R Z5781 u51 51) u115 115),Z1876,Z1876⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R Z7825 u104 104) u116 116),(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u107 (R u76 Z526 76) 107),Z4963,(R u107 (R u76 Z526 76) 107),(R u107 (R u76 Z526 76) 107)⟩,⟨(R u121 Z1280 121),Z5458,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2115 121),(R Z6858 u104 104),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3469⟩,⟨⟨(R u7 Z713 7),Z5054,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u94 Z1547 94),Z5566,(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨(R u107 Z2432 107),(R (R Z7163 u104 104) u108 108),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z4072⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4420,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u84 Z948 84),Z5319,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1757,Z5697,Z1757,Z1757⟩,⟨Z2865,(R Z7641 u116 116),Z2865,Z2865⟩⟩,⟨⟨(R u71 Z362 71),Z4681,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1158 71),Z5402,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1923,(R (R Z5831 u51 51) u115 115),Z1923,Z1923⟩,Z3255⟩,⟨⟨(R (R u76 Z595 76) u108 108),Z4984,(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,⟨(R (R Z1365 u28 28) u155 155),Z5485,(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),Z6918,(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,Z3548⟩,⟨⟨(R u71 Z749 71),Z5208,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1580,Z5591,Z1580,Z1580⟩,⟨Z2463,(R Z7289 u108 108),Z2463,Z2463⟩,Z4208⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4288,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z798,Z5251,Z798,Z798⟩,⟨Z1605,Z5632,Z1605,Z1605⟩,⟨Z2563,(R (R Z7358 u28 28) u108 108),Z2563,Z2563⟩⟩,⟨⟨Z270,Z4486,Z270,Z270⟩,⟨Z1046,Z5342,Z1046,Z1046⟩,⟨Z1820,Z5737,Z1820,Z1820⟩,⟨(R (R (R Z2928 u104 104) u118 118) u128 128),(R (R Z7755 u28 28) u108 108),(R (R (R Z2928 u104 104) u118 118) u128 128),(R (R (R Z2928 u104 104) u118 118) u128 128)⟩⟩,⟨⟨Z440,Z4929,Z440,Z440⟩,⟨(R u84 Z1213 84),Z5425,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u7 Z1992 7),(R (R Z5856 u51 51) u115 115),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3372⟩,⟨⟨Z646,Z5014,Z646,Z646⟩,⟨(R u84 (R u76 Z1437 76) 84),Z5514,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R (R Z2264 u12 12) u43 43),(R Z6992 u28 28),(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4328,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z849 65),Z5274,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1689 65),Z5656,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2683,(R Z7450 u28 28),Z2683,Z2683⟩⟩,⟨⟨(R u7 Z316 7),Z4548,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1077,Z5361,Z1077,Z1077⟩,⟨Z1836,(R (R Z5769 u51 51) u115 115),Z1836,Z1836⟩,⟨Z3018,(R (R Z7792 u108 108) u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u76 Z480 76),Z4950,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u57 Z1244 57),Z5444,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2045,Z6764,Z2045,Z2045⟩,Z3420⟩,⟨⟨Z680,Z5041,Z680,Z680⟩,⟨Z1490,Z5539,Z1490,Z1490⟩,⟨(R (R Z2345 u110 110) u125 125),Z7076,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3824⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4380,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z902 84),Z5301,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1741,Z5685,Z1741,Z1741⟩,⟨Z2825,(R Z7591 u28 28),Z2825,Z2825⟩⟩,⟨⟨Z334,Z4648,Z334,Z334⟩,⟨(R u94 Z1119 94),Z5381,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z1898,Z5787,Z1898,Z1898⟩,(R (R (R (R Z3118 u108 108) u116 116) u122 122) u128 128)⟩,⟨⟨(R u107 Z538 107),Z4967,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5465,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6865 u108 108),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3475⟩,⟨⟨(R u7 Z720 7),Z5195,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1556,Z5570,Z1556,Z1556⟩,⟨Z2437,(R Z7178 u28 28),Z2437,Z2437⟩,Z4084⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),Z4428,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨(R u84 Z999 84),Z5324,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1761,(R (R Z5701 u51 51) u115 115),Z1761,Z1761⟩,⟨(R Z2874 u115 115),(R (R Z7650 u28 28) u116 116),(R Z2874 u115 115),(R Z2874 u115 115)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4700 u51 51) u115 115),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1167 71),Z5406,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1931,(R (R Z5838 u51 51) u115 115),Z1931,Z1931⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨Z599,Z4989,Z599,Z599⟩,⟨Z1379,(R (R Z5489 u51 51) u115 115),Z1379,Z1379⟩,⟨(R u107 Z2226 107),(R Z6922 u28 28),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3613⟩,⟨⟨Z772,Z5214,Z772,Z772⟩,⟨Z1585,Z5596,Z1585,Z1585⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),(R Z7303 u108 108),(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,Z4228⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4256,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z782,Z5223,Z782,Z782⟩,⟨Z1591,Z5610,Z1591,Z1591⟩,⟨(R (R (R Z2505 u104 104) u108 108) u128 128),Z7311,(R (R (R Z2505 u104 104) u108 108) u128 128),(R (R (R Z2505 u104 104) u108 108) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4444,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1010 84),Z5329,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1787 u43 43),Z5707,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2884,(R Z7676 u116 116),Z2884,Z2884⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4706 u51 51) u115 115),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1175 71),(R (R Z5411 u51 51) u115 115),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1957,(R (R Z5844 u51 51) u115 115),Z1957,Z1957⟩,Z3318⟩,⟨⟨Z624,Z4996,Z624,Z624⟩,⟨Z1391,Z5496,Z1391,Z1391⟩,⟨(R u107 Z2235 107),Z6937,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4296 u51 51) u115 115),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u76 Z803 76),Z5257,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z5639,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R Z7388 u104 104) u108 108),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z294,(R (R Z4496 u51 51) u115 115),Z294,Z294⟩,⟨Z1058,Z5348,Z1058,Z1058⟩,⟨Z1825,(R (R Z5745 u51 51) u115 115),Z1825,Z1825⟩,⟨(R u57 Z2945 57),Z7769,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z458,Z4935,Z458,Z458⟩,⟨(R u84 Z1221 84),Z5430,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u71 Z2016 71),(R (R Z5863 u51 51) u115 115),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3382⟩,⟨⟨Z652,Z5029,Z652,Z652⟩,⟨Z1464,Z5520,Z1464,Z1464⟩,⟨Z2310,(R Z7005 u108 108),Z2310,Z2310⟩,Z3727⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4350 u51 51) u115 115),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z859,(R (R Z5287 u51 51) u115 115),Z859,Z859⟩,⟨(R u65 Z1700 65),Z5666,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z7522 u28 28),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4572 u51 51) u115 115),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5367,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R (R Z1866 u104 104) u108 108),(R (R Z5774 u51 51) u115 115),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7806 u116 116),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R Z514 u12 12),Z4955,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u121 Z1268 121),Z5450,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2054,(R Z6808 u28 28),Z2054,Z2054⟩,Z3430⟩,⟨⟨(R u94 Z690 94),Z5046,(R u94 Z690 94),(R u94 Z690 94)⟩,⟨(R u126 (R u94 Z1536 94) 126),(R (R Z5546 u51 51) u115 115),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨(R Z2423 u43 43),(R Z7124 u108 108),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3918⟩⟩,⟨⟨⟨Z141,Z4400,Z141,Z141⟩,⟨Z909,Z5309,Z909,Z909⟩,⟨Z1750,Z5690,Z1750,Z1750⟩,⟨Z2839,(R Z7596 u28 28),Z2839,Z2839⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4655 u51 51) u115 115),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1137 7),Z5395,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1905,Z5821,Z1905,Z1905⟩,Z3229⟩,⟨⟨(R u76 Z578 76),(R (R Z4974 u51 51) u115 115),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u94 Z1331 94),Z5470,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2140,(R (R Z6879 u108 108) u116 116),Z2140,Z2140⟩,Z3505⟩,⟨⟨(R u71 Z736 71),Z5201,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1562,(R (R Z5578 u51 51) u115 115),Z1562,Z1562⟩,⟨Z2443,(R Z7236 u116 116),Z2443,Z2443⟩,(R (R Z4104 u51 51) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4264,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z788,Z5239,Z788,Z788⟩,⟨Z1597,Z5615,Z1597,Z1597⟩,⟨(R u121 Z2538 121),(R Z7339 u108 108),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4462,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5334,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1792,Z5713,Z1792,Z1792⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),(R Z7701 u108 108),(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u65 Z422 65),Z4712,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1197,Z5417,Z1197,Z1197⟩,⟨(R (R Z1975 u110 110) u118 118),Z5849,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,Z3326⟩,⟨⟨Z631,Z5000,Z631,Z631⟩,⟨(R u76 Z1423 76),(R (R Z5501 u51 51) u115 115),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R (R u107 Z2239 107) u108 108),(R Z6961 u28 28),(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4309,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z814 1),Z5266,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1640,(R (R Z5644 u51 51) u115 115),Z1640,Z1640⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),(R Z7413 u28 28),(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩⟩,⟨⟨Z298,Z4510,Z298,Z298⟩,⟨Z1067,Z5352,Z1067,Z1067⟩,⟨Z1829,Z5761,Z1829,Z1829⟩,⟨(R u121 Z2955 121),Z7775,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z467 76),Z4941,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u84 Z1226 84),Z5435,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u71 Z2022 71),(R (R Z5867 u51 51) u115 115),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3388⟩,⟨⟨Z663,Z5033,Z663,Z663⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5526,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z7049 u108 108),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3753⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4362,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z882,Z5292,Z882,Z882⟩,⟨Z1712,Z5670,Z1712,Z1712⟩,⟨Z2758,(R (R Z7557 u104 104) u108 108),Z2758,Z2758⟩⟩,⟨⟨(R u71 Z327 71),Z4588,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u94 Z1104 94),Z5372,(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨(R (R (R Z1870 u104 104) u108 108) u116 116),Z5778,(R (R (R Z1870 u104 104) u108 108) u116 116),(R (R (R Z1870 u104 104) u108 108) u116 116)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7815 u116 116),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u76 Z522 76),Z4960,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u121 Z1276 121),Z5454,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2100 57),Z6849,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3446⟩,⟨⟨Z705,(R (R Z5050 u51 51) u115 115),Z705,Z705⟩,⟨(R u126 (R u94 Z1544 94) 126),(R (R Z5561 u51 51) u115 115),(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨Z2429,(R Z7141 u108 108),Z2429,Z2429⟩,Z4064⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4412,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R (R Z940 u20 20) u51 51),Z5315,(R (R Z940 u20 20) u51 51),(R (R Z940 u20 20) u51 51)⟩,⟨Z1754,Z5694,Z1754,Z1754⟩,⟨Z2855,(R Z7633 u28 28),Z2855,Z2855⟩⟩,⟨⟨(R u7 Z343 7),Z4672,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1145 7),Z5399,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1920,Z5826,Z1920,Z1920⟩,(R (R (R Z3234 u61 61) u64 64) u191 191)⟩,⟨⟨(R u76 Z589 76),Z4979,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R (R Z1362 u28 28) u155 155),Z5482,(R (R Z1362 u28 28) u155 155),(R (R Z1362 u28 28) u155 155)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6901,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3524⟩,⟨⟨(R u71 Z745 71),Z5205,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1566,Z5586,Z1566,Z1566⟩,⟨Z2454,(R Z7263 u116 116),Z2454,Z2454⟩,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4284,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u76 Z795 76),Z5245,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1602,(R (R Z5627 u51 51) u115 115),Z1602,Z1602⟩,⟨(R u121 Z2551 121),(R Z7355 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z267,Z4474,Z267,Z267⟩,⟨Z1028,Z5339,Z1028,Z1028⟩,⟨(R Z1814 u115 115),(R (R Z5733 u51 51) u115 115),(R Z1814 u115 115),(R Z1814 u115 115)⟩,⟨(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128),(R Z7740 u28 28),(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128),(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z430 65),Z4921,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1207 u20 20),Z5421,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u7 Z1986 7),(R (R Z5853 u51 51) u115 115),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3355⟩,⟨⟨Z638,(R (R Z5007 u51 51) u115 115),Z638,Z638⟩,⟨(R u84 (R u76 Z1428 76) 84),Z5509,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨Z2254,(R Z6980 u116 116),Z2254,Z2254⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4320,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z843 65),Z5271,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1663 1),Z5650,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2677,(R Z7446 u28 28),Z2677,Z2677⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4536 u51 51) u115 115),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1074,Z5357,Z1074,Z1074⟩,⟨Z1833,Z5766,Z1833,Z1833⟩,⟨(R u121 Z2962 121),Z7781,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z477 76),Z4946,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1235,Z5441,Z1235,Z1235⟩,⟨Z2041,(R Z6727 u108 108),Z2041,Z2041⟩,Z3415⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5038,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1484,Z5530,Z1484,Z1484⟩,⟨Z2336,(R Z7064 u108 108),Z2336,Z2336⟩,Z3795⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4372,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z892 84),Z5297,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1729,(R (R Z5682 u51 51) u115 115),Z1729,Z1729⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7588 u28 28),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4632 u51 51) u115 115),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u94 Z1113 94),Z5378,(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨Z1879,(R (R Z5782 u51 51) u115 115),Z1879,Z1879⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R Z7828 u108 108) u116 116),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u107 (R u76 Z529 76) 107),Z4964,(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,⟨Z1282,(R (R Z5459 u51 51) u115 115),Z1282,Z1282⟩,⟨(R u121 Z2117 121),(R Z6859 u108 108),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3470⟩,⟨⟨(R u7 Z714 7),Z5056,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1553,(R (R Z5567 u51 51) u115 115),Z1553,Z1553⟩,⟨(R u107 Z2433 107),(R (R Z7168 u108 108) u116 116),(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z4074⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z4421,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R Z969 u115 115),Z5320,(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z1758,(R (R Z5698 u51 51) u115 115),Z1758,Z1758⟩,⟨Z2866,(R Z7643 u28 28),Z2866,Z2866⟩⟩,⟨⟨(R u71 Z363 71),Z4683,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1161 71),(R (R Z5403 u51 51) u115 115),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1924,Z5833,Z1924,Z1924⟩,Z3256⟩,⟨⟨(R (R u76 Z596 76) u108 108),Z4985,(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨(R (R Z1366 u28 28) u155 155),Z5486,(R (R Z1366 u28 28) u155 155),(R (R Z1366 u28 28) u155 155)⟩,⟨(R (R Z2186 u108 108) u122 122),Z6919,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,Z3550⟩,⟨⟨(R u71 Z751 71),Z5210,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1581,Z5592,Z1581,Z1581⟩,⟨Z2472,(R Z7297 u28 28),Z2472,Z2472⟩,Z4212⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4292,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z799,Z5252,Z799,Z799⟩,⟨Z1606,(R (R Z5633 u51 51) u115 115),Z1606,Z1606⟩,⟨Z2564,(R (R Z7360 u28 28) u116 116),Z2564,Z2564⟩⟩,⟨⟨Z271,Z4488,Z271,Z271⟩,⟨Z1047,Z5344,Z1047,Z1047⟩,⟨Z1821,(R (R Z5738 u51 51) u115 115),Z1821,Z1821⟩,⟨(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128),(R (R Z7757 u28 28) u116 116),(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128),(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z446,Z4931,Z446,Z446⟩,⟨(R u84 Z1215 84),(R (R Z5426 u51 51) u115 115),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u7 Z1993 7),Z5858,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3373⟩,⟨⟨Z647,Z5015,Z647,Z647⟩,⟨(R u84 Z1438 84),Z5515,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R Z2266 u12 12) u43 43),(R (R Z6996 u28 28) u104 104),(R (R Z2266 u12 12) u43 43),(R (R Z2266 u12 12) u43 43)⟩,Z3692⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4332,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z851 65),Z5275,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1692 65),(R (R Z5658 u51 51) u115 115),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2692 u20 20),(R Z7491 u28 28),(R Z2692 u20 20),(R Z2692 u20 20)⟩⟩,⟨⟨(R u7 Z317 7),Z4560,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1079,Z5362,Z1079,Z1079⟩,⟨Z1837,Z5770,Z1837,Z1837⟩,⟨(R u57 Z3019 57),(R Z7793 u108 108),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u76 Z481 76),Z4951,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u57 Z1245 57),Z5446,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2047,(R Z6769 u28 28),Z2047,Z2047⟩,Z3422⟩,⟨⟨Z683,(R (R Z5042 u51 51) u115 115),Z683,Z683⟩,⟨(R Z1499 u125 125),Z5540,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7097 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3854⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4382,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z903 84),Z5302,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1743,Z5686,Z1743,Z1743⟩,⟨Z2827,(R (R Z7592 u28 28) u104 104),Z2827,Z2827⟩⟩,⟨⟨(R u7 Z335 7),Z4651,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1125 u118 118),Z5391,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1899,Z5788,Z1899,Z1899⟩,(R (R (R Z3119 u116 116) u122 122) u128 128)⟩,⟨⟨(R u76 Z573 76),Z4969,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5466,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6867 u116 116),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3491⟩,⟨⟨(R u7 Z722 7),Z5196,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1557,Z5571,Z1557,Z1557⟩,⟨(R u107 Z2438 107),(R Z7184 u108 108),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z4092⟩⟩,⟨⟨⟨Z194,Z4430,Z194,Z194⟩,⟨(R u84 Z1001 84),Z5325,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1762,Z5703,Z1762,Z1762⟩,⟨Z2875,Z7652,Z2875,Z2875⟩⟩,⟨⟨(R Z386 u104 104),(R (R Z4701 u51 51) u115 115),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u71 Z1169 71),Z5407,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1937,Z5839,Z1937,Z1937⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨Z603,Z4990,Z603,Z603⟩,⟨Z1381,Z5491,Z1381,Z1381⟩,⟨(R u107 Z2228 107),Z6923,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3632⟩,⟨⟨Z773,Z5216,Z773,Z773⟩,⟨Z1586,Z5597,Z1586,Z1586⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),Z7307,(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,(R (R Z4236 u51 51) u115 115)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30922 ok30922)
