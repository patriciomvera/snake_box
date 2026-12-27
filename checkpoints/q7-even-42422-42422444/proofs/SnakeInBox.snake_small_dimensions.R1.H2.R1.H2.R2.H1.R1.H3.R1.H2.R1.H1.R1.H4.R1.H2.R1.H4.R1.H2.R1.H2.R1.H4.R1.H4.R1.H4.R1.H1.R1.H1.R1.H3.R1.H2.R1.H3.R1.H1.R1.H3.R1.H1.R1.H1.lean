import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s33018 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473717) (lf 8191246172719034187814) (lf 57349)) (node (lf 8338730055520019054755) (lf 1117009264881107028) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 140200551833775) (lf 9371909858729212428340) (lf 140200551833775) (lf 140200551833775)) (node (lf 122610245099727) (lf 111059801817096) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 13490135177) (lf 3342697) (lf 14899675230) (lf 13490135177)) (node (lf 6862972516324592599178) (lf 7822320290746845429784) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1026937276696404100) (lf 1026922976333365306) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1108016365720846534) (lf 1071933684510949388) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 10134659219) (lf 12483354682) (lf 10134659219) (lf 10134659219)) (node (lf 1581233) (lf 119859250413626) (lf 1581233) (lf 1581233)) (node (lf 6376005711) (lf 1144037459110920268) (lf 6376005711) (lf 6376005711)) (node (lf 1728691) (lf 855766399552307222) (lf 1728691) (lf 1728691))) (node (node (lf 101715631349909) (lf 1116991672695062580) (lf 101715631349909) (lf 101715631349909)) (node (lf 101717107974297) (lf 9150395803058917769260) (lf 101717107974297) (lf 101717107974297)) (node (lf 52232641470535) (lf 1103503967650562116) (lf 52232641470535) (lf 52232641470535)) (node (lf 3449251) (lf 936849888300892192) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1204363) (lf 3244351) (lf 7453376411968333201450) (lf 1204363)) (node (lf 12148056197) (lf 1144037459715145824) (lf 12148056197) (lf 12148056197)) (node (lf 106115691323553) (lf 8264979114614571089974) (lf 106115691323553) (lf 106115691323553)) (node (lf 123710025212113) (lf 7453178237092054122508) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 79174300680324) (lf 3449251) (lf 114361960628286) (lf 79174300680324)) (node (lf 103915728511141) (lf 8412724187497681911832) (lf 103915728511141) (lf 103915728511141)) (node (lf 118211393167559) (lf 900825483691229248) (lf 118211393167559) (lf 118211393167559)) (node (lf 15235375275) (lf 7453250299084138692628) (lf 15235375275) (lf 15235375275))) (node (node (lf 83418980840614172431630340) (lf 14362402902) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12550824099) (lf 13422395464) (lf 12550824099) (lf 12550824099)) (node (lf 16040714439) (lf 9371972926716181774420) (lf 16040714439) (lf 16040714439)) (node (lf 7986667575) (lf 6051252716781923729434) (lf 7986667575) (lf 7986667575))) (node (node (lf 102264984453258) (lf 1035927978913873974) (lf 102264984453258) (lf 102264984453258)) (node (lf 34638576050203) (lf 9150449846254446313516) (lf 34638576050203) (lf 34638576050203)) (node (lf 1108007568553951382) (lf 828744803935240200) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3211535) (lf 891800694129475616) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4630814725) (lf 3293511) (lf 7453376415266868084784) (lf 4630814725)) (node (lf 12282355879) (lf 116558433779736) (lf 12282355879) (lf 12282355879)) (node (lf 13356277955) (lf 1026920777310109750) (lf 13356277955) (lf 13356277955)) (node (lf 15504007363) (lf 7305676342096147333132) (lf 15504007363) (lf 15504007363))) (node (node (lf 1695883) (lf 136348502523915) (lf 111063962566726) (lf 1695883)) (node (lf 7449468971) (lf 119858310889516) (lf 7449468971) (lf 7449468971)) (node (lf 57729259986953) (lf 8486511185782886891584) (lf 57729259986953) (lf 57729259986953)) (node (lf 1958063) (lf 122055723565076) (lf 1958063) (lf 1958063))) (node (node (lf 30238650343447) (lf 16644104312) (lf 30238650343447) (lf 30238650343447)) (node (lf 9002857884217955877012) (lf 17046683724) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1728595) (lf 9371972933313251541088) (lf 1728595) (lf 1728595)) (node (lf 25233924200) (lf 104463939911706) (lf 25233924200) (lf 25233924200))) (node (node (lf 53330676293663) (lf 1144016568389681163) (lf 53330676293663) (lf 53330676293663)) (node (lf 12953559227) (lf 9150566939844758159404) (lf 12953559227) (lf 12953559227)) (node (lf 122610245066907) (lf 87970057289736) (lf 122610245066907) (lf 122610245066907)) (node (lf 3522841) (lf 7453277329477995986980) (lf 3522841) (lf 3522841)))) (node (node (node (lf 319495) (lf 3490139) (lf 891820490707484740) (lf 319495)) (node (lf 96768164659336) (lf 6863008534118911098904) (lf 96768164659336) (lf 96768164659336)) (node (lf 55531042054213) (lf 9371981917422762115126) (lf 55531042054213) (lf 55531042054213)) (node (lf 134155788124324) (lf 8191210129628363997196) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 9731940489) (lf 981868290710913048) (lf 14899019870) (lf 9731940489)) (node (lf 35737416605713) (lf 139650057355316) (lf 35737416605713) (lf 35737416605713)) (node (lf 114362699792520) (lf 9150566955237920948296) (lf 114362699792520) (lf 114362699792520)) (node (lf 1704112) (lf 7305658333195195957270) (lf 1704112) (lf 1704112))) (node (node (lf 1253401) (lf 819754097288069172) (lf 1253401) (lf 1253401)) (node (lf 135802505339063) (lf 139652607492186) (lf 135802505339063) (lf 135802505339063)) (node (lf 14698569923) (lf 1103503965234642976) (lf 14698569923) (lf 14698569923)) (node (lf 140204310388927) (lf 8191093047033168429088) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1008911880453030032) (lf 1008916276754251848) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 69823350956063) (lf 8412616116499787612212) (lf 69823350956063) (lf 69823350956063)) (node (lf 53332690001951) (lf 12349145096) (lf 53332690001951) (lf 53332690001951)) (node (lf 3309863) (lf 7453250308979743342630) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 286727) (lf 3408183) (lf 11140923430) (lf 286727)) (node (lf 29140078338053) (lf 1026938371845161046) (lf 29140078338053) (lf 29140078338053)) (node (lf 1144019871287656622) (lf 9150566944242804670516) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1008928926708973774) (lf 114358336749576) (lf 1008928926708973774) (lf 1008928926708973774))) (node (node (lf 221195) (lf 3342703) (lf 7305793463174249873470) (lf 221195)) (node (lf 3288703019) (lf 1026904284635693080) (lf 3288703019) (lf 3288703019)) (node (lf 56630151028807) (lf 8265096210403906191418) (lf 56630151028807) (lf 56630151028807)) (node (lf 1108016365720617126) (lf 675621314945531924) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 10403111059) (lf 12885426187) (lf 10403111059) (lf 10403111059)) (node (lf 3691421747) (lf 136351925076026) (lf 3691421747) (lf 3691421747)) (node (lf 7449731147) (lf 1144040757645852748) (lf 7449731147) (lf 7449731147)) (node (lf 2007253) (lf 8191246163922941165590) (lf 2007253) (lf 2007253))) (node (node (lf 720660063086346376) (lf 837769595309211702) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12416639129) (lf 819749695282135084) (lf 12416639129) (lf 12416639129)) (node (lf 12618104422856248672326) (lf 16443375696) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3383707) (lf 7305766425083811184672) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597587) (lf 3375425) (lf 909820590197129258) (lf 1597587)) (node (lf 125905692565637) (lf 1144039658134208519) (lf 125905692565637) (lf 125905692565637)) (node (lf 869299194305118384) (lf 9371783759039157452854) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 123709958095008) (lf 7453205258689818394636) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 139271) (lf 3187075) (lf 108864805060676) (lf 139271)) (node (lf 846773498580123812) (lf 8486529178191163850776) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 127008023109831) (lf 1008911876090331200) (lf 127008023109831) (lf 127008023109831)) (node (lf 15168258218) (lf 855785094202769428) (lf 15168258218) (lf 15168258218))) (node (node (lf 99516071190661) (lf 14630469643) (lf 99516071190661) (lf 99516071190661)) (node (lf 169328347856932) (lf 123158724870216) (lf 169328347856932) (lf 169328347856932)) (node (lf 53331750395977) (lf 9150593984532266614870) (lf 53331750395977) (lf 53331750395977)) (node (lf 16712130743) (lf 7453223280784909303834) (lf 16712130743) (lf 16712130743))) (node (node (lf 2214846491) (lf 864793392096739386) (lf 2214846491) (lf 2214846491)) (node (lf 1414164371814563866) (lf 954857684640301100) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1794139) (lf 675614717875765256) (lf 1794139) (lf 1794139)) (node (lf 3326223) (lf 909815092638990368) (lf 3326223) (lf 3326223)))) (node (node (node (lf 11074084997) (lf 3375445) (lf 8191264192615101841456) (lf 11074084997)) (node (lf 11879637157) (lf 125354526933016) (lf 11879637157) (lf 11879637157)) (node (lf 13624729795) (lf 8412670160794827784246) (lf 13624729795) (lf 13624729795)) (node (lf 1876069) (lf 7453277316283856453644) (lf 1876069) (lf 1876069))) (node (node (lf 927837190414745734) (lf 10200743947) (lf 13288407110) (lf 927837190414745734)) (node (lf 11879702699) (lf 136350985551916) (lf 11879702699) (lf 11879702699)) (node (lf 57729796874249) (lf 9150611986836148224064) (lf 57729796874249) (lf 57729796874249)) (node (lf 17114718415) (lf 7305604289999667413014) (lf 17114718415) (lf 17114718415))) (node (node (lf 84023517438318590189256710) (lf 17046683659) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 30239992635415) (lf 125358553464916) (lf 30239992635415) (lf 30239992635415)) (node (lf 6107619411) (lf 9372063008604333998182) (lf 6107619411) (lf 6107619411)) (node (lf 136905708437688) (lf 7453376403172240179226) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 10625612834976808763408) (lf 105562445021248) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 12953559213) (lf 819754093328646196) (lf 12953559213) (lf 12953559213)) (node (lf 999920078253801626) (lf 90169080578056) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3277083) (lf 12349374500) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1368199) (lf 3277151) (lf 107764488405060) (lf 1368199)) (node (lf 1400875) (lf 8412535036313332006936) (lf 1400875) (lf 1400875)) (node (lf 117111478853827) (lf 7896071256936496496698) (lf 117111478853827) (lf 117111478853827)) (node (lf 57731273252903) (lf 108861046964236) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 10805715081) (lf 1035911486239457304) (lf 10805715081) (lf 10805715081)) (node (lf 1369129474381430800) (lf 12214435894) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 13893198019) (lf 1026937269984591948) (lf 13893198019) (lf 13893198019)) (node (lf 811059) (lf 93468555034646) (lf 811059) (lf 811059))) (node (node (lf 18143619751945) (lf 837768496066019380) (lf 18143619751945) (lf 18143619751945)) (node (lf 105015642841239) (lf 139653010145376) (lf 105015642841239) (lf 105015642841239)) (node (lf 186922681647172) (lf 16443064362) (lf 186922681647172) (lf 186922681647172)) (node (lf 140204243271870) (lf 91270202834976) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 2886000675) (lf 1144024265575612488) (lf 2886000675) (lf 2886000675)) (node (lf 96114251527134608856825886) (lf 981883680853688372) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 69825364451415) (lf 7305766411889671651336) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244331) (lf 792724800862027814) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522871) (lf 792726999885283370) (lf 77978150488493595035746308)) (node (lf 10773348923200854310916) (lf 1026940568519524363) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 175926223028272) (lf 8486529193584326639668) (lf 175926223028272) (lf 175926223028272)) (node (lf 1144036915530088654) (lf 130851011411976) (lf 1144036915530088654) (lf 1144036915530088654))) (node (node (lf 1269899) (lf 3424627) (lf 7453376422963449479230) (lf 1269899)) (node (lf 26941055082509) (lf 8486457120597125791768) (lf 26941055082509) (lf 26941055082509)) (node (lf 56630687883331) (lf 8412724206189379584058) (lf 56630687883331) (lf 56630687883331)) (node (lf 66527500755017) (lf 7453205263087864905748) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 14161240211) (lf 622599) (lf 14161240211) (lf 14161240211)) (node (lf 3959873587) (lf 116561118134336) (lf 3959873587) (lf 3959873587)) (node (lf 14027448523) (lf 9371909876321398472788) (lf 14027448523) (lf 14027448523)) (node (lf 8121147495) (lf 111060741341206) (lf 8121147495) (lf 8121147495))) (node (node (lf 828750302635262088) (lf 100064618446902) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 106115288703129) (lf 9371765739143089799212) (lf 106115288703129) (lf 106115288703129)) (node (lf 103367511432038389123694614) (lf 134705073422430) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3260681) (lf 7305793446681575456800) (lf 3260681) (lf 3260681)))) (node (node (node (lf 872488965) (lf 3522881) (lf 130853293113386) (lf 872488965)) (node (lf 56628540203047) (lf 1144050653854679160) (lf 56628540203047) (lf 56628540203047)) (node (lf 869298094524989600) (lf 8265006136212335362102) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1859683) (lf 90169349013516) (lf 1859683) (lf 1859683))) (node (node (lf 647199) (lf 3383707) (lf 909834883848290372) (lf 647199)) (node (lf 846773498580074636) (lf 9372062965723380514840) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 8486466157489772093574) (lf 1144019866924712000) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 630829) (lf 7453340371076686266388) (lf 630829) (lf 630829))) (node (node (lf 810731505810817156) (lf 15033171979) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 103915996995733) (lf 139651399532616) (lf 103915996995733) (lf 103915996995733)) (node (lf 123709085573321) (lf 9371981935014948159574) (lf 123709085573321) (lf 123709085573321)) (node (lf 16577781975) (lf 7453250302382673575962) (lf 16577781975) (lf 16577781975))) (node (node (lf 2080595991) (lf 981886982677020730) (lf 2080595991) (lf 2080595991)) (node (lf 105015911276715) (lf 1144008871808434220) (lf 105015911276715) (lf 105015911276715)) (node (lf 1558297154224275482) (lf 7674539163777948139528) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3162391) (lf 122056528871456) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13221601413) (lf 3539285) (lf 11812012080) (lf 13221601413)) (node (lf 11879637129) (lf 7084324427007554584600) (lf 11879637129) (lf 11879637129)) (node (lf 15235375299) (lf 9371909859828724056118) (lf 15235375299) (lf 15235375299)) (node (lf 7047258149) (lf 882806691430170636) (lf 7047258149) (lf 7047258149))) (node (node (lf 3288473613) (lf 819738704125280280) (lf 936859780147445834) (lf 3288473613)) (node (lf 11745452199) (lf 109963242962996) (lf 11745452199) (lf 11745452199)) (node (lf 114912455614661) (lf 963880277192048712) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040911023) (lf 828750302432985110) (lf 16040911023) (lf 16040911023))) (node (node (lf 118207768879251) (lf 900814492534374444) (lf 118207768879251) (lf 118207768879251)) (node (lf 11437512784544503578646) (lf 119861129461846) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6107586579) (lf 16442785800) (lf 6107586579) (lf 6107586579)) (node (lf 1810621) (lf 909811794104107034) (lf 1810621) (lf 1810621))) (node (node (lf 106113677861009) (lf 1026926277217255488) (lf 106113677861009) (lf 106113677861009)) (node (lf 35738356244535) (lf 8412535051706494795828) (lf 35738356244535) (lf 35738356244535)) (node (lf 14832853205) (lf 7453250292487068925960) (lf 14832853205) (lf 14832853205)) (node (lf 3244321) (lf 7453376408669798318116) (lf 3244321) (lf 3244321)))) (node (node (node (lf 79791760533807327459983364) (lf 3408225) (lf 999907981276201030) (lf 79791760533807327459983364)) (node (lf 10994520702000933650442) (lf 837753098675372056) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 117111478853765) (lf 9150449853951027707962) (lf 117111478853765) (lf 117111478853765)) (node (lf 108203214755541699262988326) (lf 7674755338759085572108) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 14027071633) (lf 11543863340) (lf 14027071633) (lf 14027071633)) (node (lf 12953460911) (lf 125356540198966) (lf 12953460911) (lf 12953460911)) (node (lf 44535388921925) (lf 981902372551442508) (lf 44535388921925) (lf 44535388921925)) (node (lf 2007267) (lf 909828289865531414) (lf 2007267) (lf 2007267))) (node (node (lf 1261025489527668744) (lf 954862086109429812) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 135802505322647) (lf 136354877866086) (lf 135802505322647) (lf 135802505322647)) (node (lf 117112149942421) (lf 134703731900490) (lf 117112149942421) (lf 117112149942421)) (node (lf 3162371) (lf 93469226123296) (lf 3162371) (lf 3162371))) (node (node (lf 11476967587) (lf 123151745384459) (lf 11476967587) (lf 11476967587)) (node (lf 106115691405487) (lf 1116991671688069172) (lf 106115691405487) (lf 106115691405487)) (node (lf 105785658228184424395685918) (lf 8191210127429340741640) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3178801) (lf 12349390886) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1335429) (lf 3506491) (lf 101166479114282) (lf 1335429)) (node (lf 125905692565667) (lf 1035951068658057312) (lf 125905692565667) (lf 125905692565667)) (node (lf 106115691421881) (lf 9371981916323250487348) (lf 106115691421881) (lf 106115691421881)) (node (lf 193520556818464) (lf 5903633720499123699724) (lf 193520556818464) (lf 193520556818464))) (node (node (lf 9887797105876965343236) (lf 3252619) (lf 7674755366246876266558) (lf 9887797105876965343236)) (node (lf 97318390292645) (lf 9371909843336049639448) (lf 97318390292645) (lf 97318390292645)) (node (lf 98531217821735768226848774) (lf 9150611983537613340730) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1621361843598295112) (lf 7453223277486374420500) (lf 1621361843598295112) (lf 1621361843598295112))) (node (node (lf 46732801155093) (lf 14227767303) (lf 46732801155093) (lf 46732801155093)) (node (lf 12148170899) (lf 125357211287616) (lf 12148170899) (lf 12148170899)) (node (lf 13893198023) (lf 8412724220483030745172) (lf 13893198023) (lf 13893198023)) (node (lf 8523800663) (lf 10067181590) (lf 8523800663) (lf 8523800663))) (node (node (lf 10404224882845061103626) (lf 1008906378532012039) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 16711688377) (lf 9371783753541599313964) (lf 16711688377) (lf 16711688377)) (node (lf 135804653068439) (lf 7453151213295266594824) (lf 135804653068439) (lf 135804653068439)) (node (lf 3195149) (lf 7453376406470775062560) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1409392645) (lf 3162439) (lf 101166881767472) (lf 1409392645)) (node (lf 10847144912193109417990) (lf 102264782405656) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 5033746499) (lf 9371846809433940754486) (lf 5033746499) (lf 5033746499)) (node (lf 1876195) (lf 7453232280287582666764) (lf 1876195) (lf 1876195))) (node (node (lf 1187975) (lf 3539327) (lf 13154189380) (lf 1187975)) (node (lf 4228259887) (lf 109962706092076) (lf 4228259887) (lf 4228259887)) (node (lf 57729259987013) (lf 8412679173491640680512) (lf 57729259987013) (lf 57729259987013)) (node (lf 1648378493358686254) (lf 7674755343157132083220) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 954862087049461892) (lf 15301959780) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 103915996881045) (lf 15033172044) (lf 103915996881045) (lf 103915996881045)) (node (lf 123709085524113) (lf 9150612001129799385178) (lf 123709085524113) (lf 123709085524113)) (node (lf 2039929) (lf 909828290133966874) (lf 2039929) (lf 2039929))) (node (node (lf 6375596055) (lf 1035930177937129530) (lf 6375596055) (lf 6375596055)) (node (lf 855787295844221082) (lf 8265105209906579554348) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 122610379350219) (lf 7231844327605877866504) (lf 122610379350219) (lf 122610379350219)) (node (lf 3293463) (lf 7453232293481722200100) (lf 3293463) (lf 3293463)))) (node (node (node (lf 7231862348606289805445) (lf 3490135) (lf 909831590682116158) (lf 7231862348606289805445)) (node (lf 12416491657) (lf 9371720692151699734552) (lf 12416491657) (lf 12416491657)) (node (lf 46734412128323) (lf 9371954895824997842998) (lf 46734412128323) (lf 46734412128323)) (node (lf 125909316706469) (lf 999900281742016524) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 5435957257) (lf 900803497418096664) (lf 130855440597066) (lf 5435957257)) (node (lf 16040452263) (lf 123157382692916) (lf 16040452263) (lf 16040452263)) (node (lf 114362699792580) (lf 8043744296414825070664) (lf 114362699792580) (lf 114362699792580)) (node (lf 1949904) (lf 720658410730946582) (lf 1949904) (lf 1949904))) (node (node (lf 963853893275631750) (lf 1026915279751708683) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 101717107957927) (lf 139652339056726) (lf 101717107957927) (lf 101717107957927)) (node (lf 14295916691) (lf 16442884116) (lf 14295916691) (lf 14295916691)) (node (lf 1720444884563640414) (lf 10335617050) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 105563922038928) (lf 1144019867797536832) (lf 105563922038928) (lf 105563922038928)) (node (lf 35738356211759) (lf 8412580087702768582708) (lf 35738356211759) (lf 35738356211759)) (node (lf 53332690034775) (lf 882806691161735176) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162407) (lf 114360215797796) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10268778629) (lf 3539297) (lf 13557497930) (lf 10268778629)) (node (lf 12550774955) (lf 8265006119719660945432) (lf 12550774955) (lf 12550774955)) (node (lf 954873085387358340) (lf 954865381221695546) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 135805726941383) (lf 114358605185036) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1812111379) (lf 12214919222) (lf 1812111379) (lf 1812111379)) (node (lf 106114751766673) (lf 105565599039546) (lf 106114751766673) (lf 106114751766673)) (node (lf 44535388872717) (lf 1144031961552699468) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023635) (lf 7305766419586253045782) (lf 2023635) (lf 2023635))) (node (node (lf 88520954929289) (lf 981883680853491723) (lf 88520954929289) (lf 88520954929289)) (node (lf 9076626847213796245654) (lf 7822230229749414133804) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1098995421161226388) (lf 1103503967247908926) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3252619) (lf 855785095008075808) (lf 3252619) (lf 3252619))) (node (node (lf 12013854883) (lf 136348502523980) (lf 12013854883) (lf 12013854883)) (node (lf 140200686117039) (lf 8043744285419708792884) (lf 140200686117039) (lf 140200686117039)) (node (lf 140202833862875) (lf 7453376393276635529224) (lf 140202833862875) (lf 140202833862875)) (node (lf 3309873) (lf 104464745218086) (lf 3309873) (lf 3309873)))))) (node (node (node (node (node (lf 155653) (lf 3506485) (lf 111061815083046) (lf 155653)) (node (lf 1351717) (lf 1117009265149542484) (lf 1351717) (lf 1351717)) (node (lf 864796144299327662) (lf 8265123228703135580212) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 140202699612375) (lf 8191264170624869285896) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 7379382255801213173892) (lf 3244399) (lf 1507432) (lf 7379382255801213173892)) (node (lf 1417261) (lf 8412616101106624823320) (lf 1417261) (lf 1417261)) (node (lf 1630279) (lf 1035930175722324026) (lf 1630279) (lf 1630279)) (node (lf 1108016365720846502) (lf 828744804740546580) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 10403094675) (lf 12482723851) (lf 10403094675) (lf 10403094675)) (node (lf 1450129) (lf 123157785346106) (lf 1450129) (lf 1450129)) (node (lf 7449747535) (lf 1035953265466703948) (lf 7449747535) (lf 7449747535)) (node (lf 1108019663920054450) (lf 107762206408726) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 101715094446217) (lf 1116991672963498036) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953526455) (lf 9371756731943835041836) (lf 12953526455) (lf 12953526455)) (node (lf 52232641470487) (lf 134703328591940) (lf 52232641470487) (lf 52232641470487)) (node (lf 3457285) (lf 12349341728) (lf 3457285) (lf 3457285)))) (node (node (node (lf 1335435) (lf 3277119) (lf 108863060230186) (lf 1335435)) (node (lf 15369412773) (lf 1035953267681312868) (lf 15369412773) (lf 15369412773)) (node (lf 106115557171361) (lf 8412553067204515938358) (lf 106115557171361) (lf 106115557171361)) (node (lf 123710025113761) (lf 84671790792716) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 94567664820362) (lf 3473785) (lf 122058542137406) (lf 94567664820362)) (node (lf 97318390243469) (lf 8486511163792654336024) (lf 97318390243469) (lf 97318390243469)) (node (lf 127008023060679) (lf 8412616123096857378880) (lf 127008023060679) (lf 127008023060679)) (node (lf 15973761226) (lf 93468420816916) (lf 15973761226) (lf 15973761226))) (node (node (lf 99516071190675) (lf 14362001419) (lf 99516071190675) (lf 99516071190675)) (node (lf 12550824083) (lf 116561655005256) (lf 12550824083) (lf 12550824083)) (node (lf 16040845519) (lf 8412697199984778100822) (lf 16040845519) (lf 16040845519)) (node (lf 17114800375) (lf 7453205266386399789082) (lf 17114800375) (lf 17114800375))) (node (node (lf 119857170497674) (lf 1116992772206690358) (lf 119857170497674) (lf 119857170497674)) (node (lf 32439015923739) (lf 9371810775139363586092) (lf 32439015923739) (lf 32439015923739)) (node (lf 1108003719927611542) (lf 7305586267904576503816) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3244303) (lf 7674755349754201849888) (lf 3244303) (lf 3244303)))) (node (node (node (lf 78582687194285503361908741) (lf 3457353) (lf 108863462883376) (lf 78582687194285503361908741)) (node (lf 15503646887) (lf 117657945423896) (lf 15503646887) (lf 15503646887)) (node (lf 13624713411) (lf 1035927976699068470) (lf 13624713411) (lf 13624713411)) (node (lf 15504007331) (lf 7453250294686092181516) (lf 15504007331) (lf 15504007331))) (node (node (lf 1433735) (lf 139647037456395) (lf 8191264204709729747014) (lf 1433735)) (node (lf 4228243495) (lf 123156845821996) (lf 4228243495) (lf 4228243495)) (node (lf 57729796874309) (lf 9150593972437638709312) (lf 57729796874309) (lf 57729796874309)) (node (lf 17114718439) (lf 9932963860) (lf 17114718439) (lf 17114718439))) (node (node (lf 47832447000599) (lf 16643981323) (lf 47832447000599) (lf 47832447000599)) (node (lf 9002857885867424645268) (lf 117661971955796) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5839167571) (lf 9372063005305799114848) (lf 5839167571) (lf 5839167571)) (node (lf 16712122612) (lf 8191210137324945391642) (lf 16712122612) (lf 16712122612))) (node (node (lf 35736342700049) (lf 1144016569262653498) (lf 35736342700049) (lf 35736342700049)) (node (lf 12685107381) (lf 8412724198492798189612) (lf 12685107381) (lf 12685107381)) (node (lf 122610245001371) (lf 8191075019440519381000) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162395) (lf 96768029491236) (lf 3162395) (lf 3162395)))) (node (node (node (lf 581639) (lf 3539291) (lf 909834889216999492) (lf 581639)) (node (lf 101166211170440) (lf 7084369463003828371480) (lf 101166211170440) (lf 101166211170440)) (node (lf 55531042086981) (lf 9372062982216054931510) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892455) (lf 7453367388276404027404) (lf 1892455) (lf 1892455))) (node (node (lf 10805715085) (lf 1008889888475185176) (lf 15972810856) (lf 10805715085)) (node (lf 11215908654132681342992) (lf 102266795671606) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 114362699776136) (lf 9371927884122838220872) (lf 114362699776136) (lf 114362699776136)) (node (lf 974947) (lf 7453232285785140805654) (lf 974947) (lf 974947))) (node (node (lf 18143619768341) (lf 819754091852234763) (lf 18143619768341) (lf 18143619768341)) (node (lf 101717107859607) (lf 125359358771296) (lf 101717107859607) (lf 101717107859607)) (node (lf 14698569875) (lf 1103492970386636836) (lf 14698569875) (lf 14698569875)) (node (lf 140204310257855) (lf 828753601639006240) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 2617548835) (lf 1026930675263766600) (lf 2617548835) (lf 2617548835)) (node (lf 34638576148511) (lf 9150485879449511854132) (lf 34638576148511) (lf 34638576148511)) (node (lf 69825498701903) (lf 999900281473581064) (lf 69825498701903) (lf 69825498701903)) (node (lf 3326247) (lf 93469628776486) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 286739) (lf 3424567) (lf 130853024677926) (lf 286739)) (node (lf 55528894341157) (lf 1035945571099918422) (lf 55528894341157) (lf 55528894341157)) (node (lf 1144019321196298414) (lf 9371927873127721943092) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1144037465621479638) (lf 8191291192222633558024) (lf 1144037465621479638) (lf 1144037465621479638))) (node (node (lf 352267) (lf 3482023) (lf 7453367415764194721854) (lf 352267)) (node (lf 24741897609229) (lf 1116976278525280280) (lf 24741897609229) (lf 24741897609229)) (node (lf 56630687899719) (lf 8486457139288823463994) (lf 56630687899719) (lf 56630687899719)) (node (lf 9076870067985174806694) (lf 7453178241490100633620) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 12013723795) (lf 12886040640) (lf 12013723795) (lf 12013723795)) (node (lf 3959857203) (lf 139650460008506) (lf 3959857203) (lf 3959857203)) (node (lf 6375989319) (lf 1144050653250650188) (lf 6375989319) (lf 6375989319)) (node (lf 2007221) (lf 891795196571336726) (lf 2007221) (lf 2007221))) (node (node (lf 828750302635278484) (lf 864791193073483830) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 16711622839) (lf 8043600165833586163756) (lf 16711622839) (lf 16711622839)) (node (lf 12618104422856248672278) (lf 16443490398) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3178761) (lf 7453340377673756033056) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597603) (lf 3408193) (lf 114360618450986) (lf 1597603)) (node (lf 8412526040113556504708) (lf 1144039658134208523) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 869299194305118368) (lf 7379562420672666271798) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1013431976714698912) (lf 87970325725196) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 253969) (lf 3219847) (lf 8191246189211708604484) (lf 253969)) (node (lf 792728653582860428) (lf 9150611964845915668504) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7896134315035445444742) (lf 1026926274868248640) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 130857051963562) (lf 909828289731313684) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 117108257235077) (lf 14630871130) (lf 117108257235077) (lf 117108257235077)) (node (lf 169328347856916) (lf 125357748158536) (lf 169328347856916) (lf 169328347856916)) (node (lf 53331750395921) (lf 9371954913417183887446) (lf 53331750395921) (lf 53331750395921)) (node (lf 17114783975) (lf 90170288537626) (lf 17114783975) (lf 17114783975))) (node (node (lf 2214846487) (lf 900822189115768890) (lf 2214846487) (lf 2214846487)) (node (lf 1414162721943142426) (lf 981879282807177260) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 52232909905947) (lf 5903651732698609958920) (lf 52232909905947) (lf 52232909905947)) (node (lf 3178773) (lf 8781559994178788212768) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13221568645) (lf 3391829) (lf 909823888732012592) (lf 13221568645)) (node (lf 12416508069) (lf 126454038577176) (lf 12416508069) (lf 12416508069)) (node (lf 14161600707) (lf 8265105215404137693238) (lf 14161600707) (lf 14161600707)) (node (lf 6778806309) (lf 96766418878476) (lf 6778806309) (lf 6778806309))) (node (node (lf 1187857) (lf 10201686040) (lf 130855172161606) (lf 1187857)) (node (lf 11879702695) (lf 100067638165556) (lf 11879702695) (lf 11879702695)) (node (lf 12101532530700077023300) (lf 9371972915721065496640) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 17114718383) (lf 7453178242589612261398) (lf 17114718383) (lf 17114718383))) (node (node (lf 84023517546408279848181766) (lf 17046790270) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 34638307581975) (lf 126458065109076) (lf 34638307581975) (lf 34638307581975)) (node (lf 5839151171) (lf 134702523547656) (lf 5839151171) (lf 5839151171)) (node (lf 16712106168) (lf 108861986488346) (lf 16712106168) (lf 16712106168))) (node (node (lf 10625756950164884619280) (lf 954868683179196480) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 12685058221) (lf 7822239241346715402292) (lf 12685058221) (lf 12685058221)) (node (lf 990912328639266970) (lf 7453232278088559411208) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3293467) (lf 7453340379872779288612) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1630343) (lf 3318163) (lf 909835988728627270) (lf 1630343)) (node (lf 90067113590792198824411146) (lf 8486322012608304431128) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 125907571876035) (lf 8265006138411358617658) (lf 125907571876035) (lf 125907571876035)) (node (lf 61029808365607) (lf 8191246158425383026700) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 11879456905) (lf 1116976279532273688) (lf 11879456905) (lf 11879456905)) (node (lf 11879702701) (lf 116560447045686) (lf 11879702701) (lf 11879702701)) (node (lf 14698537163) (lf 1035944469373550668) (lf 14698537163) (lf 14698537163)) (node (lf 679987) (lf 7453277321781414592534) (lf 679987) (lf 679987))) (node (node (lf 1261025489527685140) (lf 864790093561856052) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 100617327796375) (lf 126459138850916) (lf 100617327796375) (lf 100617327796375)) (node (lf 186922681647124) (lf 16443113520) (lf 186922681647124) (lf 186922681647124)) (node (lf 140204243140798) (lf 8191102054232423186464) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 3422871587) (lf 117656804573260) (lf 3422871587) (lf 3422871587)) (node (lf 96114251527134608588390430) (lf 1008905279020564532) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 69825364451407) (lf 7453340364479616499720) (lf 69825364451407) (lf 69825364451407)) (node (lf 3260715) (lf 855785095410728998) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1106053) (lf 3359035) (lf 909828291207708714) (lf 1106053)) (node (lf 11611185315) (lf 1035947770123173978) (lf 11611185315) (lf 11611185315)) (node (lf 175926223028256) (lf 9150611980239078457396) (lf 175926223028256) (lf 175926223028256)) (node (lf 1843297) (lf 999873891047030792) (lf 1843297) (lf 1843297))) (node (node (lf 1400971) (lf 3473779) (lf 7674737351848366751806) (lf 1400971)) (node (lf 3288703013) (lf 8043744270026546003992) (lf 3288703013) (lf 3288703013)) (node (lf 56630687948871) (lf 8486511182484352008250) (lf 56630687948871) (lf 56630687948871)) (node (lf 66527500738633) (lf 87970862596116) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 7748434236364146507923) (lf 1105996) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282405043) (lf 117660629778496) (lf 12282405043) (lf 12282405043)) (node (lf 14027448519) (lf 8265123246295321624660) (lf 14027448519) (lf 14027448519)) (node (lf 8121147479) (lf 909809595080851478) (lf 8121147479) (lf 8121147479))) (node (node (lf 1269787) (lf 100060658843659) (lf 1269787) (lf 1269787)) (node (lf 12416622745) (lf 7084387488397454164012) (lf 12416622745) (lf 12416622745)) (node (lf 118211661586583) (lf 7453115184498247565320) (lf 118211661586583) (lf 118211661586583)) (node (lf 3293449) (lf 7453367399271520305184) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1409359877) (lf 3547567) (lf 909828291610361904) (lf 1409359877)) (node (lf 10846928735012479320070) (lf 94568200896536) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1597507) (lf 8412580088802280210486) (lf 1597507) (lf 1597507)) (node (lf 6913040483) (lf 738667311682322444) (lf 6913040483) (lf 6913040483))) (node (node (lf 647215) (lf 3408255) (lf 114362363281476) (lf 647215)) (node (lf 1433647) (lf 98967589650476) (lf 1433647) (lf 1433647)) (node (lf 8486466157489704943750) (lf 8412670166292385923136) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1957999) (lf 104463537258516) (lf 1957999) (lf 1957999))) (node (node (lf 954846693886673028) (lf 15033524320) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 99517816152213) (lf 14227767372) (lf 99517816152213) (lf 99517816152213)) (node (lf 14027448521) (lf 9372062999808240975958) (lf 14027448521) (lf 14027448521)) (node (lf 16577781943) (lf 93468823470106) (lf 16577781943) (lf 16577781943))) (node (node (lf 4228112411) (lf 1008908577555300359) (lf 4228112411) (lf 4228112411)) (node (lf 105015911276699) (lf 8412670155297269645356) (lf 105015911276699) (lf 105015911276699)) (node (lf 1558297154224209946) (lf 84671522357256) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3211543) (lf 10738270240) (lf 3211543) (lf 3211543)))) (node (node (node (lf 11074183301) (lf 3359063) (lf 130853695766576) (lf 11074183301)) (node (lf 12416508041) (lf 7379472332187444281368) (lf 12416508041) (lf 12416508041)) (node (lf 8338874188302428700867) (lf 8412724203990356328502) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731139018789) (lf 909828289194442764) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 5435957261) (lf 837753102634795032) (lf 8781587038866296668234) (lf 5435957261)) (node (lf 12819226795) (lf 12080218164) (lf 12819226795) (lf 12819226795)) (node (lf 110514274869385) (lf 1008916274136842312) (lf 110514274869385) (lf 110514274869385)) (node (lf 17114718415) (lf 7453205264187376533526) (lf 17114718415) (lf 17114718415))) (node (node (lf 118209782161559) (lf 94567060308012) (lf 118209782161559) (lf 118209782161559)) (node (lf 11437512780695877238806) (lf 123159664394326) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14430150867) (lf 134699302060040) (lf 14430150867) (lf 14430150867)) (node (lf 16376365244) (lf 114359544709146) (lf 16376365244) (lf 16376365244))) (node (node (lf 123705863905425) (lf 1035933476472012864) (lf 123705863905425) (lf 123705863905425)) (node (lf 35738356244527) (lf 8486322028001467220020) (lf 35738356244527) (lf 35738356244527)) (node (lf 15101305045) (lf 93467615510536) (lf 15101305045) (lf 15101305045)) (node (lf 3277089) (lf 108862657576996) (lf 3277089) (lf 3277089)))) (node (node (node (lf 9740205138888510980100) (lf 3440993) (lf 108864000032838) (lf 9740205138888510980100)) (node (lf 102816082665643) (lf 8412553050711841521688) (lf 102816082665643) (lf 102816082665643)) (node (lf 125907571875973) (lf 7822320309438543102010) (lf 125907571875973) (lf 125907571875973)) (node (lf 131407143526599) (lf 111060070252556) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 14027202705) (lf 12080701492) (lf 14027202705) (lf 14027202705)) (node (lf 12953460909) (lf 126456051843126) (lf 12953460909) (lf 12953460909)) (node (lf 44535388921869) (lf 1008923970718318668) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007251) (lf 12349259798) (lf 2007251) (lf 2007251))) (node (node (lf 88520954929301) (lf 954862082686615563) (lf 88520954929301) (lf 88520954929301)) (node (lf 7010591510958326464662) (lf 139653412798566) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510330671253) (lf 2007224) (lf 121510330671253) (lf 121510330671253)) (node (lf 3187075) (lf 7453277327278972731424) (lf 3187075) (lf 3187075))) (node (node (lf 12013838499) (lf 125353386082380) (lf 12013838499) (lf 12013838499)) (node (lf 140200686117051) (lf 1144013269854945332) (lf 140200686117051) (lf 140200686117051)) (node (lf 105785658223678075989245982) (lf 7453367386077380771848) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3211569) (lf 999900283486847014) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1597573) (lf 3522875) (lf 7453340383171314171946) (lf 1597573)) (node (lf 12148121765) (lf 1117015860944044039) (lf 12148121765) (lf 12148121765)) (node (lf 106115691421857) (lf 7379535399074901999670) (lf 106115691421857) (lf 106115691421857)) (node (lf 1585320401457250336) (lf 7453160222693544607756) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 81000834017446539126980612) (lf 3375481) (lf 111063425695806) (lf 81000834017446539126980612)) (node (lf 103915728511147) (lf 8265123213309972791320) (lf 103915728511147) (lf 103915728511147)) (node (lf 98531217821735768159698950) (lf 9371972912422530613306) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040878283) (lf 90169885884436) (lf 16040878283) (lf 16040878283))) (node (node (lf 46732801122309) (lf 14228185172) (lf 46732801122309) (lf 46732801122309)) (node (lf 12550856883) (lf 126456722931776) (lf 12550856883) (lf 12550856883)) (node (lf 14966972619) (lf 9371954912317672259668) (lf 14966972619) (lf 14966972619)) (node (lf 8523800631) (lf 130851950936086) (lf 8523800631) (lf 8523800631))) (node (node (lf 10404368998033136959498) (lf 1026920779659116598) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 16711622809) (lf 864785691555921964) (lf 16711622809) (lf 16711622809)) (node (lf 135804116066455) (lf 81372987424776) (lf 135804116066455) (lf 135804116066455)) (node (lf 3244301) (lf 7674737335355692335136) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2483134469) (lf 3211591) (lf 7453340386469849055280) (lf 2483134469)) (node (lf 88859811120685952352403462) (lf 105563317338136) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5570617411) (lf 963870381587398710) (lf 5570617411) (lf 5570617411)) (node (lf 15369789635) (lf 91268860657676) (lf 15369789635) (lf 15369789635))) (node (node (lf 1433745) (lf 83571943604235) (lf 130855037943876) (lf 1433745)) (node (lf 7449485359) (lf 11543347244) (lf 7449485359) (lf 7449485359)) (node (lf 40136939708425) (lf 9371909865326282195008) (lf 40136939708425) (lf 40136939708425)) (node (lf 1958119) (lf 111060607123476) (lf 1958119) (lf 1958119))) (node (node (lf 954862087250813060) (lf 15436144742) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 9002857885867424759972) (lf 15301640268) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14027399313) (lf 9371972930014716657754) (lf 14027399313) (lf 14027399313)) (node (lf 206716307161192) (lf 12349292570) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 6375858207) (lf 1116994971229945914) (lf 6375858207) (lf 6375858207)) (node (lf 855787295844155546) (lf 8412679162496524402732) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 122610379350171) (lf 7305631303900850290696) (lf 122610379350171) (lf 122610379350171)) (node (lf 3326231) (lf 7453250307880231714852) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1105927) (lf 3359067) (lf 12752191550) (lf 1105927)) (node (lf 12416589961) (lf 8264952076524132401176) (lf 12416589961) (lf 12416589961)) (node (lf 55531042021443) (lf 8486529194683838267446) (lf 55531042021443) (lf 55531042021443)) (node (lf 134155788370116) (lf 101164465848332) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 3288604689) (lf 83571944030232) (lf 13959495760) (lf 3288604689)) (node (lf 16040583343) (lf 125356405981236) (lf 16040583343) (lf 16040583343)) (node (lf 936859236700815496) (lf 8265105225299742343240) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1949872) (lf 7453223278585886048278) (lf 1949872) (lf 1949872))) (node (node (lf 7896026202252887867526) (lf 1035922481355735084) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 101717107957911) (lf 123159932829786) (lf 101717107957911) (lf 101717107957911)) (node (lf 14698602707) (lf 1103490770423824406) (lf 14698602707) (lf 14698602707)) (node (lf 1720444884563640382) (lf 130852219371546) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 123156108083344) (lf 109960223096904) (lf 123156108083344) (lf 123156108083344)) (node (lf 35738356211743) (lf 8486367063997741006900) (lf 35738356211743) (lf 35738356211743)) (node (lf 69825498701915) (lf 891813890416492552) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211559) (lf 122056797306916) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13490004101) (lf 3391845) (lf 111063023288394) (lf 13490004101)) (node (lf 11745452195) (lf 8412580072309605793816) (lf 11745452195) (lf 11745452195)) (node (lf 1026930679425286276) (lf 963872580610654266) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 135805726941351) (lf 122055186694156) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1812127763) (lf 12214255627) (lf 1812127763) (lf 1812127763)) (node (lf 12953460909) (lf 109963645616186) (lf 12953460909) (lf 12953460909)) (node (lf 5167947789) (lf 1026940568519524428) (lf 5167947789) (lf 5167947789)) (node (lf 2023603) (lf 7453340372176197894166) (lf 2023603) (lf 2023603))) (node (node (lf 101715631349911) (lf 1026919680147488820) (lf 101715631349911) (lf 101715631349911)) (node (lf 9076653869361651826838) (lf 7896017206044386557996) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9003002017000365523092) (lf 1103490773510832196) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3260675) (lf 882806692772347936) (lf 3260675) (lf 3260675))) (node (node (lf 15235080355) (lf 963886877550231636) (lf 15235080355) (lf 15235080355)) (node (lf 105015911309487) (lf 8265105214304626065460) (lf 105015911309487) (lf 105015911309487)) (node (lf 123710025162959) (lf 108860778528776) (lf 123710025162959) (lf 123710025162959)) (node (lf 3375413) (lf 8191210143922015158310) (lf 3375413) (lf 3375413)))))) (node (node (node (node (node (lf 286725) (lf 3522869) (lf 114360350015526) (lf 286725)) (node (lf 29140078338083) (lf 1144030862645379156) (lf 29140078338083) (lf 29140078338083)) (node (lf 1144019871287689398) (lf 8412697181293080428596) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 140202699612367) (lf 909801898499457032) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 1138699) (lf 3285391) (lf 15973417070) (lf 1138699)) (node (lf 26941055131685) (lf 963853888912982040) (lf 26941055131685) (lf 26941055131685)) (node (lf 47833655337027) (lf 1144016568389828666) (lf 47833655337027) (lf 47833655337027)) (node (lf 1071983720075411622) (lf 7453160227091591118868) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 12013707411) (lf 12483387450) (lf 12013707411) (lf 12013707411)) (node (lf 12953460881) (lf 125356808634426) (lf 12953460881) (lf 12953460881)) (node (lf 5302214727) (lf 1117018059967332428) (lf 5302214727) (lf 5302214727)) (node (lf 2040053) (lf 7453376400973216923670) (lf 2040053) (lf 2040053))) (node (node (lf 101715631349897) (lf 1144013270459334708) (lf 101715631349897) (lf 101715631349897)) (node (lf 106115288719513) (lf 6863008545114027376684) (lf 106115288719513) (lf 106115288719513)) (node (lf 47834326425623) (lf 16443293766) (lf 47834326425623) (lf 47834326425623)) (node (lf 3514795) (lf 999900283084193824) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597579) (lf 3309887) (lf 7674755355251759988778) (lf 1597579)) (node (lf 15369281669) (lf 1117018060974129252) (lf 15369281669) (lf 15369281669)) (node (lf 106115557105825) (lf 8486340043499488362550) (lf 106115557105825) (lf 106115557105825)) (node (lf 123709890896033) (lf 693631315408535564) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 94567463469188) (lf 3506553) (lf 12751536190) (lf 94567463469188)) (node (lf 103915728511117) (lf 9150593950447406153752) (lf 103915728511117) (lf 103915728511117)) (node (lf 118211393151171) (lf 9371846814931498893376) (lf 118211393151171) (lf 118211393151171)) (node (lf 15973761194) (lf 7453277320681902964756) (lf 15973761194) (lf 15973761194))) (node (node (lf 117108257235091) (lf 14630469639) (lf 117108257235091) (lf 117108257235091)) (node (lf 6863008549520194945170) (lf 117661166649416) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1712209) (lf 9150566962934502342742) (lf 1712209) (lf 1712209)) (node (lf 16712130791) (lf 87971265249306) (lf 16712130791) (lf 16712130791))) (node (node (lf 119859250946186) (lf 1144014369970962486) (lf 119859250946186) (lf 119859250946186)) (node (lf 1414164371814629418) (lf 900814488574951468) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1108007568553853078) (lf 7453160220494521352200) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3260687) (lf 111061412429856) (lf 3260687) (lf 3260687)))) (node (node (node (lf 9463472261) (lf 3293515) (lf 7674755358550294872112) (lf 9463472261)) (node (lf 127005875298467) (lf 119856968712216) (lf 127005875298467) (lf 127005875298467)) (node (lf 14161584323) (lf 1116992771199696950) (lf 14161584323) (lf 14161584323)) (node (lf 1859779) (lf 93467883945996) (lf 1859779) (lf 1859779))) (node (node (lf 1695879) (lf 10200743943) (lf 114362497499206) (lf 1695879)) (node (lf 7449468967) (lf 125355869110316) (lf 7449468967) (lf 7449468967)) (node (lf 44535120437257) (lf 9371954901322555981888) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911055) (lf 130851816718356) (lf 16040911055) (lf 16040911055))) (node (node (lf 47832447049751) (lf 16644137080) (lf 47832447049751) (lf 47832447049751)) (node (lf 1499191) (lf 119860995244116) (lf 1499191) (lf 1499191)) (node (lf 6107603027) (lf 9371981942711529554020) (lf 6107603027) (lf 6107603027)) (node (lf 136905708437688) (lf 7674728324857902694426) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 53330676293657) (lf 900825487650652224) (lf 53330676293657) (lf 53330676293657)) (node (lf 12685107373) (lf 9150611975841031946284) (lf 12685107373) (lf 12685107373)) (node (lf 999920078253867210) (lf 720650714149552136) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3195163) (lf 792723701350400036) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1122439) (lf 3211615) (lf 936856486981271620) (lf 1122439)) (node (lf 101166882275464) (lf 819738700165857304) (lf 101166882275464) (lf 101166882275464)) (node (lf 55531042021381) (lf 7379562422871689527354) (lf 55531042021381) (lf 55531042021381)) (node (lf 61029942616135) (lf 107761535320076) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 11879456909) (lf 1026904284635267079) (lf 11879456909) (lf 11879456909)) (node (lf 1369121227842879504) (lf 105565330604086) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1663051) (lf 8412724213885960978504) (lf 1663051) (lf 1663051)) (node (lf 974931) (lf 91269531746326) (lf 974931) (lf 974931))) (node (node (lf 13745439023113) (lf 837768495797583924) (lf 13745439023113) (lf 13745439023113)) (node (lf 135802102669463) (lf 126458870415456) (lf 135802102669463) (lf 135802102669463)) (node (lf 8043744303020015894674) (lf 16443015204) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 140203773386943) (lf 7010510433512864399392) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 2885984291) (lf 1035937874518523976) (lf 2885984291) (lf 2885984291)) (node (lf 69823216705591) (lf 954862082686812212) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825498701855) (lf 101164197412872) (lf 69825498701855) (lf 69825498701855)) (node (lf 3162411) (lf 7453277330577507614758) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 548883) (lf 3473719) (lf 7453277332776530870314) (lf 548883)) (node (lf 55528894275589) (lf 1117010364392734806) (lf 55528894275589) (lf 55528894275589)) (node (lf 1581121) (lf 8412724202890844700724) (lf 1581121) (lf 1581121)) (node (lf 1144037465621479630) (lf 122054918258696) (lf 1144037465621479630) (lf 1144037465621479630))) (node (node (lf 614411) (lf 3359091) (lf 7674728344649111994430) (lf 614411)) (node (lf 3020251173) (lf 1143997876692156440) (lf 3020251173) (lf 3020251173)) (node (lf 47834057990211) (lf 8412679170193105797178) (lf 47834057990211) (lf 47834057990211)) (node (lf 66527500755045) (lf 84672327663636) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 14161207443) (lf 13422878792) (lf 14161207443) (lf 14161207443)) (node (lf 3557187619) (lf 109964048269376) (lf 3557187619) (lf 3557187619)) (node (lf 7449731143) (lf 8043744303011894837332) (lf 7449731143) (lf 7449731143)) (node (lf 2023543) (lf 8781541974282720559126) (lf 2023543) (lf 2023543))) (node (node (lf 828746454143238280) (lf 864791193341919286) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 136901614297241) (lf 8412535047308448284716) (lf 136901614297241) (lf 136901614297241)) (node (lf 12618104419007622332438) (lf 2007144) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3211529) (lf 104464342564896) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7158066364012550996100) (lf 3440961) (lf 122057199960106) (lf 7158066364012550996100)) (node (lf 1368103) (lf 1117019160485757030) (lf 1368103) (lf 1368103)) (node (lf 869299194305052832) (lf 864791189114060854) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 123709957996704) (lf 8191075021639542636556) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 385041) (lf 3416479) (lf 7674755369545411149892) (lf 385041)) (node (lf 846773498580123788) (lf 9371972893730832941080) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 8486430125394151096454) (lf 1035933474257207360) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 827469) (lf 12349243412) (lf 827469) (lf 827469))) (node (node (lf 117110136316053) (lf 15033171975) (lf 117110136316053) (lf 117110136316053)) (node (lf 1387137825643986964) (lf 126457259802696) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 12396576851988690042896) (lf 9150611998930776129622) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 17114783959) (lf 7453232287984164061210) (lf 17114783959) (lf 17114783959))) (node (node (lf 4228128799) (lf 963872583899070522) (lf 4228128799) (lf 4228128799)) (node (lf 105016045559979) (lf 1026915279751970860) (lf 105016045559979) (lf 105016045559979)) (node (lf 52232909840411) (lf 7231817306008113594376) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195157) (lf 114359947362336) (lf 3195157) (lf 3195157)))) (node (node (node (lf 10000375941) (lf 3424597) (lf 114361021104176) (lf 10000375941)) (node (lf 11208532105) (lf 136349643374616) (lf 11208532105) (lf 11208532105)) (node (lf 15235342531) (lf 8412679167994082541622) (lf 15235342531) (lf 15235342531)) (node (lf 55531981545509) (lf 792710507210866700) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 1140957193) (lf 810731504870522904) (lf 999907975907491910) (lf 1140957193)) (node (lf 12819243183) (lf 102266661453876) (lf 12819243183) (lf 12819243183)) (node (lf 12101532530700077023240) (lf 9371981922920320254016) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 17114718439) (lf 84672461881366) (lf 17114718439) (lf 17114718439))) (node (node (lf 84023517546408279781031942) (lf 819749693805658123) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11437260579116744491030) (lf 136353669906516) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 5839151123) (lf 1103489669972656136) (lf 5839151123) (lf 5839151123)) (node (lf 2007261) (lf 7674755346455666966554) (lf 2007261) (lf 2007261))) (node (node (lf 10625756967207516225560) (lf 963875882433953856) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 864795044787683500) (lf 7896026217641687826484) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 999919527894007962) (lf 91268592222216) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3178785) (lf 104464611000356) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1122313) (lf 3342687) (lf 936857586492899398) (lf 1122313)) (node (lf 10994466657705893576714) (lf 9371765728147973521432) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 125908377182403) (lf 8412580091001303466042) (lf 125908377182403) (lf 125908377182403)) (node (lf 56631493189671) (lf 891789699013197836) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 14026940553) (lf 1143997877296545816) (lf 14026940553) (lf 14026940553)) (node (lf 11879702701) (lf 119858981978166) (lf 11879702701) (lf 11879702701)) (node (lf 14698504387) (lf 1117009263874179148) (lf 14698504387) (lf 14698504387)) (node (lf 1666396739890462770) (lf 96767089967126) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1261021641035644936) (lf 900818890580885556) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 105015642742935) (lf 136354743648356) (lf 105015642742935) (lf 105015642742935)) (node (lf 1531270608053633044) (lf 1103503966308384816) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 140203706269886) (lf 747685506053357600) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 6644097059) (lf 117653516156939) (lf 6644097059) (lf 6644097059)) (node (lf 96114251522628260181950494) (lf 1026919677798481972) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 69825364418639) (lf 7674701293364533772296) (lf 69825364418639) (lf 69825364418639)) (node (lf 3309867) (lf 891813892429758502) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1138821) (lf 3391803) (lf 12349423658) (lf 1138821)) (node (lf 12148056227) (lf 1117012563415990362) (lf 12148056227) (lf 12148056227)) (node (lf 1441187619047604256) (lf 9371972909123995729972) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 53332689952801) (lf 8781650052977196253192) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1663115) (lf 3506547) (lf 108864402407486) (lf 1663115)) (node (lf 3288702989) (lf 8265105198911463276568) (lf 3288702989) (lf 3288702989)) (node (lf 98530627489893313900199942) (lf 9150593969139103825978) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1621353597059760200) (lf 720657311219318804) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1220629) (lf 622603) (lf 1220629) (lf 1220629)) (node (lf 12550840499) (lf 119859653066816) (lf 12550840499) (lf 12550840499)) (node (lf 14966989007) (lf 9150566961834990714964) (lf 14966989007) (lf 14966989007)) (node (lf 8121147447) (lf 114359276273686) (lf 8121147447) (lf 8121147447))) (node (node (lf 32437673615379) (lf 963870384875814966) (lf 32437673615379) (lf 32437673615379)) (node (lf 16711622837) (lf 837764093791649836) (lf 16711622837) (lf 16711622837)) (node (lf 135804653068487) (lf 76974940848136) (lf 135804653068487) (lf 135804653068487)) (node (lf 3326217) (lf 107762877497376) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2483101701) (lf 3457347) (lf 12349472816) (lf 2483101701)) (node (lf 10847144907794593103878) (lf 98966247473176) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 4765294659) (lf 8486367065097252634678) (lf 4765294659) (lf 4765294659)) (node (lf 6913024067) (lf 6272640659568023879692) (lf 6913024067) (lf 6913024067))) (node (node (lf 81605370723245044590002182) (lf 3441023) (lf 8191291225207982391364) (lf 81605370723245044590002182)) (node (lf 3288719403) (lf 100067101294636) (lf 3288719403) (lf 3288719403)) (node (lf 1646665) (lf 9150539929242110165056) (lf 1646665) (lf 1646665)) (node (lf 69826438291535) (lf 107762072190996) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 954862087250813074) (lf 15301640199) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 103916265447573) (lf 14362001484) (lf 103916265447573) (lf 103916265447573)) (node (lf 15101206735) (lf 8412724223781565628506) (lf 15101206735) (lf 15101206735)) (node (lf 16577650871) (lf 7453277323980437848090) (lf 16577650871) (lf 16577650871))) (node (node (lf 6375596059) (lf 1008908577555300363) (lf 6375596059) (lf 6375596059)) (node (lf 105015911211163) (lf 9150539918246993887276) (lf 105015911211163) (lf 105015911211163)) (node (lf 1558295504352788506) (lf 693629116385280008) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3227927) (lf 130852622024736) (lf 3227927) (lf 3227927)))) (node (node (node (lf 13221666949) (lf 3408215) (lf 882809992917844030) (lf 13221666949)) (node (lf 12416589989) (lf 774702703892070424) (lf 12416589989) (lf 12416589989)) (node (lf 1613893) (lf 8486511180285328752694) (lf 1613893) (lf 1613893)) (node (lf 6778560549) (lf 936849886958714892) (lf 6778560549) (lf 6778560549))) (node (node (lf 2214731785) (lf 837753102903230488) (lf 122059347443786) (lf 2214731785)) (node (lf 16040452267) (lf 116560312827956) (lf 16040452267) (lf 16040452267)) (node (lf 114912455614601) (lf 1035937872303718472) (lf 114912455614601) (lf 114912455614601)) (node (lf 17114718383) (lf 87970996813846) (lf 17114718383) (lf 17114718383))) (node (node (lf 118209782145171) (lf 1026915279751708679) (lf 118209782145171) (lf 118209782145171)) (node (lf 11437512784544503480342) (lf 125358687682646) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 14698586323) (lf 16442818572) (lf 14698586323) (lf 14698586323)) (node (lf 2089087) (lf 936833391868379162) (lf 2089087) (lf 2089087))) (node (node (lf 123708011454617) (lf 1116998269764829248) (lf 123708011454617) (lf 123708011454617)) (node (lf 35738356244511) (lf 837768491838160948) (lf 35738356244511) (lf 35738356244511)) (node (lf 123160135155924) (lf 96766150443016) (lf 123160135155924) (lf 123160135155924)) (node (lf 3178789) (lf 8191246171619522560036) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9740205143286557491204) (lf 3490145) (lf 1071965575314260038) (lf 9740205143286557491204)) (node (lf 11745468587) (lf 9371783742546483036184) (lf 11745468587) (lf 11745468587)) (node (lf 125908377182341) (lf 8265042167208377647162) (lf 125908377182341) (lf 125908377182341)) (node (lf 131407143526567) (lf 8191264172823892541452) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1204243) (lf 12080021515) (lf 1204243) (lf 1204243)) (node (lf 11879686289) (lf 136351656640566) (lf 11879686289) (lf 11879686289)) (node (lf 42336231399437) (lf 1026938369496236108) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007219) (lf 999900282413105174) (lf 2007219) (lf 2007219))) (node (node (lf 84122774184073) (lf 963869285364187188) (lf 84122774184073) (lf 84122774184073)) (node (lf 9076653869361651925158) (lf 139654620758136) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1098999269653364932) (lf 16443179112) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3195139) (lf 96767761055776) (lf 3195139) (lf 3195139))) (node (node (lf 15235063971) (lf 125351037075467) (lf 15235063971) (lf 15235063971)) (node (lf 106115691372719) (lf 8265096207105371308084) (lf 106115691372719) (lf 106115691372719)) (node (lf 123710025195735) (lf 107761266884616) (lf 123710025195735) (lf 123710025195735)) (node (lf 3244337) (lf 7305766428382346068006) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1204359) (lf 3162431) (lf 104465013653546) (lf 1204359)) (node (lf 11611185285) (lf 1117015861950873696) (lf 11611185285) (lf 11611185285)) (node (lf 106115691389105) (lf 837769591349788726) (lf 106115691389105) (lf 106115691389105)) (node (lf 1585320401457250336) (lf 82472767504396) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 95117487743109) (lf 3408249) (lf 909831585313407038) (lf 95117487743109)) (node (lf 103915460059301) (lf 8412697165899917639704) (lf 103915460059301) (lf 103915460059301)) (node (lf 118210990497987) (lf 9371981919621785370682) (lf 118210990497987) (lf 118210990497987)) (node (lf 16040878251) (lf 7453232284685629177876) (lf 16040878251) (lf 16040878251))) (node (node (lf 10182836929063844724740) (lf 14227767307) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12282388643) (lf 136352327729216) (lf 12282388643) (lf 12282388643)) (node (lf 16040714443) (lf 8486529211176512684116) (lf 16040714443) (lf 16040714443)) (node (lf 7986798679) (lf 999881587628425238) (lf 7986798679) (lf 7986798679))) (node (node (lf 85232590957989897410068490) (lf 1026920777309929483) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9150449853405433594008) (lf 8412580083304722071596) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 1108007568553951430) (lf 666607518621007880) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3293453) (lf 108862389141536) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630618117) (lf 3227975) (lf 104465416306736) (lf 4630618117)) (node (lf 11745419427) (lf 109961363914776) (lf 11745419427) (lf 11745419427)) (node (lf 6644359235) (lf 981884780365316150) (lf 6644359235) (lf 6644359235)) (node (lf 15369789603) (lf 747674510937079820) (lf 15369789603) (lf 15369789603))) (node (node (lf 1695889) (lf 105562176487435) (lf 999906876395864132) (lf 1695889)) (node (lf 3154468903) (lf 116559775957036) (lf 3154468903) (lf 3154468903)) (node (lf 57729796874311) (lf 9150566950839874437184) (lf 57729796874311) (lf 57729796874311)) (node (lf 2089199) (lf 909808495569223700) (lf 2089199) (lf 2089199))) (node (node (lf 1237015) (lf 15435874315) (lf 1237015) (lf 1237015)) (node (lf 9002857885867424759956) (lf 15435874380) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101206673) (lf 9372063002007264231514) (lf 15101206673) (lf 15101206673)) (node (lf 206716307161192) (lf 101165405372442) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1318945) (lf 1116994971498381370) (lf 1318945) (lf 1318945)) (node (lf 846779546229620890) (lf 9371909854331165917228) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 121510733373595) (lf 7453205256490795139080) (lf 121510733373595) (lf 121510733373595)) (node (lf 3408153) (lf 93469494558756) (lf 3408153) (lf 3408153)))) (node (node (node (lf 73735) (lf 3391835) (lf 999903583229689918) (lf 73735)) (node (lf 828759099600830600) (lf 8412526029114077249560) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 46734412161093) (lf 9150611981338590085174) (lf 46734412161093) (lf 46734412161093)) (node (lf 134155788370084) (lf 7453340366678639755276) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 5436088337) (lf 954846692946640920) (lf 130855843250256) (lf 5436088337)) (node (lf 1450033) (lf 126455917625396) (lf 1450033) (lf 1450033)) (node (lf 936859236700815496) (lf 9371909869724328706120) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15973613744) (lf 90170020102166) (lf 15973613744) (lf 15973613744))) (node (node (lf 963870386017198214) (lf 1116987274916986924) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 105015777091751) (lf 125358956118106) (lf 105015777091751) (lf 105015777091751)) (node (lf 14430134467) (lf 1103486373048336416) (lf 14430134467) (lf 14430134467)) (node (lf 1720444884563509310) (lf 7453223284083444187168) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 123158188531864) (lf 954873081225707592) (lf 123158188531864) (lf 123158188531864)) (node (lf 69823350956087) (lf 900818886621462580) (lf 69823350956087) (lf 69823350956087)) (node (lf 53332690001999) (lf 909828288926007304) (lf 53332690001999) (lf 53332690001999)) (node (lf 3227943) (lf 11006705700) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10268844169) (lf 3457383) (lf 13960151120) (lf 10268844169)) (node (lf 12550791339) (lf 8486367048604578218008) (lf 12550791339) (lf 12550791339)) (node (lf 8412670170696942895236) (lf 981886979388571706) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 131407143297191) (lf 9396092940) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 5570224147) (lf 12214951990) (lf 5570224147) (lf 5570224147)) (node (lf 11879686289) (lf 12482871354) (lf 11879686289) (lf 11879686289)) (node (lf 1695823) (lf 1117012562409111628) (lf 1695823) (lf 1695823)) (node (lf 1859795) (lf 104463671476246) (lf 1859795) (lf 1859795))) (node (node (lf 101715094462601) (lf 1026919677798285323) (lf 101715094462601) (lf 101715094462601)) (node (lf 9076653868811560468630) (lf 8043591158634331406380) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1098999269653250196) (lf 1103496271069052996) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3293443) (lf 891813892027105312) (lf 3293443) (lf 3293443))) (node (node (lf 12013887651) (lf 1008922873824018516) (lf 12013887651) (lf 12013887651)) (node (lf 140200551866551) (lf 8412679166894570913844) (lf 140200551866551) (lf 140200551866551)) (node (lf 140202833862871) (lf 8191246156226359771144) (lf 140202833862871) (lf 140202833862871)) (node (lf 3391797) (lf 855775195645329446) (lf 3391797) (lf 3391797)))))) (node (node (node (node (node (lf 548869) (lf 3359031) (lf 122056931524646) (lf 548869)) (node (lf 55528894275619) (lf 981902375571374166) (lf 55528894275619) (lf 55528894275619)) (node (lf 1144019871287689390) (lf 8486484157588052852788) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 140202699579599) (lf 8781559980984648679432) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 106507) (lf 3309935) (lf 122058139566174) (lf 106507)) (node (lf 26941055131661) (lf 1008889885857775640) (lf 26941055131661) (lf 26941055131661)) (node (lf 56629748359235) (lf 8043735281518988918842) (lf 56629748359235) (lf 56629748359235)) (node (lf 1108012517094375590) (lf 82473304375316) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 14161191059) (lf 12886007872) (lf 14161191059) (lf 14161191059)) (node (lf 1466419) (lf 126456320278586) (lf 1466419) (lf 1466419)) (node (lf 6375989323) (lf 1144039658134208588) (lf 6375989323) (lf 6375989323)) (node (lf 2007269) (lf 108861718052886) (lf 2007269) (lf 2007269))) (node (node (lf 6789122479188201341064) (lf 1144013269854748683) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 136902151184567) (lf 7084369473998944649260) (lf 136902151184567) (lf 136902151184567)) (node (lf 52232641372183) (lf 16443326538) (lf 52232641372183) (lf 52232641372183)) (node (lf 3547567) (lf 101165808025632) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335443) (lf 3350935) (lf 111062083518506) (lf 1335443)) (node (lf 99517413499013) (lf 1117018061242564708) (lf 99517413499013) (lf 99517413499013)) (node (lf 106115288670369) (lf 9150422830154240180278) (lf 106115288670369) (lf 106115288670369)) (node (lf 123709958095056) (lf 7305631306099873546252) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 139275) (lf 3539321) (lf 130854635290686) (lf 139275)) (node (lf 103915460010125) (lf 9371954879332323426328) (lf 103915460010125) (lf 103915460010125)) (node (lf 127008023044291) (lf 963875879145537600) (lf 127008023044291) (lf 127008023044291)) (node (lf 15973564586) (lf 96766955749396) (lf 15973564586) (lf 15973564586))) (node (node (lf 117110136283283) (lf 14630838362) (lf 117110136283283) (lf 117110136283283)) (node (lf 1482805) (lf 119860189937736) (lf 1482805) (lf 1482805)) (node (lf 53331750412365) (lf 8412724221582542372950) (lf 53331750412365) (lf 53331750412365)) (node (lf 16712130775) (lf 720660609754202138) (lf 16712130775) (lf 16712130775))) (node (node (lf 981886983751221386) (lf 1144014370239397942) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1414164371814629402) (lf 9371846803936382615596) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 9076798001593970114710) (lf 82472499068936) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3293455) (lf 8191264183819008819232) (lf 3293455) (lf 3293455)))) (node (node (node (lf 10000343173) (lf 3178833) (lf 111062486171696) (lf 10000343173)) (node (lf 8486322024707295297670) (lf 123155503644696) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15235326147) (lf 1144014369366573110) (lf 15235326147) (lf 15235326147)) (node (lf 1859747) (lf 765688909446594572) (lf 1859747) (lf 1859747))) (node (node (lf 1695919) (lf 10201653272) (lf 122059079008326) (lf 1695919)) (node (lf 7449600047) (lf 126455380754476) (lf 7449600047) (lf 7449600047)) (node (lf 57729259970569) (lf 8486529200181396406336) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911023) (lf 7010456384819777716246) (lf 16040911023) (lf 16040911023))) (node (node (lf 84022336846697872777953286) (lf 17046757502) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 34638307680295) (lf 123159530176596) (lf 34638307680295) (lf 34638307680295)) (node (lf 5704933443) (lf 9372063007504822370404) (lf 5704933443) (lf 5704933443)) (node (lf 136905708437688) (lf 882790196339834906) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 53330676293649) (lf 105562176585792) (lf 53330676293649) (lf 53330676293649)) (node (lf 12953559221) (lf 9371972904725949218860) (lf 12953559221) (lf 12953559221)) (node (lf 999920078253867162) (lf 7453223270889304653832) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3244315) (lf 909828290805055524) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1237127) (lf 3244383) (lf 13154844740) (lf 1237127)) (node (lf 101166882259080) (lf 8264961083723387158552) (lf 101166882259080) (lf 101166882259080)) (node (lf 97926681115943860034904130) (lf 864793388137316410) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 61029942616103) (lf 7453376395475658784780) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 14026940557) (lf 1026904286984699928) (lf 14026940557) (lf 14026940557)) (node (lf 11215908654132681342992) (lf 109963377180726) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12175202411205714526218) (lf 9371954905720602493000) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 974899) (lf 7453250300183650320406) (lf 974899) (lf 974899))) (node (node (lf 18143619768329) (lf 837768490630152203) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015642841255) (lf 136354475212896) (lf 105015642841255) (lf 105015642841255)) (node (lf 1744981) (lf 16443031590) (lf 1744981) (lf 1744981)) (node (lf 140204243271902) (lf 7453232291282698944544) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 6644080675) (lf 1117002667811340360) (lf 6644080675) (lf 6644080675)) (node (lf 96111964126363120197550110) (lf 963869282075770932) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 52232909938767) (lf 7231979435594699227144) (lf 52232909938767) (lf 52232909938767)) (node (lf 3195179) (lf 96768163708966) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 548899) (lf 3506487) (lf 96768432144426) (lf 548899)) (node (lf 10773132750418740527108) (lf 1144031962157006934) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 35738356162593) (lf 9371954894725486215220) (lf 35738356162593) (lf 35738356162593)) (node (lf 1144037465621446862) (lf 9127657480) (lf 1144037465621446862) (lf 1144037465621446862))) (node (node (lf 1155211) (lf 3391859) (lf 107764890763326) (lf 1155211)) (node (lf 3020251149) (lf 8412670144302153367576) (lf 3020251149) (lf 3020251149)) (node (lf 56630151012419) (lf 9371909862027747311674) (lf 56630151012419) (lf 56630151012419)) (node (lf 57731273498697) (lf 828750302298767380) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 12013756563) (lf 13422911560) (lf 12013756563) (lf 12013756563)) (node (lf 3557187603) (lf 12885524544) (lf 3557187603) (lf 3557187603)) (node (lf 7449862223) (lf 8265105231896812109908) (lf 7449862223) (lf 7449862223)) (node (lf 8523817079) (lf 7674755344256643710998) (lf 8523817079) (lf 8523817079))) (node (node (lf 828750302635278472) (lf 900819990092513334) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12953526453) (lf 9150404810258172526636) (lf 12953526453) (lf 12953526453)) (node (lf 12618104422856248573974) (lf 16443621486) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3227913) (lf 855771897110446112) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1089541) (lf 3506497) (lf 11409358890) (lf 1089541)) (node (lf 56628540137507) (lf 1144040758250029158) (lf 56628540137507) (lf 56628540137507)) (node (lf 869299194036617376) (lf 7896071254737473241142) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 123709823778976) (lf 7453223273088327909388) (lf 123709823778976) (lf 123709823778976))) (node (node (lf 647185) (lf 3359103) (lf 111063828348996) (lf 647185)) (node (lf 846771849111306380) (lf 9371981900930087698456) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8486466154191170060422) (lf 1116998268757835840) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 827437) (lf 101165002719252) (lf 827437) (lf 827437))) (node (node (lf 117110136283269) (lf 15033491552) (lf 117110136283269) (lf 117110136283269)) (node (lf 169328347742228) (lf 136352864600136) (lf 169328347742228) (lf 169328347742228)) (node (lf 12396644407632502292496) (lf 9371972927815693402198) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 17114783927) (lf 91269800181786) (lf 17114783927) (lf 17114783927))) (node (node (lf 6375612447) (lf 981886982408585274) (lf 6375612447) (lf 6375612447)) (node (lf 105016045559963) (lf 1116987273641558060) (lf 105016045559963) (lf 105016045559963)) (node (lf 1558297154224275530) (lf 7453178234893030866952) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3277077) (lf 936836690403262496) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11074117765) (lf 3490133) (lf 122057602613296) (lf 11074117765)) (node (lf 12416589991) (lf 139648178307096) (lf 12416589991) (lf 12416589991)) (node (lf 14161633475) (lf 8486466144289054965814) (lf 14161633475) (lf 14161633475)) (node (lf 7047258181) (lf 855785093665898508) (lf 7047258181) (lf 7047258181))) (node (node (lf 2214731789) (lf 819738698689216519) (lf 114362765934666) (lf 2214731789)) (node (lf 16040468655) (lf 105565196386356) (lf 16040468655) (lf 16040468655)) (node (lf 12101532530700077006856) (lf 9372062987713613070400) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 16040911055) (lf 8191048005539336503318) (lf 16040911055) (lf 16040911055))) (node (node (lf 100615582834835) (lf 837764098019508268) (lf 100615582834835) (lf 100615582834835)) (node (lf 11437512784544503578662) (lf 139652204838996) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6107586627) (lf 1103496267042521096) (lf 6107586627) (lf 6107586627)) (node (lf 2007229) (lf 111061009776666) (lf 2007229) (lf 2007229))) (node (node (lf 87046201075363972919787536) (lf 981890280943468608) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1564735) (lf 8264961099116549947444) (lf 1564735) (lf 1564735)) (node (lf 15101305051) (lf 8191102041038283653128) (lf 15101305051) (lf 15101305051)) (node (lf 3211553) (lf 7453367401470543560740) (lf 3211553) (lf 3211553)))) (node (node (node (lf 9739988966106397196292) (lf 3375457) (lf 13289062470) (lf 9739988966106397196292)) (node (lf 10994520702001000833034) (lf 7084387477402337886232) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 125908377215173) (lf 8486367067296275890234) (lf 125908377215173) (lf 125908377215173)) (node (lf 61029808136231) (lf 8781541968785162420236) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 11879587985) (lf 11543085067) (lf 11879587985) (lf 11879587985)) (node (lf 1450159) (lf 123157516910646) (lf 1450159) (lf 1450159)) (node (lf 981897982089117834) (lf 1144030862041055308) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2023669) (lf 855785094336987158) (lf 2023669) (lf 2023669))) (node (node (lf 1261025489527685128) (lf 98965106819124) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 135802505322663) (lf 139653278580836) (lf 135802505322663) (lf 135802505322663)) (node (lf 186922681532436) (lf 134703329247300) (lf 186922681532436) (lf 186922681532436)) (node (lf 1148553160883421374) (lf 7453250305681208459296) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 11208532131) (lf 119852807847947) (lf 11208532131) (lf 11208532131)) (node (lf 106115691405495) (lf 1035926877187440692) (lf 106115691405495) (lf 106115691405495)) (node (lf 105784551419033653416149022) (lf 104462731952136) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3326251) (lf 909828290939273254) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1204357) (lf 3440955) (lf 999900283755282474) (lf 1204357)) (node (lf 15369281699) (lf 1144034161180262490) (lf 15369281699) (lf 15369281699)) (node (lf 175926222913568) (lf 9150620987438333214772) (lf 175926222913568) (lf 175926222913568)) (node (lf 193520556818512) (lf 81373255860236) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 9887652990688889487364) (lf 3539315) (lf 891817186803892286) (lf 9887652990688889487364)) (node (lf 3020201997) (lf 8412679151501408124952) (lf 3020201997) (lf 3020201997)) (node (lf 98531217785703672605851654) (lf 9371954898024021098554) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1621361843598311496) (lf 828752501322055700) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 46732801122323) (lf 1138764) (lf 46732801122323) (lf 46732801122323)) (node (lf 12148170915) (lf 123158187999296) (lf 12148170915) (lf 12148170915)) (node (lf 16040730831) (lf 9371927890719907987540) (lf 16040730831) (lf 16040730831)) (node (lf 8523800679) (lf 122055857782806) (lf 8523800679) (lf 8523800679))) (node (node (lf 50031738740763) (lf 981884783385329718) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953526425) (lf 8412553061706957799468) (lf 12953526425) (lf 12953526425)) (node (lf 122609976533143) (lf 828743704423596040) (lf 122609976533143) (lf 122609976533143)) (node (lf 3178765) (lf 882793494874718240) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630585349) (lf 3227973) (lf 999900284157935664) (lf 4630585349)) (node (lf 10847144912192639614982) (lf 100065759117336) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5033730115) (lf 9150449851752004452406) (lf 5033730115) (lf 5033730115)) (node (lf 15504023779) (lf 7305658327697637818380) (lf 15504023779) (lf 15504023779))) (node (node (lf 1187979) (lf 3506559) (lf 122058944790596) (lf 1187979)) (node (lf 3288719399) (lf 105564659515436) (lf 3288719399) (lf 3288719399)) (node (lf 44535120453701) (lf 8265105220901695832128) (lf 44535120453701) (lf 44535120453701)) (node (lf 69826438291503) (lf 108861583835156) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 7822230218758660702340) (lf 15301640203) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 101716973625493) (lf 14630469708) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101206729) (lf 9150593986731289870426) (lf 15101206729) (lf 15101206729)) (node (lf 9372063017957162926262) (lf 96767358402586) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 4228112407) (lf 1008908580441292858) (lf 4228112407) (lf 4228112407)) (node (lf 855787295844221098) (lf 9371900847131911159852) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 12765570287405265141786) (lf 828750301493461000) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3277079) (lf 999887085186564128) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13221798021) (lf 3424599) (lf 891817192172601406) (lf 13221798021)) (node (lf 11879620745) (lf 8412490000317058220056) (lf 11879620745) (lf 11879620745)) (node (lf 46734143692867) (lf 9150593966940080570422) (lf 46734143692867) (lf 46734143692867)) (node (lf 13134550210374361710628) (lf 12349177868) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 3288473609) (lf 864774700399067160) (lf 13556842570) (lf 3288473609)) (node (lf 12819226791) (lf 119858847760436) (lf 12819226791) (lf 12819226791)) (node (lf 114912455598217) (lf 1144024264971223112) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040730801) (lf 8191075027137100775446) (lf 16040730801) (lf 16040730801))) (node (node (lf 819738705199775878) (lf 1026915282100977708) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 105015777091763) (lf 126458199326806) (lf 105015777091763) (lf 105015777091763)) (node (lf 14295916739) (lf 1103464382010146836) (lf 14295916739) (lf 14295916739)) (node (lf 69826438225983) (lf 122056126218266) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 123708011454609) (lf 1144019867529101376) (lf 123708011454609) (lf 123708011454609)) (node (lf 69823350956091) (lf 864790089602433076) (lf 69823350956091) (lf 69823350956091)) (node (lf 1826911) (lf 855785093397463048) (lf 1826911) (lf 1826911)) (node (lf 3227941) (lf 111061680865316) (lf 3227941) (lf 3227941)))) (node (node (node (lf 9740205143287027277830) (lf 3514795) (lf 936859785516154954) (lf 9740205143287027277830)) (node (lf 11611234467) (lf 864774696439644184) (lf 11611234467) (lf 11611234467)) (node (lf 1026937276696404162) (lf 9371846811632964010042) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 127008828350631) (lf 909804097522712588) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1543675923) (lf 12080734260) (lf 1543675923) (lf 1543675923)) (node (lf 1450157) (lf 139650191573046) (lf 1450157) (lf 1450157)) (node (lf 5167996941) (lf 1117010363385823308) (lf 5167996941) (lf 5167996941)) (node (lf 2023651) (lf 101165136936982) (lf 2023651) (lf 2023651))) (node (node (lf 101715094462613) (lf 981883683873701940) (lf 101715094462613) (lf 101715094462613)) (node (lf 9076653869361651925142) (lf 6715425585324827770924) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1098999269653364884) (lf 16443228222) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3227907) (lf 792721502327144480) (lf 3227907) (lf 3227907))) (node (node (lf 11476983971) (lf 126452897726540) (lf 11476983971) (lf 11476983971)) (node (lf 140200686117047) (lf 8412670159695316156468) (lf 140200686117047) (lf 140200686117047)) (node (lf 123710025195727) (lf 8191237149027105013768) (lf 123710025195727) (lf 123710025195727)) (node (lf 3260721) (lf 7453340380972290916390) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 1597575) (lf 3211583) (lf 7453367404769078444074) (lf 1597575)) (node (lf 15369347237) (lf 1117015860944044043) (lf 15369347237) (lf 15369347237)) (node (lf 106115691389089) (lf 7896044233139708969014) (lf 106115691389089) (lf 106115691389089)) (node (lf 193520556703776) (lf 6272586616372495335436) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 774698310208405636) (lf 3424633) (lf 8781560010671462629438) (lf 774698310208405636)) (node (lf 103915460059277) (lf 9371927857734559154200) (lf 103915460059277) (lf 103915460059277)) (node (lf 127007083520195) (lf 9372062984415078187066) (lf 127007083520195) (lf 127007083520195)) (node (lf 16040681643) (lf 91269397528596) (lf 16040681643) (lf 16040681643))) (node (node (lf 10182981044251920580612) (lf 14228217940) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12282388627) (lf 139650862661696) (lf 12282388627) (lf 12282388627)) (node (lf 14966972615) (lf 9150611997831264501844) (lf 14966972615) (lf 14966972615)) (node (lf 7986798647) (lf 1071939182069088278) (lf 7986798647) (lf 7986798647))) (node (node (lf 120409073868947) (lf 1026920779927552054) (lf 120409073868947) (lf 120409073868947)) (node (lf 1531963) (lf 8486367059599694495788) (lf 1531963) (lf 1531963)) (node (lf 999917328870719638) (lf 5903633718300100444168) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3162383) (lf 8191246169420499304480) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2483200005) (lf 3260743) (lf 107763951239216) (lf 2483200005)) (node (lf 12282290339) (lf 10201169944) (lf 12282290339) (lf 12282290339)) (node (lf 97322144410151951708749891) (lf 1008906378532192310) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1892579) (lf 8781397853597086302220) (lf 1892579) (lf 1892579))) (node (node (lf 1433739) (lf 117656804573195) (lf 7674755370644922777670) (lf 1433739)) (node (lf 4228243499) (lf 117659287601196) (lf 4228243499) (lf 4228243499)) (node (lf 44535120453641) (lf 8412724209487914467392) (lf 44535120453641) (lf 44535120453641)) (node (lf 1958095) (lf 114359142055956) (lf 1958095) (lf 1958095))) (node (node (lf 47830433718291) (lf 15436177510) (lf 47830433718291) (lf 47830433718291)) (node (lf 9002839869819446395028) (lf 16643981388) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1008921229322158224) (lf 8486529217773582450784) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 25233924214) (lf 7453340374375221149722) (lf 25233924214) (lf 25233924214))) (node (node (lf 35736342749209) (lf 1144016568994218042) (lf 35736342749209) (lf 35736342749209)) (node (lf 855786745484361882) (lf 8412697176895033917484) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 122610245066955) (lf 7674566185375712411656) (lf 122610245066955) (lf 122610245066955)) (node (lf 3490073) (lf 765702103586127908) (lf 3490073) (lf 3490073)))) (node (node (node (lf 188423) (lf 3440987) (lf 104465953521726) (lf 188423)) (node (lf 101166882275492) (lf 8486313005409049673752) (lf 101166882275492) (lf 101166882275492)) (node (lf 55530505183301) (lf 9371972910223507357750) (lf 55530505183301) (lf 55530505183301)) (node (lf 1099004218327990436) (lf 104463000387596) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 5436219409) (lf 963853892201398296) (lf 999913473465630800) (lf 5436219409)) (node (lf 35737416622125) (lf 136351522422836) (lf 35737416622125) (lf 35737416622125)) (node (lf 110514207752328) (lf 8265123239698251857992) (lf 110514207752328) (lf 110514207752328)) (node (lf 15973613744) (lf 7010510428015306260502) (lf 15973613744) (lf 15973613744))) (node (node (lf 963870385950048390) (lf 1144008871808172043) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 105015777091735) (lf 136354072559706) (lf 105015777091735) (lf 105015777091735)) (node (lf 14430134419) (lf 16442982432) (lf 14430134419) (lf 14430134419)) (node (lf 140204310388959) (lf 90170691190816) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 123158188531856) (lf 963880280480464968) (lf 123158188531856) (lf 123158188531856)) (node (lf 69823350956079) (lf 7822320306140008218676) (lf 69823350956079) (lf 69823350956079)) (node (lf 69825498701911) (lf 936849886690279432) (lf 69825498701911) (lf 69825498701911)) (node (lf 3260711) (lf 130852890460196) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13490069641) (lf 3309929) (lf 114361558171728) (lf 13490069641)) (node (lf 12550758563) (lf 9371810764144247308312) (lf 12550758563) (lf 12550758563)) (node (lf 1026937276495052932) (lf 1008908577555447866) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 135805189808295) (lf 130851279847436) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 5570256915) (lf 12482723847) (lf 5570256915) (lf 5570256915)) (node (lf 12953460881) (lf 116560715481146) (lf 12953460881) (lf 12953460881)) (node (lf 5436465223) (lf 1026943867054456908) (lf 5436465223) (lf 5436465223)) (node (lf 1859763) (lf 8191210135125922136086) (lf 1859763) (lf 1859763))) (node (node (lf 88520954912905) (lf 1035926879402246196) (lf 88520954912905) (lf 88520954912905)) (node (lf 12416639157) (lf 8412526040109193527340) (lf 12416639157) (lf 12416639157)) (node (lf 1761367) (lf 16443277380) (lf 1761367) (lf 1761367)) (node (lf 3318163) (lf 909828290536620064) (lf 3318163) (lf 3318163))) (node (node (lf 15235113123) (lf 1035944471588290644) (lf 15235113123) (lf 15235113123)) (node (lf 140200551866543) (lf 8486466143189543338036) (lf 140200551866543) (lf 140200551866543)) (node (lf 140202833862863) (lf 7674755336560062316552) (lf 140202833862863) (lf 140202833862863)) (node (lf 3424565) (lf 108862791794726) (lf 3424565) (lf 3424565)))))))
set_option maxRecDepth 524288 in
private def p33018 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47ca93ac79f016949ce14182e4a36b46d411a5269830204ca456d2690169223e456888f0dd949b602e926ca4e30e841f3526fa4261fd203bc05d00ed49b601a806ea4d7059c06a82b70fc1479e06b91c1881e0ba23f0c05d23ce21ac3f08233001600148e051e780ba1e4c3dc91e687d71d5c1f552698f4a208e4428822a4cf03ec0d8808b07420d2c0cc92530f8f1ed43e351c9802202d48e48774a4cb21ac3f65261836602249304837913220da931c101243d49861f38199104a21ac3e5525f8f4202d292ec3a1239702d48e58198a4b70b3c36c5259a482105a92bd2150391495602e80cd012e01c43cdd2130f35494e07d814684d70e8413552518a9217642d8524f8bb23502926c2cd080d492e045826aa4930f5c2084815915a2052923c8850fd5491604b92438fda21ac3ce51c3811e039415191c2a483227c41651a58a8a46923c2c785109d45168a28618a47f1c3c39e516b91662176456885c902745ac409489f9142227a3d3c7a7016948f642c8877116d212e456884aa477058c195523986160caa899c7e522660b8a91bc1e923f347e48d94829882220a44095235a32a0ca2919c7190bbe1d72918c30b065148be180842ca45b0c04214522b86220f941d3522981c646b2457c8b1115e4522913c5170191489616e8264a447148c306522181c21dfa90fc06706be055a90ec185083e03a40ec520f8616483a90dc26d016a47243f3521991521f9290bc8990fb948563e8921391321e3a900c0612401484602f80b523ba0532907c32922ca0e9a441c8b110251de63ee877911061ae2906c28904d9482e1c48404a407465439e4799a4061e62904c285240f09b4902c7e724074784172417f808e05fa900c03300dd47fe06d91e8a3fb22ac3cc51fb811601840f491ed23f309b43ed91f791561f9a8ecc06123d9210604780e7013d1f66068829105c91dfe0478045013d1dce3ec87e10ee61dfc3c5884123b147d63d180b4a3e702d43cf87a30ee61de43c5883d23b3476403951f18fc221ac42051ef8ff20b928f6c1e9046947ae20f81d8a3d302d43cf87730fe20b928f3c06f0006051a8f2c09705c6478e3cc91e191561fca8efc0950a2203228edd1db01691ed644c87b4a3bb1ed444c87a2a3b71e9489381468ff31dfc3fc51d9800e125a8d6c08f23591ec645487b0a35f01bc05a91af0f15475e20682e8a3ab22143e451bda37a1f628e9c1b1028d474616b8378a39f22a43ec51cd91561f1241cc8a91071472e3e291c991561e828e3c421080d47163e681caa387013c04f47df8202055a3dbc7b7110a1f7a8e0c14700de46fe3d891bd91521e2a8ddc7cf0f5b22ac3d651b9860210c28dbc77f0fc146d63f080b50efe1e9a0d2c091034946ce0f48232a3630b8c05a87f1235f22a43cf51ad809a027a8d5c0bb081546a687c873a834f02440d351a7a2061b6287ec70f21f9204636187688f0f1e1c4085165a2ca204a3a3c7090e8d07e60fc81fb0e0546962b591a3909e1cfc3c2c785114946868b787898f1222ba8cfc3010dc1467603e818ea337054c1bc51998e221a4439d518f909e0c2c3c2880306554526387875c8f031cec8a4889f0f0220b48c7515ba2b6204a8cbc32b232b22743fec8ad0ff9464e44e873ea3071c2c8c15191913e1e04416841090a7214c3c4c78911361cfa8c7c525231b1b7c8c5c2dd082114b63b988470a59462607881dea30f150c2b551858e3a122c2c4518386260cf28c0c72922ad45fe3c288750c3145f63948705070e1d1a3a2c7050e8945ee39a9156a2f31bac19551778e1e1cfa8bac1f3005920a63c48828a2e721342b5517190ea1e144178412a2df1c6c3ae516d838a104a8b5c7891052104a8b4c829100f22c440347ff8ffe104c3c0882ca2cf22bc8b2c8b10ff5458e184832aa2c30204270515f8e120c54096833ca2bb050c1a8489191221bb2426c8a110991efe3c287be90b72124458885aa2b722c444d51598a7a18ba8abc7050e8545563c0880b06a1454e4588852a2a322843ff42f1860a0bc4064514f8e4245360a1858aa2970b4c14051498e76451e30b9145913e2284439465b8e0e196a8a1c71b07ba0d3a8a0c5430ad144fe00b802908f144f60f8829d050144ee1f983b8a2730ccc08281308b4b11242d251379c1212f46fd513585ca1f64899c8a90fe144c61e283bca25f02f430686090e5a168a40ec8a9103944b61e48752a25702f40ed512980d612b439884aa82ff0194074817f0105449e44287b6a24b0f0c18a833a83eb0304062802c83e707cc0fa8702a24701ac28c84aaa24301ac3a187250e4e12ca88fc0e902f2076288ec6d90dc20b3c88dc523019144660838564a22f1bdc37e85a0a22b145430447498e4a1d2230dc5db0c35444e074817903b544460808132a21f02e40ef474b8e0a1d2a886c7050e461d1a2d2c0950a3213ba2cfc5a50df2167a885c6250ea544263108752a20f1c2c1118660a20b16842cf8731220521ee04a844310f5440e289806b09a21104256510180ca144c26a84aca1ff019407684d7010521ee28884ee83ef07dc1404539915a21ea298c5310a72032287ec73d21f71d6c87cc89b21ef22c445750f58e261cfa879c111034543c638a873ea1df155c2ac802ca1db1cfc3738328a1d70c441e883a4a1d307dc1688246a1cf1764872c5490b5d) (ReplayFast.packedGroup 6 0xe8472482710fce22ac3f98ee302ee0b9c7bf4ee39d220b9e14482e68eff0ae46e58f2d1ece035c0d983a1081e1dfc74e81771fdd1f7603390030fba36bc79188250fbe3a2a412c0d7057205a441292008fbb019c72487df0fb9392615c81e901f23c4a3eec2b9011607a41d082710fce22ac3f98d9923ce3a423bfc1690f8a072211ac08b057202d4423877f03d208d40b0817b02e61e3c44c87e904e20e8479c478f8f1e377475587a181ae48023bfc847046a05ec7f7423580ce055c00b80e30143023c05040b5908e08d479a8fe5201a02240d983a1058607a413887ed10d61f2c05a8e490efe1e847b980cf23f20a2c7e0825920651e86033817902ad1dfe04480f5033102d680682c3011207a41d082710fce22ac3d087e911321f740d98fb91ee640cc02280e100c2019c0be808323da412c334904109aa411406e80b50a0241242cb815c846b211c15c8ee322663cc480f8f6f081e08d4809817d00ce1f7c7218ea100723dbc79880db0112479414882591f7508d67b7840f1e6206cc15c901302fa096411a8101008a03843bf813107960aa211ac04500ce05f412c8fbb03c640a407080831ede036c79880891d4203e401f929f0469407e0d980890572019c074817902ae005c07a810101063ee472190131d4200e406880e904b23eec81481e3052246cc11ac06105c646c43fa88990eee1f5c3ee8011042208d424786532042134c80f47438e4e1d0a899c2b9011607a489991e1240e38847918287242309b43f388ab0fe60b9a903c1e90572481c729920981a20a1c8fc520783d2481c143828504b238ba903c2b901160e8413887e711561fcc1738e2901a247e604583a104e21fb4435879d1e26000c04b42e785720b9a8f0d1f91e7207a404582b904b23ca414291e104d947e60f4808b05720e8413880e103d21dfc14191e10fce22ac3f982b91efe0b9e06d82e6a3c31f9c45587f30fd222643ee804501c2018415c806702fa020c11a91e101be036c7d18fa909aa19a47cc51e185720b92899c1e901160ae403380e902f2055c07a8fb922663884068828704da1f9c45587f305c646ce20681d8a26707a415c8f129fef0a1c1428e2e9e27022c0d983a11e253ee6074911f0efe0f2495084289dc70ae47f08f2d07423b8c7b3840f01b60e8415c8fb91fdd1f1604587d30f9e221445587eb0f8a4a027dcc08b04b23ee40f28285226609c2775d1e10fcd3b8e045806702f2055c010801702023a747718e3901a20a1c01c826fa48a09ba771c0e90141211e4238ee31fee40ec80d90591e7e3bac7c5808923f2036c8d951f9850a09647e551b383d20adc9034eeb81123bac72e82b7011207a4143826d0fce22ac3f992109dd703a415b8065008a416412c81851dd63f2c041909d01be0a1484c91fb09aa19a48484eeb83d20adc12c92091f953b8e7718f351fca40347759135811206cc1d080fb058607a4789d1b304e13b8e15c8f131dc647e47738e43069644d47dd8259202544d6068806103c60a4489a8232a3f30ae404581e923f23b2c70d83a104e21f9c45587f3050e484606882e4a3f30d2c0f4808b00c20ae49088e21050e47e2908c34b03d2022c03082b907424b02771c2b91fc23cb47718e39011606cc1d080fb050e483613791b38fda21ac3e581989e27400c81382b91e263b2c1a581e9011601848d987dd11321fa413682851e52096479c4f1383d2022c03082b9074209c43f487e7113222ac3ee87f3241a037c06d929303d2018402280e1057201947788f0f1da606140418f1309aa08d43348f04a41b0ae407092730efd44560d980610696494a456c62322290b9e20782e6908f22b484d47e58f1622a43f2920c8a5f211c29748ada46e400a412c78f11321fd48e043ed915a48440a685eb0f7220941f648ad8bd2179c45683eca46f48dc938834b1e2149c61618061258636bc79a8f311d96035c04581e9036e49ac8d987e11e461f740b288991d161fa4914828304d948de95f923720060d2c9388ecaa46f4afc91b92bf2586400a259c06b09654b0e16180610112409c1d081e9258309c43f488990fba46ca95fcff720763cfc80d8deb1cba0adc04481e901ae0a1c90352379e5a3cd47108f3100c20b0c0438287246d4af6306860f2577156c2e552478d7a1db23e4d2470f9149c604482c306963bac6d28ee71c36035c1d081e9050e4814138482590d62092410c2c300c206cc938882123654ae63a8842890431f7444c8820a56f3fbc1a58ef08f8722a43e152b5810e0344148803b012d4ace07b8163028d4ac6014847ea55f1a3461952ad80d20d8c0ab52ab829e044a954c4a30b4543fe02590fea54f018411a52a58a2a1b7a951c53703c14a8612c82a88f4b1e9405a529f85061dfa933c06124cd4a76079851301914a6e07992998a2a032294bcae307ba2be23d7c8850f5d4a5629b86e0a5270d2c8d9479f90721e2a296c0b50a5a1e7a948c2ef01914a3e0bd81d8a51b0e241ba528b857a46ca944c09305920322942c2fd0191477607781da907b02d48ee81488f4702d43cf87a3115222643c5883d250a1252943c5250dc14a160038072a5070d2c3f0528184e2002c0cc527fa4261fa293ec36d04c947ce06b850b0cd247ca3d4c7a9016949ee05a879f11521e2c039527980ba059c0a4527787a207228f9c4c100ba)) (q (ReplayFast.packedGroup 6 0x1eb411991d904e218d408e811f0e3e0e8c6fcd2310a8e1df43fd403d81ae07a415a912304da3a643f492130f4100468018011007a37e2738c28701a2457a6fcc1611bf2037c0688d931ce243fc7318e5303d20ad412c8ff71c5e09b402087e90fae08443298e769bf307a48fd92051b2500f6008816120060ad401e8dbd01c2011404184b523da02bc06f8fa321fe13547c98fa91f3210d43348f1323b100f60089003016a37e401e8ddd01c605848f5507b880a100c396888785b61d9a01ec0df01c602d40478045007a096490481610106019444390bf09aa41ea869d0d70cd2430283dd07b0cd241aa85fd0d10cd2199c85f920121a537e68d98e008a5f20cc2974011816a00440688df91c52364c068921d1ca537e66fc8010a4130a0c04f4df99bf23802903c62303bd47968f2910b03c147ce28984b29bf3032c6e3c04501411e763968766807b487412f4011a00607a46e38011240a38a2008c1e900c20ad404591fb1b260a1c443826d0cc61fa493287b5242e1e74119834523e61f2c6d281b101f605243d3857f092613f46fc84b308661104008803d1be547ce6c991f31b3147ee8fd825903d2394c902c28722bd480616d8521019147ee0f491f99fee457a8f9c039012d371e8018dc71b7a47b68f38f5d04b23dfa8f3c1e9056a0a147f74dc7a00646cc6e351e5809e038c153809e9b8f038c8d88283050a371c027809ea36b1d9416d8408a36746d48d94d719ae21d4a8f0c02702160cf411551d39e5a1edc77151c185b603228dac283244146ce80191b183d2457e15a8feea297484c037513d835200cc3f35139888211f2899c04d014944968f78792a247079401a826d24fe01ba890c03b03ca025c921826ca1e703c40ed500d856a4032874c8310825412e22384450e0541260da8832a08b01bc8df8ee2a0831cb42fe8766a077201c3fd501f856a0a14806c1e51fdf48141364fe590ea185a455c0d100760a444554fe181e214fa7b9cf7302b13f0606887989e6b151422e85688fb71e348fe8295012d1e663cc8096816b400c05a83450fb63cd27dcc1671dc51f6e81390030fb602d240fc27123ee207a7b9c73506e91f6e84d834503d20adc79687db23ee09c41d08f4e913303e444c4f35a0763cd48068f67857e0e840f482710fd20dee90b823286e70dcc37d837a847308e4789d1f1092d0fb60dd83ec91630afc8fc48ab810e4792454c0612369228615b91f28ee7018c3b94899857e3c4a135c08b04d5225e15c91c0912b021c92a48938e0a4482448c1ab25652236035929c911706ac93c4889835649aa443c2bd23f501ce02e807280df0174037407580ba01d2038c05d00e10666044819884670184119409b810e026a136c08b04d9066e044819a833b02240ce449780c6125a04bc087012d139e04684e6892b018c24a449b80c6126a24cc063093108de03082368477018411d423980c208e20a6c05f0299052602f81488297017c0a5414780be051a04cc087013109c604582708e871c143a1488582f64ab243bc8a11121215e450885690172284405477791321dda3ebc8990fad20ce45492748ee322a43b84831906620c240dc8331035201641988048f8320cc3e0487590ee21d2430c87710c1216643b8858909f21dc427443f911610fa021c88b008521f6445887c9087222c421477d91621df2413c82711112206413888090db209c436486b90d6221a43fc86b10fd21a644288688fa722143e9477591561dd2376c8970dd920d644a86ec8f07224c376477d911a1bb221fc835087d010e3c1804280231df4008477b8ef600423bbc77700211dd63ba80108ee31dc400847e781aa01743f343e7874206cc15f83e69e5b01849454ee381f6017c8e9477f83521dfa3a3c7270e8d3a961e1915e9d3b024c8a547498e0a1d22724c0532271372e049913c89df025427740a5811e029232ec7070cb90cfe385833e86831c2c1a0424780d2091a140c093050107de04981f68aef1c242bb44ad80d612b20aec06702b9057e033815e81070194041409f811e027a051c08f0145056e033815a82b3019c0ac46618e0e198232fc7070cbd15f6384857c8af31c242bc45758e1215d22bdc7090af50cf6385833c86871c2c1a1433b8e160cea423c09121e5068e04881a2834302440d044af80d612ba258c06b096112ae03584aa8fe705dc93147ed8e4a455a3f2c70b22491f7e22491228f1f01a4874426f85b6489a05ac0b5213508d606d81e901120adc0b487e5240102d642380b5046a09bc823415780ce05ec0ab426f85721e3c1378f2d1c423cc47918087050e07a4908426f84de1f7c81347e7a4ae01ba3efc08905720e840f482710fce22ac3f987df01ae39cc14382e48fbf0ae49048d9284df022415c8fe11b9638e41d080d700620a1c137478fa04e1f2c15c808b0f1e3a2c7968daf1c4200cc0f480d7050e4914136478f81161f2c15c806703660e843ef81e904e21fa444c87ed02ae05840bd878e8fdb0ae40f480f51e251f7e0458e391d3a0a1c07c920c8f97019c0b987de846b211c11a8f351fca403404481b307420b0c0f482710fda21ac3e590330efe3a940bb877f1d4a209608087dd80ce055a3bfc08901f2066211ac235204d0b9e322802c846b02d442382350fba1dfc1738daf1e46209474581771e710b9e0f4808b0572) (ReplayFast.packedGroup 6 0x7a40458061054648a475880f9006601bc3c5878d239e48643b887ad1e5a476413886350e3e0e8c08f85470dda1e1c1a8428d8022400c005848d057a07a40458061051a122413883a107463974018806f0f161e343c891cf106647f43d687d31e5a47641a2871f091e3ac43e58f8b0132072c29390990dae427c333909c891f1f0c2474489857a022c03087e923ee484c90b925f00de01dc8ec84fd006e00c425a84890cc6398c6fc8e66851b0044801800b0fc20af4151811d235a3ac208ec2bd03d2022c03080f9006601bc3e4878b0f1a0e8c8e787710f5a3cb48ec86350e3e0a3408e47e1857a07a40458061074209c43f491f72386484c90b925f24da01bc03b91d909fa00dc25a84890cc63f3c6fc8fd0891f03e43b8819b0132047c31a848f0a9e116486a479791323aaa246c2bd03d2123477d83a104e21fa4909926d00de3b6c0188796891b0af493f87e10696416407d848d04aa3f2a246c2bd0fc20d2c0f4808b00c200d4936878b0f62473c41987710292476427e84330afe123433184b321211e5e8e18e1a85470a0c15191231f95002e801801100161e5c4584d938da61d9a3cbc2bd03d21e5c07580ef01e636f46ff81a91c0636946ee87f31b2636641cf80f90f91380e0d482cd057a07a4045806101f61f241cf8ef10806101c1a28ee3224e1e942818e029de310746ee4797857a07a43cb8ef11b4a377420e87f31b2636641cf82710fd647543bf928f1b793bc66ee841d01f606c416682bd03d21f241cf91d308051e5e77887969bd71ec48e24daf8c72196a6c9c2cd083a0d7c20147c58d7a1a9a3bcc77923b11e5e902928a884b06a40d88ed28017400c15e81e901160184008842501d6039407780f31b5e37ac6de8d9324f237fc1d087c50f9209c400581cb000647dc3cb925f0a4e0262212c011084a22c64588daea4e3109c79c48b184b63ce2212d00303d200442128ef11bd60a3c4584ef1857a02d412b825b1f8d10960089003057a07a4045806124e2109493c92811bd6364c1d08ef0a5034a04945c25b1ca54a0693c82bd03d2022c0309221050609b48fb925f00ca023c27e80c8884b49c480182bd03d2022c03084251bd6364c1d081b31de3023c13887e923ee1ed492f911509fa369446ac0670191109680182bd03d2022c030801100ca3bc472e83a1036609c43f491f70f6a497c88a84fd1c3605e488f80c911aa10941dd4ef1857a07a4910828304da1fa43da82f3223e096c82c91151de149fe0d981b11df549e60d981a91f1549d63f487b5222949c600882cf0d4d49960669263806201ba929c0c70a7d0f9e206842707ce0d143e592b6851b0a34891400b87420afc3e19219243e002c138521f874206cc0cc520d88120c6c1de5209859a4a6a902c2f724414806099813b020a0cea819c63f0d5100f635f80c8802300f40089032a3f304040af51f180ae11e2137c06704dd47ae1a28f2ca24347f43e74011807a0044809437186e20da4381511b8a3e481286ac43f0f0539c616d911a8fb718e43544499a3e212623ccc7ad023d004601e80111e710a2686c850f21a900468018289002100f601e9046816b0a2c890403d807a02d48018e710f32480472187db02d2059c75087f31dcd1f6e01880db0fb601ba8ebc30b07491e6606d91d71c86374412c879900763eea3ccc2b704b23eec1488798a3af475c70051e79cce19a473b51d783d2036c12c91f89ce3400c01e91d71e6238840f48e70a3af0044813403d807a411a899c513095508ee3db823a9fef052475cd1270ef5381e289853e807b00f4813423581ce028201ec23501ce00f2144c28924c908d601e80e3200649c405a8e07046a36bc7a68ff71d161fcc76581671d723d427fbc1e9056a05a43d0878b2432494a11ac03d01c6381c80180b5046a479a7c9c1671e2108d67c982349fdf110423c4f93a4ca0a0c8994ebd805611ea11ac23524ea3af475cc0cb01760ad426480770f16475c3c94e0780223c8a01ed1eb200607a49388f9301b600f46d78e071d1601347f7403da3d63e4c0b0900323ce498c026804f007908d611a8eb89f2705848019271002236bc7918f9303023ca47fb804f241147ae8019271016a47ac9068daf1c0e3a2c3f98ecb02ce3e4c8fd8f289c0f07a415a81690f423e4c3c58f292432013c703520da3d6400c05a91e7241a005c026804f243e00f40b481671d09498e0f49262a4eb05a475d4ebd846a3af2906d209241947ae05a801123d63c8a938d047204e49c47a7527390664712938c06d23cd49ae013822aa4cb036c8d851e7a006479c008526381b63fba92ac1490f8e066a703d20904d9380e2808e070eca380a8e9c34506be474c6d251d78ff2475c9084887910e100a8f3ce0104b2479c7eb5253851209b23d7c11f0f5e1dea922c6a90c72191c11551e781b6479a921c441096548de0c081d8a43b01bc0188e52a42307a48e79219046609c41a2839f0805483606b91b0a40b165c2594ff783d20ad413687e924263fda008d0030022480606b828923613fbe15a809f05063fba3e4c1990f9209c28fdc04f014147b60f9822aa36701cc8de8f2ca17f14846fcc4410959047608e8df9023d3fde3d08eba9f27035c15a828522453a663858705073900f60f48061056a022c01e82851d3203e43d080330f161e348e792190ee2))) (q (q (ReplayFast.packedGroup 6 0xc4c19f4f31902e454491c4f298e6a054c1bb4f2384f244c2789c6390d453c3e43886169e0b1cd40a985a09df718e4778c46f0cb516ce2ed85b29dcf02042714edba2e6217a769c2d3080d3b3e43888731096227c2b586e50e7d3b1e763832a9d9718f431d802c9d8f1b9c39f4eb18a4a187a755c5550b893a8638387529d230bb49424e8b878a1d4a742c53d0c55399e36580c89cc71c4c39f8e5da482104a721c89f21e138be35e87689c5309e43524e218c72197270dc279076d380e18583aa9bf30bcc2144ddda4a2217c6e8c89f0e7d36f628a853d019136962a285b49b33023c07180c89ae3014405048999ae206c444c4d719ae23b1c0dc8f429ae306dc0d981bb1d9d22c60789206913306d40d98efe892f125c3cfc79f00e522360789298903f00dc06b84c700e51f9e31f86a28fc3410c25d903e8f9302442ff85f9019200740d147b78ab617123d6c10903411e5e2e088468f07025c89081ca8ddb05dc3ee448f881e06b43f3448d836e0d2c0a344898ab6173c2fa85c487cf040c0d043e38342069408885c4815747bc3dc400b8016409a008c78b00e5002e7a7800b20060f8c00880aa85cf00d4039420f8c8e0b9a055c3e70156083c3f9907887cf0f9c05544878ce619e438143e782c2083c08087dd068a3d9c84d420f9f263e92055cebb02d23e92008c00b02c20044055927107cd02ae008800b200612240778161015603bc24382bd03d2109c1079058891303bc0b080ab091241640f487968913109c077848782c207621f3c0ef03b10a8e3978766841f0e8440f83e6815b17f431340ab88420762053c44d08961c0a03ac08b057e4972005c0112006002c06580ad014e02ac6e880d501b203347b790251c8610cc79880751f76095480940759d4200cc04781e3041e0b344469021205213043348075237a4a9a107c1e32036083c77382a32025083e1a591150f6e08ca05acf13254d02ae00880b5014f002c05580ad0196400c00883e301aa036406680a71e463d34710820f1d1610ce0268234841f023c019820f059a108444692111e921e2c03a84c11ea1083e79f820f1d960a8c79c420f869603dc79687b7028d029e00583e3019a39cc00583e301b2035405680cb20060044053820f08663e8c7bf82551eba00d42434433884248dc83c420f814e002c1f180d901aa400c0f480ad019600442198f8b074209c43f487b50fae445476981011efe05dc02691c3013e04c47ae8283064e00d4107443383d248a414182a504da1fa43da92171e5a0d143e5843309124adc82c4489884e06040ee8e99221510ce84c91151e1d029e00583e32006004405380d901aa02b42198e911f463dfc0198487859a10747d48487011e13044468f98890f123c03a443381b202b4065843320ee108406581df0c4a028c1528d708867023c86782cd111a10840ec8421059a07a41c48403073e09c43f4921721a64762053c00b07c6036406a900303d2029c056806109123e2c7488fa3074203e401982710fd2484c90b8777086601d48ec84b5090e198c24c8f988913002c1f180d9014e02b40659003002212242468eab01f200cc82c81e900c20e8413887e92426485c3bb807523b210cc25a84870cc61264835448d81960a8c06580ad01b21224053848d01f200cc3768efb03d2029c05580ad00c242743c1801b00a2422c26380750f161ec48e787710292476421a857f0cc647cc848478381960282376c1e900c20e8413887e924261ed490b877700ea44548ec8433096a121c3318f050933144c256448d9d62499c742448983d242641d082710fd21ed488a8f0f054641da1f1c3e3002110962a9857487c7380412d9078851f17fc6c9400b8016409a11bc1e324da46f41194195893208da08ec313067502d612d90128017400c008800b016a047479c841d04aa3ca416682bd091e49b208ec11d036a06a416682bd03d2022c03083e3051e10947148fa7006201bc3c591cf24323cb48ec8271068a198c1cf819508161dc43b284331f5619bc88d8f9888b3147c259428f87c60a3c16682bd08421bb21f1c28f023a0f8c0d482cd057a49b43c5921108423dfa147c2cd057a1074908878b24da116208ec11d03d20af4244826d091a0a3c72946eda4221e2c90e448d859a107412a82bd091a123e908878a891b49b403780311c5d047615e848d0f1607a490c826d0506123c293811d1d55149e07291ac891f12343c591cf1e5a0d1415e81e9243209c41cf82cd083a100a246d26d07c6116612a8fd687c7470c7e340b58016400c00880b51e7e1164246848f07c61e2a247d2631c41123600580b50022400c22c8e21057a07a4244826d05163ca412a8f3888b33cfc22c83e30f1649b48e18f2887c70af40f491cf24323cb41f1827088b33cfc22c8f231e720af40f4848d0f161e448e792190fa63cb493b8270891b49b412a8f2888b33ce40728f3f057a4a0c1518eca851b1cb42fe876a816b002c8018011051a039407784591cba0af405a8fcb04aa416222cd279057a07a41d0848904e110fe0298101066e0e8e0bb81308547109c947428d8016400c15e81e901160184008848d027a0a340d9927905463974018806f0f161e348e7921923fa1eb479691d904e20d1438f83a3032a1f2c04c87711d6218d408f854708b21e0c21f866921390a8e0d99279057a) (ReplayFast.packedGroup 6 0x3a1a9cac70f0eb14e469ca84c9272201ac8645395a7224e4e032806b1bf54e4625f84bd00ca383a9aac72b26a94e3e1eb9148a55b06c4956538b81864e2a9c6c72d26e94e2e20c8408a7131ff41945387a5f21d029c2c1630c314e0e05c816103c23a3a9c0d0611bb5125e0078005092d3a3e03380651d1d418625f84c520c14dfe08c856ea6fb01ac03384bf1e0e059c7ce537b87361d2a9b5c06b00ca38443378dfa8e8b1d149b59156a6db031403580670c1e4db430653799dba37240b38f5ea6ef01a403380651b9a3b940b38f68a6eb01ac03393738aa6168a9b5c0c50e4e4daa3a2c745073201a480380671e2e4dc43a280c301724dcc0f08fb102ce0e2c468834b21464dbc204537387361d129b8c0651c194dbe39191568e8b1d14840536d8ab6168a3a2c0c50e8a4b1c9b5c7230c1d3a3e7418e8f1b2e019c0328da182c63682747c0671d0601946db4e839d1e059c0b48e829d1f3a3c0b28ed0a6d3059c7c253678172076a9b2c6d704c94d8e0359070a6c31d749afcfe5116d4d761ee916f26b710449acc83111714d5e3fe832a93c3080c16e8260938b278446c81c513894d5603580690d861a229a9c3c108594ca699488c6a6a321d430e534f80d2019c1fe831b06f94d3601b84bb11294d2e034806706260de29a4c39b22194d1e034806707ee0dca9a2c119230d001e3c8883f097e125400380708ee71dcc953534383c60b149535341808a0384041533f8036007c012802b21de15e299ec52109594cee31f86aaa673110c27748458e5e1da22e0c5c1034d139e27386b910d6211299bc1b101f605323d3c05f03721e9a0b9c17302b14cd602a84e108f54cce086859302bd49560d880fb02c649523bcc66f0ef14cc623a80530cbd4cbe72e8740a60b17f4820828d1e924b2c98286270f960da42a987090b3a15d488186730e054cb656d8a4902322d22995c06700ca07540c4532991e6046448d532787821d4a992c6c30e561d9a991c7110e754c862a9931f8e6a1c0a8f9c4df23e6138a96fc7350b411b9637286e725bd4c7639783f70ed541ae31c87db20d61a8a98dc6370cb5409632e865b00ae409298cc7350b394c5e18c812706814c562ed85ae88e711ac239802ca6270e4c040818ca563005c958531187ba104a987c051014940ce04a809320654c3610d8342a61702041335039a032396c1439038a613454c2c552d5812a024c37b86a890231cac40848f1a5aa23c2983c43923914c162a985fd0e5a1682981c1d508614c06040818e906b20d44278568a5ff1acc3ad52fd8d761b6a97dc09501261f6a972c5cf25c94be644e87fd24714bde96a890b11e14bd619592f3900a229c39f52f19d9e1862977c3c925b14aa639892a8a5db0cac40292eb914e43c296ac09501264b52974c3e521f94b9e44e87fd24614b9604a80910bf21722971c5450ad54b5e04a80910ba24b5a970c8cb11ee046448f515d8e42457296fc56b25bb0cac96dc80510a14b66047809305594b5e2aa85ca93b3023c04982ae91fb23f401087dd02be27641cd894493b34b1c4a249a787364b1a485c3c9121526364ec89a707ae26324ecc3d107ca2762966c351259a1cf296ac7db0d5e24e2967c7511217023c049890aa593025404987c492170bcc15648fd920a4b2447e8715062204f448583d1259d45568aa88b4a5a74b341a852c9920a23f401087dd027a0e5c96983cf25914b4e18892d18e2a4b3e1a8873f259b1e1c4534f3f8e163cfa965c5fd0c5116c62ed85b0a593024c0488f3b202a0e8482d52c78e4e1d12962c877116945ce1e49172a5871d4421852c18d7a1b7a4d8c5db13614afe8df814683fb07f40ff8702a56f022c15a87a6a56701840f18770a55b03ec41e43b1811a141c4194391858606ec8fa422783fa042c16983b106d23a7420187dd064a089c1e48391254304a41a1529f8b26112c259529d8e2e1d6a94cc0ef01914a4e83384c520f94a2e29084b0a50b0b2414c928183e20a0293fce5b00723aba876c413105620b43fe889f21d949e60248082a4ef22bc44d52718aba16542268702a4cf12740164ee180ce3b82931c78f04c1497e92580c901220ef2786ce5d21e13b86035859e86ab3c2c78686671dc10d361a686e706a91fbe41387eea4bb19f41234199836203ec0cc479b8f36025a925c09305a6032291bc0d700dd48a621b87750f1920f602f883ca43b03dc903c1b103321f1c0a4520580ae00b28f7c5fd0809476632091d38e661c0a775c2b505c63bac92551c58a3e12c282cc51920b10ed61da91c385a6100a8ded151105946861f291a0a35b0b3420551a590ea22da8b9c2f30861448e1cc874aa243086c19d511b8ba61d4a86ac5d30ae9434e3948744a13f1c3c8d2413b8ab6171a09ac13b002e04d284ec3cf2465426622a8568a1231bf432d508b85a61022835c2d51b95416622484ac8903087c710447788ee006c240502980a240962218478a043455c37b865ca037201419450138bb618627e8c5d10aaa15da7e7c315077916de2f485b69f97150c7e3c84b0ad13eee2aa857a9f570f5c1d44fa788aa36ba7d1c1531f331cd42d34f938e6a0dda7c5c3010db53dfe2a985789edf177c30c4f67810206427a8c5370c5d3d3618483dd06a1111637e865d0cb6015c22284789e93174c7a1c5530aed3cfe1e387529e73)) (q (ReplayFast.packedGroup 6 0x1f8603290b7033a07b405c816102c637047088df5096e38240ec811526ce18942be87e09c2301940f681631b82058405c81db096a07b485b806502c637046a88e1126fa108c3a9537d80ca07b40b081631b824dae05c81d8a69f019c779514b8696265285bc065273a37821d7c1b90b0e05220cec06b20de0ebc9c981ed00d6452c821819d075e07b49c98d5b022a12d403593c126d6059406b806b00d2016c7ff90b721820adc3d0841f0f1622c49a790c6a6d7007c009887b1fa211e29a7c1b90761356e03580671e0d06761d7939303da01ac0ce8d5a8fc307541c79328833b01ac6c2914b033a107c211806b0172442c0ed81610fc242de06b806b00d2019c7838fff212a179e15b93b8833b452c03580c300d2019c02d87e101ae36147838fff02ca03dc3d082b70f161ec43e1848d212a443c8858623216e431c7a581b501123b8c4198149068a179c201839f0339452e0358115096a031405c801f00264f049e3853f08f211ec31285770dfa3b2612a865c9ab742a426290c4875f0ebc0358f9c8ef306dc9d843af875e1de2429c71310a616221d7c06b00ce00748a581ab035206b47648ef9075e452c0d5806700d606bc7848d5b22124d3a8a5c4b5018a02e429f939303da05a406a803326d6452c3e8536b8c264e4c0f68169268703540e54099819e0262979c73506f949a67708a0ca16f00741d7c3af0341384600f80130ba611e24fec34b1111026e148809a92b717bc43687ba91c7078c11947858f0a1d02102c805065d07b610281ed096a01ac0328ead1bc241bc97984bb20cd08160f684b5003e007400982050ba611e44718139072604ca102d34f0409238e03580651b363adc25d8eb4840b07b410285d700d60074009895b216e27f49d38689272643147ce84c526fa185485488e30ae64ea24fec01d002618b42e9926883db1de403381ed2686130478c84b5040a27f40f6936b269e4d0c25d84c127464f3c2eb8ee11d864144708939b2216059c7d953a380d240229a1c20526d64d3c2eb806b1d6e36149a1539b8a16016c0dc8587117e4e2e06b82b7106620f43c5800300dd4dae9ce81ed80ca37840f6934f896a031405c853e83db08140328d510bae07b49a1c7531c23384431449fd80ca27f46cd89fd274542de03581ed277e3ada4fec20513fa1de403590b72736175c25a80c501723844314853ea16f01ac03286d71bf601a403586850bae3b8403380651b4e37349b585871415256e035895b20de12fc83e46898c421a224fec4b500d61d4c9a793cd279236123bcc6890c424f2a344c06b00ca44dc7074621897e130486d4205896a1a244fe8205275a12fc25d84c10c421de486d84b5097e12ec31093cf098201ac3a993d3216e4e6a941c01d00260f2c09850b780d2019c12a8fdd1f66402478c803501aa059c037878b239e1b5c871866f2685188697990b70c4242ca3bcc205275a12fc34489fd27a21de483e8e110c5d22a60f488a88ef31a244fe8205275a4f449e986290982030c035806900ce4e6c7d990091e32414406a81670356222415b9283068a42949c5841908061d941d690e3205e14343bc53d38c46384484052f9a5f246629e8c4b509761d4c9e7d34f1afd4eb634489fd040a4f3c03584b520de43146c284c5275a42a29e7c9fd040a4f3c035806900ce1884311906f1e0e3ffc7ce8d8501aa059c0d590c90ea64f4482182b711124a0c1a29095083246d436d53d180d609547e9803500d601a47ff806f0f16473c36b90cb0cce4d0a822c03120894f3e03590c6a79701ac9e053b9836e4a0a102c9fd0d1201ac03282051bf6256c03284b51aa2382425b8df5275b4bcc9d653b3a4ee48fa9d6c62f0ea638460c0801d00260cd4098495b80ca3782102c0651bc227f434493712772081249dc0692765081603580651bf64f2c03284b5279e365400f801308f6383c31093d1066a188c0328dc1019e019c6d381ab003a004c1028283026205843c1803b043e3722102c06900ca37340358dfb0cd2188c6e080cf010e019c6d381ab12764eb436b86851c2209544ad897f058a14346e48205115124ee03480651b9a01ac6fd866905ba1b6c35d893aa7a301946a88752a79f02e400980a0a79b01946a853ad80ca37529d2c7152743480c8b1534f803e004c384870708f94bce00f80130ae611e250ec72f269d2866979923893fb4eb49d289fd27721d1450e8065274228643488e0ea74303149d7937126aa183a4fed3ad00ca27f49d093cb9bea12e470753a1896a007c009847893fb4ee43a28a1d275a12ec26089fd27421d029e4c4c1097642e29e3d0a9098e43229d6d3b90e8a287403590c9275a1a4450c53c5913a4f0e3fe9162a783431426490c8a7432274425856e8d131a249d081eca77f12fc75f41ed80ca366a0f5c1ed03d61df29dec73b0efa226a9ddc06500ce06f40c453b98c264e429d5c01d00263cfc0985391a7564e4425a80c50172019429f8e08a76f18dc32e53b58dfa1bdc2d153b380ca09829d8c2c325054ebe3989374a75b031403590c726aa183c398936ca7574e449d284b5018a02e4035853f21894ea61c98138a74f06049b353a5896a130406280b9272214fc86d53a38d124e862608ec2a73f1ff4197468980d63ada342c6890dee1a129cec06b273741bc2609082a73312ec832539782ce) (q (ReplayFast.packedGroup 6 0x538e2158255085953861dc83bb01260c82a6fc09101260eea30acf8d21421854851432186420c8c01654dd9ebe103c7e1513ba2765352a6dc0c70c1153661db94d78d3a1c0a8ddc11f2376072aa6ac3f30ed5534e183870f25e953468cb923ea99f1c1c190863d0e053c3e2ec8f0f21cd4d6e9ad875aa99b17a49ca54cb8d0e1a0c29084aaa99350ac1ee935aa98f045497a54c588de4c6aa61c31b07fa0ee2a05c545281553061499466a73b1cac9ce5195a32a0cbaa5fc6b30db550fe2ed943ea97b0f7491946438e66190c3814d298bd2176c69454bb838a52c2a5cc30925e952de2948616a96b17a469354b38dfe0edaa58d1450e7d52be2e885550aea3f44a56c4432957015423d54a9822a458aa53c63d042e1972a52c5550ba215d2a51c63d04321972a50c7310e05527e08a8fd0a93b17442aa80572937014c2bd5191a3221cf2a4cc409076d51ae359946aa92f0c6c1df485b88c6216aa4ac1190ad551ce3ac94730c2d524e2308568a9230bdc94a548f8612223c8c953d984864f625dec119283129665c88bbd02862962906c1a3241a0eeaa46c5370db94b7696e856ea917177c3ac541da83a15a2a44c3090e3e1df2a43c3030dc152161e7918aa4b7496c3705483a8ce0a4c20854818e660de2a3fc2030cb951f608c8a3ca8935124878547b861248d439f547986060322a3bd2dd268951d642887c102d54a461819290a8e71494a38c6b30db151be29286b30dbd51b602780a4a8d70b7436e54698416519e1848328a8cb1a14a31c2490db9518612786daa50f0b74943545f8a3a0322a2ec3c106360fbc1dc53d98e664f62a2ac30928a9516e28791e8a8b30b7415453238d1a4c8aa0cc6e52831515e1ee87fe846b0aa415686e1043a08d2a2ac2030651514e13394519b8e0ac2a27c5110a3a1b7a89dc6fb227551363988680a1d343a445c520d834648329edd3db0ed5512e0d19130a8930c2491a544785b61b7aa22c2fb0dc1510e3968702a80b0f24a02544185361b7a9cfd39f0e7d46568ca8740a86f0254a1b8574a87f177c6915437888650dc016543d902e50ee3878dd0a8730e0c1b95437820615daa1ac3d11e1950ce0ce89e6a8630f747864f0f90ba3c3a196c309065950be2ae802ca4b3496439f542d85ee0ac2a15c71b07ba1d6aa14ce910dbd509e398859ca84b0f5c91f915b23ad508e395868a88a31144221865aa8431bf437b859ca83f459c3ad541d88aa196aa0dc1090345506639f9179913a1ff44259178a82f48d43a047ff8ffe458aa0ac7270b39504e132829904c5504612d82b09a1b176c2ef8d0ca81f0464527539fa73e2272a06c02d06461e6e2af87028c4318843cd485b8a8a216c6d2540ba62a216e42d8568a8130f3c9d954078bb64eca9dfd163237a105a949d2931bc145969df818e9c07380c8b29230a4ef49dc39f540585e60ac29e2d3c521e1500e17d86dea803015c15853ff8232291a9fec6691f714fee1c28372a7f306744b653f7843e19829fac21f0cb94fce0ce890c93bb06744ee53f1838a28d29f7c08103114fb6391876aa7d70bdc37053e9843a0ac29f3c50123d145e68bc856a8a13357c30a8d8a89cf142427351a18e3646823c1c0cf0f0501d60d98074a3c304048f04deb81aa37aa003c0d9000d4f2606f82e8872301841c8442781de109a04dc03b01354f1e9e493c6a6431c2499053e5859a4a62903c0fb240d16de2a485b6a27b05a489e426b857e09aa44bc0db112d22560188894a6cf3d249b3409980720262982c72d2609497616c925ca7c70f748b7489180be224289dc3c122754f4e18a93d28be30b4c2f841f785a207da9f0c25b0db94f7e044808b1c054f7616a80c8a7b71bec1db53d986360dd29ebc6f922ad4f561fb8844a7a70f0c1db53d18e5a1da2213c42703bd4f3e19486eb0ad14f3606b8496a7971c041bc448f82d200cc24753c1862a0f0c1dc53bf82ba47e40c8477381ce028a24bc4970ee54ef629187650c194ee6301813aa75b014c09c4d498ba615da38ec71d0e261c646a453a981e603bc31651378e6a1ccc25746218c4244da3cdce0f0c4318849e045c180621e6a088c1110b8108ce0f182c30465371e0708dc6a74f011c080817502654e8e2aa85c6a73b1c0c82591a98c8600b27dcc70f23521d623cdc0cd0f3601ba6f5c1b102ce37ac7dc42a3880e0a8c20153938a36170c3065237806648da376c10106b61bb29c8c1ef048d4cae13c82a8a16f022407d81b12391384689681d883db18cc34693bc833b019c0ce81ed1c22130478c4e1180ce01946d34dcd8a8a15a26e5d39311491e263c487588fc346443a046898b86068a2f8c3ad1b950fb64ba848b12fd07b60ce868903da1f841f6816500ca04540338e1087db4e440ce87e103da05943118ee107da237c2c3939c87db07b408a93912656188c77081bd0c2606743f08165098203dc85b805b273a06e42858587075e373445f89cd0f7621b43a085ef0be2229c4188413082e0f741ef83d701ae0fb29cec19d098243826e6c5871b994d9e033806b0b3e03149b3539390ea187a9bec7990f654d9e7e8938d0c1937361cd8a0c8fc31f8403281ed022a019c6e68e118312231a6e6c19d0d1201940348dcd216e0674708937d083e37bc9b3834b070a23e29bec0b9033a077c708c0650c463b8470685871241) (ReplayFast.packedGroup 6 0x4f22b15c1632c55555e1e39556a6570f14995409b81a2026aae7c3c32b9d05ce0808172a60b174c98251db80be476a908c2bd242158ae0d595c6a55b0224956562985ee086c13356278ba618bab09c5cf2c2512ae32084aaac4b011c041512187964482b11d52f1021588632d94a708e5587e1e58752ac3b015423c522781e2489ab0dc1d72c29397672e873c9ccf1b2473356198d961db2b0bc2cf253158561fc80c8ac2717e43155611a37a56d2b07c08102a60632b06cead1bc20594779560b8bb645ba9d8c6a503ee1a2a797cdb31e823cbc9d88ecca78f024404a85ca9bf74f1c6fa8dfb1c1d58260aa85a32b761682b03d0e1218e1304706560586ee092c1be5603a102161c83755a1ab265682b00c3610e0557fe0a78378abfb054c78287011f2557ee12683788d8b12a4362944c8d8f0bbc36386dcabf31be437d8112abef18ec236865aabeb11d4a7755f3849e0df2af8c6ff0dee0ddaaf7c5450ad957b62eb862894c30f5c53055eb8e6a054c2d155df8c724094aef55e9a76e18dc1218c3d044a3fbaadbc5110a7d30f6399868697172e2c3588c3c9a6f15542ac81a69a53015409b4d0d9a52343469b4ccfab6e333aaf3c55d08a534c618d919a90bf1cd442f471d8e3a34c2a0fc31323b13a0e1eb941f2461368636082c90dbd365e7418db71b42365aaf2c46d0aae15eaaf1c6bb0d491e6e398879aabc307dcae955dfab663882aeec09101260ef2aedd015206a0a1c72b55cb812a572a7decfbd201e392c1458fc29f7b3ef414282911c893ef671882871f792e161ee83d7170957661eb83a6abaf564c98f55d58a2a183aae9c6852ad21f7a98fc55b263d4af695e85c885930b2416786a4aba30b2414055cf862a0cf2ae6c1090fb9572e221802cab93110ca2784eea72f571474993971b35571e07b8148ab8b57146d381691da957160b181651b81570e2ed8fb8ab83113c27755bf82b20de22d5c815111e16ac1d354e9a9d2172aadecf37081e3c92addc51f095956e67d98e0f20a23c6444490089e9b1c6c7a655b7993e0f4463155b587ae104aad9c6391e261aa40f8959cab630c4c98f4f739ee60dca6fdc4b91bf556be24c933d0db940eea33903b1e9956b637095950db54b4e38792d322ed55ee39995930e053496abd8d2498370f5c60d55ab88825662ad4d59d1e25569e81e8fcd050a4072ad2c3792b4704343814fc9a06a3f2414290149bb712f42648ddaab431cd43cd559f8cba1bfc19d559d8d52566e3608280ab330c5c18c802cab270c74ac9556f80d2030cab7559780a22102acac5170a7d564e18f802cab23145429f50fb8e1e43eaac7d02f214a0e847ac47898e1e1e229c5c06127153e167f98de3206e3bd44448f849a4b31c41f28c368a5314a430f4d0d8bbe349254dcd0d153528865108a170bb2283aac6c4732b171cd42af831f0e0556262a485e92309466e39a919aab0f054c1b955859bc2170472b5583a6321cd4ac0c70106e9307e1eb83dd183d55fe82d9035081e3e0a754c3d70749344e1e88a749a1f375c75481691ef12a6e68785e91a252a4e5498a9b0bd22a5254fca9f1533176454c557d8e6e1c0aabdc3dd07ae309aabcc80b116955de08281070e0555d618f8374aae70c2c1848c20aae34b9c91f556f80ce101c1b94d318e2234c2ab6c3f1019155ae28f84e0aad31cc43415567893a1382ab2c7dd0b45558e0ce8950aac302ec204555f84060972aaec441095d497e29a853d24bd556e132927904bd556629b84e0a29b17a48a65557871e46e2a3cc2cd081117fe99288110bfe0ffc6de45ffa64a1b0c40885ff0dba0ffca3c5555aa6e0ceaaa9c3dd082145362a4914ca037406c4285551916a50aaaa7ce7f05223f7a91ec719247a1d62aa6d3590eb543a61ee90e92855552e3578b80aa9306f48a255478d5a2eaaaa2c6ad1761550e1788430aa831cc438191a98c8246a2a9fc71902864f8c91ed23d0b1554f644d88a521ee21d48a48619079e48be0de922eaa77212ca3952778e1e49daa9cc383245950ee919943b11694c26984889aaa6f0854110802caa6b0c2438d8876aa670e5c8dc55318aba4762a97c6c3264a1b6c90486d8a91f1c54a47552d860614ec36e552b838a37040b28ed4aa531c6c3908d2aa5b74b6c2b655278f4a21a42f755258bd233caa91c30902320caaa90c3090e4221daa8fd3e322ce519a549c5db0bbe2a4aa8ed16d237b46f4195551b8a361822a8cc395221942be2d085a30a3e1832732c45d216642bc2798e64aa2f095c32e5515817a183a87dd0fb0e7d37763898ddcaa2704340ad55118aba510aa87c55d093a114aa39c871116651ca6e8c2230cbd217e2ae87028b63176c3878dd110be22d42d8914903260f3c9e0550d838a1862a85c84d1b9951ce38c85df28e5542622a8dccaa0f11cc32d508b877a422c1dc5477823251daa82c2e105be1e92a81c45d2281540625184e0a9ff1a1c12684dea9fb18dc32f54fb89465132a7cc5d70ed51ebe2a785510f5d53de0e28416a9eb1c548d18dcca9e747543bd5147a28e1cfa979c15325e553c600c802b08f1474e383863723a516c62a285b0a9df089433054ed86121c541a754eb8f964412a74c51b0c1d539e0ce88d8a9cb0194033818e98170c841db4c018e1e1c543888c6097f32fe460585d918012fe62ef85db17f1))))) (q (q (q (ReplayFast.packedGroup 6 0x2d4512801d128e0d54399855106920fbc0d0455180d601a40338065003a004c09b90071e2e38348638ec102ca4ff447443558e721cdc03580692c9103760628957013e183c51287390df61be403580690b8e17343a880dd077a517434f86850e6d03764ab8a25016a031404f860f0df2171c2e880dd01861544205838506a9154639c83490e6e10ee35d962c869301a403393fa81bb0074009813926523b0204fc0b5144a24bc04f875f0e1a1cfc45288750c2e149436c409f944a24bc1a38957016a0d2404f870d0e7e229443a86f9003a06842e385d10c3206f4386872f11f20c2400e80130272019c03292f52c824ca204fc72f0172004c2c083c9013e23e40ce870d0e7e229443a86190c2e037444d9153081a0c24a2492f5007e10ec0d68927124215242c5914f0696154221dc3090e1a1cac397873f1136201c1a89449033a229443a889d102a1ff42068065087648ec30b80dd0bba1d847308df1052e22522c0c70d0e561cbc39f88a510ea226c403889d102a1ff42068581079e1d8430b861901ba10ec2ee885d102a1bdc4ca898921ce475c27282690d5517760ce9153100e217440a87fd00b60c241a783510bba282c4dc854921ce494491c923123ae16240f584390a0a00fc15e90b68bbb17740b381ab24ae01da0e4c7d30391177603580651bfa19bc70a443b881a01945038997135e0c2491c83ed06a244f40a1843b1bc51606386873f114a21d491786188aa301a403292151b9d0d2600e913b0692068a21dc39711c10d2689d80b5125e28944ab870d087a17442de873f113a229442588750c2e246c4908013017202848a0891309f213c473a40b5868e24bc5128957016a0d24b1c843a887b1bbc993443b8e5e1c3437c873f113a1ff421d892111f2004c00e81310286067446c9163265217442bd88db08de1ab4473443b8e5e24842ec89970bb2050c47043ed86160e9a1f4c46f13d61ab4504434992ae24841f4892e816b24bc05a834907d3177c4a3435580ce019400e8013031a0f9c09c85d10b8d0d264ab8920816b0d1c5128957016a1cbc4ca83090e56282c3aa840d0e1a1cfc968889d11361ff44038353046208bc1a485811ab50d260dd819d117e016c6ad850b0876125441d883f104621a41f485f3247248c42a8803f0ee902d6397872b0bae0d1c4978a250e1a17642ee83551342284c18490f525a2226c4038353016a150c1a489fe816b0b0c8a9819d0b1a07ac3be843d01690d5651283470e1a0d5439f889b100e454c2c683ed06120d4c2c0c66d291d0fb639788f886ab01ac03385811e0d0d2637786f913ed0d1e49789570dde1be44ba83550bae17644bb83470a8627dc4b8434792ae25d41aa9071144a1c3403480670e7e227444d83491dca454c386858d0e5e2584395897f00ce19bc3368669068d0d26386872b12fe1cbc4b0873f1136175c0358587028623341f68349072e4d8c3b0877d0cd641d21f6c143119a0e5c7f64355a0e228944ab806b00d20d547ff8957144a41c41aa872f12c225d4386873f1136201c1f686eb0b0a0d4a1f6c70d144a24bc4ab897520e21cac397896107da25b439f88a510ea226c8a9889d1096019c032914f119a25bc4b891870c3204540de964092df255c512907106aa031403490070c121d8e4b794a508de25ea1aac72f12c21cac4bf89750e1a019c1aa866f0cda19a439d889d11360d1c2c283490ef90d5639789610e5625fc035806900ce3c243af876306aa4d8e0358143069623341cb90569e1301ac0338f0926c6050c1cb88cca0e32894497895712ea031403580670c1e26142ef964b1e1241c4466814326c60e0c4b0507180d201ac80080671e1249dc838834b070a2582b25c92f12ae25d44c285df018a183c5128069200e01ac03493fd12fe592634296478d661e229fec66f27f94c2693b834b261243d2b22ca0d1402019c00e801311d604dc0a181191d0d590e06a9215839248540385639872e58e2b20c397030d54f622a93678a4a136a510c92f1442177c2ed8a06a32f23b42ef88de944b448c4a04a2393be177c4f449f78ba2171c00e9327034127ce4ca85df1349255ea9e89570e4e1cb406294331dc227e430694a508de266e3568a2492af54f43968731018a06744ab89e51dc227dc30694a508de1ab45114957aa7a1cb4b20819d12ae031405c853f13b61ac4a22895092af1cb439a80c51dc24d9c3068115294a11bc4c8830912ae27cc8cb932292af174437786ad0d6244b44ab499193221ab44cd5641818a3b8430694a52c7f4fe4237954992de25ee356897aaa7b24bcb2095491dc2175c2bf840d0e1a019c032953d296206746f0963f1de554f677085d70e5a1cd4386839711a223b493b873f07ca234c1e0953caa9324bcb208ee10bae1c340338065003a004c0b081370e7e55249cb56418e4e2502b1fc0d5035607243e892130f6a01c400181489fe71cb403580670ab6180c2d34fed80d601a47f685871fe558f60b281631b8958ee03480670dfe1bdc1bc563980d2019478fc30104c93c76185877c802300d49598010868f3c7c3b0875f1e023c741a38581111d58de2e88752ac6b0c441e8834eac671af4789563185f61b6ab17cfcb113930f6035806900ce1ccc61e86ff06f9386e1e28e1aac5b01ac034868489ff38a413c94b2800f13fc00353c98576) (ReplayFast.packedGroup 6 0x7ac11d892f017212341aa8961263a25ac0f081c5070d1236008848d29aa4c744c4448d8172019c032801d002607840989396870f01ac033848c86ab24bc2f98011017201ac033806506aa0e1c0f095c5083e27540e2848d9daa161c7ce441f8e2628621c3c06700ca4c743b589a3083e1c4cae28a1886ab4fb41e7835507320e2c4c54355861624bc05c806700ca1034a8e81e12a5508ee49781eb0bb2016c46688d111c22874469823726de23aa11bc30b0e2643d450c889d022a1ff44258fd12462237410185432282223c32a84550c62197c47341eb80b624bc05c874503d623ac46688d121ea4c7450e889d114e078446b88d30ffa20c41a3923100d2019c9b890071e2e3ec4444823707a610420f5c05b002202e4033908126e23c5c0b38fb103c2107c3b54165879e30f20a3c63f1c5102d638c91552465016e062860f125e02d402d806700ca0634b0691972101016e05a80c50c1e24bc035806900ce0d5402d870f22ee226c87b89210bbe48cc9b890c7200e3c5c7608551058616149fe80f7036e05940a381eb0475016e1aa80b5018a183c033806500b625d4506874514423f444fd839b11be04647439397017201a446f81e10232107c1c38eb322963a7a02dc92f00d601a4033806500b6177c38c874526e2431c8038f171d822304019858502ca03dc4758189037a12345008fd1142a1864438886f10ba43dc0f590e724a248cc21c8eb9222912362c287190bbe1864438886f109643dc0f59141246610d475c848c86ab02d40338065130a0d540c481bd0b9a0e6c51845cd833a27a4507892f00d6019487a889d114a212c43a861914423f442e68a0486ab283c49780b900ce01944769397037a07841cc8a3121ea2274452884b10ea4d145028fd11442186205ac0b5128d08ce0669044816b00740098139018a183c008835514421d1405a8975141a08cc4ca85dd022a45249e188b28bbb08cc2a8899484671c3c08a806900ce49dc1e7837d063628644d640b586aa2884062860f046602d22c0c6b30b0108ce4798719022a01ac0348067003a004c86390071e2e16149848131034605847ab8ee30f7246dc93b8233273d0d56062860f0bba2484a52801106aa1d14a19846f133627e21aac71900d601a403390c7200e3c5c2c2930900d215542e885c700ce00740d088f906360d541be45dd925e177ca52819d07d2288a04fd3e326b256d2008c011013e02d63a28940813f027c00880b5125e030c03580690bae177493487230e521c94393840913e6282c50783dd212a3fe433490a48bbb177400889408be701ac033906f0b0e3bca2eec92f0bbe027c00880b500d601a43918725145e17741cd908320de19a47f845dd8e5224bc2ef8723134a15fc05c806703c2465c0e281431da902d649789d50e8a1c8c39389d70bbe2732008c09f016a25ac00885d7125e1c3437b85dd1dc227342ef89d70e5e262ca2482030e7e2274425830928924bd408a85f31fa2272a2f9d14108aa195432f89d08bbb175c497806b00ce273c2ec859f139917368a0953d0c3d14ae2eb8ee08a1b105c1a4d2870c3d02d605a892f038a231c00888f30e1a02d41a4830925ea04549dd4349925e175c1a485df11f21cbc4a3434986920d8603580670b3e265205ac0b500210d2639a89208393080c13040b58e1a24bc39f88a7106202d420940dd87ae262205ac3cf0bae491c4a385df07ba248439a88f8802300440b0892f013e1c34062805b0e7e229443a80b50afe0374399872f0c1e0d2445e89d313ae49dc3c482c70d6a271c30b86190a5606b40e487a486930d14386873f114e20c4034806700ca0d242098411037a0b747c283611ff637c44448efe869301a403383cf07120dca1a3c8a71062229443a81c70c3a04fe06f841681bb23cc386809f0022019c032910f11f2062418494c6816b027c48380b512421cb4386873f113643dc47c93e3128d02d606287350e5e04fc3078348802324bc04f870d018a02e4035806900ca07840088755118e06741a380dd0e6a273430780b4892327341ee8994887b3bd49b48de2868f0044463809f01720784386892f033a03143aa857f0c1e01ac0348065120e02d693b8789058e07147b58f9f1b86496428693fd2799004639c809f002204fc1ce80b5270623b439688de816b004409f870d022a02d439689752972265205ac70d125e027c05a413f8e6a1cbc5074011813e02e40f0892f0e1a0314035806900ce01942bf80dd0e661cbc51789d70c1e261446188ed038a067476b8f6b1f3e370c92c813f0cd212440b280d70022465206ec09f017207844638739073a007400981311d1d02d64eb94bb11d9027e386892f12ae28941a380b5013e037421e85cd141e285c476854921ea377444e889b114a064c3fe915310ea453c2c58619134a058ca2e9239137d173621e80dd018a255c04f860f016a0d1c4978a25069201ac03485cd0f121acc34292770f120b1c39c840d0e1a1cdc1a2892721ea229443a889b22a622743fe85491bba18642c5813f02c648e493045cd91c21c3437b873f0f122274359885d21ce160627286a2887b03144ab809f0c1e02d41cb9080869301ac0349007218e4ff45058733132a154493b40dd8692037400e81a10ba210f22a8c06900ce401c1a58f1686ab0f3c93b434981ba03144ab809f0c1e)) (q (ReplayFast.packedGroup 6 0x456c8755311a5f64c429c1c021002a04c2988c093142a4c429b8c46f08494d8e00a802326c54c46988893f0d1a24e24c1c98327c54da696b8021002a04ca9b1c2f704554d6637e86a8a57b030404a809125794d5e12582aaa6770bdc36d49f386024a523a4c3950e91220604a809326751e56018869913e622043ca535186165842983c505260d4d1e0498091063644c29a2c2590cb94c464a292d522ad1f8e44087e29bf30f246fc4fcf812602441e18fcea6131cac361863f0d014b1635e944109194abe015802906494a1e17b92fca4f704940a8818ca4d30b340645261805a067ca7052578c7200a413c83231c521f6c898851d033e13ba928c279078a4cac917c2af01ca028290ac3cb04360aa2901c6030f39472e1eb954d2b6946ee29c93890dd2195a8cbc7152406519a545c6ad151546563b18b68953f137c54f8d70a2ff18cca445155836e571a8a7c1d52a65452e38a8e5ca22b181c6c950c781e21b8285bc6f120eb024c04a86a8a0e3148436c5045969a046456f503b8d5a31127ffc6ad167d3fee36586da9fdb0e24b074fb18d821b6a7cfc53b290d3e161ee85f28deb1bd43a78f73abba23f27b5c2ef04820992784c6bb0db13c1e73086d89a5b1ab46964eff8a761b8254fc0e701c21382549ca93153e2a9a77ac63f0d493bae1e890eb08223b8e13494589d7b006475e4ed781ae49b2760c0e903b53a3e08a8f429ceb56840164e618a46585a70ac25f04c202041ce4dfd8ab657026d1c05d1b45378e06b8de29be30c341954de381b6037c6df4da380be018c6d14dcf80ba035c3d2c2b50f4926e64dc926c9ab7154caf54c6f8e1258da04cc5db2729025e01c80cf012e1ac404c4c3d81ee06ac8dd4b178b9e068a518c7510559289e02788408747154c7a1857500aa0e8a512c5531e09288e7a485d3144301542ba4a1d87ca0c441d24a1784f20eec1db86ff021e1a243544a158c7e578a509c7f505c9283602688409413040c08385c6823b0dfc08e4a078d761f9a502c09305aa489a500d0570cd23faa024c04902ea040412682590fba3dcc199813085871be4ac042398cd20b0c11c49f9999a31bc1f28c3493ef30dc9578c3493e7033403949eb8a2612c2414d0eb07a220a24ebc80b10ae0d44375858c93074d64988495d8c4e03c431447f7944e257410589828fa71f4c3fb49d59bc2059c77949d39baa059c77649d1804e04c2012c02508f5052607d8148939f18e4164929a939b07f414049cb8a364ce24e3c5d30c5126fe14382b505c526ee0fe8e9c937349bc17149af83f23cba4d4cdb309823d6224bc669092d26961618832874704041d149a3821a057a4c5c01713150e9e18883a693431fe444b499b8116022470f499783ca0a14775498b805211ea4c4cb651496071458d498581d207824c0c10902b125fe28c8449096525ee15a945a92ef2c4c0e28a4292e32c7c5b481c5149d25be02f806106a51dde1e482f30551152e3da87770a96571a4b6c3c9072e48b24b5c5cf0bf2171a4b2c17712c304040ad495782324d5a499c5d1277124860a9818e923704b41a1491381ae4494039490d85b24e4247cc05704552386acc802d02460cf246dc5370db123661e1834091af174c29b862691a70204a8048c38c7e1c0a343c641094e1a1a460c2231c4122fe0968578917b4b143ae48a190a2212c41888710a19225628d84ee91131c2ca0f48658bde066c8e68864907718fc34148238d7e1a923b1cb1722462c5c3b1889b21ee22743fe8b670e1e20ec5b1882316060f04444875b079e0c04710842904460e0c56c945515dd22263598f8a904720ec5b18b170ec622743fe8e210406088c411483b962e0c045b3870f0ec6226c87b86e10db61acc3ad83cf107620fe3578ac290770c041e482fb085203c41cb81da8ec71d8c56186b11671208e9188ad88ef7157c2d1477586024bf23b1c3c905e612045b1876316ce4c8c97e8b648ec724cc4978399085210c437086db0ebf0b6c91342fb87920bec2164745ac5e45da001c0890002000c8e546098e3640ea2f9c71b22aa45ba020c43700821dea24ac05d24f50b4604982d1019110e62828439092907fe14081ff0d4517860bd81da8837106c3a945dd81ce1444050801b09dd173631c86a48aa31af436d448d8d7a1a9220fc5d127450e1e16e955e83d753e430c40c5818a24820e4c715039251ea062c05b26de067448680c503d6050c46343559fe20d2c82d40c580b607ac1a280671de60e740348ee500ca369c0358f0706aa0c24008892f1e3203143b58f17079e10742f08eed25a2230445040c580d60194270852503d60d140338ef3073a10346d3835506121c840ce892f018a007400985d70c120e1c09b96451d0e4b4420f88dd2962046c0d69642883f4e5c87a81bd26a222921c3cfd10ba24eaa1aac1eb0e420d1402d8011018a019c9fc88cd02863bcc9b78981073a43d444d880722a60d542eb8609229e150c3b1897086ab1daca6a83cf12ca0c441a8423b879e53e211bc5d70c3107ae02d892f018a02e40f585d70c121d1411d81e106aa234450e823686ab019c032801d002657149cb8137294a0d5450e963f070e27544dd81c5247245fc4014387a1ea107c45288752a1a26a21aac39d131607147c1423b80b608ec47c4237919a23ac11b88d284770e0c9a341eb80b6) (q (ReplayFast.packedGroup 6 0x56c60738d70ab4b146c306552f863e56920f6c71103d9453638c914ca3c34d54a974ce3802e478266fc70b2b611c76387871c8c870c743214cd999b2338c2ef8cdead27256cae353dd8d461aa429093dcad230f04a704a6d94da0992b47c0e31ae1546e2688e068b87170ca8d517580a645d2b46c0cf03955a2e1659298ad1304c409a8055294905260d8814889ab1354b43c18327f95a160298130ad070144221847a87d70b1c1f545bb820616ea9e5c6f927954e069c0906cad0304b47a1541dab6a49048bb47478a821bf4a0e46ed8dda1d1a9b0c5df26c13bfe405834e860b0c1477f567dac6259f4a225145a28a43d2b3bc53b2bd3138c92184e0a9d704ac2388578a873268c8fc8576a35f090ca1c511b851a47048204839944a3d242a9849ba9d643521dbd5e926350ebe384911a829759dc3c783b6801b0334018806f0f161ec441c808700ba06e428583af0b0e46bc006814b0462126ab3fc7310b450e061c088e10252460a3f3c6cd0fcd59f628b83c9245a46e407891c09e0f3c1c370521b8116486aa75c62729d618a2b3dd2af014d59e62d181012ac90d4e0a18352840309fc100567785ae091ab3ac4051ef159ce2eb841e8ddb154c7a1857500aa11ec01484470882168c0bb87dd0dda4c828b4d169069d57661e79018a5ff0c4444746e38c621b8c97f86a482df017c02e816ea4ab17cc45988b90ffa205441892392b6a4954aec52e7a5ce45dab38c8b90eb959be1c692c6acdb0f5c919566b841e1aa2b34c2ff0861599e0d581caaa0f1bfc18f831d2a0d599608c8b10ab5748c4197811915fd499e96f931902aa499a74fc06b2b5527f67598ea71d0e366c74989fd1d3d598e00c80270265598616b840297c32f845efcbdd08c62f7ab2fc6bd27a959760bc8372910f221c3b54ca582b61d0c1ce499787a20f9465243a181b6103c1d08996a9e702240f294f3243d1e7e28884ee88731e7c21c5307811a4c1ab2dd0430b2e413a93ac1e924ea09aab2cc0b703bd50be083942eaa9b5534a1c519d83a246729f6c3930ba604b42bb87010aae15649f6544b84f2495ca255657ab26356c2a987090cee466ab2ac3c918dd594e0719651809a0282b27c97103ba3e0ab26c6bd27a130be60f8c2e977f1ac43568bbe978333f43588bc0ac97147499c56499a1a350a157c279078a0abab22cb170ea5588671080571b5d53be10e942c9ff70bbc7fd4473ac42529c765847329dd459ea3391672855051e35d8146807b1b0401e564186260e04094833e9e530c4c1c08f28a73b154c7a18d5b0aea04ac09284a72b264e7280cc26907491a0632084a70d013cf682f901907423cf2b1fc3cb04360472b1cc029003604c2b1bc11915b1517e5a2811915ad3efe04a806905b2517a726c0950a360322719cfbf1c9a38cc1428e4688570f04215562fa256183ab16c6f90e020dda454c2bd115127564ea8f82ac3f1c2cb0f5091a12215e2b12c6b30b9933ce67986ad1a4d585e27686a2ac2340241a58f18ac1f0f94188814325a546368bb83dd114e43ec41886b3231930fe3568c3eabc709e435454d7825e527446c50118dfe1bdc1ba4fc5843e4eda689c103034529be06d94d694c3298468983dd07ca29ba7dfcfbf20220a2c7e24fbf85220a1c7df48d9862a2362a95c037098a54aa2ddc5bb0345568e25f952aa9af0aec8fa5337871210ba33fc24709660d142bf93368cef19dc33f87028ec31d84a6b42398ece1bdc35141958a060b1c8fa400f869619a426085870472003c0ca55a18cfa560629084b2aabf03bc46a554d84a210baaa2c10b2b4554f60d682b9106554ee04582bf23e948168259204aa57036403947ef8cd24a9a160c2c104da1fbc35c48a9811622a23e3cf3107d9066699b87c703314a960648e67254a364aa86c3030dc203b413355018e5e0ff471754f980f6138a544c33b2306014c0994a5594aa295c3588a88a98f1abcaa24a558d5e1ab452a4c9d993a2acaa5dc5530b41485617b9214993b1abc9964ba3881e3dc25c2cb8517461abc61249f993f232741e88c60984b317c66583d119352e8e3578b99973230cc1f28c6c97330f741eb8c22972727e41ee83d718492e165c28b8717260f945d14b85970a2e441e88b98a2bf037c8af4d1394c2344c53f4a6da722099a530ca6114d934964ea8f78999f34946674baf8d5a2ebaa5cd5931f252ace5198abd02322acaa44d1270081521e06d901e83f700ac0fd865d08fd51ee3d991f704d5517602b847ea8b7013409c545980aa04e29b1d363055d20ee35d883aa88318947f0540f94962d2c08c8adc94c716ec0d24a6194c2298a96ad40f15c13b6e96a91568b5f151476d85aea57b183495e80c8821f043c0d053fd81da589296ad3fd27e64dbc37b92d528820b246de4fb19bf628f265dca490d5a28fa60dc3dd1835323e6478c5107a232ea164c2c91f61510639395d4a83f095471053fd8e0a4ff43a986d922ae1c9c35f936f283e173c308541fa2ae1c9c36c86bf26de183a9fed3f30db21afc92d86e122ae4b5494c872726de1d44317860e974b1abc3568ba4a7f73cfc09a53edaa6e0cfa9e6c5432a7615a29e1c4c321894eee8128476a75716e44e553a389a2196a8d2d1a50c354e261808266a6b3090c13243bfa6b235221ddc095012602441dd83bf0ea21c042e5515ba1e2) (ReplayFast.packedGroup 6 0x3d7a0fcc1610afe0d5c0fc43598e6a4744a5c43578796058414181511f0606a43c1802f007204e475640cf8006058408783cb078a0f243a882831e920664ad880cf074605d4ac240cf833221ec41c86231e920f9c9828a230c26033c0c18f3b0332184c5118f4910724c14311887b019e060cad88e571e92060c41c862302c2184c2bf81f99de605243da87d12d1a3e0a0e1c3e515c9033ead8855302c215fc3a780cf03f259fc6ad840503860c940a485c11b4d0c963da91270fa21e44b4692651b81070e0e18da31c5638747398d951cbe39a40a480d50a0a1ed43bc953b1c761e3c72241f98aa615fc035859522061104461818f024a05841ab83252d2e07e40fe83a0864b008c049832506b20e861d08e1d1cbe391493a8e3a8743070c1d08da71daa00c43c143a182921ed43e8968d1f1a3dc493a8f68819f063cad883e7024a154c0b08ecd1e4a3d3c7118db30356033c01883a10b2a440c220806b08720d5c2d78023064a0d6479745af82c21d3c4d796968873154c3a78f59262255021d0cdb30afe3d2c4d48438838706cc0d88efc837f3a6c75183a11d4d06662a990d4832f12d4039400387960f141e48751000623dc479819725962b820cbcacd159e065c3a18ade832f1d4490740038ea20f241e283cb021e249c3aa8003080e0b6c16686da80070f14087917b034a175c3a883c90796249ca2f86130506384431780030aa643545118f4921fe0454941813100420404082819724721fec40287fd21ee220c453882b22ee06643a18b1c83330f5c9f1969f2b6a37bc6f58efc832f15fc57c81971f1a3c940cc8ed4832f065c6f781671df9065e20783dd13a62b8c94d873505960df2001c1a50bae15fc09a9373032e2c0457c88ff15fe480c8e981bf038615142b58eb31d1a16bc2cb885107be3adc4028505065637c4001830f260d065e8c7819712314dce7c68e9328ea0f5cb324e11a2f61d3c3a88e11016e02e49b9547596022bfc90191d30a8a15ac09e9474a6e7188c783518f962a2c44b32918e92331d0c48c51d395f2480c7438eb31d1a06661ee8198924f249c8e989051616240496549279256249c9658b60a3a70c2caf685fd2b562d3c2a98a231e920454098832b0202041440288a72ce24dcc3a18b7521e21d0497a8af70e222dcc25191d316621a4c5b756718e1a1c9c39f8b74abdb25740ec8628ab574b548c7545f919628e4463945f149e4b2e39685fd0ece1dac056875f2595517e3a18a3b149a483ea0e8601037a57b248ccb5f208a2d348c78b08832f1c3c39f889d0ffa56ac0cb920f15fd065e387873f114e20c444e88150ffa0c2c1eb923928fe50743009249074a43ec08c945f032e070c2f582bb03ca246490d4ec7882620ac41687fd113e3b1a8c7d18f25c545ee3a8874f12ba38443145045a08a293276cc1151fd9156e0fc92f28a330f5c1e88af689533a54b1e8ed8821f0f241e284a9021e156c28c85d722f62c3c5a08b3f0c022bf2a3fd43d2d3d156e3a8855aa77311549fb5255838a2c0a907d41924072bfc08c8a38821f12a41e28afd079212a45879203021e0f143a8855b095216a42bf83d12772483c2eb8b4107a20c4492a93e2a41f04ec0c987ad241e445ca3f53b989520f2c569520389522ba22adc55b0c065a8c9dc410f8e9e1d441e284a90ab6480c0878b40a4070f242548b0f09522cec57484a907962b4c1ee857f0506480ca3386512d36175c9f188b51172202c4189670ad3712a42ad8751078a04ec3d685a1222e1c9cb5286b321fa2cfa901c3dd0e361fec3fe90f710561d6c20888af8d660b7436d410f8c06480c457810eace30c241ee8f4d26ba104c8a1832b2c56036c15b80aaa6eb00449ba5443833a271295dca3d184b2c340e28b2886af0d5c20248af8d361712254c481095118061eb9276821f156c9dc810f288512a628c84a90b2e18041e585f50c065a6c2ad8751278e1ab44578e910ab61d449e386e10db600f429d96a697332e6461244a9ad3a1464300855b0ea24f1c1e585f50c065a6c7489671257622bc27696a90b4612b435d84a90dbd5aa61e5969b1d221ab42ca86db2d4f11dc01e86e101da37ec595569d8a3218042ad8751278e0f2c2fa86032d363a442ad8751278e5a72b4dc01126d959c628c86030bea175c35683cb078a0f240c99393160a1ab4b4d8adb1632281c1eb969f16d6206c38b96708a33156c3a893c7078a04ec2e287ad0b3e1684224851922525a9c770803d0a764faab53c3c50f5a445cb52c6a505361b6a457c55b078a22bc30189332d471cb43d685a0915f1d442ad85752d46175c45756a38ea20f142ad813b0f5a44149f556a18d7a480ab4fc3d707d922be35683cb078a0f247e881152d362c1458c8adb07ae48e43a187fb115e2db2b4ec6db0dc214ec01e569b8d5a2dba254c6bb095203cc36d44a9942a09d4254903300d603220afc10b02bd06860d085caad3315242f4858898a31c543878c509a7b343469e5697824a04ac016568d83525a3241cc5d310710fae0dd83eaad2b0714a0e519d872e4672a45c719291526fe06889be942f0f1450b4dcf8116373a03bc0d700ed47868f08810a1a70e3486946818e621a024c2c1791309471e16691c68d0f1cc434342d180d20b4238ec7390e393aae2e88eaaa22b1cb488a499b810e266a511c5531445)))) (q (q (ReplayFast.packedGroup 6 0x184c1e4828300723d040228f25035a1e0a022c00b00060f1408781a500820a6c7998f41057e0a944cd8e2302c215fc1e488b1030205ec0c28f571d1a3b342cf88991b66455402f85a5019a1ed40228f4e80e304e40c64041878a043c00181a5001601041c48f3a8083000c1e2810f034a002c79b81610c2615fc1e480391e820ae479d80412b7a22c40c0817b030a3d5c2cf88991d1a3b346d985a52b8e017c06b8f4f0f6a0234022c50723e901062bf8283057205840208f25030205ec0c28e8d1d9a36cc91b91bf22a901060d680fa807347bc83d400b80061d4401c8629001601040bd903500061d4401c8629008205ec0bc8161054a0a0cac24041808a002c0018751007225740c980cf02c2184c087857f0796167c44c85a500820bac2cf85131dc20584309857f019200540109311027243847618f1921ae16b42839692808b002c0018751007218a44ae81610c26043c2bf83c5079206cc2cf85a50082471c36b90408083413c82380451dd9002e001875100723b844ae8193021e0f141e480410366167c03885130b4a492c0df840705ae002a0dfc51322364c4486b41b382a623f41379041080901c6770859f0a26492c88b84e50d5101160da81cc8083000c3a880390c520584309810f0afe0f2414180410bba0a7c1538045036601c40df81cf039640b40e68ee8839f3f6c76e81cd8b5a141c4ad8148839705842bf81e504d61fa490987b51dae05246d381851de506fe8138fd71e220794a3d814880e315fc0bd817920f20ae40d98de100ba035c84080890b5a141ca934045a146426c80e81b50b5a141c2f7886710d21ed46e781491bde447c77e404180061d4401c862902c2184c087857f0082428c0da80451dfa167c0a485a50f76426c43685ad0a0e17ba022c17b20b5010614680030ea200e4314895d021e0f141e48041008a57f403890810b5a070c5804071800601143a880390c5205840878283037e05e483c887b00e23784833934d20dd01c60878070837f00e4087859f00e3169483c404581a20ae40d980030ea200e4314895d02c2184c087857f02f606142cf851300e206fc02285a51e2238043bc9002837f3c5c70685e7200d01c616e82d126ad011604485ad0a0e549c956805d1b4d010615c81610afe39ec72b818102f6061470b8e1d1b2a052406b9127255a1e44283850f0f4239cc73f8fbf1c7500e601c80411cae000c067862300823e0c0d485fb0bfa175c0b08613021e0f2c1e283c90506023c2ee829f054e0a94ad880e700e2019402280c9056606fca2d818b02a61014abf80fb1d4e596c81e900f1f8640fc07c803f00c610d4a7941bf856606a40b0857f005203d40a8818b020a0d64202957f01f63bb402f81ca81f7036c17187d3039d01c60c7819102a2516a020c0390c4617ec2fe8089019e000c0b08613021e0f2c020805d00e203ec7158e930bba0a7c15382a528b656c47d28f711ebe3dd407a8f9503ca00d49148ed681f7184c00185fd0bf6188c01c804100e205842bf81a901aa03ec0df8e1d02921ee43da9127236e1f443c881cf039a392c150926d1c6107361e283c91dae103c7188e5f053a092c2028e4523d638ea0dfc6230006010403685fd0072184c2fd807101f6062402e80cf02c2043c2bf83cb078a0f24141808f0bba0a7c15382a528b656c4073801d01ea032415981cb037e482c02e80891dfa426c80e8fcd211e052421b81e5006a3ae20e5c089201e3f0c823903f1dda0794a448148837f03540d4840f039e26e43e88edd0f6a052207dc3c50792054c0bb84051c2e3acc14f82a7054a06fa038c06d02c2043c1e283c9022a03e4019818900ce054c2cb88fd080a072c06a80fb0fa21f3c90991cd00e21dfc0e18e5f212a56c425d908e838714640e18b1e839702247ce8f8d036638ac02e85dd053e0a9c15295b101ce03241598fa51ee23d7c7ba8f95086e14140f280d7239103ee0d49342808300e4311800302c2184c2bf80fb0082449c0a481ca81f7184c0018623007203ec07c85fd01120584087857f078a0f243e887cf0f9a1ed48e68149039a054c0be84051b2a37bc14f921f1ba507366d38e1d0bba0a9cad88f111dba3c0c21b803f2566094c77240418c26000c311803901f6058402081cb839a06a40e580db03f205f470e82a51dd907366e0817d1da901063f580f90072188c2fe808900060584309810f0afe0f141e4805f03620c941d085dd054e0a94ad88389080a481c0e68fa51ebe01047ca41cd8396073406d851920790e861e283c9050638ac0e580db1c960a6c722826b249a397a192c1b102c2184c1928e2b0396036c725829b054239140f28e30864b045409e818903620584309829f054e0a9412983251ebe16547e1432583ca078c7f140fb82c2043c2bf83a102921ed489387d101f60c940c18d95053e0a9c6e981e51b910c9670b829f054e3a8c0f28e9a81f70c941d081b101f6017c04481610872060c749859581b6072a21ccd950bba0a9cad88e011b9201046fa432583f2060c70b82a51d4d07e66ca82a51ba900e631180cf00060584309857f050607e419281a92d1a1e0c3e8803900621ed40a483a1874205dc0c18da687433a1c0be8d9a864b188c2bf861306490d5e89f9458864b058419281491daa05f42e08dc0864b05843d9832523fa096c12c8f75256a) (ReplayFast.packedGroup 6 0x2bc20d4c10f01a604545768fed148905be07c80ad09464c2208fd31b047503e60bc830b0006043c14180f9023e24b45b483d70e1e507430091770bd64b9ca3f81a9113a229c40a85ab10620e940f39249056a036c90d411f821e000c0bc80f9015a034c0df894712962bdc08f873f0e222dcc0b781b396de066e3568b4082df1d3ca51931b0c6e563208fc179021e000c07c81bf01a62bdc0568115114a229c43a88310a1a000c1e48fed12e103e6185892512522d6c5b083d7283a18048bb85e328fe07040e3889d114e03e40f4819a815b05e4185810f02de047c08b80ad03660f5ca0e860122ee178ca3f81bf0382071c44e88a70112066c49281e9902a20c48ea83a50f4a49220d9cb3116c215140e78b6f03661a447e28b72836706cc3a041cf8d261e14a4940ada7e605bc0878115015a034c39681cf12562bb45938153039a06c40de964d07120bdc200818700fa4a92038c0711d95073e08f811b022e02b40bc830b01a615140e78741282e2274101881510964f7c6e684550caa07a422b81ed03d653f411dcaf103f31b3442295d91de907b63a08203113a0a0c388888f0c62079c32f89350ee21f5410841eb8cc22daa0f4c6611655073e9f980d3262207348f08b2d0e221a3439f8b2b113a4fd4318888e839b1a4c348931123c22bcc5b58389043e0bdca868e670db5047e0b78751022a3d0c0bc810f13ba2d1448f8b23037e2d3c08f86912c462d2a0dfc5db0c01047e0b78741114e20c44528875113a20540bc830b282e00fc3a88115015a3d0c0698aeb1646058414181bf079e0fb41d2841101f2079415a811f0f56486413641bf8e6a1dac2eb94b7166506c63a088a510ea4cbc0d6c23b0c31065643a81ea82df1d4408a8f4300062d1c0018b29021e05e41858b5b01be1d0444e884b1b9a505c22a82030caa19845b140df8d261a445b18fc516c902b60bc8283032a06b4b4a81c5015a037c20990ed265e20b44178651113e21d45958b6f0c3246642eb932516d5037eb4a83cf01be1d0439f871102de1a4c5988811165905be5b7881116d5037e1ea83d3038a227445288a7102a1efc43a883127be05bc30f861901be105a056c1ad023206540e28179050602b4388873f24b22274453881510624f7c8b683d307aa0714388873f114a1efc0b788750c3e186406fc0df27cd02b69f980d3022a1d443a781b10aa615ecaf284751f8a2bcc49f8735015906c67e28b4a835b4fcc0bc830b01a6045408783cb0ea21d3c5228a37147a06c452481ad148206fc0e5cfc5281d06fe34891990367505c44e82031096542433041ad8e6a232c2a9857b2bca06b20d8ca3d118a23243498741282e227401f8655040e212c6e6928714961ebc0f641ad88ea02b6ac980ac832b000c08a93ff168e1d447a14179822a1d447a183c507962b340bc83c5021e2c042a289051202480c0698ae3022a3fb457d8195109e22948bb91991616588c5834195878a15a4a49845527ee2c120bcd33b078a000c644810f190e034c5719203022a3fb463981790d221a4c6458fc5160905e61e286b30d7a570c58540d382f2034c08783c507962c0456694f50a8a512422a8655291e080c58286310cbd05e63a883c501a604547a18afe81a7043c1e480d30e2a0f2c0bc8b15159e1514a24948f0e7e080c3258631113a2c6442590990cbd05e61e480d3162205263a88e8e81f71af4962887b0d45034e18887150afe0a0c1e890f11e1a4b4444e889b2c56205440387b301a643aa06cc52527d5034e1a791f7057a07a413640cf8a3a13ba066c0ab029102b631c8702813f104c920923e80eb4b545a740718dfe1bf4020c155022500ee009801d00ca01c2003d58b264204c40039592801756ec9da40078882356a001c3c507921d44001800b015a00ec03a800715f20f241e2800300161d44056803b008201d60a9873500d201ac06185a3080e1c0497940078076000c00380418712000c3a8800b0c4e18bc05685fb00760f241e2810f034a01040a9824105d6511c1b9404183a6101c06480932622563a003c0030076054cb3787350ea2002c31781d30c4e17ec05683cb078a0f240038115030255bc0208a230332356c2208045080e03241bb8969137a534c4e14045817e564c1ac404187920f140c0956f079601048e384071da60b5c8cd831f28b64eb415540418302054c1e5874f2be2561cac582d10272516c9d680152d160aaa003c0030076054cb37810f078a1d4400580ad0c5e189c2eb81a502c215fc1e480071616010403a86b3008a3c5490e8f5280eb2c2c3c48b08808b0f1436f829b054a266c0228503013e03e49038efd1dd2387406988ff00e9027e7a08ecd1c460f841ef80f701a620f2022cf1b243a3d6a020d1c7288e101a003c15302c215fc7468e871d7e02240d881490f6a449c00391c7080e3a9c15982db01be4ab42818ec4800f054c743805f02c215fc75980071b36061475640078f22036400381951d6e3b140358ec32622132473080771d4d00ee00583c507921d0c3a8862f037a189c2eb80ad00762be40208c29184e1c3c3c4946b24b101064c18b0a807706f401d804107a23c3404f8b74808300ec57b860115e900ee5728b1f23422c7201cc1c3252d002e1e2810f034a002c79d800307120f140878003034a002c02082a51c460a84795803b02c2)) (q (ReplayFast.packedGroup 6 0x118468141c381ae449440f40398072070c58542a7981e17a45fd42a5a96a350214fc5db0bb2337214dc6450c8e5a5a136d0f121f250aa005c00b222d09aeae79183080908ee2028321211508deac9960083f3095c37041ed806603540b4806e83cf022c0438e40822304441f38a630aed073e0e78d050d622f120e7c6af175d072e35781ad8d5a2aea087c07d04b903ee18f92aa80071d0c0018481000d037e38b85db0eb9036681d8c5c819b45a4209407182f60772003cfff16d9000e1e48071019a001c06c800301be3f1458c8693270d037e97c8b1a8007033403880072472201445387fb1106073c06c830b000645dca0c874123322d3c3498b4b1f8a08ea001c0cd00e2001c91c8805114e036400180fb01be1d0207dc0cd00e2001c91c8805114e1ff406c819d039e1d448bb8a190e82466438693110d2603ec5b58af316e6528c0d281a9149503ee9888fc523c22dba06cc0cd000e01c4001810f07960f243a8874f01f606b491c880310ea073c0f381cb26e210947a1937508e2154c0f481eb01b204c465d8027038a08dc93341eb92721ab448b41e995d21ab457840d9a6ea154c6ad8f0501b213449de86d88397154c91c87fd10564fcc4878ae703d245b40e58a3c83d31cd448793f32472200c43a83cf07ae2cc43b585d71432186438892bb273a2cb20f3c071019a50640d88481169106c63568b32835b033403883c9036250645868b11019a01c40039239100a229c00183c907961d443a7842508e23d0c9ba81cf039a2c643569323139206b465641cf86164bb20e6cc330d5a30b20e5cd5b144a06942ba84410c8656ea0dfc081124106c61e480cd00e21d440d89371161906c6a0c8b1081f7033403880072472200c42780fb0006043c3a88b2916b64dc45a38545277215b20b7c15307123e4a07dc00316c61ab40018b38800f05bc00183c501f631d400386910d26324c7e28c9081f7072c0b78003078a1d449b881bf1921001e1e2800302de001c0d88c908137026c8f187d8800f072c2a980cd078a000c0b7892f021e26dc03883cb0ea21d3c7a1857508ea18e407d8007192e55cca6841cb80060f1403880cd02de506464441bf878a06c63568c7e82df0334038816f078a506457f416f878a0f240b78af8835b18fc00341a58aa63d0c6ad9697088215d20cacc670d5a31b20b7c10f078a000c066807107961d443a7816e82f32bf43568b0482df240458089050aa605bc92a8a391e860494095857502f222743fe832b060e0c24aa08ae3144a03646ad93bd234d05e648089050e7e45dc878871116162b8c9ce8b0682df3b1c1e7816f25ea0cac386870f10060654585416f8dce0c2439f8ae3114a1cd443a86192026175c3b58b0a829329c43568a72823f306c63b40d98256154c39a8d5b000e110437f855b2d2d034e35e86d8819b0f2c0018ad9078a2b341e48acf0afe0a0c0698acb07a20c448788f0d25a2227445381c5038e205441890eb074e104415a80cc81a7043c1e58ad700062b641e48acf0e6a047c06c8ad10292034c4528875202606c4570414987961a4c3488adb1f8a2b7206cc11f0e6a0f2c0878ad700062b641e48acf00e21d4406c81dd1f06052456a8553084a0e8c2d184d127d5052645092e281b3047c08783cb15ae000c56c80710ea20e24040892102922b54971884b10e2036430f414991e623dc6ad8425144a1344783411f8796000c56c83c9159e06f40e28a3502a60e2408f930115a1047e1e5800315b20f2456781c5146a0e2447988f70ea212d408f8ad50aa63d0c0958d5b144a147c2ba84412cae12b208fc3cb00062b641e48acf038a28d41c4810f15ae0f14566807125c621244278883114a466456e8fc504862b6c8cd8693060e48fc0fc8ae081a70f2c91f8ae1079623dc8cc91e115b902b640b84612a1501c61e580ad11ee047c39a81490006043c1e580ad02f205bc03881ad07960f245678a3515aa2b4456b81c52d2a151457081cf03622b6c34881ca80e305bc06981bd00e1034e05683cb27f2000c08f8735021e05e406983c9159e2b4456c8ad7037e2b840e681b080e30f14087811f071206940a980ad079605bc9fc800302920f240bc80d3022a061c03c8acf15aa2b4456c8ad7037e151457081cf039a2b6c3a0821f113a212c6e6845500e2197a0b7c0ad021e0f2c56b83cb015a05bc51a80ad0796000c0a4816f035a047c39a817907922b3c0e281bf15c206c48f08add0d1a120456d41ad97ea58dc52d416f9db2047e1e580ad01a62b2a07cd593005a191c9904025802a0092056c1150ea23d0c1e480ad16220f2408780ad162a151407c81790616047c1018661276e197422a8b1b0c621c4441a411f8792043c0568b1501f219240bc830b01a648c497387fb1006201458f8883109e229c6e6873f08aa1c4408f8b1a81f302b40698115021e0f2407c811916322c545728a3b0a8a073c7f68b0c81f305241e480ad1621027e1eb809e815b1d4408a80ad1e86034c07c816f1fda2baa07cc0f90e5a000c3a881151e8605e40b78b47148207140d481b10ffa48c410186511c422d220d4c871105607140d6916c82df046405681790616034c08a81a90a8a05bc0f38fed14961c4439f889d1096223c6e686310c66115432d8a4883cf151457987110e7e2274425888f1b9a18c431984550cb6) (q (ReplayFast.packedGroup 6 0x45da008c19d0fda279400f801080b70374006819d00b64dbc8ab8727018627a400f83950189030e061805b26de455c39484090e4e0374006819d120e01ac03480670022007ca73898f13be0f740a18edf1df219a4780405b80b606744f3801f030d07261849476830f037405c81e1125e241c035806911d607141464011a2ae0e54008405b8e22464c02d80dd033a1ff442581c9030e539c4f1865b0cc20d8488386fd04064fe486a832f023227720e4c05b08aa1c4406e806b00ca0724a7388e709c2007c2378525125e23748a091470a56237a0e4c0dd120e02e40358387003e24bc0f081c503924dda1c3c19d13c6276c24086b12ac50d8606e819d017201ac03489c503c20a367b481c99f3a19a47d9405b80b6061c0ce86ad13b5061e035806509bd016e34686332646227429c84550cae1ab4357820300b6254a06ec00d071200340ce80dd030e0e6c4f34187801a03740c380dd033a263c03480650392003406e819d131e507c0ce89e3051a1abc4a882f70e2a241c39e889d102a465c101819d265626ac1e890eb2322521c8a5428d833a241c035806900ca1a344f293550d0a27a435991670406082c13082f712a1061e1c993f881bb00341c980dd04aa4a542a8803a81bb00341c9890700d6019449d84e105ba149429b86d7125e004401d87690ece0f3c2eb84111fca20ba02dc2f7127500ee008806b00ce016c9b6859e803f01ac0329558801b0e1c463803b003e01ac034806706c2003406e93cb1ab60fa486a40dd86c2003406e806500ce007c0c785af037a0454483828d132a061ca2b8a0e851b01ac0338065051a167a06ec01f0b5e04b42e9897526e25522006c36101ba27ec2f3800c86c30194033801f031e01ac1b09603269d0d860358065051b22c42704187920e06f40348067030e0dcc39783cf06f2104c18391bc830f061c00f828d00d6019426d846f13210a3629b801e830f241c0de85ea81bb1d2c0c389408077443ca72400d8b5e00ec0328067031e241c035801d001a0f3c06e859f06c212441e88a0f135a1dac3b693c127a61be458b8d130d3e171206ec3cf120e030c05c80dd132a12441e88a0f135a1f249e040dd8bae0f3c0de828d0bea344c9e0894713060372006c387003e01ac034806700ca105477790571fd6375c54f84e11c9e22c4006905c882b1c2c00f80c308060f0c0358065221613820c3c065003e061c497806b2ab1061e2fe8387030e10540de94e500ce01a41b983cf2c764f2c4668cdf2696237c397943b11d9105630980b9082a07847c1441580ce01a40c38373079e184c2fe8907082a16fc9a5870d0c0252c22dfce6312e9061e30985ef030e10542df86e70c030e1c483806b00d2019c032910f1da23df47b18db72736496220ac06b00ce167c2d785d7022a4bc20c3c5ef030e184c4838387017201ac034806700ca22ec0f088d11da23df47b18db70e2a43c41a594b1114e142c0dc8831271610522f7c387037a539446341878bfa0e1c061806700ca43d42a1889d109615ac08a8601037a061c46688d12b9e3bcc20185ee8c0343d444e884b228211544528875003e01ac03293670c3d17f603380650bfa04540c686008dcf16fca584601864e159c99445fd864e159c00e8013007604dc756403b80ce00ea2f5c06900ca17aa1aac3551de50e1e033806513aa05849b5401f8c0202e400f81d882731c0419e401f8172077c0338069003e0dcc1e781bd120e1d2ca19819d0bce1dc200fc01f13ba06f43a59433033a241c4c7910f033a43c41c38f0d286222749fc83cf07a227a442589ab051a573c4ef8115230d007e0de819d003e263c2fe85ae803f007c22a806900ce4f2c86a910e803f241c3a59433033a01ac0348067003e0dcc1e78601037a1b9c09c8d5b0ee3398c4ef41398dce1d2c00f8067027250ca373d36b0c0104e64ee81390075180603380650c0104e6b1d806700d24f2c0ce934b19be1cbc4ef874513d1007e0ce806700ca007c4f181390c03063c4ea94e6827302e40ec819d131e06f40338065031a17f43a594330e2a241c00e801302724964034806505ba088c12e45fd822a241c0348065025a4fe42f5d225277d0e1e38a873f113a1ff4034806506120ca41c39258803f0674324801f13ba17ac4ef898f120e030c03380650bfa0f3c201934f0286539c752818d031e4fe408a81bd0ffd17f60338ef30bdf416c034834b1fe117ae0ce898f0e9650cc48380c300d601a49c6840913d20f749d78ee113ca175c50093b2803f007c009856708fa419a2f3c06700d24f2c0358d311f4617f4ab745dd8ba6189a1e9c3d31df917062e98f508b7f1c4c38a89948b5f0194033818c8b2f1a8c35482d51399165616881ce8ae332043588b968adb0c441858bce8ac31c1ca67940c8ab71c24abb857122e905be18f816e8a37399cb0a93d08a332d6c5a9850d8bd22da2281c0910191115e5f08bf708ba2fb2153cbf9054e300a227c4b9278510e685c90c9096e436a21bc5bf0a36570221acfcf080d105e3898c5087db217c73a43d3a146161c84a4381ad2e15e21bbc09506ee0e021d1c7030743158c2b0802c86ef113c44443598ed21842192d5e30a3a38a2171c64704ee1a9216bc3c504f20ab2168c3cb26190afe0cf856302250af688b9568856b022482442b383c61fba155ccd519d6) (ReplayFast.packedGroup 6 0x1a446a242a5854a34d20ffc1ff0d4d2b8e29f8fe101e610ba56ec5550ba2068408185ca945b28b41bc4ad58dfa1712566c0bd0c192a7e1fa8a5294e71c242aa870294e324e40c44a5b8e121ebc4734a538a6614ec0644a4b9f9622ca51dca9b272928be02682b0945b0c4c1af815902020cf23f7ca190fdd27ee09789fa944314f406444ab8d0a1a0c28f84aa8cfb14f433ac53501910dae33e86752cfe0dac98f9222943328842bb4a0fa7522822505c70f0bb6451a504c53d0dc12816511847b033127fe1858203246924fe121873310751fa62a99311071202046ad927b29d62484250849d005a13cc3f4823f04c914c6298893f0191069e08181a693fb17a49c749cfa63a148c9ea49c5871202044e289bd2622273c0168123262527ee093802c93d3075c4f3c38305fe10ba215c3ef0855061e60a8d21155a061c64d49e588d224e24f1c567064e4cb4a0c49df863e57fa4eec3cf2875276e384949d23d9274e1f7838327b1273e9888081137a27140a7802c939354bcadf49c5847e085413149bd844259024ddc85f07d926e62ef878889ff0f1427f49af920252824d6c55d11ed26ae0eb966893530e5c981499b82c630f224dc5530ba6126c7a4406583aa01924cbccd90bb617a466d498f87ca43dc441898f22dd26560a180b4931f175c4c783a69323050c2f485f2931f064c20f48a98ba644b2368c3e506221c3c13690f1286a227444d88a7234206bc40a88071062143c50e834f2492036c45442bd8d660af2367c6cf0da2032208fc11f1856047c4cb8c64823f047c1e88c1b187122b677e8def02ce3e3227cd32509f22042062c6bd2c9a38bc92386fb0dee03141dc42fb85f61af4b269247115a500a4bac6af14a510de0e29434817338bc3b38437017125ae2a4917e92d3154c47b495d8f5e15da4adca092d1113e6a6d840289e702ec0ef42a385461db2278c95b09f213cc2788e5089f3418c27c8e5292b7395483b84f520c9254e47888c492a3098c12f80eb0105252e86381da928f598c1a0451ba22a146a4a0cb29228a2c9249fc1d70c5d01a62fc80688ab70394051400d801a156a281c00d0a050e8e00683a2874300341d043ed801a0fb21bbc00d06ed0e0600683808537003414d4561801a15820d2c00d034903e600680f8927700348ba4939801a5a5a497c00d2d2108de0068236808b0034022423b801a08ea496c00d27b91d7e006875e925700347834927801a59f248fc00d25212466006966a922f00349f64907801a541a482c00d1c992406006942e91ff00348d448f7801a550201ec00d0079146e006851a91e700348ef48ed801a4812475c00d238123a6006926891cf0034abd48e1801a498246fc00d1d95237600692bc91a300344e748cd801a2812463c00d18152316006961491870034b0d48bb801a489a450c00d11c122660068e66911b00347304473801a11ca444c00d2b9521ce00695d690db0034ab645ff801a17fa434c00d2b31219e006925e90bf0034ac94839801a550a417c00d2a6d0c8600683208fff0034a7047ef801a50da3f5c00d25111fa600692988fcf003492547d9801a4f923eac00d1d211f4e0068d988f9f00346de47cd801a22323e4c00d1ce11eee006920885e3003417847b9801a4472064c00d019114c60068530805b003401647af801a43ba3d2c6bd04f21e922e1c6bd1c5209e437f86f70f8a44c42e187668f4b02e43b347a1977a2b423c8c6452a211e1618a839322411e0e59586ad16410ed635e92470ece1be437b872f0b8e0ed424647798d7a17e414683e9248e1be4397848d076a25aa1f1c3e30b911dc637d86ff062e1b9e7178e9d09191aae5d28b2a8c0318fc9d845fd838a149400f428f801a0a3c6de9428886f0b4c0ff8437137502e63e280b9091917be2a885ef0db108e600686bd0db2154496482390d46482437b8e2e8beb0bdc2a845ef801a1cbc42292090ecd17ae98485a50fcd10de37c95c1086e364a2f3c63f0d9a1aaa2dfd0bd216216b47a345af84f252ccaf1452b88ea4cc42bd4491814a4c3c027866088770c8c0a882be882b0e4c3f243e98b9e17e437e86f70b8a1a6c14643ad8b9e17e435e876d091a0a341d686ef0ea50e1e381820f801a083a1b0c12303390a362fc8766833b0034aaa4137801a0854a9b8645074503162e186a28173191444a4069a9aa1bbc1e0913b033e5912033c6bd1f1501961cb842e807717e4314401fa2e2187a00ec10102b1004eaa28158801b00341808013001a01a4032839704c9004e9f9819d003e02e40ed80c526ea4ca4009801d026e3b8401d8ff300ca01a400680671f164ef44fe419d801a01a4032838f04c9061e08c8a1882cb1c046a440dd8b9e1d4a061c5d11f7501ae8ab86f91a91016e2d484ee80230c2438d83dd285622cc45a90e90ffa202c91d8350801f071430e400d80b603740ce8907017201ac0338065001a4d549b789e511d228b4270801f0a4a24bc0f081c52b8a187c4398ecf113e27fc87a938d1415003602d800d0022003c21d8a2e801f016c0ce800f003e50cc4f2806900d61a14359819d120e09b487d8165131d003e02d80dd033a02e4035806900ce01940f080c32866539ca2189e50d0a4ddc7d98ed51b823e74359878921f6142c00740c3925e016c035806509c2149421d890701ba23a451681c51b96)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1acc31c8e2121021a8c12a879f0db91efe33091f304b22502122c71d002e02944dd813d0e7e22943df8245149e25c45a792d502d509167d38244937704d438e81dd1b5e1154122964f149e25c49cb8e9309ae09649f0825b1566197434e8fbc848b3884101824509ee4b9c57f49418cb619848f986f72bf5249e03c814d262211cc0148017294e1c1c31c89ba924301e4040893f029a4c442398017294e241c383863907da0dec9888079071202047b58a52846739ec7068f1704663d5a41cd31107060c047c583050dc22a7c57981db085d062e0c58a3b0a8637345a8437ba62257a427080bd15f10016172800506f61fd23d0cdcd0ade450408a82bf16a1091639f889d10961ff412291410dd610aa27bcbe50d622de2215c32906cf2f9c3588b7a848b468c2b4418ba2ee1e2444e8fc7153501e60a68245031601e427b8b308317529c988837f0626088c883865d067e18ec4fd961c80f3053403c82450316529c9888367085657dcafa87af005a0e1459492bb164a177c4a0442b947a1e845914367829a01e4122818b03ba529c988869106ce57dcafa87af005a0e1425789891f063e7449084c11b810e1639a960886cf077409a940f13123a4a0c5d31107060c047c589271c421b84ad685171fc203b44f388390856099431c8daf20d6577c1b3836f14e64ce203cc14d294e4c441c4838500f257dcafa8939005a053c0c544f78d222dca23ccab90d622c82222cac70d622cf203cc14d048a01e45a08b730d621a442408ba680f30534122838500f20e245868445165a11e400d863b0cb64fd48128441014a41e48378e570cca13dc3c48cd10bbe334a23cc639144101e60a6869113ca0e242228079003618ec9fa9025014a41e472b84f7167901e6257906f097213048338de100f211e2222c4450712054caf5836b1452110432d4a298e1e1cfc4538831088a2884af883cf24ee175c7cc918b2b5d288632d91f10cb9279665686b109022e7a4a5c1010262014c4a549e3a3f60ab220ec3cf083a26e6a5f90fa92974c44330865d08ea237a490c2591c41214e6f08ead02d23e0a0c5c18d031601f40ef4687831e0c0c0ef43b7ac6251143af8df886d718ec0054245829a4c44399931b276e18dc02b836b048a0edc0a64681817a077a1b5c14d26364edc02b86370e0e4c441b54245abee532c1228a5a86d70dacafb855311cd0dae399870708f211143438681094e0dac2ce43e1923e28221efc5dd125617020a6c3e1029a0f7ca4887e9967617be3588ac48bcb4c3c91080a3014a1374a96801b2b0116c65d986b119d1163e5ce86b1195515365248adb177a2d22296c53722c23b9c838924287c305341ef949103950f7e57a83df0d222caa1efc93f15ea2daa1eaccc70d22328a0a6c14d077b4c4435e85ee829b2c1c0a68b62869311c477343479fa22794a52414d960e2dbc0a683bd164e1c4439f88a510ea32ec0e2834924b10b7e17b932a829b24fc4a582df029a0c6c3f483bd164e2c1c1a2816116aa177c38890f5287626e444d834707be0f8435a866522a6214c2c7854d126e476a16fc3bd029a2c9c3488b0705be2b6c4908b2a85bf2ebc582414d960e05345b1416f8d6233fa0a6c14d160e2dba0a6cb07029a2d245938b0702de2d520c3c6b119e905be2ef8543144226e20a6cb270d222c1c4a5931102de0c6c0a68d4119ca346457b8aa1030e3034385837f0fca573c1e18221042a045454483ed213e0b7c69a4187977a34620a6cb0716de0ef40c3816f164e1c443488b0707aa2d2418d857f068a14b40e2873f2962227445285e510961efc43a861f15b60dfcae783c3022a2a240b581710ade03d40a691bf2a5514b618d931115062974385837f0fca0f0c2d88221042a2a2454e82df07d90f564f18b48877b2c1c5d242df86361cd49888029033e055402283bd06f2294c34e9462830f2c9c3488b0712962bdc595416f960e2d8c59387110d222c1c4a5816f179e2ab464d8ccb145628a40c381c5296258fc39f9259178e229445386b105c20b7c43a88310c3e104c28083d50a592f3e5d28a492d2a2c125d7d177114e20c444e881507ae4b9ca0e924923ae071c80f4ba592962c620b7cb270d222c1c4a58b2b071202047b5816e8fd31c243f48a251ab649c4add4b27960e24fc5b54b078d1a24fc57dc6ad16792be64bf892c95ef0e240408f6b26221fa47f68a5322c23b9c24e89c580aa11fa490c12d138a11a499f416f81020e2498887e91fda24842038f2902de57f43e694591dcd2bd649f868d0d262cb2510c66510a5276e1e083ef2a71252e4a589db07ea0c0498886e11f16145c51049db92964c441c183010db61b8421780650a2e03c429b80c905b2556a4a5d3111f16252c18089db2aae1d7c37049db86021b8449f8f8b070a252c4ed93110706249c18083f5153e145c3af928b019203b4a86826506da08fc0e589d511f237ec54149dba6220e0c493830107ea2bd437085530e6a4c4428b80c901da543413289db06da4ef4a5d4af586021b849888383124e0c041fa8a9f0a2e1d7c064843101da54343a893fb08ee09941b6823f272e08ac00d95af1f61252e1c283830602252c21743859f160c0457986e107ea0e14988851701924674076927c95e70c041c2842f15e63dac16c965c95e74c4437088bb085d169e2a985a695cf) (ReplayFast.packedGroup 6 0x4161c781dd0e160d0c19d87e5020a1c0437d86ff062e10143009201176e011c33085970f0631dc4b087df13aa29848478def0976425263bd201008e559469182672ba228524a8c60b1526428a300c33b06861f9418b89fb15ba04bc37f86fb0e021c2c2cb84e90b4a180448f895101761b0463b86a503ee09724a8c24712a1169e3ee860d0b4d36a6224859695bb13b456e4d3ba49e34ea367c6cf0d0936663058d989b4f11a424e84de9a031ab46804da3a9d2171a6cdc49f209653fa6cccd0d210134f6600873e9a67127c226957c9a1b3434b248d3d0bb234ca6cad009205e3c647ac91352149364e93c8083008e0d0a644cc891945350622f8461175134d601e86d89a6313bc2cb43c7a06626b21c7c38f078e3cfc180875f078e4b644784d23a402006cadd8d19904a1682689ce072b22167a644cc8908f933ae2209128895316b47024167895205a40b38e8899d318847f78ca2896f33a425b84bb098a424a674d08d1bce12fc84449ad8c7e26b2673c7c90dbd26b63cd89ad005933965238a4d148a282c5274cdf805211f2651cca319be130c2628e0e99bf382426390da99bb58f46d446018d76180266dd0a52c2256e225bcde9096e37b21a4c349012a110c63a43b7876e45ca411c82309dd31ce639878299b332042174c7590d231d209cc1390af1334e64886e099a31a943538095041d32ce7d98e0f02ce3c62651d0b9216613246fa405580aa11f2649c1d71131324688590f2876f242c1db4c6598ca3e02645c0d705d249bc0374c8988821882643c029003604ca642d2010685320605d81da945b1ccc946499786261ccc516429f932e336414f8ce698ff00cc0188e1698ef49e4041812f0685296e52d8c7698e74e0463993991bbd31de6f2907f097e41ca63ac9fb0679313e627906698e7418425b8dd898db031c2054c65898a3dea628c33b067a014c8884c4f9bc212ec8374bb7976e0d0a2acc46f0ab130f646f885f26410a36397828c91cf476447f88e698731cbc12193250d8612aa615c5371dcd00ee2e7803a882b024c047936305590f6e1118414828b0f6c0a28350985302f4b3b4c2788660ac260dc5cf2c3d303e0ee8fb2981b1bec57c849d10d1302e9969162980712ec6f24ad1a8fa2b425fdcec31c1e05a47d945e58ee61792577c97716a5275e5778ae48b5f0f2c1d743e9895e112c2ba4361862a0d821b5c63706d50eb61f483ac83f71c64b4c41ef83de07ea1a3d2d7068d0da61e285ae82bf0da40af47a380c61e8a2a5c0fd0a951bb639386ec91d3023c47448658e42275a0dac1b510c9125e260849697f30e0caa648e181b654f20fdc01903f50eee1dd88e091a34bec46848c7a9be231a5facb19149207145b14aef95de071451b4be1a7e22b625e7c7090ba63a2a5e3c3c529312ede02a920097671174a818dcd1a452ebe5c2905e93472ebc86a4435817e10d2469c3130e660dfc12183790e160554a98882e8693088402a834283bf27ec4178342833b0e4c434819c81df02040c68ba50e16077cb2c80ef01e24d6413283491dce234c8b089a31d3e19da5d7c47108d227ec3d78d48918b128c39885532cf23dfa303d3d10c0e23125d3ccb9230e32ca5d2c3931ecd0676450802703392e8e0408ee72ace11fa583c553160e1cc4251875115f259e419e49a9893e137a1b0c39307860d84ae742f387920bcc4d44b9f8e261c546264b93955a29a41ee8a7a97231eec3b34b79856e244a598c47100a615f2152d43f05492cb63568c4692430bdc1e5892124292ca66e3826092431e3c10d892095e74cb475649f9972627e2388c25709c50f7e3888af2864714dc1ef41df8726077a15fc323057d2c9e040839716430c04133826527220b6436d4b0d88e211a44344b078e62128c2a996791e852bfe65883d119092be638083192ac9077e040812d03be06424a3c317128d1d7e36d92b90dc21d7c2184af78bae260a57ac6af15692bce3898715189d2b1e0a8836a957311741554a9f81c60ab254ec6b301312a2656e8fd092d31c244b44a83a682098252dcddb1bbe13048364a3b92723d0a1f0d31107c128a662386b1172128866198c5318be29a4b4a8c2293cf05bc5e149e393c60aa24f2c3c1229d26ee49b893524e526be87888a7106209b428794312aa606bc8ff494b87261c2c18a87e52b9e0854110812311fe26ba1dec8ff0d0501e61de80789283294c37049278f9a10ba490d45104c10f861f080c8920f17343ed88458da613ba41cd01d1746403a1aec26706ba09823dfc55f0709100620086cb10890dee236837a8f6f180c3db4559a1aa19842ab85590e391e861d085c48e3b529c112802c883310643a9437b8c6e11d452d427d8ba6062e291862680f34c4403c86e1029a1b6203cc079262214f40c5803d0db5062e29a9311123d0536181803c80f3062c03c814d262211cc00b94a70f5e11bc13e814f220e252c2bc427d831601e40a69311120e11cc01494c508de005ca5387af1de21bdc3df84250ba242ba122c7070c72562a0c5c14d09020534460818a84672754549823283172484493893f00f2053498884731072241c122818b13024c44239810d0e0e18e47108371292e09f452986e104ae0dea0c5c71d026a091439f889b21ee22744258029057e1efc22a87a103162edc3588cee8317182c425818b1536)) (q (ReplayFast.packedGroup 6 0x573c08a83151f9e1c2c36d856b0a8226322e0c029276a167caf38689211515ae227856b109e229469e81ce8b2f1f9435d86850493092436d435580924dec02481391f9e0d8418a870b06aa165c2d8c49d089634ca2cbc3550092020409c8fcf06c200ac18a84e109be14cc2218a070296247c132452d9a3634447878d1688734b8c8c38bbf19e10d561c7804902720f6c7528785052e02947e7836100560c543858355029614b482c80a70e6e166c2cb84390d5611dc22781cf1cca420c0e586911a05165e34382648a5b04e402483db1d4a11dc3c284a3087213ee13586aa887304e4ae7804902ea01f41aa8fcf06c200a43f28315052e0e3c3858d130c021cdc09b426b84d610e2251c13900920f6c75284770f0a11fe6fd86aa889f16c435686af17510d563f28fcf06c20e3c4a586bb06aa112450343558d0a5194126918922c909ae22790b3097a42a2131d22f05510596131826b1a3d04e609c821b119504e61aa8049052e04e40b2847f0946137629b8ba30a59128e1c7840509462e6482d44a3871e1e0c024813902ca11dc2028b850d5e350482a447f827210f64a883498d76236a1a1c645096d05960968164852f088495041df8dee12da0cec223039d04e60ef8221042a04e402482970442085438584b720ea067427685d50ea50a5e32288f11141077e19d83170dfe01241a181290246077a135c45d08c23412131c45f08c233b20efc38f0cba101425b8889014a2e147e68e5f211e0a5c27d8655175904e6024812d1236085409c41a780fa56b209cc33d0dfe1bec380870b069204e2075d2d70342077a024c38f009203ac3f2822104d503ae07581a70e96524413183558446567a131c04901d6069c29b870b0ea63c2437085cf11b61afc131873706aa095caf443558e160d0c19d8c8722321bfc69842cb8d7e57a2131c2630442085429b8af90dc211fc38842638a6e2edca7c8c84834f069c1108049071e09ac1c78263080a270a131c1a704360e3c20280eb0446012411081dd170a0d5412b824d04c60b2a1aacd2518a20ccc68742cb86aa55fc572426398a223f46718c0d02b5069e02480eb06860cec4a38bb7190a01ec37f8dd1071e1f9420281dd04ce098c1658247034e25844ea8a611f9a423c7c690a50ca62fd20d3c4a3289a1b5c26e404981d610f410a8221009205941c781a700fe165a0d3c74b066617044d441058dfa41d43d74049887a088410a80eb071e1d2c082825713460cf409380491f9e27ec23494a50c010126075843d071e085410d82210e96041412b89a3067a093403f82230092069c3d786ce809310f410d838f01d60854110874b020a095c4d1833d024e088c02481df034f4c4458640498aa62c1c1c78405049a095c3a581dd044611a424e94a52cf2069c36d80490dee579c34f89f6961b10145d749f7aafe0d544fb8d9493470ccc09c84d70dc104164d1833d13523f3c08249a98e1627ec3d784691b4e34cc26f498d841e1aecabe46cf93f611a4a52874b024e1b3c107898c93470c541998105161a04e2367c70b13f61914367957c91970bdca29443d86760c5c38080eb071e10f44d185c1816e165e0ec85c0887b03ac19d86ff068610f403f88ca86930d242cb48cba0ea00f41648a530db110f618b87e5071e098c133810505de2c344fd89a9048d041620292d7087903ae0828d9301d621a607686e084d70c5443495ce820b041418a95cf0fca08841c7826b10d304cc081908a820b04141c780b703b223f44ea88ca820b58a41c7810506860cf41108869042a09ac2028b872c1a270a5c3c33d06322be40ad410584d604141118bb70cc104161358c8700aa041438589b122160e3c202882513aa270e530905a936f423c6f784c7214926c66518782931b1694496416582ca0cf2229d0a11bde12fc84a426b820a174c3858752820b0e3c0ee8105016e3f3c21a8d9304d64da421ec8fd0182077430688cb1a4a10f44c689b71362270a135c8fd1b2e232a082c105043658a46c9934101d60ac211dc4ad267a416406381fe820b041411080a5044608542298477071e07745c3823b04d621a4016833d020630cc95d8f8298670774845840512a212bc61989cda7fa313a4a8ca150c7e281c35d95e084d7077401486450266573c13584b7139a13b44a8423b820a088c1108453170e085423b838f03ba1c2c57c8869005a0cf44d6810304761e0c61993fd18ef12646fd4c339912095c12695af2afe0d5421c8c330d1e30d257cc0290c8a04cc19e95cf0df612dc2248af8970f1c2c6288ce30e021bec37f831510d2056c6d48af8939b0cf437d87012b9e1c2c6cb8d9304ae093405d957f06aa2734aed8b8688a704141108223042a0e3c63a802908a6364c12b824d2ac21f740ee8c6586aa55fc0e64a6994f62aac556918d14d1114e0828221042a31d42298c6f18c9114e0828215044231d401487af071e07740d0845302b631da632c38f00520c543004a878d5a2a1a2d3cc651b6d114e0828215044231d432280290f5e0e3c0ee81a11a4612dc1a484e90892114c19e86fb0b4d114e10a8645096e11241c782230f0608843d7870b066626b422980bb060629b2229c40513aa298422944b7ab3a1a8a229c64508a612dc274853e9a4700a43ee41a18052174427681a098ef10144ea895194c22542300c1a32115) (q (ReplayFast.packedGroup 6 0x4854134828300920e541c78055072603640a48d43192a315c50d8cc3154a287c38d90eb062220a440b881b102a202c45c882b2c6a0d448b7942b08260b140a0850f23fd052606c814b242a09a4024838f00aa0e4c0a481cd192e456c62c41cd871e01241c980550296485413480d902920a0c93b90fb22ee143c44e88a7102a20c4209841101b60aec17287f1039a456c1d489990569073661089b3136a26ba0a4ccbf198a31ac6188a790e1e583c1888a1d196e205c40d889f101622e49918351069e45243ad823d027a08b42eb82bc81b301241ca80550292052c90a8269071e0e4c0e680d9193e2ac463181c5102643aa06ccb09149a0714209882b102a287406c41cd99921ab4657414982964854134821b079601241c78055072607340a484af0b1f2cb462f44af9e1a456c0e28a7482930a0c93b90fb22ee178c44e88a7102a20c42098411038a071c15d82e50fe2052477583a9119e0ad20e6c19519961ab46584195a2ee227440a81cd143a065224fc6ad18cd0f5635d863f29f5052e0248395071e01541c981cf170a052a11ed1771999052e0e58bf502950806a578a8882972884786858e826f2c740e28b6680ab08f4460814b0d820154100813700920e540e742019f9e012410088d904aa250209bc13700920e3c1e18055075e127c1c981dd02961acc35583d51f6625c487d86ad0d5e08ec1ee8b88826f0e3c0248393078601541d781dd02961acc24f8bf50d560f547d94055839604dc46c80550092095494a8259071e0f0c18a83930c8212ba09bc05500920e4c6438137252a14dc12d89c509c511fe5df8cfa826f01241ca81cf071e01241c9833700aa052c24f831507863f3c36094990f1e11fc16e826100fe00f202ac04902963f3c02a813711b2095427dc6e1057f14f401e413780920e540e7804907260e3c1e183150c821c2c02a87530b76127c0a58c87267a045406e86b30d560f542cf868880ab127c1c783c3062a052c36094990f1e1acc02483930c820e540ee805511b209641108255272e29340ee9397026e300439f889b114a43dc43a82bf12ea322434988412012383c7d990512b720adc63f8c8b285625c215fcbf51d6229a202ac049072a0e4c1c7814b07860c543609499093e1e3c19b81cf190e4cf402a847f05ba0984b4384fa8297230415f849f071e01241c9839511b6052c12a86dd0a4a073c600873f114a21d40e58bf50c3e2d8a257c1dd272e29220a5c049057e2364100814b04b61b6a100c49f071e0804300447f980211fc39f88a71062531c35686af0476554c5c4447f97ea496458c423b8d5a1abc5cd414b91b201241c98c87138a0afc024839307860c5424f894702960984a9684e30a6608ea15fc8c1009212bc24f839307860afc1d786db0db211dc12a88d9190e126423f44af84b24f84b4388d8857f0e3c024839307860c543208395095e0cdc12a82bf03ba19049cb85c0857f08847e782bf105e083cb0b45c18dba149467244af893e0f0c7e788d9095e4c5c0978cd1041e1e3c13f86a304c227ec22484e9060614fc31086aa895f2364024838f093e0c541e1839300aa321c2e084af08fd1a26600873d087322744258439089d1a1e1078a728b831904643800b0d4641642cf93932115127e02486bb0b82127c1ca81470d0b23040e742eb85d633222e0c2550db5127e35d86870092285413f8fcf11b21a242e089fb093e1a1412984de8d1323641c786bb0d0e236c024839303ba18fca7d8417028e23041e183150c821a244b88f5f1daa2964367925905ba0a4436e8a0d1c551b3e3578cca8d1318fc35d868729f6105c024838f11b60e4c39f88a710621a2436d82dd2aa6275c92c46898c7e1aec34394fb082e0e3c39f889d1096236408a81471182072c5d3468780921aec503863f28c2574a175c6af174108f618a838f043609e499582eb178d08061c7804907260f0c18a86411f9e080446c80c3057e11a441742018aaa535c2e8831507863f3c0248395071e1c2c19b8127041e1c0c39b84250b82080413f823d2931180618a83c3024e1802320d5cd211516ee2dd908a8b8311a44fd45b1a0b242fc351459785723fa20b3c16719ba367226ed28b13d61b6211dc2ef0fd61b5c47986a68447416411d802b0685069e12b81a680930e3c02483c30796165c26e82230cba1bfc19f456ba4f2095c504416582ca15ac3488ab88b2f012419c8e2100920f2c1c783c309b90156643805489bb10145c2905a8947012c04140ef871e04b40774489a666121a1edc3db07ca0f7463343db983a0f5c6164361818e10221aac6670cca3fd214bc53f1fc201f40c841398272323a136c71b0eb63bfc45a4139985e0f9460f8c68826f29e45538a6704da2a92024c1391f9e01241b083150e1612243a585b100920a5c09c8ea52b9e1f941aa84890e960f6c25187371f9e0d840148315071e1c2c09b86008947012409c87e5091202047e78361062a1c2c3208d9b09be138422184a30cf61a8a251d3650d090f6e1ed8fcf06c200a401583150e16240447b84dc89130d5402481391f9e0d840148315071e1c2c2518449014e1d2c2448a070e6d122618a84890c0115ae34886931a390f56348869307aa35141368c5a8947012409c83db1d4a11dc3f28fcf06c200a4ae78785062a0a5c1c7874b0b2e128c12b81750b82) (ReplayFast.packedGroup 6 0xc4c399824306ea10d420382db02f226f44ef83bc82f30c4ca40873306ea05644c089970ac61d446d140ad809202b44a291e081df08cc024838f033a03bc02a83130e66090c51689bd13be10d420388ff05b61a0a077c19d04660124385872b02f20c4c1219481145a277c168819d02f2029c119804901de30e20cec23300921c2c11e805506261ccc0ce423d80921cac119870b02f20c4c0cec243047905e60538049071e13e2053c23300920e3c385819d06261ccc121837502f2029c14b89bd13be0a3411d8435042a0e84473428d8d9a0a32053c179071e01240ce8733062608cc12183750e160a5c4de89df05d608ec21a8407105e23fc16d80a70d150bae0ce823300921ccc189870b048652041ba8179052e277c168c63f0d9a0dc4a11844b0ac905e60bc8297833a012439983130466090c385823d8c7e27220cec38f0092067402a423380920dfc02a821b871e20447fd8402833b1cac99288110d86598420184ab0a6e1b1a0a5c8550b190296ab595e880930a5c052814b230201220a5d519014903ae1268372814b02b414b80a5062a44840ce87e4814b0a5c075804923020a5c07580492c7e0292094c823096d03ae1c780eb047a58fc062823d2c7e0f2c14b91210dfe086c0a58275071e03ac39682ea81d703ac1198129052e0e3c168963f04360f2c89086fb04c609d4175c4031c5d0b46a8c80a4857b14743b34233aa3202b446082970b2904ce37e864508f615ea075c2bd04660c640758133009a08f419894ee847b1dc415e4233857a0a5c168877081d70af418c83170e020a5c11980eb07961dc2119d519057a0a5c11983330662232c11980ad057a0ccc71081ce846702b415e83170df60a5c1688233039e08f448342bd852e4434056829722421a1214bc2bd052d0b1613b8262857b0dfc49042b58dee123214bc395014b02b434240a3a8da156c91080a3014a098405d827b8032091a11ec46d220d08ce1408e9d018e1b541ac876e83bf1a94353864509dd02e6016890102021682056c0ad2c7e01541e5821b01721af417b8c270dbd0656928804d055d02e61c780ad2c7e01541e5821b11b20d0437d86ff0171052e13186a90d4a006c42240b99c5e470c24640ad918202e405686bb1102478449f80488293182c11940ad815a02e40a0c0792105049e01684ed1231048e35e92c91c5e1d9c36c87bb0aa1043e3578aba815b02e402a86bd021e1b6409183c32b9e02b482088db075e14d43c184b10291048e05c81270246085402a870b032a0a5c0ef412380aa1af4385812306721d4c0a0848d0f8a1bdc2dc876682833fec940412380aa0e3c3b892c9067a1d440914127821e01541c792c90d7a02e438587e50ee20cfc19d8751028204bc0938cd1041e07dc351814b0d7a4b240978127041e1a8c66887e515ba13ac4fd827b123e032436f80ed04b9050664396630282077e35e81df032a1b7c37b95d1091905069648123876a18140a0410f821e015435e80b90e16088436c823d0786573c0568123221214d429e8cd10fce1db211ec0550d7a1b6410a870b047a06540ef82978dee0d0c0a5848c847b085411e84ed068508f61c787790d7a1b641108215259220bc45081230ea20ed430288b1174a0a5a0efc1950f3e077a087c055071e1af405c87e5047a0064013802b0c8e334435181f704f6043c151c8950545043e96484eb123e043c064423d8fca015435e838f047a0cfc094812319a207dc74e95d1248e1b7c12e88b102ea319211ec6fb0dfe1b9a11dc31306ea0e3c79c87e5249a0de49d3825c839b071456141b5a5ae1a1a0bcc917025a024c04a83be818b180c3968886817302e4062837f00aa1af41c7870b0ef2174c3a988db07860cd40ca86f90dee15ec24686a31d7a5744ae440c586fe02e405680c506fe015438586bd032a1bdc24686a302971af42a886d92ba200ac3cf40c598de0cd47e840b9871e0dfc02a83930e16031406c92c923c205e405c83df039607745fa8b191ebe4964149814b14ad02e635e872d2d4202e20cac6bd017105e61c7837f00aa4b248f086bd0ef2410446d878303962cec1ef873f113a113c4258bb282972e5c5e184371719031602a80ad1f9e1af41d685ff01b2410446c811507be10e439f40ad862a0f0c7e780550e161af4062875323c20ffc05687e52b9e085411086d914a61e0c0a58ea518ea15cc9fe879113d6313a0a5c055078603147e783ff0d7a1f9436c8a532b9e1c2c3a991e1071e1e0c35e86d90baa4624b5089eb0292069c8b2414988ee2732056c0550786036446c8fcf0d7a02b498b812f041e3344351827f13f613a40a0c91f0aa1036612a8550815b01547e783c30e161d4c06283cf23c21754b5083df07260e3c0a0873f114e20c420981cb17e90156460838f015a015401c40ad80920e5400380ad00aa036490a82690292163c8ad8b0a829307a4a1e8a1d02f1036606c80ffa98e2dba06cc0d915ea2bc206cc0490726015406c80ad087a05e4600861306222954a1e960f074e1fa436893230d1a18cc44e92e927664bfc2d5850f01fe06d2056c0d900aa01241ca838f0292332461b8c710622052c90a8c1b0b5e52441348cbd196a1e0c05683a4829705241c78049072a0baa0a4c38f163e0e3c02a8149242a09a40ca4149871e050611d8b1881b30e3c02a80390296)))) (q (q (ReplayFast.packedGroup 6 0x524497e8b2b064b1a445b542df913a229c40a88311dd60b7c58242ff9c42028c2a642af80ca38840518b18851f1c4c3c0419d80f20c5a051c0490d5a028c710828f1682067418d83fd1c3607aa0cec28f033a1ab405180650d5e01e45878b3916822bf4569872f06161af47178741282e1d9c1e7889d114a081c2eb87e1102a21d430b915f23ad039618d80e4833b1ab40518e21051e0672072c2af24a23c8c70d932b01ca005c0d18b17064a17dc2758ad483d7540407f419d8d5e06720cdc72f0d7a4b240cd419d83d62d0455d872f03390a3e35680a300f21c3c357828f06360bfa18ace1b290a4caa17fc065161e2aec70d932b079e0b748c8428f814601e435786ad00ca48fc4538831113a1ff45878afd15a64924ada94252462036c806419d8d7a066e200828f0ecd043e1348ea88157067424640a381461ab405593110d1a043c5a091e11679043e349868d00ca0124710873915d2043c1ee819b06121abc55d82f70f060eb41169143035b20243fe865128cd066e5f58bef17ba50ec1ea8be6821f1a4c3468ca9195a328435783d51576329c16f83db287502ae35680ab16821abc2a882f7157502ae02486ad15a62ba438a873d113a1ff4a3388a71062226c40390f727420c24357864b111e043c1ee93e328563d34aa9914b0576160c06d80ab2c55043e0328b0e815b036c4cd40a380ca388405193110d1a1a4c356810f015a0d248f08cd6815b34240568cd4821f1a4c346810f06921e0a087c049195a2fbc6218cd52922236c55d86b30416459a056c6bd11b5028e05182df0395028e03280a30d5a2d0435e8779208217ac1ef80490e7a227444d87fd15a6043c91892390c96045478e85411a9202b2087cc1d190631f44b58c7a8147019435683db21fa1acc99d810e80cb019c0518e2100ca1fa2051c3b707061dd41c2406580ca1a343568775167901960cd923f113643dc05186af0d5a06b4b2a830100ca10343b18377166d05be3588b8c814705bc032839706024c2c05195ac82df0f1c18a838300f201940248e2105fe05ba1e3c315070638841e38049026a2bca1e3c04906f71ab456943158092388418a8f8b0d760e140e5932d278a50646244315809238847c586bb070a072c56d42ffa80a0dec3bb42bf8706090c14bd1af2aea0562022c5d30e6a06645118f4308d204c40138021020202e402285fb0a6101967108065052e1fa403281cb052f0e0c4858777079237e44d587e7007a14d4a01416f993a0a5c22740a380fa0bfc13340658602019498886e1057e3e2a032c775060201943bb940529220bcc3c78a8280cb05bc1808f8b0146453c0328751078d028e36583010092028c18a85d325ee324c37087cf0c510f1e364876511e2254c4618e84862b04d418a43bf8aee28642ba898b02610ef63c1869315cd06fe1c481be834315540d043b580521efa1d6c0491c290ea602f854a874f01248f643958c6e2b1a1c9c71926c1039607288e8870b1ddc3c783011652501211dc5d112b63f420b7cf8b0d66388411d838501fe05bc7dc43859f1638841c280ff072e1acc18090fd079e4bdc21781d100790e167c586b30602012471080a303962dbc7dc8a5506ea175c5de8ac5089e38cc34f8eaa84773e2c1808e2104764a54359830100920e1403283cf21fa03fa1c2cc010e76227442581cb16de0e147dc847f0bae17a424d805484770c0494a8f8b060208ec03289e505b6102a11dce2100923e2c3598c010b9e1cec44e884b102a226c07f83851f721c242aa85d7264e086c0c9823a82df05bc1c9847f0bb62f0a1c9c83f0d5a176c5d5416f8d5e05bc23f43858d56113c64e856f089e11843f4416f8bb605ba11dc0ff047615c44c781e884771ab4357823a870309e450b93da818749441408195002e006c061837f0dfe068c791437fabc60c94277437ba2e637e489580e30fcd0de638488a886ef0264a378a0a86eb2dfc3588bec86e303b4ad6435987820bc443684288687006c8f94341812202542e4433f88fe1abcaa3433d8d5a17ba19dc70725ae1554a52864306f50cd644487a086671cd40aa855f215d0cc61e782dd0fc10c662a98380862f0e248414315a0a23f747618e7d05222aca168c30105a10c4e2a9846d070a11d42368c3c8623183caea85230dbd0bee2a9873502a642ba175cf491446154cb1c838502610b4eaba815906e50b460ea9336856b182c840906f20fa378425f829e85471ff4a5442978dca45e439d428da27a3d4a0c5c5170315047e09c811f091627e2140d25100a20aba11ec1d3007908ee5c48bb124562e52119cb8d04431ac4620421b8b9e171a02ac055177508560148027096e1a943cf8da10501067632286bd05461f120c3c847283616820bcc279056a1e92097c71506224b3208ec0bb05da0b4c4f140ad815a2d0c2a48b4481df09a48ad40ad8a8a150c5a840a785f61af41fc8a53280501563578186809301240538fcf07860c5402a837f0e66090ca409183023a040410a88d32b7e0ddc503405580aa029c7e791e10091029e056837f0626012412180ef014e1cc41ba838f025e024c04a85e7086904be02483130e620dfc121948102aa234c09791e1047504be097896881df012405380ad06260dfc3858f39042a08841e340ad80aa086c02440a780921d24024838f0466029c07780ad00aa) (ReplayFast.packedGroup 6 0x21d49c2918684cf227444d885d21ee0262126c0d7056e125a121cd0718820f746554225854a34ea111cf91098236e210dc01719bd06de9eb857882e702ec92940e38f5e15e200ec173003a06dc071856b1c4106de1c183b70851038e1c18f1f003a038c1268e2081c7038c0b9c9f3021b0e0c20040e381c604d41c181410602007408682410cfa1b82086d17d070603441b78d9881ef1d443af40e38706038c756814122fa4112071c3010706007407185d3047e099c112895c81c745f41c18fd101a205046cc40d187060cea00ec0d113e60072068c301003a034417583831d8210ba068c01d01a20c041c1872f07ee0b4c120894081a30c0406882eb003903461c182650706007406880e320b640d477981b7026a3bcc6f083452c1a3ab491b80f7257d038e1c1801d1bf20e0c068962d047e4ae410d826681a30e0c95c842f096a26040b98159021a368c30580d12102416c81a8de11e763ab40dd8a93054e035c15c80890066046424a8a9b0a0e140429640d187064ae42178159021a05cc2bb401d8706007439793d507ee273c3c182d3057e12c406882510dae296a068c383003a1cbc1fb931d05a6090415f89cf09621e0c1e3842f0f9a3b0452d401d81a200740718222847701940e7422387060fd418084310ea2456421b40e387060edc00e80d107ea075c21083ef03fd034600e89e90706038c041801702b20dcc120825101924ae406840e3803a0c041c18df913d24ae4071837304ba05640edc027002e08aa071c241019203460c585350db100761c1801d01a20fd41f78ec1060245cc43481fe81a30e0c9a08e57052e0c0481a842f01a2444c071805f1de500768c08383081a378402e801d0602276c81a80d701c60f3c1fa81db22e60c448408223048608ec09a847710a63ab46278ad11501090e14f8a93189e27544c5815883b73784895962f03b612c43e980f120de395c83e82b5006208ecad181350f263ab43fc904500ea4f240a4c07921f9038e81a840d068a416c21782b9225658bc17484b121021fc43fc906f037620741d8850b07d641e495b90850d3e405200ec3830e66090c4e98331052e007480a94131d3900761c182431fe2274c6f0840d068a3cb490b91cf0fea1e2c0718f8303da3ab41c2801d07ce04c4b44804d0291038e8ee81db01c640d44df8e56852f0e0c14b444b8792108421c419b8bb6066a21ed639267d10e654f89e287bf07cc1ef4041863e010221bc0c90a6a339c3154435a442156ca368266885304a4200c30506020bac21781db060202047b5894085d70c04175412993b6577c4ed836f2bee3e2ca5384010c7204a2200c69d0d3e56a21b7c30113b63e2c37095ad0a2e10a457180ed06de099219dc40106020fdc98e89270dc10c4ea52833b062510a62aa85d10c7229cc0d0852b10bd0b0e32d865d00ae0fb210dc22b11f2526a10ac77513e6276c111830113d210bc01e81ff0dbe0904311837305864044ac187ad02b2086c10a42eb87ea25020ffc0c9007a513c0ff4045809201147a48a23070a04c2022c04505d5101e2308be487ff11ec2bc4385863e04041c243f99496522a1f9c31b1c35002e322800a84fb14d413e86de879717441e543df83fa098a1e5c5551b450f1e9ea83f713d222621c2c24329010dee029822a869351b403240418abe010219ec55d00590a5e1218733052d0cc6013831d047e56fa0f8c22b03e2491218ac1f300590af648282bc85ff38f43378e6c855f425c3378ffc823b000cb26811d08050a3e13c949883d70fcc1c040998132160498a419b8bbe2d42072c04901c903be48594031bf245cc35f81d711d5039603282030d5a0deca248ae8815b15ec055c05324d604c2051cebd11f1019601f8e2101462cea01fc049007e1ac405580a300ca388405680e501de066c18d80791c4207ac99583311c35066e5ce85c3199503be7108065014601e418d80ef247e229c4188315067903be65c8b9d197e386c2ef940881cb388405180ab007e02b403280791632039403c8b6316aa2dbc39786bd1c5e1d9c1e785d7051d039691f889b21ee2d8c5aa966d160902b601f80ad0146388407287e8815b00fc05680a31c420cf40cd8b6e815b00fc03c80ab055e02b471080a30e1e1cf444d90f7113a205456d8b55160a5a7c4fe938f032659cc5ae40ad8e1e00fc03c873d114e20c444d90f7055e184c0518e21160a0bfc1eb809f271e49240b090fd035e036c15d850f137500fe02482af0d6202ac0518e2101de00fc05680c30fd102b671080a3015904be626943b18a502b65cf8b6315e22d5458290f5286a456c1e8889b114e071c40388312c6a46c4208403f81de388405182af01562e7c30985671c42028c56d8af10fd20d24061873d232e4e9458288a7007e0f440978831229602b420840ef9c42028c15780ab173e0cf41c28adb0e7e227444d90f7173e2d8c5788b55169252f4184854316de223c35e85c30c622c1407786a4870b02ac19e8e2101462e7c5aa8b4906921cf444e884b2a065244595433d814638843f440ab809202aa16fc003075d02ae71082af05be0cf400180791c4201940518adb0e822274453881510620f1c582830b070a2dbcb2684012d420f3c80c80aa878f0c6c18a4385a84a3b8c92442df855e028c710833d00062bc416f90f08693028c71087e905ee)) (q (ReplayFast.packedGroup 6 0x294089439d80920e722cac1070af9152e9eb83be84470cdcb4241b58446152a095c12b024a068442f81b488374bec20d400b8c7e002a296c10b0a59126e078849a834f02040d341338c7204ca1a0c7510b75059625a8164866b0d0419a41458e4205122c7c9950dd654fa087c3d7021d160618d84ed289515ee59584799c42087c23c456580f248fa1d8c3b11c41158e1c183b68abb087c810428f878a0a3a2adc3070e050bb61fe831b29b21e5ca614273878a0bb413989e28a9b1cb4a5d448fa55e1e4220dc4ed05010bfe76190511c1e42942478fb2857b080c03241d785fe3a02034d0451d5d00ee3bc92e50bf201a401d88c303ae586406440698bf201a42e782bd2c2614441f142bd817a031c2fc80690b9e0f8c28e82bd0eda1bbc20d454b9f423e5c25d8dc4803b242c00e4531809228d2282c9db01c9093684d903d1bde42547fc8505049914b61ad815a8a5738b471385871c31148608986d889f71c5c9ad44f98c76197a0a6c14d25f613ec36d414d8c724bec0a684f911b6196c29b800d0d7e592c3ec85cf0c560c0c3e444f9829a18e497d8e210cb600349dd85d3075e17c42e686bf0dae1f64317414da5f6053478943b18762173221bc3c10e0e10da0e3c049179904fe0e3813f0c3d13b631c95e3043208a492b84ed005913ae0ef836109fd0d0e6fe834289d300ac00d822a89630f5c0a444af8c0e1e72255cb71199e280482f449b8c46564224cc89711c21fc224bc53f0ba611da246c5a910f50f86a8b86e0868716942ce42d19a1a03941124107826a04c40838574859f1a540948696812f1e348fe8096858301e49d9423da77a569435342058bc60b02093c19f024d07e699680e52089075666780e51731074e66784528227012408981d503a601942ee8a0f007a008498893ad1d85044e08981d300ca07e42ee820500ae33a2102c1d300ca07e465141d58226243c2ee8113047a18b20e9c1d3040a075211ecb23047a2b42102c6e103df09543a541d595be1774089862d03de07548228205167e117459741d58bba2d342ee86270b9e044c0f782cf03a6075442892e2859f345467e845d19c107be31385cf16be17740e9862d03de41144a2823c840b280c11e41ef83aa2144af78b4c83ab080c10241d39c4218b437093a90602074c9bd81d883a71b8408985dd08ee074c2908945123d074e1358b2e822718b40ea81d30226019494a937b05de4584290894501910756316929506060c040ec41138c5a4a549d4811313e60762089d295059e09548b0852107c2420a086c5df26be522a050c5150191016637e86ff022500fe02481d507360b4401f824f07161e3c3a1931104a6092c8ab8c29021a1bdc050805903de123202cc13500b10286ad88343014101668f984df00b200a4224891885a307541c5878f007e093c3a1839b04a601248ab86f7021a14cc16884df08e2125c7e8887b0d51125e0988027091b0b2412342d1a20612ccb1c81b6821b1b7408684e083ab1234168403f891a092c02481d5092e00fc127824b07360e2c24c822d009240843c1874309361a3c60a8bd914ba2f445fe83dd0916050c43288b5297e4a7224dc74317a630645ed8a5f17fe1c6c1ee8143069a203c3c38859117245343ae8c070bae15542e894af0b8912661c5824f04a612643c186db05b2091c01594f105d512661258661071653c412382d928c1125e1278550891b092c032403f84960e0c24680e51c4200fa246c39905a3012456f42158032274201fc3990092304c024838301ca092c01f8bec83ab305c5f18e210d1e304a094c07901c9043692e802b2b4103be2d4860a808b120497d8015021a4bec00a8383025100561808015008a0fd41c181d5079203bc4d5867483ab0e0c00a89db008a0fd40ff89ab0a7a075c3a8862e802b0124011801525f60c04977822b230201944a24045808a0b441c18049003a024c010809502b257c43544045870637e40ea8045042907561c1815303aa2fe40c740458092008c1c18df925f600541158021258e011497081311d2e01943fb42818502198223fc71b069e55e48b7444f86120f74a8e41a9823206a4195c7fd10960cac3759494813f0f5c346809f284a1abc87e93b32322036c0d7897a88870f3c1f9443786021d7c99344318b0e3c62217c9cb10f6189a214c3c504f24832200c5992bf10fe6114821900590fbe37b86ff2be657c21f5c095123d0f1e5238a43149e0fe4520400d801a025437086d90a3a247a1d8d2850db500361d8800c86e731fc037400d9c42085c00643398a160932006c6391b5e144499c93bb0aaa003420f85d10fdd003631c8095001a0b243e7400d8a2236bc99c863907624eec7e88443012a3884006870d022a0dcc76d88d100ae080c9d585d70e0e575443983c70db61acc750833900060fac5c0878917050fae9cf8ac8878f045410187530db60ce435886b3078e0cbc3fd90f70eb2342c9e28c46878f2fcc3c48bf0876318e404a83858592294a1b9d2470d7a1b6446886da85fb1d44a0842a585fa140a112c225054a34ba1b7c5331a690cc641f89e686234cf424c86d885d731dc6514223844612e42638dba84731af4964823905a7154406980f30a221fac24686f7172238ba15fcf230dfe578a087c6e9021e1b8a15ac39722e50a5e2ef8543291648f445988b71096) (q (ReplayFast.packedGroup 6 0xc2a987090332529456680c90b3a0f7c1a1802d094e12b4b3d844d2bc503262cd8c72818710cc6e380211362009c1ce81772ca2008400194ab2d06111c22083af0b3e154c010912f2bc60802028cdc7011e00847bf898b1d7a56c4028802d088218843c140bb96560394597409d826e03945fa4059804e02ec08e8709000644b4967851b05f2016404e93e880b31c2401380bb018612bc0018c6f09de01643e240c38092123a02cd64d00061c2489692cf0a3631bc02084af004213bc01680c91e26016406140c9a60a154c38493bd0ec2042c2a640c385f2030c15880e72581030e17c80d922e6324496040bb800607ac384872d0aa6030c0f980bb0ba224cc3f787b68177009c13c872d000644541c081df236a061c1a182be814f000c0108ea10dd9006e001801b28020c6202cc02913160c62010c02101763e2c182803c804302ec02480a708e2016401092cf02623d0a05dc003075e1d0c02c8027073a0124053847108d211bc0018415019207745fa80bb2d4205e408e40bb81a60c8414780bb04e5034e5cc967481931d0c0648059004e0e740ee81371f05032601380e4814f01247bf855300b2029c0298131020258e40648027084a1d0c1ce819905ee392446293f727d610cc518878f28260e740ee91012cf2167c3968341080a12ac0728bf517323de2064c04927ee448c001842505ee4b647bf80a700a601647248203022a009c2a98199294a1c240988103288a3e2c29284330a6614ec51885f90a3609a434e87030e1a032456f832f0ff6200c44188751612103418583a5079e10b40de8b3f01a62dd430d919481a71ab469c40c981ca4e7c56d40a785ee000c4ec8f7f004e016446294a505520ac43c78dc72ca2594c05d825d019210b40ca80a7081503263a1839c80b30bdc02c8f7f294a010477d8553117e000c20a829b0632543c24e86db0d3e0ab44f1843301c10106015804080b3034c2e885d3004e01640488095018241d496482bf0c1a1bdc47e94ba80b311a406985d1008215cc2a994eb005a05449f784690aa653ac06985d1008200b40a885730ba60324013868109e64ce40718279023a01643519223220a52ec37082a52bf1016688b8a6300b1038e00186a903be10e444691168083191c02040d388d211bc2a994eb00065a0420a8a3b04ee084c13140c980061c243a9896d004e4b3c15a968f0842112c0e882d704ea146c205404184ee033a01fd1ab18da46b46b887e70559009e0248027063a0c7c01f80410192025401684491ab604c2064c049004e1bfc18e831f007e01042a986a9012600b406484412bd604c2064c041004e0c7418f86ff0d52024c01686a3007e0c6c39a81992bce543c25280d3144a04ac0d293bd01c60a640a983890192063ca2086e081c7034c01386ff0d52024c39a803f063604ac51281990d46000c35e8acd2ca250b2069c049004e0c7c01f80410261032612c80ea808300fc0268040807f00fc06480511efd033e35280cf0d51032601f8041800653ba01fc0270dfe41d4013831d01c6009c18e831f005a3d2418d86ff034200fc44486a30d7a488a01fca25004e0c7418f802d0092154c21e84412631009e01393210c8a18e432380490e6a000c3848f7f007e055402089d9005a0144a774041882a23b201fc0270aa63dfc990863900921cd40018709001600fc2388415070d009e39a80492642191c322802705ee010205ccbe1159d010600185530e124b6449c80b8804f0554990855325be009c39a877b0a3e008402083ef059a0bd406440b9a5b258e449d8a2f0261010618f8553264252940aa873525be066400186db277a1a74b0282a8807f091401f8709256100fe0aa855f004e010439a85a1007e3d247e88f4302220ccc3a883fd05da1da201fc2452561009e01f80b9037e012409a80210ab21d0c013949111f208ea01fc0b9037e012409a846f037e00fc02481350ae61c2401388f900061d4a01fc03f0172055439a877b09a6008400b8027067a06fc03280d3230204da069c38302aa0c7c0108f9305e20d7201fc0b902aa1cd43bd84d309a206fc0818115009204d4237803f07064e2201fc1550042005c39a8027067a00fc48f835c807f1c24ac5873502aa157c9548021002e009c19e877b096a0c7c014837d1f260fbc8c0824101a601940ee803f182633246a38aab26a24de47ba8c99052649445e2403f80ca2a2c456937919663dd415c803f1bc6082c10682e512261fd46d58d9f0f6a19fa09bc137149902e602487350052008400b8027017205543bd851f076a06fc09a898b062605348f0860c837f009c0108029127244fc0aa80210e6a1dec268855f0b4224ac0df44a1a622023c04980911e7a40e44a740e181c2136a19ec4a10ef60cf42d14601826a4c449708eae8bff07e475645bb8afe14642ef85ba8bf715f402385948bf321b41dc452daa2614b438145eb8a3e224a2dcc5eb0b7117de03089a48be328dc5758119159517be9878f7e8bd758e409a95bb0aa634622dcc5b90269179e0ab810b0f35173e310955d19451736a2e91f28b931ab467745c7a4722c0a2e0c04915b116ee2ec8b608317174c7a488d71a92062c2aa86108b73154cb3c41cd9466073455b45af80ae0e9a2d5d231160516665c680e5171d12be05e80c10da612ba089d29511b614dc3a587ed04b6) (ReplayFast.packedGroup 6 0x22c4be8963010643ac276896680d301a4024885d102a00940428089011625f404187070c7208a410c85810742259c7d5898707561cbc2ad4069902a4f7c49b80850b02240a012c0691212027403d80890116009407285050aca597c4e08e0301c50096012809d00f601c48bb8a2a80e3019c48440698406033a012c025121201ec8cf8f8b0902388403880791b5e1dd443d91032b2e24f4486806880e324248cf84811c423e2c04680870116289c070402580f602740128565014e2522012c90901a200947c5919f090238846d786390eea24342d89597127a01c403440d180f624240728025013a2cac4ce871501e61a443ba893c814f597c4844025813a242403d80a700f2159401280d101a63882012c6af13b60e0c01283b712bd034604280d11455029e04e890900f6039405390f1133903ce39e807a814f0c140a68e2123f612048cf8f8b042e36bc31c8775014e546c25b890d00e1038673b869f1c8d034e044808d010e1c1c18291fb1cee396c712800d0b7a106204ec909113a0274024893701a623d406cc81527be240a069c50500f5033e032807a818b053477d85d4813b02744ed8481014f18e438393270112021c0458491014e114406280cf0b7a387a062c0a70d3e3e2a053c4911c4218e450386a3127a24346d78069233e4e8c85f409d9206012444e881527be23d2041c089011a25cc6d2897880f701ec47786b1122901ee0628949013a24c4041886101a601ea041c943010624a4044808d1b4a16dc48e89230ba6029a03dc8fb00f624240418819116e0364a1582790d6613aa069c0831252038443080d281c302240468da50b6e2474013892281a7250c04189290e0a0224046881901b20c6c74585d3122a512c48e885b126d0276041894300f60224046808b0c2624244a489290b66176c069886311f620c440d80d9063609e470d823d079e02748b688c88107020c07540c5a6de250a041c08312060f14637807b121203844a4803b1262250c391891d035223249a489428107038403d839f1292012447a93df102e454404180f3123a046446480f711f6519c08380c51245041e101884d0a8654848a086310c96115432f893681ef434c4a140f3809223d4a4f808281c701244c340e180f62424071841b01c103ae02488f481c7038c48180d9103622e4b368923102a20ac1eb916d1192269c4a140e392620534070c9370d5a245206cc07b0112022c4818fab1211034e1ee8089011a16cc8b5960a8193253435889928187046422740bb82322d1a04ec38d202d020e79893de80f7448c4a14071927a021c045807b00e238d471b869f0cca38fa03dc93d00d2021c0458e470d3e075a038c0870cce19a4737869f03cd01a6046808723ce38e2028cddd21ce064c27282be809b1214273404187e232049a9403f8602058401f80410dc20f0487991b8808300fc1e0922d07e246e40b0814d1356467c43385350c4a14dc3808359077e180201fc161007e00544f9877506021b8436d8b210ad614f4360808304f6097a01fc30102c21d2c01f8045008201341db86e10db61afc0a0805121064c440ff88bb2a1a03b4571826506da08fc1bd8d9680a30edc180804d086a0144988894080a3014487f807b0b2a041c034405184ca07dc81c8ac8809b0fd466c404186021d443a68cd3258500fe0b092f70e961dd418086e1164203dc87f8daf0bf604d42ff4025876e0c041fb84a10675006e51a92391471002e2e38ad8800f4bec1fc82c50059000e16f80270036000c3e58007004200942cf88b102fe07740c08a5b0175001e010801b000605fc0138199231207740c0800701ca4a4c595400380360084013803f073a060c0bb8003294a001c072800b165616946fd400b80b2008401380e500162cacaf18405173226da01fc03f0007006c2b980030e121d4a01fcf830036013401080270aa6066404e94a5017600fc00394a5025a04940cc811500b2008401380030e120394032804115b6080c19787fb21ee01442788173082a069c2148939031e313c2cd967a80a3090c67f8cfb1a0e582c620403f8b4a313c0ba859f225e56441354025888252aa00dcf4900b2008401385531efe3f44028801b0b3e0094061401b80423dfc4c58fd10aa6009c7a480510346016400187dd00361a0401294210b3a1bec845803f0f0602f40be80d32b6e145c351402586c21a0422085a50a2611ec02b8065004a0da466740258c2a2d9a00dc0211efe262c2a98027009a3d247e880510fba068c75e80250aee016499c80c902fa01c406c844108f61f5400d40d99d7a000c2ce94270df6422c202878301a6125c0b980f3048e075412682fe81a7101401c845281933dfc010898b0aa6009c0268f4900a21f7475e8025007e462427989852abe006c06483fe807f00847bf898b1fa2068c02c80270006154c0c8804b07fe11042ce86fb211600fc01c905a8187167c67585a080a33f4402c8f490c1a147c013836124462b340108f7f1316068cac885530aee4eac001805108f6015c02580650d461bfc84581d30f05014622386a2809b371c010802700a2594c21980c3009a20940698199013a169c3c140d3a95627542208a5b1479013602880c30866371c010804d295603262208a5b0f0501360138051025a030cb298dc7031e049402c9651017a10cc026808f0042))))) (q (q (q (ReplayFast.packedGroup 6 0x4bec16941278e1207cc2d7837b0af1047610f8bb50d6233b2012c0250bed04460128498821700947fb409f804a027a084c02514dd041e01287a281ef0094a9340f3804a0ea2075c0252391039e012849481c70094a8240e1804a14ba06cc0250f4d034e012839081a3009441e40cf804a1ea2064c0251065031601291e88167148c3b2860e816341a46019072815f150c2ef88bc814f2f7c22f8406813b0314750408f8d5a2cda046c75526de2d82045c23916c100be39e889d0ffa48c45804019873200fa00bc1190655004e00b801900261b5c01740898e9e10b474c404f8cf6091a017c5070a1603240179079208e013c0448e7305223f5c4668fa50092022c75d810102ee5a12044c69d0126039c496404f85061f6c8138287050a39cc7eb804f009207c2017c02f0d3e2852017c50b0a0e03243609059012a294a009c019002e004c283850b0a1e02bc27e82830bae0a246c7808d210a432c8298089005e1dcc73f808f1f6a108c648408f8a1e421404582911d8a3f7c08082228113143c842817b02ee3ed4762808b0ee639fa017d08501a600bc08481011eb644f4762402f81120d141b1835b06ca402c01786fd0d064a7a017c0950e060e1c31f86a1005e416481884b5236502262248095050657341ce815b1eb61c9c2c9913d1d8a283449d954e8033143c78d85071e22005c14186d701123bb200bc0130a023c54283850b0a02143c141907d21ba433c8628d890892005c2c9859b0032029c75f808f096a4164243835b013a57341468fac814f02546c48283020224ec7ec869f20560a14145904d0a4e39e2047c5011b12141c867850f21ba023c0678fac811f00cc05881692c850066280801720fa05840bd81771f5a3afc00c85011d7e141c867806d096a328c0458e790bde40a200cc0330162590a00bc50b0a02431428390cf0892362428790dd20fa01b43ef897f014e568433c867321424014271801702f605dc7d68ebf01164c3c73c40179b1226042968f53068a208434f902a80271404287801321ba004c20685070a16143c05984fd0506006486c90852196112404790590fbe44a42c980d11d8a005c5138e7f0116034e0698fb4802f112482c91290fbe164c0688ec5012a363c50a81fd01b2005c08589ac81b3164c8948d8f03fa00b406c8677110a093c1138fb520a6103c85340d99fbe198c036900b03c64a9c8e7878b03da3ed407887eb04c1034604a8d8f05060404506893b1cfe3f7c1489053012f093c41d408f8a16143c8659085081a02bc0598283096a134485d803700e61e2c8e7808f020205dc5068e7f04463f7c14890530092093c80588e3068a3292047c50f210a10341418ec5011e289c73f808b1f6a03c40bd92a2811f143c05784b50a16432c26890bb006e01cc3c9887f21c601b47ef8653011a414c14286950d3240c4331807924c502362878507011a436200cc0130a1e3c6a009c5070506025c00980191dda3c44044c69f1dd20a1c1428e1d144e3b7200cc013012e141c00c828320f21a7caed8a271f91006600980970a0e13f400c90470112409c04982d511aa03c40738fa51ce6103c045909b0fe63aea044cd87081a0a1c1428e731fae023c073826f2136103c7d2817b23c900662858507019202bc0598283012a034482880d901ce565c4208a2704de40fc00c869f1f86569c263900f05ce07943c580e101123f9a06cc0d1081a392c34f80d91f79038690c91cf04e20f4479640d9887e3a9c069808b1ee9034e078928e81a3142c28380c9052a1a6c14184490d3e103405784fd0b4a034c14280d11f7a03640708e5f081e38ac07881d881c30d7c449839c81b310340b0817b02ee0dcc715878b081e397c16d824b242238ea068c0950506039c4208a2704de005c6b295a701a25372069c0951ad23914073884104de005c41c80d182f602740ab931f02b103268609043019239a4143869f204503261418841009e1a7c7e982852045004e04b85070a16140427e8f1500264314206929f219e25fc2cd907d209a36240688fad081e428416d87f306be100c75f839f03da1e2c3e1877f1ea60ecc06440d19b12033e04e80c98d361c0a04ec35b0216055a009d07d209a43146c486790ce6027405390a1081e3eb40bd8012814f0d7c0af8488813b19cc6c4840d0b26121c1ad85e71f5a103c85082db0d9a102204bc5010dae141c867808d89fa0faa045c09703d902261b1925c810f411403c81f8810b09e40938f2281071af41d8407b866e04d42b98659042a0534029813102061c2421f93832c7255dc03d846f0cb2087c12c82550496154432487af0e12020c993839d03ba08dc89b8cdb001a01e42e5857b1a1a182cb0340838f5e1c244a884b70e6e08dc006407b88de1c2439883b5073a106410f892f00e30034ad940518bc61ad47dc402580f6009444e805100d301e43a0405191f6009444e90f100f5009607580d9004a01a4710807100a101a63fe820328ce0324a36807b00f2021c73e405192b21ac44fa402580d20f14637807b057a1ff4034802500f6020c206873900060f1442e83290dd6021435689ed13de01441d789f0810b022404685b51421020e140820306520c1c20d944a80d301a448a40718d5e23ba034c6ad00d21ac44774069819e080c3fe8069009201c4a3388fa80e3217440a8025010a) (ReplayFast.packedGroup 6 0xfcc13c837f07f600a4906407f809201fc1e2803b00f20fcc13c83cf05ee278c05e81df0d6643f40d9407f802600ec0328069063603fc198807f0e061504133833e80ff1bf4093405980261ce403280030aa61cd41d385af00a615e201dd50100ca01cc072811d188205bc02c803b0b8501ce1a280e500e62c6201dc6bd00760ebc150829d04fa077a039c23900e501de0248c1480e70d140728b6f0e2a0f7403b80730e7a43f49d98e5d1136229c28781af100e20c420882bb00eb036c0404073868a1ce404382dd00ea01fc11686db0d661aec8b3820300e60eb40914075868a039403a4087810e554a040c0810d71021e721882c8103209c43580cf01b201841a64077868a0f7438a80e50e7201dc348812300922b6c03f822d0cce4d6c8b382dd04060eb203fc3dd29da1e1c975407781ca1c5439e889d0ffa05d403ac04915b501ce71080e5064900f606d8033835e0312009c01302d100ae0b880170f79004e6b9801300561c1c3828d6502ca3632009c259002500ae6b98013005606f40c280331b1a1c2408e801300da1c1c3858079025234845568c1518be04640b887c125d500ce6c68d730d6643ec009802b030a1c1c38287090e1601e474c8033007a594c0c7403d881a025c6b58d55057222aa019c01304b23592015c709023a1acc385802b0bae00f403b8fb900ea00cc039407780e600ac6b98013012e4c4403c807f0f92020404440738056175c384811d0d661c1c6c687890d760ef2025c2b7013500f66b9803d1ab100ae6b9802b007a35646c68d73007a1c2400987070e0a1c2c043817d27dd00f600987090e16060c09a402b807a1c2408e80130e9a1c1c37786f3024601cc6c580771afe012c10d847d227200ac2ce833502bd01de38487071b1214245a3846116c501ce00980ed2b2900f63a6862880670204009c03d0066004c04b874d0dc24a547cf851500e61b6a01ec033012e1d3437986e10db614ec03b93c7007901de04b8033252a1b6c00992232c9a1bbc0598e2f006601dc0c340b3802600cc0c38537012e02cc36d40778a6e575400940738eca0b6c46e40339aa21c1c384803308ee35fa019c1770245004e00981231aa205e40c8801381ce004c25a8d731aa2017404b87070e121c2c6c58d6b1aee361406b82b90376142c064878b09be36349588077067201cc083811102c2359c01985871abe34a44428d5682d3025c36d40e79b1a039c0c34013830e004c6c680e7812e1b6c16d931114a5004e6bb818709a235fc6c680971ad6354401b81870026362c0dd86ef0ed61bcc2d080970db614dc25a874d0e0e1c2438580d70572070c07382830a0e1aec0b4897f1ac6171432982248027025c0c386db09a214dc29d8d731aa206540098d6d1b0236446bc80d70572207c3c987f905d2225c2068d6102f607820cac35f0dea09ba009c1871aa235cc29d8537012e1b6c0ca80130bc23572009c1871aa2025c09e84b50376066c01b8d6b01ae0ae4489801301cd066e2688d7e832b13446bf80971ad63634988881f04de1e4c4d08d76830f025c37041799afe05de2638d8c812f061c09187070e1206546c6809708ee05e40cd81771a99066e26384c31a9d025e6c28187012e1f7c50389ea832b061c091819b098212ec0ca8d828337066c6a9825b1ae9066e0c38123097235fc0cac18703231c1c3848476830f42dc0c3418f810e35620c3c91f017a0dba0b2c65116d9025e0b286ef012e059438386ef0e1235d41ea883b024609446a584c708ee35ba0b2c16502f3096c6b9416582f242dc0b282ef14a505960bc86d71b1a048c383870902ca11dc0c341658e0e1c143848164830f048c3788d4d098235ec82c86a282f30c0c36c86f120ea00f20bbc4c91af9027e3878069113643dc44e87fd00f248c49c794250962027c1038204824711e43c1411d82461cbc08e80e502ee01240958ada82ef047439780e50e1a1cfc44e87fd025605d6032945515e1047608e87230e5e3114356812b18b9047639181750dee33b43568d1f023a19720bac17702ea0c2437b81790cb6197422a8203203645020bcc1790e463ffa0bcc72316d905de396872319ee04ac69641758e4601240ba812b182505d602487230bea552a0b4c4e90b99057686b90e10b5a3d620adc5d3085e43520acd2312892308a06fd1a501bd05069b78141029a1d0c0ac95152baa1ee20a0c14103de40820a0c6e10fda455c37b865b22061d2c9b786db2042096410191230e864dec02485250d6605340a0815d022a5a140818135083e581c153832f100621d428c815b0c3d05760a091570dee0b2437087ed0cb6440c9b786db25f640843a582590e864dec8c0814d02d23f440ae8a932c0d05a68ab86f705921b8432d84550e964dbc36d92fb204209643a1937b23021acc0a6815d078d057e2dd851903362d620a0c15f22ae1bdc16486db25f61d2c81082590e864dec8c086e1147a05040aec8bb02ba4e5a0a0c15f0dc21fb48ab86f70cb6440c2ae959726de40843a5825922461d0c9bd918100921ce40a6864912ca5a140818135083e0a7c0a0415fa2ae1bdc16492fb128101c6202807082b725dc086897082b3030430741578812231a050c0a10f7105562d58ad882a70d54157414183ba2c9451e8c251b863edc3ca852a825b19740a6825706e20f82095c6bd2c66)) (q (ReplayFast.packedGroup 6 0x2c60458e21040602c40728069113a212c3fe800d021e11549e7410f9b5e022a072cb330d622af2058cab50d622ba204fc0511691022644e87fd0111022e02887e8801b01240288adb0902022c31c962125f601a444d90f701ca1c3c0248065042e196c0068455063613dc3a280b106cd022e0128049029a2b6403282170c72588497d80e50e1e047439c8daf08e611ac22a84f70e8a45dc04f889d11360d9c017884b21ee1d1c1ea856f0ad200342b081150dd6067cafc843b011604f42f883cf25a5039608e804915c101560288054818b01440978c5e810b0a74032407f85d6048a006d5b3001a0f3c74e96250eb501463568051039601fc04280c5078a039401383af021e32c46538ca913ba0fca087c505018b012457e80c515a5021603f804900ce2f5c08780c518cd01fe0428afd00fe1034087c649007501fe03f8b40810b0214062c0e500ca27fc034408580922b4a03fc40d0252014432487390396000c91f889b114e43dc4188085271e175c03f80c500922b64b368be6818b56d40de89c680ff48fc185807f2ae102160428afc810f036c0624085881a04a402886490e72072c00180e507e60f3c16090fd0d660b8c5e78085005e501ca92408586364d1c042949d00c901460728049010e0144034889d00ca080c3fe810f0d5a2f94918813b18f1043e08e85c8810f0144032811d0d5a043c0438bf2821f01a444e812700ca080c03c853900a21ab4587889b21ee2054043813b17aa043c08886570a6e029a09dc1cb078a0c6c1f983cf07f605244339470810f01e4034889d04061ab48dd8bbd08aa11840438a3e80a3049c3568b0f0d5a04745a0870f00ca080c03c8069113a06c435681cb114e20c445288750ffa04ec56983292376244459c830f061a119422d83f3028e04fc1e78b3d23220524209805105760704075413b95a601a444e87fd24622bf2093c5630395044603488a710624924a3584b0820f171401740e7883e00ba062c2bb0189013644d915321ee227442e94cd0bd201341639148809b15240fd9185009a4392059c34507b62bfa045c321077602cc0cf875101161cda06ec45d0245036613c8234819f36b42d68df281971ab454b40c98d5a2ff2009c013058502ce00983a28163004c1f640ad80263a2a050c7c716050236390835280e30f9c1e5406f9ec23c842d68f5c80bb048c9498199226602c202bc01302a2166c18a4025811a18e497d80711c4202b402b8fef27763c4c50386c1043e577c0598ec9004a1b841e088bb29c610740504025811a18e47108071015a015c024873902464eec5038f130d66243410f8fef01664d1476486bf06ae11541ce81610c42048c046814d00e20474600873f1146210c710946d0a4a14fc06580a1004a1a4422240258f12133c265805d18fe01bc3c590fd0376142c06480250b2d02ce3608639024604b452d86d714d902b66d7808c814301c408e808d1c42080c02480b280e30234240808d025602b47108071002602340568739019e496c09592fb1c4236bc04d86390b62529cafb871d2bea1ebc0a6812306421c0c39b80a1073a04b452d40a1927205447e8859f159a0282067c01325f6388404d86392bee1c74afa94a70f5e04ac0a6918902e610240068f132b661b5c190812d0e0629b439b839d02a229c2056c08d1f16467c28b830102560534ad680b7015a2b8c21b91aa815b02340a6812b1f16467c28b8fe11c42080c02480ad019e02ce0598ae0819f467c2928f8b0d660c0420e87891416538c00693530bae00bc3a883e28167512451440ad825610340a69194813f502c6e684e510923c4c87b8a9c813718e450386bb0492574a046c0e5011a02660398af0812f15542e88065014602b2047c0e515e1023604680e500ca080ca248af0811b0e3c072837506020e3c03380e5182a048c1e487751822466444e889b114a212c87b8875011a2b641bb802f2caa2fdc5f6845d0a5215bc0de95332659023600983c901ba00bc072837917da3cd45fb408b880204ea044d231061601fa043cc2b02450206230812280ff229c418889d102a56d492494871d5100be017808f16b900be0a6804915ae01fc8c0807f011a0204017807f16c22d6c5768a4506120f744ca874316a1020e06d80c481034dec03f402f805e2c5203fc02f162a2d6c5af8083005e02240408087160200ec18d808b012e01fc5a28ac1177a09e41f98f23148a08f44238f04812f00bc01d8b61010e01a444d90f716ba1abc5a88ac1088648ca045c02f00762d840438069113643dc5ae86af1582009c1f9909d16a102060418b01025618e4044802f00ca080c59b86b128922b040408aec8113012456b408380922b5c044820316be48c440288a7073e01a4043808325ce2d82044cb5f1c42021c4928b5d01121abc08e809f16c102260438069113643dc5ae86af1582009c5a8966d011501fe3578b5c805f025c03f89db01122d7c0338b610e1e01e415e802e812f025c024807f180a1abc2b18b7c812f011403f4017802e21c2044d18100ff448c5af807f010f03945ae407f80fe448c2408bc080ff01fc0328203090251245c5407f8092448c60480e5180a01242408b7d0d622fa200cc0490031016601d807f0dee01640248065040601a444d90f7113a21743fe808101fe0cc419f80990dd615242154081878a) (q (ReplayFast.packedGroup 6 0x37c03985770262040c57b80e6816b448c3a1800f016202d2065c5df07ba163a05ac14104721494024937b149202d45ec8c1515b22ff41ee8392816b02d45aa40198e86050411c800f068a02c4292804926f643fc00c80cb01ae036454b8aad172628d453d8aa10612177c23f951f26ba08b44f040d9847203645ec8c1515b22ff41ee94bd00fa050c43288b481b31c7c11c8309016a2c4c6938d2f07ba0714066866721d102d611c8b6f16c6050c18480b507ba2c6206bcb571a8a34fc6088aa9198e177c18481431f09032e0028b5704722dcc5b285df1312187443790f727c62c6a007d1812246003a00cc3991641003e0a08af10162003c9bd80190e8608e4881852503ba1ab461d8c47185a29940e2810d0cca3e7200cc141187e314a007c0b12302315411c8c610e862d5c2ef852526f629ac00c8c35001e21bc43c90f71062522c45794f6818b045405cc04100e615da058c53701624dec05893d70092174c0a683be8163053400ec01d000a000a051c51100b5028625a8466813f12d4167409d899a048a04cc4bd0245025e25d8122811f12fc091408b898a048a044c4c90245021e2608122810b130c091407f898e048a03ec48b024501e62d4860c805f172c0174077833e00ba039c5d1005d01c60368bfa809f0b64027403f809200fa034c11d1a41012e02f810a805300a412d874a80534dec87f857f23020124292823922ae1d2c89181b7294a1be437d825904a613549fe804712ca04c42ba90d50bca14cc014810309de1d4402583cf077200e2025c57f0472182c0af904f00e201a48618fd5200242ac73584f5009501c65b2839316e501a6034866908624382034d0070b0e3b92033c1b50245019626c826b024501762e7812280b3032c5424055a3e601fa028c0a115b1013623b8eb4808b120401dc0030d5a004a001c00316d900960018a4c8047000c09b401d80062dc200ac003039d004e0018b3e801b000c56440058d1e048a001c065003a00140098069113643dc0a680790092000c2748015001a028c5028023012e15ac01783af00ba0f3412a803b0db61acc02a94cd01fd008e002819d0025007600280490006053400685d3166208ac0118322802700540a68073001a0144012899f06450016001801500a20014039823300f2001418b8044800b003400e9091003a000c00280691136454c44e87fd002a04ac03c8203001a11bc32c812300260ca4183804d03ba4c8449f8fd11f6600bc0e68971131256243588b34809b000c478800d08de001432c820300d222743fe801306520c1c03c8389264224fcaae800328da007493f8161061e0cbc09195f7068a085cafa80150ace1ebc38e814f01f63bdc0268f870d024624279850300fa296a026d37d1121004e0068659003a000ca36800500d2229443a95f7025601e41a282172bea159c0248ad925f6217c38e801301ea013402c81610712053c93f8ef702422b843d583670f6222447b74059802a0124002807903ba02e47d9404d80f23b0a00ec00d2bee085cafa92fb020a36bc49c8573000a01e400687390aee15d403d9082800b003477d80248007007400a800d0e72019410f80030426014417b9491009a00141a38551044a182c04c8389210d013600e949105ee013400a800d0e72019410f800300e6014403c855117320312002c01d292200540ee805100ca087c5fa82f7096a01cc1418f871eee092c12c8f6d1b8a0adc5bc80d7000901361e2827905ee08d200ec5f5001a019410f804d04020144032821f001a0094034889d0ffa087410982030092041400e85d300b204cc08a832f15b50076006802500d200540288065043e013401788a510ea22743fe81230e72000c1018049044a0554a5b801d1a0d016600683af010a056c354404d815a00540068065043e00942e985d100b10116028801517ea303a020c555005d00760128069024601440268cf4802b007400a83c1001a276c0128c6f0139007600a89db004a021c00a83010782036400e8301002a010403280490156019ca5f804480cf012400a89db004a0194180822b00462502022c00d002a276c012801d00ce1ce4032949d08e23dfc168878901fd007600a800d13b60094032830100ce01244f294910ba652340ed8b310262062a00ac08b005e011402480770112005400e8067001a019427481db293a3f4407c8070811700741a4801d00a20114562808b008b011403b408b809201dc1c1803f060216a400a8069113643dc033800d00a2022c17d82250c1640dc14a8e588117014455083771559022600e88f0802b005403bc00d004a3bec03b40878eea2c9a03bc73900a2007403b82210b3101de028801d0ae2019c07f830107ca26e200ec00d003a019410180510902012403380250042105c1bc873f113a59543fe9631044a0564b238ae0803b0af400e82f3008a01a444e87fd001a009c033804900a20554044923117fa021c03b4089803a0114006802700ce01446468c9b010f50ec1e7896c803b00340138049003900360068481011500360438051149200345de809e810f022c24080b10116003402880e5011e01a449a8b19010e0224087408f80e6023a087c3cf07e62c12072c11d00a22dba058c397076e022a043c0790e1e022c1418149058239748c8850f035e021a045c08b0162388410194490019) (ReplayFast.packedGroup 6 0x18e0d58082807b1e1c40588b9105a1d74209803d0821007e319830907ba1c5c00f834f08fe06bc406880b10fa20b4338841100c6020a018cff9214a3f3481e8031212902d605a802701d303fc2bb40b588d2001c043812d016a12cc88184590bba44aa05ac12d025603a405a4045ad0e011209cc253008904de0c280448267096c0224131849e0112097c259008904b60c080448257011407884691df6060499a8537010903c6003808702fe0174022818101e202d203cc649008a01e40f440f384620aec13640338c6604ac103820d01b603cc10583090e3600cc030806312de203443e86510ce100ce06d8033025503ce0d783090e36143c2f1942b116622d43fe888f1016458c7a6816301e61f44b33412b8c660f74184871b2a3e4f8c23f85f3117a260c103820b041a22cc11881ab01b61ff48b1923b01e6284a080c10116a5028e31980cf014603342a1888f28e5031e5f38bf31792032c0634111804e001ca1c41078fbe4714083408fa14237bc0479094816702cc0888c468253176428641278a3e049601380070966490c2ab8574808f011c24f40b3808e02ca08fc047023d048e02389888243011ca3c411d808e2e4a089c0470271044602383da821f011c5fa406b808e1a02006c06b001900e60238038821b011c5cc410b808e2982082c04712e10406023897681ff4f5c00640fb808e422a07cd415001903d68ab800c81cb1ca400640df8e4e003206cc7250019035e0238cc0819f011c58940cd808e2c42063c04717ad03060238caa817f011c56740bb808e2c6205bc047080902d602381d88163011c53b40a7808e29ea051c04714f1027e0238a7e8137011c53e4099808e30d204ac0471739024e0238a508117011c5cd4089801a1d0c05240878fda0032018c2b70cd200c41594085808e077200cc0bd018e145400c4081801a01cc020857508d2001c3f685eb12fe007203fc027000e55741f44025804a003203dc113001901e61c5800c80e31d0c006406fa3020032027c04f0db5015e04092dc80ab029c22b405381762b62018c7e3013d0066479801c802b005400c805300aa01fc0188db080ab42b42d68f4480a7022404280ce8033006404480851bed0066705807f2169005600c85bf01160052023d123001900ae08c802a805300a454c8aa6805317a4014403fa11e425404b8dee805f009c4b095130aed00a62ed8a94804f00343a58007004e1b84014825b005d00a600680270dc21d2c12d8056804f00348ab80530282448c2e9805b03ba001c039936f01de1ca437d8751005215cc87f8003091a009c320939714a900a600680490a4a014c02d91570e4a1bdc3a5936f00e6174c0039123036e10f401f821500aa028c12d804700521b6c0988b57020600340a081dd0ea21aa4acd87ff079e2bbc077806f00e2349c5dc820b15b101c606f80fe80a700348ab86f900a61d2a013c00d26de448c20280271302057202dd37b0019015e00691570e4a001c16586d880a7014c00691230ba60e6c0ee838b0ae601cc8ab936f0dee4fac87f848d00060bdcaf1840505fd014e00680070aea0124022839b087a00fc8ab872500aa371c17e40458e96003201fc00d04b2455c392805480770504006402f801a455c392805c804f32cc53090a4804b05042a54023812200ba00ec041003900862a187190ef90036022800c803f0c2438d80cc800f001c3a1803a802b3d5486f85ad21a1001e0108f7f08ea57dc11c80211e9200543a180271e8601cc01180250cb2001c39886c500f200540108f492bee3d0c03980250aa61d4411c80270b42167402b8093016e02fc47e95ad0602055a003c0211e8600547a495f708ea01cc01387430046009432c812d0622001c0c4818d0b3e126c21386e0800f00540108f492bee11d47a18073004e1d0c01180250cb21d440a8803f00b64bec00f80072b6500feafb80c10e39009611c93b70cba0c4431e8395284207d403c4023804600947104023873a008a012c659025a009403995f704723e2c8cf851700065104051807900e2059cae6801880431d0c2a980211c42014c012814d0aea01ec01f802383ba008c7c140538042109423681251c421204478871c8043005401387510ae60084029865f09f21bfc37b863d0c6e021c47e893913f616e2043c027104a577418c4053804204042b98751004e014c32d86ff1ee6237a010c01506d615cc32d40159df61d0c0108014806337fc2d68e0a804f4604013800c805f0254017401f805a09fc66886a90a3a016a00cce13095236d2009c0131f363ebc0438dbe8027004c04780991b89004e6dd80891f41000e00187ed001d000e00184750025000e00c800f003e000c007801901364eda00fc64913163af44448a06803b01cc083401988de004e00a9287001d00360068012801f003c00c800f0026003c00e8481001b1ac4006401988de00ea007c0b1001e4f5c05a80d70032007c01880cb02824dec65d4031a2461ab4587401f84724654024937b15b22a1c18483dd132245740398809054615da00cc0b5047202c4680912304722c7c9bd80192246135c0a08239001e02c429295b101fe08e44b881dd05060bdc6e0801f1c563dd401883d91f81035e05a801908e24f5c3a18239001e02c45ab80d70d5a33e206bc74316a61d0c8918b1307ba1494024937b12ee)))) (q (q (ReplayFast.packedGroup 6 0x4d401d80d921723ad49968005281d005601d823900e2004c57080bf00b628d456c806f002a071c5fe83dd0d5e2dec2fe93ea802b000405f805b146a2b6403780cb17a22f2c14b86af0d664cec5bb401380e201ea006c001169d002e1ee91630ff61ff487b8807105650ac9f18f4d0822104c004850f057606e403a400780020152001ca410003021c000805b000601242e98024800700042e9800d1ea1000600380030002007c076853e800f000c00080bd026656b2001c001026600cc370400180b6000403f8015000e006411c80ef001a2604005801b0026000c7db8cb3005100560038019047203bc000801d13d61f7caae8014803b016c0038019047203bc000800d0016006c009848d00063edc7d485ad1e4d006e0038019047203bc01d80010202048c087812900fa0014866400b847200ec0008019001a001c005806702460014087400181fe001c013857508d2000427095810db10006299801b000203d437d80e5047203ec1e1805b0002009c05680f501ca03fc2bb8efb042a02ac9c1891f009e098200dc02701fe28642ba84690aee040c048802d01ea006424686f7000209fc354401981fe0004003807300460064073801d00ee25fc00d84df08e2138410783848037006400e807301fe03a42ba803b29590066003801b0032017400380a48037001c11c860e801b03fc0138575007a15da000c2390001002e0778067020204a486690bd012e384a000c06f00b6000400586130109002e006802b000e00340008613001603bc05c91f91df602dc02d801b005e029c35680b0805f009c02080310ae9006e00080b7003607147c6401b8002002c003861301de02e4017805b022a28e4024801b0ff61ff487b882b2cda0414209402f801a001c0008613001603bc05c91f9010e049c77d80b7019e044c5ab802f00b60162017c8ad038a04e47c78f890cd23d92005c00d000202dc003800b02c200bc01c8615006622b201cc02b0019002e00080b70016011430a4033804e135c028400d800e03d406c800d00ba007e09986e0801b03d406c807f004e1be42ba80b7000e000c852811f2191000601c80008017016c0854001816e001c005804b001a021c5ab801f0076000200fc5d3008e188c07880b90afa35242468d372136428c2d68f40801b00ec043805f000e012c00580b716ae27ac000800d007e007a000c049019e2c0c6258d2b15b215b46939529000213ec8e58e8301e600ca02fc0070016589c01d8d270d5e4fac5dc404b800e002c77d804b00be589c679405f804e02d4028c0ff0ae9002e005804b816e011601380f50df215d401fc0032149007e022803e8017002c00f8047810e174c3138127001a019401ec0b501e1007e00580b7010e001c088801f016a01fc1e9808f2a2a04dc251401f804e021c0038575008201ac077812507a5002eb1385c12c4e02dc193800b003e2da42f490a2803f589c07380b90326045400f400b800e03bc2eb832716d21c643ae88b30ffa03140054031915a04bc099813909a600c2015cefb01661ab4086401f8c2a014200bc1c50055003e0e280170c31002600086b300f201bc99d803b046500060248009000202fa004c0710eaa00241ee83450cc61acc36d84dd026204840a94009800201241a287550d66016c51a80710076236c56c80cb0192031a000c009001e19bc33380010c660c241a287170cc6007c3ab834b007a223c42a8591008500f60258541000e033c040854900e6041c04a8f0a803f00241848717003e2024459835100e2033c01e85830eb900f60048001003e22cc38b830900e2033c319917f0ff6458c19481150caa45bc2f488350172033200fc00100121c5c1848633111e1ff48b181150096001c06785490171002600780610012000431983090d6a1adc38b83dd007a3d3409e813b00c6175c415888f0a82160c04180df0b41003e004800106121ad435b800f228606b400f400f8012000431983090d66003c02f83cf07ca1ab402384ff0115020606785490a86033405c808123f243242c28f1880bf0d1438b834f10122034447887d0a8219c4241805f019e16142a48543019a3c6404ad1f90171017e07c85d708fd012e06685430085003e00080090c660c2438b86630d66012c066802701ea1be42ba800f0db1012e03880cf0a86223c404808d2676016c04940098d5e000601d800900021ac4060404380e2033a004c03b00020c2438b805f0cd608bc0048f4d0086454443b946722c6082404a935d013a160c0dc80fd2b8e012c3d985470f3102769ae85832a462d540038b48812b000402f804322a25302021c7170d6e1ad400080610cd608bc0048f4d0cde199c1ee8309105a22d4209841127c606bc17080e30212449c41b86b105260a5419488010ff6210c3be858301fa0344b15888b22da038407b809d0a8a153c050804301d500261ee800880bf0f7418491430013202440587fd105a520a000c6b3000200ec99d809480030c2435b871707ba04ac02f8001001202a44b786091016084441687d714261042095c6b3025a04ac06f83dd06121ad435b8717007a450c7a6866b027a04ec2eb80631056223c2a085a080c7104c0318410825b0c2435a86b70e2e1acc096413b9306018c9ae412d80760f7402d933b14ae255401e915c825700ec99d8bba81071abc359933b157d) (ReplayFast.packedGroup 4 0x37404382aa800f00040668003000a021c02d806f013602640e480428007004402d8005000e000c000800c800f00540038011000a002401d805b1975002608c830900ad001e00a801100b6001400380030002006403886330e3e0c2411c805b0012027c051802129221feca348092801300642a186330e3e00242a183090472016c41a84631519002600495352aa10066038805b0d5a2a12003c00100e20054008823900b6001400c8119003a033c00395231006213c009937f026a0414042864f1d29006600080050022003611c80cd000e003200ac001002208e401d806f00b6001400a80710036007c00e8018803f34bc00380ce803b046438f83090a86050c4ab87bd101221540b6816b22ba02342c5858d01aa124c0699213032e00d401b92db0659006e000871f06122a3c55680a711ca047454b8009299250ac13680f30a8622cc45a88b9045e54d43fe880b10ae20c431a866d22c6051420985890236045c06d85ed01d5005600a8001000a004411c803b00b62ab40538009285622cc3fe8c0a802b0004008803b000a005400cc0cd000e01a200ac005002208e401d8015003201c469740198076001400880070175005638f83090a86050c03e895702950046037803b03d1001e0048010800b000402d8015007611dc00380f50002)) (q (ReplayFast.packedGroup 3 0xec0248003010e316a007c00d00220064061800e8023021c00a803b00b62aa2006c00d001f0124002400d864e000c0438010801701b4043801d002a0084006807116ae00440078049000300ec06b8d3f000a0004005400f8bbe0124002800f000d003601d8015004201c400f805b01362aa4006801b0a61008600a823916e5007e02d8aa2803b002404385370112148200dc07906120f7438d86ad150a177c9e680af0c9a547a005c00b00f100660248006802b01240014009809200ec00440018002014a008c001169500360008a9080130024001808715f500260008b490012000402d8135265a0132004c0010006) (q (ReplayFast.packedGroup 1 0x7a001c239002a000c02d8049000e021c55740038006012400340038032012400280710006003402d801a800f002c0038005002e0032001c06f001e) (ReplayFast.packedGroup 0 0x10e005402480090026000c11c8b730002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33018 : (runProg 6 (evenMask 217) (s33018,get4 s33018 0) p33018).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3989 := (m.poolC true [11, 26] [2] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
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
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h14 h28 h30 h44 h46 h54 h64 h78 h79 h84 h102 h108 h116 h117 h120 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s33018 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3568,Z7615,(R u1 Z3 1)⟩,⟨Z859,Z4582,Z859,Z859⟩,⟨Z1597,Z5389,Z1597,Z1597⟩,⟨Z2438,(R (R Z6870 u44 44) u108 108),Z2438,Z2438⟩⟩,⟨⟨(R u84 Z187 84),Z3800,(R (R (R Z7763 u28 28) u44 44) u108 108),(R u84 Z187 84)⟩,⟨Z1070,Z4839,Z1070,Z1070⟩,⟨(R Z1764 u102 102),(R Z5536 u102 102),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R Z2660 u116 116),(R Z7036 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4066 u14 14) u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u120 (R u84 Z1226 84) 120),(R (R Z4971 u14 14) u78 78),(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R u7 Z1986 7),(R Z5737 u102 102),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2963 121),(R Z7263 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z584,Z4306,Z584,Z584⟩,⟨Z1423,Z5206,Z1423,Z1423⟩,⟨Z2200,Z6618,Z2200,Z2200⟩,⟨Z3333,(R Z7448 u28 28),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3609,Z7667,(R u65 Z28 65)⟩,⟨(R u84 Z904 84),Z4670,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1640,Z5424,Z1640,Z1640⟩,⟨Z2482,Z6926,Z2482,Z2482⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z3861,(R (R Z7787 u44 44) u108 108),(R (R Z295 u78 78) u102 102)⟩,⟨Z1113,Z4883,Z1113,Z1113⟩,⟨Z1796,(R Z5587 u102 102),Z1796,Z1796⟩,⟨(R u117 Z2764 117),Z7112,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z464,(R (R Z4086 u14 14) u78 78),Z464,Z464⟩,⟨(R u121 Z1279 121),(R (R (R Z4991 u14 14) u78 78) u102 102),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u71 Z2022 71),Z5778,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3034 57),Z7293,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4350,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1461,Z5245,Z1461,Z1461⟩,⟨(R Z2238 u108 108),(R Z6754 u28 28),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3384,(R Z7472 u116 116),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3649,Z7712,(R u1 Z45 1)⟩,⟨(R u84 Z948 84),(R (R Z4741 u14 14) u78 78),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u65 Z1689 65),(R Z5458 u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2547 121),Z6975,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z326 71),Z3967,(R (R Z7819 u44 44) u108 108),(R u71 Z326 71)⟩,⟨(R u7 Z1145 7),(R (R Z4929 u14 14) u78 78),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1828,Z5633,Z1828,Z1828⟩,⟨(R u120 (R u117 Z2855 117) 120),(R (R Z7167 u44 44) u108 108),(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩⟩,⟨⟨Z499,(R (R Z4114 u14 14) u78 78),Z499,Z499⟩,⟨Z1339,(R (R (R Z5011 u14 14) u78 78) u102 102),Z1339,Z1339⟩,⟨Z2083,Z5842,Z2083,Z2083⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R Z7366 u44 44) u108 108),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z768,Z4419,Z768,Z768⟩,⟨(R u126 Z1530 126),Z5290,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2334,(R (R Z6789 u44 44) u108 108),Z2334,Z2334⟩,⟨Z3439,Z7516,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3739,(R Z7741 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R u84 Z1019 84) u116 116),Z4799,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1726,Z5502,Z1726,Z1726⟩,⟨(R (R Z2612 u116 116) u118 118),Z7006,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨(R u71 Z361 71),Z4018,(R (R (R Z7849 u44 44) u108 108) u116 116),(R u71 Z361 71)⟩,⟨Z1196,(R (R Z4951 u14 14) u78 78),Z1196,Z1196⟩,⟨(R (R Z1869 u108 108) u116 116),Z5685,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),Z7220,(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨Z546,Z4254,Z546,Z546⟩,⟨Z1374,(R (R Z5035 u14 14) u78 78),Z1374,Z1374⟩,⟨(R u121 Z2126 121),Z6338,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3255,Z7408,Z3255,Z3255⟩⟩,⟨⟨(R Z809 u79 79),Z4486,(R Z809 u79 79),(R Z809 u79 79)⟩,⟨Z1563,Z5357,Z1563,Z1563⟩,⟨Z2408,(R (R (R Z6844 u28 28) u44 44) u108 108),Z2408,Z2408⟩,⟨Z3505,Z7572,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3574,(R (R (R Z7628 u44 44) u108 108) u116 116),(R u1 Z10 1)⟩,⟨Z881,Z4598,Z881,Z881⟩,⟨(R Z1604 u79 79),Z5395,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R Z2449 u79 79),(R (R Z6874 u44 44) u108 108),(R Z2449 u79 79),(R Z2449 u79 79)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3825,Z7769,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u54 Z1080 54),(R Z4853 u102 102),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z1771,Z5544,Z1771,Z1771⟩,⟨(R Z2664 u116 116),(R Z7051 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4071 u14 14) u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1239 57),(R (R Z4977 u14 14) u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u7 Z1993 7),(R Z5746 u102 102),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7275,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z594 u108 108),Z4314,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u84 Z1428 84),(R Z5211 u102 102),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2210 u44 44),(R (R Z6674 u44 44) u108 108),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3341,Z7454,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3614,(R Z7676 u116 116),(R u65 Z32 65)⟩,⟨Z909,Z4689,Z909,Z909⟩,⟨(R Z1654 u128 128),Z5430,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R (R Z2503 u108 108) u128 128),Z6940,(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩⟩,⟨⟨(R u7 Z303 7),Z3866,(R (R Z7799 u44 44) u108 108),(R u7 Z303 7)⟩,⟨(R Z1124 u118 118),Z4889,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1808,(R Z5601 u102 102),Z1808,Z1808⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z7128 u28 28),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨Z480,(R (R Z4091 u14 14) u78 78),Z480,Z480⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z4995 u14 14) u78 78),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2041,Z5800,Z2041,Z2041⟩,⟨(R u121 Z3048 121),Z7314,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z707 7),Z4370,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5258 u102 102),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2295,(R Z6762 u116 116),Z2295,Z2295⟩,⟨Z3390,(R Z7477 u116 116),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3707,Z7720,(R u65 Z64 65)⟩,⟨(R u84 Z997 84),(R (R Z4745 u14 14) u78 78),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u65 Z1698 65),Z5467,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2560,Z6986,Z2560,Z2560⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R (R Z3975 u14 14) u78 78),(R (R (R Z7828 u44 44) u108 108) u116 116),(R (R u71 Z333 71) u79 79)⟩,⟨(R u71 Z1158 71),(R (R Z4935 u14 14) u78 78),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1837,Z5641,Z1837,Z1837⟩,⟨(R u120 Z2859 120),Z7181,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨Z515,(R (R Z4119 u14 14) u78 78),Z515,Z515⟩,⟨Z1355,(R (R Z5015 u14 14) u78 78),Z1355,Z1355⟩,⟨(R u57 Z2095 57),Z5868,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3121 u108 108) u116 116),Z7377,(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R Z779 u14 14),(R Z4428 u102 102),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u126 Z1541 126),(R Z5316 u102 102),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2345 u125 125),(R (R Z6802 u44 44) u108 108),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3446,(R (R (R Z7527 u28 28) u44 44) u108 108),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3754,(R (R Z7746 u28 28) u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1023,Z4807,Z1023,Z1023⟩,⟨Z1740,Z5512,Z1740,Z1740⟩,⟨Z2623,(R (R Z7018 u44 44) u108 108),Z2623,Z2623⟩⟩,⟨⟨(R u71 Z365 71),Z4030,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1207 u20 20) u56 56),(R (R (R Z4955 u14 14) u78 78) u102 102),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u117 Z1909 117),(R Z5711 u102 102),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u57 Z2946 57),(R (R Z7234 u44 44) u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z557,Z4260,Z557,Z557⟩,⟨Z1379,(R (R Z5041 u14 14) u78 78),Z1379,Z1379⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R Z6478 u44 44) u108 108),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R (R Z3259 u125 125) u128 128),(R (R Z7419 u44 44) u108 108),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u1 Z823 1),Z4510,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1577,(R Z5365 u102 102),Z1577,Z1577⟩,⟨Z2413,Z6849,Z2413,Z2413⟩,⟨Z3521,(R Z7586 u116 116),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3579,(R Z7641 u116 116),(R u1 Z18 1)⟩,⟨(R Z887 u20 20),Z4627,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5403,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2453 u79 79),(R (R Z6880 u44 44) u108 108),(R Z2453 u79 79),(R Z2453 u79 79)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3837,Z7776,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1088,Z4863,Z1088,Z1088⟩,⟨Z1779,Z5566,Z1779,Z1779⟩,⟨Z2674,Z7076,Z2674,Z2674⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4077 u14 14) u78 78) u102 102),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1248 57),(R (R Z4981 u14 14) u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u71 Z2007 71),Z5760,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3020 57),(R (R Z7279 u44 44) u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z598 u108 108),(R Z4326 u102 102),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1432,Z5221,Z1432,Z1432⟩,⟨Z2215,(R Z6702 u116 116),Z2215,Z2215⟩,⟨Z3355,Z7461,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3619,(R (R Z7684 u44 44) u108 108),(R u1 Z36 1)⟩,⟨Z935,Z4730,Z935,Z935⟩,⟨(R Z1658 u128 128),Z5436,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2507,(R (R Z6955 u44 44) u108 108),Z2507,Z2507⟩⟩,⟨⟨(R u7 Z315 7),Z3881,(R Z7806 u116 116),(R u7 Z315 7)⟩,⟨(R Z1128 u118 118),Z4903,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1816,(R Z5607 u102 102),Z1816,Z1816⟩,⟨(R u62 (R u54 Z2792 54) 62),Z7139,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4095 u14 14) u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1320,(R (R Z5001 u14 14) u78 78),Z1320,Z1320⟩,⟨Z2061,Z5810,Z2061,Z2061⟩,⟨(R u121 Z3058 121),Z7337,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z716 7),Z4392,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1484,(R Z5267 u102 102),Z1484,Z1484⟩,⟨(R (R Z2318 u46 46) u61 61),Z6774,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3422,(R (R Z7483 u44 44) u108 108),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3715,(R (R (R Z7728 u44 44) u108 108) u116 116),(R u65 Z68 65)⟩,⟨(R u84 Z1002 84),Z4771,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u65 Z1704 65),Z5480,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u54 Z2573 54),(R Z6993 u28 28),(R u54 Z2573 54),(R u54 Z2573 54)⟩⟩,⟨⟨(R u7 Z337 7),Z3990,(R Z7835 u116 116),(R u7 Z337 7)⟩,⟨(R u71 Z1167 71),(R (R Z4940 u14 14) u78 78),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1845,(R Z5654 u102 102),Z1845,Z1845⟩,⟨(R u117 Z2864 117),(R Z7192 u28 28),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z523,Z4206,Z523,Z523⟩,⟨(R Z1364 u28 28),(R (R Z5021 u14 14) u78 78),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u57 Z2102 57),(R (R Z6014 u44 44) u108 108),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 Z3209 126),(R Z7386 u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z801,Z4446,Z801,Z801⟩,⟨Z1554,Z5321,Z1554,Z1554⟩,⟨(R u126 Z2380 126),Z6823,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3471,Z7546,Z3471,Z3471⟩⟩⟩,⟨⟨⟨Z163,Z3759,(R Z7751 u28 28),Z163⟩,⟨(R Z1049 u53 53),(R Z4815 u102 102),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1753,Z5519,Z1753,Z1753⟩,⟨Z2637,Z7022,Z2637,Z2637⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4056 u14 14) u78 78),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u120 Z1217 120),(R (R Z4960 u14 14) u78 78),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z1925,(R Z5717 u102 102),Z1925,Z1925⟩,⟨(R u121 Z2951 121),(R Z7251 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4274,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1386,(R (R Z5049 u14 14) u78 78),Z1386,Z1386⟩,⟨Z2171,(R Z6546 u28 28),Z2171,Z2171⟩,⟨Z3317,(R (R Z7430 u44 44) u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z843 65),(R Z4527 u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1581,(R Z5371 u102 102),Z1581,Z1581⟩,⟨Z2426,Z6853,Z2426,Z2426⟩,⟨Z3545,(R (R (R Z7593 u28 28) u44 44) u108 108),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3595,(R (R Z7650 u28 28) u116 116),(R u65 Z22 65)⟩,⟨Z897,Z4654,Z897,Z897⟩,⟨Z1633,Z5411,Z1633,Z1633⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6902,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R Z269 u14 14),Z3854,Z7782,(R Z269 u14 14)⟩,⟨Z1103,Z4875,Z1103,Z1103⟩,⟨Z1790,Z5575,Z1790,Z1790⟩,⟨(R (R Z2692 u20 20) u56 56),Z7089,(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩⟩,⟨⟨Z456,(R (R Z4081 u14 14) u78 78),Z456,Z456⟩,⟨(R u121 Z1271 121),(R (R Z4985 u14 14) u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u71 Z2016 71),Z5768,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3030 57),(R (R (R Z7288 u44 44) u108 108) u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z620 u14 14),Z4341,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u84 Z1438 84),Z5234,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2234,Z6742,Z2234,Z2234⟩,⟨Z3373,Z7468,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3642,(R (R Z7695 u28 28) u116 116),(R u1 Z40 1)⟩,⟨(R Z942 u20 20),(R (R Z4737 u14 14) u78 78),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u1 Z1672 1),Z5453,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6965,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u71 Z319 71),Z3886,(R (R (R Z7813 u44 44) u108 108) u116 116),(R u71 Z319 71)⟩,⟨(R u7 Z1137 7),(R (R Z4925 u14 14) u78 78),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1821,Z5619,Z1821,Z1821⟩,⟨(R (R Z2848 u53 53) u56 56),Z7158,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R Z491 u78 78),(R (R Z4100 u14 14) u78 78),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1331,(R (R (R Z5005 u14 14) u78 78) u102 102),Z1331,Z1331⟩,⟨Z2074,Z5826,Z2074,Z2074⟩,⟨Z3071,(R Z7356 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z723 7),Z4402,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1496 u125 125),Z5278,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2323,Z6785,Z2323,Z2323⟩,⟨Z3428,Z7495,Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z87,Z3722,(R Z7735 u28 28),Z87⟩,⟨(R u84 Z1010 84),Z4783,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1717,Z5493,Z1717,Z1717⟩,⟨Z2596,(R Z6998 u28 28),Z2596,Z2596⟩⟩,⟨⟨(R u7 Z341 7),Z4002,(R (R Z7839 u44 44) u108 108),(R u7 Z341 7)⟩,⟨(R u71 Z1174 71),(R (R Z4945 u14 14) u78 78),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z1865 u108 108) u116 116),Z5672,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),(R Z7200 u116 116),(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨(R Z541 u79 79),Z4231,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1369,(R (R Z5028 u14 14) u78 78),Z1369,Z1369⟩,⟨(R u121 Z2119 121),(R (R Z6154 u44 44) u108 108),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R (R Z7393 u44 44) u108 108) u116 116),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z805 u78 78) u79 79),Z4468,(R (R Z805 u78 78) u79 79),(R (R Z805 u78 78) u79 79)⟩,⟨Z1558,Z5346,Z1558,Z1558⟩,⟨Z2402,(R Z6840 u28 28),Z2402,Z2402⟩,⟨Z3498,(R (R Z7557 u44 44) u108 108),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3764,(R (R (R Z7755 u28 28) u44 44) u108 108),(R u84 Z181 84)⟩,⟨(R u117 Z1058 117),Z4831,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1760 u102 102),(R Z5532 u102 102),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2656,(R (R Z7027 u44 44) u108 108),Z2656,Z2656⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4062 u14 14) u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1222,(R (R Z4966 u14 14) u78 78),Z1222,Z1222⟩,⟨Z1937,(R Z5724 u102 102),Z1937,Z1937⟩,⟨(R u121 Z2956 121),Z7258,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z577,Z4283,Z577,Z577⟩,⟨Z1391,Z5198,Z1391,Z1391⟩,⟨(R Z2186 u108 108),Z6590,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3322,(R Z7444 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u65 Z851 65),(R Z4546 u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1588,Z5382,Z1588,Z1588⟩,⟨Z2430,Z6863,Z2430,Z2430⟩,⟨Z3550,(R (R Z7601 u44 44) u108 108),Z3550,Z3550⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3569,(R (R Z7619 u44 44) u108 108),(R u1 Z5 1)⟩,⟨Z864,Z4584,Z864,Z864⟩,⟨(R Z1600 u79 79),Z5390,(R Z1600 u79 79),(R Z1600 u79 79)⟩,⟨Z2439,Z6871,Z2439,Z2439⟩⟩,⟨⟨Z189,Z3821,(R (R (R (R Z7764 u28 28) u44 44) u108 108) u116 116),Z189⟩,⟨Z1076,Z4843,Z1076,Z1076⟩,⟨Z1765,(R Z5537 u102 102),Z1765,Z1765⟩,⟨(R Z2661 u116 116),(R Z7043 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4067 u14 14) u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u120 (R u84 Z1227 84) 120),(R (R Z4972 u14 14) u78 78),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R u7 Z1987 7),(R Z5738 u102 102),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R u121 Z2964 121) u125 125),(R (R Z7268 u44 44) u108 108),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z586,Z4308,Z586,Z586⟩,⟨(R u84 Z1425 84),Z5207,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2202,(R Z6622 u116 116),Z2202,Z2202⟩,⟨Z3334,(R (R (R Z7449 u28 28) u44 44) u108 108),Z3334,Z3334⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3610,(R (R Z7669 u44 44) u108 108),(R u65 Z29 65)⟩,⟨(R u84 Z905 84),Z4674,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1644,Z5425,Z1644,Z1644⟩,⟨Z2489,(R (R Z6928 u44 44) u108 108),Z2489,Z2489⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z3862,(R (R Z7791 u44 44) u108 108),(R (R Z297 u78 78) u102 102)⟩,⟨Z1114,Z4884,Z1114,Z1114⟩,⟨Z1799,Z5592,Z1799,Z1799⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R Z7114 u44 44) u108 108),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨Z469,(R (R Z4087 u14 14) u78 78),Z469,Z469⟩,⟨(R u121 Z1280 121),(R (R Z4992 u14 14) u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u71 Z2023 71),Z5790,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3045 121),Z7301,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z4362,(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨Z1464,Z5246,Z1464,Z1464⟩,⟨(R Z2239 u108 108),Z6757,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3385,Z7474,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z61,Z3656,(R (R Z7714 u44 44) u108 108),Z61⟩,⟨(R u84 Z952 84),(R (R Z4742 u14 14) u78 78),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u65 Z1692 65),(R Z5459 u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2548 121),Z6976,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z328 71),Z3971,Z7820,(R u71 Z328 71)⟩,⟨(R u7 Z1146 7),(R (R Z4930 u14 14) u78 78),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1830,Z5636,Z1830,Z1830⟩,⟨(R u120 Z2856 120),(R (R (R Z7168 u44 44) u108 108) u116 116),(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨Z503,(R (R Z4115 u14 14) u78 78),Z503,Z503⟩,⟨Z1340,(R (R Z5012 u14 14) u78 78),Z1340,Z1340⟩,⟨(R u57 Z2086 57),Z5852,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R Z3118 u108 108) u116 116) u128 128),Z7367,(R (R (R Z3118 u108 108) u116 116) u128 128),(R (R (R Z3118 u108 108) u116 116) u128 128)⟩⟩,⟨⟨Z775,Z4420,Z775,Z775⟩,⟨(R u126 Z1533 126),Z5292,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2336,Z6790,Z2336,Z2336⟩,⟨Z3441,(R (R Z7518 u44 44) u108 108),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3741,(R Z7742 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R u84 Z1020 84) u116 116),Z4800,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1729,Z5508,Z1729,Z1729⟩,⟨Z2613,Z7010,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z362 71),Z4022,(R (R (R Z7851 u44 44) u108 108) u116 116),(R u71 Z362 71)⟩,⟨(R Z1203 u20 20),(R (R Z4952 u14 14) u78 78),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R Z1870 u108 108) u116 116),Z5686,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R u57 Z2939 57),Z7221,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z547,Z4255,Z547,Z547⟩,⟨Z1375,(R (R Z5036 u14 14) u78 78),Z1375,Z1375⟩,⟨(R u121 Z2128 121),Z6378,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3256,(R Z7413 u28 28),Z3256,Z3256⟩⟩,⟨⟨(R u1 Z814 1),Z4490,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1565,Z5361,Z1565,Z1565⟩,⟨Z2409,(R Z6845 u28 28),Z2409,Z2409⟩,⟨Z3506,(R (R Z7574 u44 44) u108 108),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3575,(R (R Z7629 u44 44) u108 108),(R u1 Z15 1)⟩,⟨Z882,Z4602,Z882,Z882⟩,⟨(R Z1605 u79 79),Z5396,(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨(R Z2450 u79 79),Z6875,(R Z2450 u79 79),(R Z2450 u79 79)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3830,Z7770,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1082,(R Z4857 u102 102),Z1082,Z1082⟩,⟨Z1773,Z5546,Z1773,Z1773⟩,⟨Z2665,Z7062,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4072 u14 14) u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1242 57),(R (R Z4978 u14 14) u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u7 Z1995 7),(R Z5752 u102 102),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7276 u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z595 u108 108),Z4318,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u84 Z1429 84),Z5214,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2212 u44 44),(R (R Z6690 u44 44) u108 108),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3351,Z7455,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3615,(R (R Z7678 u44 44) u108 108),(R u65 Z33 65)⟩,⟨Z915,Z4691,Z915,Z915⟩,⟨(R Z1655 u128 128),Z5431,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R Z2504 u128 128),(R (R Z6942 u44 44) u108 108),(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨(R u7 Z304 7),Z3868,Z7800,(R u7 Z304 7)⟩,⟨(R Z1125 u118 118),Z4892,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1813,(R Z5602 u102 102),Z1813,Z1813⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7131 u28 28),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨Z481,(R (R Z4092 u14 14) u78 78),Z481,Z481⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z4996 u14 14) u78 78),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2045,Z5801,Z2045,Z2045⟩,⟨(R u121 Z3055 121),(R (R Z7316 u44 44) u108 108),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z710 7),Z4374,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5260 u102 102),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2308,Z6764,Z2308,Z2308⟩,⟨Z3412,Z7478,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3708,(R Z7721 u116 116),(R u65 Z65 65)⟩,⟨(R u84 Z998 84),(R (R Z4746 u14 14) u78 78),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u65 Z1700 65),Z5474,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u54 Z2567 54),(R (R Z6988 u44 44) u108 108),(R u54 Z2567 54),(R u54 Z2567 54)⟩⟩,⟨⟨Z334,(R (R Z3976 u14 14) u78 78),(R (R Z7829 u44 44) u108 108),Z334⟩,⟨(R u71 Z1161 71),(R (R Z4937 u14 14) u78 78),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z1839 u44 44),Z5642,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u120 Z2860 120),Z7182,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨Z518,(R (R Z4120 u14 14) u78 78),Z518,Z518⟩,⟨Z1358,(R (R Z5016 u14 14) u78 78),Z1358,Z1358⟩,⟨(R u57 Z2097 57),(R Z5990 u28 28),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R (R Z3123 u108 108) u116 116) u128 128),(R (R Z7379 u44 44) u108 108),(R (R (R Z3123 u108 108) u116 116) u128 128),(R (R (R Z3123 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R Z780 u14 14),Z4430,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u126 Z1544 126),Z5317,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2346 u125 125),Z6812,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3447,Z7533,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3756,(R Z7748 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1044,Z4808,Z1044,Z1044⟩,⟨Z1741,Z5514,Z1741,Z1741⟩,⟨Z2626,Z7019,Z2626,Z2626⟩⟩,⟨⟨(R u71 Z366 71),Z4042,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u84 Z1209 84),(R (R Z4956 u14 14) u78 78),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u117 Z1911 117),(R Z5712 u102 102),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u57 Z2947 57),Z7242,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4262,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1381,(R (R Z5042 u14 14) u78 78),Z1381,Z1381⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R Z6518 u44 44) u108 108),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7420,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u1 Z825 1),(R Z4518 u102 102),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1578,(R Z5366 u102 102),Z1578,Z1578⟩,⟨Z2415,Z6850,Z2415,Z2415⟩,⟨Z3522,(R Z7588 u28 28),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3589,(R Z7646 u28 28),(R u65 Z19 65)⟩,⟨(R u84 Z891 84),Z4630,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5406,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2454,(R Z6881 u116 116),Z2454,Z2454⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3839,Z7777,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u54 Z1089 54),Z4868,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z1782,Z5567,Z1782,Z1782⟩,⟨Z2680,(R (R Z7078 u44 44) u108 108),Z2680,Z2680⟩⟩,⟨⟨Z436,(R (R (R Z4078 u14 14) u78 78) u102 102),Z436,Z436⟩,⟨(R u121 Z1265 121),(R (R Z4982 u14 14) u78 78),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u71 Z2010 71),Z5761,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3021 57),(R Z7281 u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z599,(R Z4327 u102 102),Z599,Z599⟩,⟨(R u84 Z1434 84),Z5222,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2230,Z6725,Z2230,Z2230⟩,⟨Z3357,Z7462,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3620,(R Z7691 u28 28),(R u1 Z37 1)⟩,⟨(R Z938 u20 20),(R (R Z4734 u14 14) u78 78),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1659,Z5437,Z1659,Z1659⟩,⟨(R u57 Z2509 57),(R Z6957 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z316 7),Z3882,(R (R Z7808 u44 44) u108 108),(R u7 Z316 7)⟩,⟨Z1129,(R (R Z4921 u14 14) u78 78),Z1129,Z1129⟩,⟨Z1817,Z5611,Z1817,Z1817⟩,⟨Z2825,(R (R Z7141 u44 44) u108 108),Z2825,Z2825⟩⟩,⟨⟨(R Z488 u78 78),(R (R Z4096 u14 14) u78 78),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1322,(R (R (R Z5002 u14 14) u78 78) u102 102),Z1322,Z1322⟩,⟨(R u120 Z2062 120),Z5816,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u121 Z3059 121),(R (R Z7339 u44 44) u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z719 7),Z4393,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1485,Z5271,Z1485,Z1485⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z6775 u44 44) u108 108),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3424,(R (R (R Z7484 u44 44) u108 108) u116 116),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3716,(R (R Z7729 u44 44) u108 108),(R u65 Z69 65)⟩,⟨(R u84 Z1004 84),Z4772,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1706,Z5488,Z1706,Z1706⟩,⟨Z2576,(R Z6995 u28 28),Z2576,Z2576⟩⟩,⟨⟨(R u7 Z338 7),Z3994,Z7836,(R u7 Z338 7)⟩,⟨(R u71 Z1169 71),(R (R (R Z4941 u14 14) u78 78) u102 102),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1848,(R Z5656 u102 102),Z1848,Z1848⟩,⟨(R u117 Z2865 117),Z7196,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨Z529,(R Z4210 u102 102),Z529,Z529⟩,⟨(R Z1365 u28 28),(R (R Z5022 u14 14) u78 78),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 Z2112 121),(R Z6022 u116 116),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R Z7388 u44 44) u108 108),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨Z802,Z4450,Z802,Z802⟩,⟨Z1555,Z5322,Z1555,Z1555⟩,⟨(R u126 Z2386 126),(R (R Z6825 u44 44) u108 108),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3472,(R (R Z7548 u44 44) u108 108),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3760,(R (R Z7752 u28 28) u116 116),(R Z164 u20 20)⟩,⟨Z1051,Z4820,Z1051,Z1051⟩,⟨Z1754,Z5522,Z1754,Z1754⟩,⟨Z2651,(R (R Z7023 u44 44) u108 108),Z2651,Z2651⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4058 u14 14) u78 78),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u84 Z1219 84),(R (R Z4961 u14 14) u78 78),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z1928,(R Z5718 u102 102),Z1928,Z1928⟩,⟨(R u121 Z2952 121),(R (R (R Z7253 u28 28) u44 44) u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z573,Z4275,Z573,Z573⟩,⟨Z1388,(R (R Z5050 u14 14) u78 78),Z1388,Z1388⟩,⟨Z2180,(R (R (R Z6554 u28 28) u44 44) u108 108),Z2180,Z2180⟩,⟨Z3318,Z7438,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z845 65),(R Z4530 u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1583,(R Z5372 u102 102),Z1583,Z1583⟩,⟨Z2427,Z6857,Z2427,Z2427⟩,⟨Z3546,(R Z7594 u28 28),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3596,Z7654,(R u65 Z23 65)⟩,⟨(R u84 Z901 84),Z4665,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1635,Z5419,Z1635,Z1635⟩,⟨(R (R Z2478 u46 46) u64 64),Z6911,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨Z270,Z3858,(R (R Z7783 u44 44) u108 108),Z270⟩,⟨Z1104,Z4876,Z1104,Z1104⟩,⟨Z1791,Z5576,Z1791,Z1791⟩,⟨(R u117 Z2757 117),(R (R Z7091 u44 44) u108 108),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨Z460,(R (R Z4082 u14 14) u78 78),Z460,Z460⟩,⟨(R u121 Z1274 121),(R (R Z4986 u14 14) u78 78),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u71 Z2018 71),Z5773,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3031 57),(R (R Z7289 u44 44) u108 108),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z621 u14 14),Z4346,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u84 Z1440 84),(R Z5236 u102 102),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2235,(R (R Z6744 u44 44) u108 108),Z2235,Z2235⟩,⟨Z3375,Z7469,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3644,Z7699,(R u1 Z41 1)⟩,⟨Z943,(R (R Z4738 u14 14) u78 78),Z943,Z943⟩,⟨(R u1 Z1674 1),(R Z5455 u102 102),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2541 121),(R (R Z6967 u44 44) u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z321 71),Z3895,(R (R Z7814 u44 44) u108 108),(R u71 Z321 71)⟩,⟨(R u7 Z1139 7),(R (R (R Z4926 u14 14) u78 78) u102 102),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1822,Z5624,Z1822,Z1822⟩,⟨(R u120 (R u117 Z2852 117) 120),(R (R Z7159 u44 44) u108 108),(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩⟩,⟨⟨(R Z492 u78 78),(R (R Z4102 u14 14) u78 78),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1336,(R (R (R Z5006 u14 14) u78 78) u102 102),Z1336,Z1336⟩,⟨(R u120 Z2075 120),Z5827,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z7358 u28 28) u44 44) u108 108),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z725 7),Z4414,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1497 u125 125),Z5279,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2325,Z6786,Z2325,Z2325⟩,⟨Z3430,Z7506,Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z88,Z3733,(R (R (R Z7737 u28 28) u44 44) u108 108),Z88⟩,⟨(R u84 Z1013 84),Z4792,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1720,Z5494,Z1720,Z1720⟩,⟨(R (R Z2607 u116 116) u118 118),(R (R Z6999 u28 28) u116 116),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4006 u102 102),(R (R (R Z7844 u44 44) u108 108) u116 116),(R u7 Z342 7)⟩,⟨(R u71 Z1175 71),(R (R Z4946 u14 14) u78 78),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z1866 u108 108),Z5673,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),Z7209,(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨Z543,Z4234,Z543,Z543⟩,⟨Z1370,(R (R Z5029 u14 14) u78 78),Z1370,Z1370⟩,⟨(R u121 Z2121 121),Z6206,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7394 u44 44) u108 108),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z4470 u102 102),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1559,Z5347,Z1559,Z1559⟩,⟨Z2404,(R Z6841 u28 28),Z2404,Z2404⟩,⟨Z3500,(R (R Z7561 u44 44) u108 108),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3776,(R (R Z7757 u28 28) u116 116),(R u84 Z183 84)⟩,⟨(R u117 Z1062 117),Z4832,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1761 u102 102),(R Z5533 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2657,(R (R Z7031 u44 44) u108 108),Z2657,Z2657⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4063 u14 14) u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u120 Z1223 120),(R (R Z4967 u14 14) u78 78),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u54 Z1943 54),(R Z5726 u102 102),(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u121 Z2957 121),Z7259,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z578,Z4290,Z578,Z578⟩,⟨Z1392,Z5199,Z1392,Z1392⟩,⟨Z2187,Z6602,Z2187,Z2187⟩,⟨Z3323,(R Z7445 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u65 Z853 65),Z4554,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1590,Z5383,Z1590,Z1590⟩,⟨Z2432,(R (R Z6865 u44 44) u108 108),Z2432,Z2432⟩,⟨Z3563,Z7602,Z3563,Z3563⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3570,(R (R Z7623 u44 44) u108 108),(R u1 Z6 1)⟩,⟨Z869,Z4586,Z869,Z869⟩,⟨(R Z1602 u79 79),Z5391,(R Z1602 u79 79),(R Z1602 u79 79)⟩,⟨Z2441,(R Z6872 u116 116),Z2441,Z2441⟩⟩,⟨⟨Z194,Z3823,(R (R (R Z7765 u28 28) u44 44) u108 108),Z194⟩,⟨Z1077,(R Z4850 u102 102),Z1077,Z1077⟩,⟨Z1767,(R Z5541 u102 102),Z1767,Z1767⟩,⟨(R Z2662 u116 116),Z7047,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4068 u14 14) u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u120 Z1228 120),(R (R Z4973 u14 14) u78 78),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u7 Z1990 7),(R Z5741 u102 102),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7272,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z589,Z4310,Z589,Z589⟩,⟨Z1426,Z5208,Z1426,Z1426⟩,⟨Z2204,(R (R Z6638 u44 44) u108 108),Z2204,Z2204⟩,⟨Z3337,(R Z7450 u28 28),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3611,Z7673,(R u65 Z30 65)⟩,⟨(R u84 Z906 84),Z4686,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1646,Z5426,Z1646,Z1646⟩,⟨Z2495,(R Z6930 u116 116),Z2495,Z2495⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z3863,(R (R (R Z7792 u44 44) u108 108) u116 116),(R (R Z298 u78 78) u102 102)⟩,⟨Z1116,Z4887,Z1116,Z1116⟩,⟨Z1802,Z5597,Z1802,Z1802⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z7122,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨Z470,(R (R Z4089 u14 14) u78 78),Z470,Z470⟩,⟨Z1282,(R (R Z4993 u14 14) u78 78),Z1282,Z1282⟩,⟨Z2030,Z5794,Z2030,Z2030⟩,⟨(R u121 Z3046 121),(R (R Z7303 u44 44) u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z4366,(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5247 u102 102),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2240 u108 108),Z6758,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3386,(R (R Z7475 u44 44) u108 108),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3668,Z7718,(R u65 Z62 65)⟩,⟨Z958,(R (R Z4743 u14 14) u78 78),Z958,Z958⟩,⟨(R u65 Z1694 65),(R Z5462 u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6978 u44 44) u108 108),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z3973 u14 14) u78 78),(R (R Z7823 u44 44) u108 108),(R u71 Z329 71)⟩,⟨(R u7 Z1148 7),(R (R Z4931 u14 14) u78 78),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1831,Z5637,Z1831,Z1831⟩,⟨(R u120 Z2857 120),(R (R Z7169 u44 44) u108 108),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨Z512,(R (R Z4116 u14 14) u78 78),Z512,Z512⟩,⟨Z1341,(R (R Z5013 u14 14) u78 78),Z1341,Z1341⟩,⟨(R u57 Z2089 57),Z5856,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3119 u116 116) u128 128),Z7372,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z777,Z4422,Z777,Z777⟩,⟨(R u126 Z1535 126),Z5301,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2342 u125 125),(R Z6791 u116 116),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3443,(R Z7520 u116 116),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3752,(R Z7743 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z4802 u102 102),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1732,Z5509,Z1732,Z1732⟩,⟨Z2619,(R (R Z7012 u44 44) u108 108),Z2619,Z2619⟩⟩,⟨⟨(R u71 Z363 71),Z4025,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1205 u20 20) u56 56),(R (R Z4953 u14 14) u78 78),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z1871,Z5687,Z1871,Z1871⟩,⟨(R u57 Z2940 57),(R (R Z7223 u44 44) u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z548,Z4258,Z548,Z548⟩,⟨Z1377,(R (R Z5037 u14 14) u78 78),Z1377,Z1377⟩,⟨Z2131,(R (R Z6386 u44 44) u108 108),Z2131,Z2131⟩,⟨Z3257,Z7414,Z3257,Z3257⟩⟩,⟨⟨(R u1 Z817 1),Z4494,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1566,(R Z5363 u102 102),Z1566,Z1566⟩,⟨Z2411,(R (R Z6846 u28 28) u116 116),Z2411,Z2411⟩,⟨Z3517,Z7582,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3577,Z7637,(R u1 Z16 1)⟩,⟨Z884,Z4614,Z884,Z884⟩,⟨Z1606,Z5397,Z1606,Z1606⟩,⟨(R Z2451 u79 79),(R (R Z6878 u44 44) u108 108),(R Z2451 u79 79),(R Z2451 u79 79)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3833,Z7771,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u54 Z1083 54),(R Z4858 u102 102),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨Z1776,Z5553,Z1776,Z1776⟩,⟨Z2668,(R (R Z7064 u44 44) u108 108),Z2668,Z2668⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4074 u14 14) u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1244 57),(R (R Z4979 u14 14) u78 78),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u7 Z1996 7),Z5753,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3018,Z7277,Z3018,Z3018⟩⟩,⟨⟨(R Z596 u108 108),Z4320,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1430,Z5216,Z1430,Z1430⟩,⟨(R Z2213 u44 44),(R (R (R Z6694 u44 44) u108 108) u116 116),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3352,(R (R Z7457 u44 44) u108 108),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3616,(R (R Z7682 u44 44) u108 108),(R u65 Z34 65)⟩,⟨Z917,Z4702,Z917,Z917⟩,⟨(R Z1656 u128 128),(R Z5432 u102 102),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R (R Z2505 u108 108) u128 128),Z6943,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩⟩,⟨⟨(R u7 Z305 7),Z3875,Z7803,(R u7 Z305 7)⟩,⟨(R Z1126 u118 118),Z4893,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1814,(R Z5603 u102 102),Z1814,Z1814⟩,⟨(R u62 (R u54 Z2789 54) 62),(R (R (R Z7133 u28 28) u44 44) u108 108),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨Z482,(R (R Z4093 u14 14) u78 78),Z482,Z482⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z4997 u14 14) u78 78),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2053 u56 56),Z5805,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z3056 121),Z7326,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u7 Z713 7),Z4386,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1475,(R Z5262 u102 102),Z1475,Z1475⟩,⟨Z2310,Z6771,Z2310,Z2310⟩,⟨Z3413,(R (R Z7479 u44 44) u108 108),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3710,(R (R Z7723 u44 44) u108 108),(R u65 Z66 65)⟩,⟨(R u84 Z999 84),(R (R Z4749 u14 14) u78 78),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u65 Z1701 65),Z5475,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2570,(R Z6990 u116 116),Z2570,Z2570⟩⟩,⟨⟨(R u7 Z335 7),Z3986,(R Z7830 u116 116),(R u7 Z335 7)⟩,⟨(R u71 Z1163 71),(R (R Z4938 u14 14) u78 78),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z1843 u44 44),Z5646,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u117 Z2862 117),(R (R Z7184 u44 44) u108 108),(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨Z519,Z4195,Z519,Z519⟩,⟨(R Z1362 u28 28),(R (R Z5019 u14 14) u78 78),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u57 Z2099 57),Z5998,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z3205 126),Z7383,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z781 u14 14),Z4434,(R Z781 u14 14),(R Z781 u14 14)⟩,⟨(R Z1547 u78 78),Z5318,(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨(R Z2347 u125 125),(R (R Z6814 u44 44) u108 108),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3469,(R (R Z7535 u44 44) u108 108),Z3469,Z3469⟩⟩⟩,⟨⟨⟨Z141,Z3757,(R Z7749 u28 28),Z141⟩,⟨(R Z1046 u53 53),Z4812,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1746,Z5515,Z1746,Z1746⟩,⟨Z2629,(R Z7020 u116 116),Z2629,Z2629⟩⟩,⟨⟨(R u71 Z367 71),Z4046,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u120 Z1212 120),(R (R Z4958 u14 14) u78 78),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u117 Z1914 117),(R Z5715 u102 102),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7244 u44 44) u108 108),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4266,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1384,(R (R Z5045 u14 14) u78 78),Z1384,Z1384⟩,⟨(R (R Z2161 u46 46) u58 58),Z6522,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7421 u116 116),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u1 Z827 1),(R Z4519 u102 102),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1579,(R Z5367 u102 102),Z1579,Z1579⟩,⟨Z2418,Z6851,Z2418,Z2418⟩,⟨Z3524,(R Z7590 u28 28),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3591,(R (R (R Z7648 u28 28) u44 44) u108 108),(R u65 Z20 65)⟩,⟨(R u84 Z892 84),Z4642,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5407,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2463,Z6882,Z2463,Z2463⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3840,(R (R Z7778 u44 44) u108 108),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u54 Z1092 54),Z4869,(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨Z1787,Z5570,Z1787,Z1787⟩,⟨(R (R Z2689 u20 20) u56 56),(R Z7080 u116 116),(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩,⟨⟨Z440,(R (R (R Z4079 u14 14) u78 78) u102 102),Z440,Z440⟩,⟨(R u121 Z1268 121),(R (R Z4983 u14 14) u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u71 Z2012 71),Z5766,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3022 57),(R (R Z7283 u44 44) u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z611,Z4334,Z611,Z611⟩,⟨(R u84 Z1435 84),(R Z5224 u102 102),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2232,(R (R Z6727 u44 44) u108 108),Z2232,Z2232⟩,⟨Z3359,(R (R Z7464 u44 44) u108 108),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3627,(R (R (R Z7693 u28 28) u44 44) u108 108),(R u1 Z38 1)⟩,⟨(R Z940 u20 20),(R (R Z4735 u14 14) u78 78),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u1 Z1663 1),Z5438,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2521 57),Z6959,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u7 Z317 7),Z3883,Z7809,(R u7 Z317 7)⟩,⟨(R u7 Z1132 7),(R (R Z4922 u14 14) u78 78),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1818,Z5615,Z1818,Z1818⟩,⟨Z2842,(R (R Z7148 u44 44) u108 108),Z2842,Z2842⟩⟩,⟨⟨(R Z489 u78 78),(R (R Z4097 u14 14) u78 78),(R Z489 u78 78),(R Z489 u78 78)⟩,⟨Z1326,(R (R (R Z5003 u14 14) u78 78) u102 102),Z1326,Z1326⟩,⟨(R u120 Z2064 120),Z5817,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u121 Z3060 121),Z7347,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z720 7),Z4395,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1487,Z5275,Z1487,Z1487⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6777 u116 116),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3425,(R (R Z7485 u44 44) u108 108),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3718,(R Z7733 u28 28),(R u65 Z70 65)⟩,⟨(R u84 Z1007 84),(R Z4773 u102 102),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1712,Z5489,Z1712,Z1712⟩,⟨(R u54 Z2579 54),(R Z6996 u28 28),(R u54 Z2579 54),(R u54 Z2579 54)⟩⟩,⟨⟨(R u7 Z339 7),Z3996,(R (R Z7837 u44 44) u108 108),(R u7 Z339 7)⟩,⟨(R u71 Z1171 71),(R (R Z4942 u14 14) u78 78),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1851,(R Z5658 u102 102),Z1851,Z1851⟩,⟨(R u117 Z2866 117),(R (R Z7198 u44 44) u108 108),(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨Z535,Z4229,Z535,Z535⟩,⟨(R Z1366 u28 28),(R (R Z5023 u14 14) u78 78),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u121 Z2115 121),(R (R Z6086 u44 44) u108 108),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3211,(R Z7390 u116 116),Z3211,Z3211⟩⟩,⟨⟨Z803,Z4462,Z803,Z803⟩,⟨Z1556,(R Z5329 u102 102),Z1556,Z1556⟩,⟨(R (R Z2396 u78 78) u102 102),(R (R Z6835 u44 44) u108 108),(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,⟨Z3488,Z7549,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3762,(R Z7753 u28 28),(R Z165 u20 20)⟩,⟨(R u117 Z1053 117),Z4825,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1758,Z5525,Z1758,Z1758⟩,⟨Z2652,Z7024,Z2652,Z2652⟩⟩,⟨⟨Z387,(R (R Z4059 u14 14) u78 78),Z387,Z387⟩,⟨(R u84 Z1220 84),(R (R Z4964 u14 14) u78 78),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z1931,(R Z5719 u102 102),Z1931,Z1931⟩,⟨(R u121 Z2953 121),(R Z7254 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z574,Z4278,Z574,Z574⟩,⟨Z1389,(R (R Z5056 u14 14) u78 78),Z1389,Z1389⟩,⟨(R Z2183 u108 108),(R (R Z6562 u28 28) u116 116),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3319,(R (R Z7440 u44 44) u108 108),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z847 65),(R Z4531 u102 102),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1584,Z5375,Z1584,Z1584⟩,⟨Z2428,(R (R Z6859 u44 44) u108 108),Z2428,Z2428⟩,⟨Z3547,Z7598,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3606,(R (R Z7656 u44 44) u108 108),(R u65 Z25 65)⟩,⟨(R u84 Z902 84),Z4666,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1637,(R Z5420 u102 102),Z1637,Z1637⟩,⟨(R (R Z2479 u44 44) u64 64),(R (R Z6913 u44 44) u108 108),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩⟩,⟨⟨Z285,Z3859,(R Z7785 u116 116),Z285⟩,⟨Z1107,Z4877,Z1107,Z1107⟩,⟨Z1793,Z5580,Z1793,Z1793⟩,⟨(R u117 Z2758 117),Z7101,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4083 u14 14) u78 78),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u121 Z1276 121),(R (R Z4989 u14 14) u78 78),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u71 Z2019 71),Z5774,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3032 57),(R Z7290 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z625,Z4347,Z625,Z625⟩,⟨Z1443,Z5241,Z1443,Z1443⟩,⟨(R Z2236 u108 108),(R Z6746 u116 116),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3378,(R (R Z7470 u44 44) u108 108),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3645,(R (R Z7701 u44 44) u108 108),(R u1 Z42 1)⟩,⟨(R u84 Z944 84),(R (R Z4739 u14 14) u78 78),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u1 Z1675 1),(R Z5456 u102 102),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 Z2542 121),(R Z6969 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z322 71),Z3923,(R Z7815 u116 116),(R u71 Z322 71)⟩,⟨(R u7 Z1141 7),(R (R Z4927 u14 14) u78 78),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1824,Z5630,Z1824,Z1824⟩,⟨(R u120 (R u117 Z2853 117) 120),(R Z7161 u116 116),(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩⟩,⟨⟨Z493,(R (R Z4103 u14 14) u78 78),Z493,Z493⟩,⟨Z1337,(R (R (R Z5007 u14 14) u78 78) u102 102),Z1337,Z1337⟩,⟨(R u120 Z2076 120),Z5837,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z7360 u28 28) u116 116),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z758,Z4416,Z758,Z758⟩,⟨(R Z1498 u125 125),Z5284,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2330,Z6787,Z2330,Z2330⟩,⟨Z3433,(R (R Z7508 u44 44) u108 108),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3735,(R Z7738 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1017 84),Z4793,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1723,Z5497,Z1723,Z1723⟩,⟨(R (R Z2608 u116 116) u118 118),Z7003,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨(R u7 Z343 7),Z4010,(R (R Z7845 u44 44) u108 108),(R u7 Z343 7)⟩,⟨Z1182,(R (R Z4947 u14 14) u78 78),Z1182,Z1182⟩,⟨(R Z1867 u116 116),Z5679,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u120 (R (R Z2927 u116 116) u118 118) 120),(R (R Z7211 u44 44) u108 108),(R u120 (R (R Z2927 u116 116) u118 118) 120),(R u120 (R (R Z2927 u116 116) u118 118) 120)⟩⟩,⟨⟨(R Z544 u79 79),Z4248,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1372,(R (R Z5030 u14 14) u78 78),Z1372,Z1372⟩,⟨(R u121 Z2123 121),Z6314,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7405,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z807 u78 78) u79 79),Z4474,(R (R Z807 u78 78) u79 79),(R (R Z807 u78 78) u79 79)⟩,⟨Z1560,(R Z5352 u102 102),Z1560,Z1560⟩,⟨Z2406,(R Z6842 u28 28),Z2406,Z2406⟩,⟨Z3501,(R (R (R Z7562 u44 44) u108 108) u116 116),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3789,(R (R (R Z7759 u28 28) u44 44) u108 108),(R u84 Z184 84)⟩,⟨(R u117 Z1064 117),Z4833,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1762,(R Z5534 u102 102),Z1762,Z1762⟩,⟨Z2658,(R (R (R Z7032 u44 44) u108 108) u116 116),Z2658,Z2658⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4064 u14 14) u78 78),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u120 Z1224 120),(R (R (R Z4968 u14 14) u78 78) u102 102),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z1977,(R Z5730 u102 102),Z1977,Z1977⟩,⟨(R u121 Z2961 121),(R (R Z7261 u44 44) u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z580,Z4291,Z580,Z580⟩,⟨Z1393,Z5200,Z1393,Z1393⟩,⟨(R Z2188 u108 108),Z6610,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3325,(R Z7446 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u65 Z854 65),Z4562,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1592,Z5384,Z1592,Z1592⟩,⟨Z2433,Z6866,Z2433,Z2433⟩,⟨Z3564,(R Z7603 u116 116),Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3572,(R (R Z7627 u44 44) u108 108),(R u1 Z7 1)⟩,⟨Z873,Z4590,Z873,Z873⟩,⟨(R Z1603 u79 79),Z5392,(R Z1603 u79 79),(R Z1603 u79 79)⟩,⟨Z2444,Z6873,Z2444,Z2444⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3824,(R (R Z7766 u28 28) u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1079,(R Z4852 u102 102),Z1079,Z1079⟩,⟨Z1768,Z5543,Z1768,Z1768⟩,⟨(R Z2663 u116 116),(R (R Z7049 u44 44) u108 108),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4070 u14 14) u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1235,(R (R Z4974 u14 14) u78 78),Z1235,Z1235⟩,⟨(R u7 Z1992 7),(R Z5742 u102 102),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7274 u44 44) u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z593,Z4311,Z593,Z593⟩,⟨Z1427,Z5209,Z1427,Z1427⟩,⟨Z2207,(R (R Z6658 u44 44) u108 108),Z2207,Z2207⟩,⟨Z3339,(R (R Z7451 u28 28) u116 116),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3613,(R (R Z7674 u44 44) u108 108),(R u65 Z31 65)⟩,⟨Z907,Z4688,Z907,Z907⟩,⟨Z1649,Z5429,Z1649,Z1649⟩,⟨(R (R Z2501 u108 108) u128 128),Z6939,(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩⟩,⟨⟨(R u7 Z302 7),Z3864,(R (R Z7793 u44 44) u108 108),(R u7 Z302 7)⟩,⟨Z1119,Z4888,Z1119,Z1119⟩,⟨Z1805,(R Z5599 u102 102),Z1805,Z1805⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R Z7124 u44 44) u108 108),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨Z476,(R (R Z4090 u14 14) u78 78),Z476,Z476⟩,⟨Z1288,(R (R Z4994 u14 14) u78 78),Z1288,Z1288⟩,⟨Z2032,Z5796,Z2032,Z2032⟩,⟨(R u121 Z3047 121),(R Z7305 u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z651 u79 79),Z4368,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5257,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2241,(R (R Z6760 u44 44) u108 108),Z2241,Z2241⟩,⟨Z3388,Z7476,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3689,(R (R Z7719 u44 44) u108 108),(R u65 Z63 65)⟩,⟨Z969,(R (R Z4744 u14 14) u78 78),Z969,Z969⟩,⟨(R u65 Z1695 65),(R Z5463 u102 102),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6980 u116 116),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z3974 u14 14) u78 78),(R (R Z7827 u44 44) u108 108),(R u71 Z332 71)⟩,⟨(R u7 Z1149 7),(R (R Z4932 u14 14) u78 78),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1834,Z5638,Z1834,Z1834⟩,⟨(R u120 Z2858 120),Z7179,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨Z514,(R (R Z4118 u14 14) u78 78),Z514,Z514⟩,⟨Z1352,(R (R Z5014 u14 14) u78 78),Z1352,Z1352⟩,⟨(R u57 Z2091 57),Z5862,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R Z3120 u108 108) u128 128),(R Z7375 u116 116),(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨Z778,(R Z4426 u102 102),Z778,Z778⟩,⟨(R u126 Z1539 126),Z5302,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R Z2344 u125 125),Z6800,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3445,(R Z7525 u28 28),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3753,(R (R (R Z7744 u28 28) u44 44) u108 108),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R u84 Z1022 84) u116 116),Z4806,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1733,(R Z5510 u102 102),Z1733,Z1733⟩,⟨Z2620,Z7016,Z2620,Z2620⟩⟩,⟨⟨(R u71 Z364 71),Z4026,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1206 u56 56),(R (R Z4954 u14 14) u78 78),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z1894 u53 53),Z5692,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u57 Z2941 57),Z7232,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z551,Z4259,Z551,Z551⟩,⟨Z1378,(R (R Z5040 u14 14) u78 78),Z1378,Z1378⟩,⟨Z2136,(R (R Z6434 u44 44) u108 108),Z2136,Z2136⟩,⟨(R (R Z3258 u125 125) u128 128),Z7417,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u1 Z821 1),Z4506,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1574,(R Z5364 u102 102),Z1574,Z1574⟩,⟨Z2412,Z6848,Z2412,Z2412⟩,⟨Z3519,(R (R Z7584 u44 44) u108 108),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3578,(R (R Z7639 u44 44) u108 108),(R u1 Z17 1)⟩,⟨(R Z885 u20 20),Z4618,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1614,Z5402,Z1614,Z1614⟩,⟨(R Z2452 u79 79),(R (R (R Z6879 u44 44) u108 108) u116 116),(R Z2452 u79 79),(R Z2452 u79 79)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3835,(R (R Z7772 u44 44) u108 108),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u54 Z1086 54),Z4862,(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨Z1777,Z5558,Z1777,Z1777⟩,⟨Z2669,(R Z7072 u28 28),Z2669,Z2669⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4076 u14 14) u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1245 57),(R (R (R Z4980 u14 14) u78 78) u102 102),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u7 Z1997 7),Z5754,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3019 57),Z7278,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z597 u108 108),Z4322,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u84 Z1431 84),Z5220,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2214 u44 44),(R (R Z6698 u44 44) u108 108),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3353,(R Z7459 u116 116),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z35,Z3618,(R (R (R Z7683 u44 44) u108 108) u116 116),Z35⟩,⟨Z932,Z4706,Z932,Z932⟩,⟨(R Z1657 u128 128),Z5434,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R (R Z2506 u108 108) u128 128),Z6953,(R (R Z2506 u108 108) u128 128),(R (R Z2506 u108 108) u128 128)⟩⟩,⟨⟨(R u7 Z306 7),Z3880,(R (R Z7804 u44 44) u108 108),(R u7 Z306 7)⟩,⟨(R Z1127 u118 118),Z4897,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1815,(R Z5606 u102 102),Z1815,Z1815⟩,⟨(R u62 (R u54 Z2790 54) 62),(R (R Z7135 u28 28) u116 116),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨Z486,(R (R Z4094 u14 14) u78 78),Z486,Z486⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5000 u14 14) u78 78),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2054 u56 56),Z5806,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 Z3057 121),(R (R Z7328 u44 44) u108 108),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u7 Z714 7),Z4390,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1476,(R Z5266 u102 102),Z1476,Z1476⟩,⟨(R (R Z2316 u46 46) u61 61),Z6773,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3417,(R Z7481 u116 116),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3713,(R (R Z7727 u44 44) u108 108),(R u65 Z67 65)⟩,⟨(R u84 Z1001 84),(R (R Z4750 u14 14) u78 78),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u65 Z1703 65),Z5476,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u54 Z2572 54),(R Z6992 u28 28),(R u54 Z2572 54),(R u54 Z2572 54)⟩⟩,⟨⟨(R u7 Z336 7),Z3989,(R (R Z7833 u44 44) u108 108),(R u7 Z336 7)⟩,⟨(R u71 Z1165 71),(R (R Z4939 u14 14) u78 78),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z1844 u44 44),Z5652,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u117 Z2863 117),Z7185,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z522,Z4200,Z522,Z522⟩,⟨(R Z1363 u28 28),(R (R Z5020 u14 14) u78 78),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u57 Z2100 57),Z6010,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3206 126),(R (R Z7384 u44 44) u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z783,Z4438,Z783,Z783⟩,⟨Z1553,Z5320,Z1553,Z1553⟩,⟨(R u126 Z2377 126),Z6815,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3470,Z7540,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3758,(R (R (R Z7750 u28 28) u44 44) u108 108),(R Z162 u20 20)⟩,⟨(R Z1047 u53 53),Z4813,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1752,Z5516,Z1752,Z1752⟩,⟨Z2632,Z7021,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4055 u14 14) u78 78),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u120 (R u84 Z1215 84) 120),(R (R Z4959 u14 14) u78 78),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R Z1919 u102 102),(R Z5716 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u121 Z2949 121),(R Z7248 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4270 u102 102),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1385,(R (R Z5046 u14 14) u78 78),Z1385,Z1385⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z6538 u28 28),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R Z3263 u125 125),Z7428,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4523 u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1580,(R Z5368 u102 102),Z1580,Z1580⟩,⟨Z2423,(R (R Z6852 u44 44) u108 108),Z2423,Z2423⟩,⟨Z3525,(R Z7591 u28 28),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3593,(R Z7649 u28 28),(R u65 Z21 65)⟩,⟨(R u84 Z894 84),Z4646,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5410,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R Z6897 u44 44) u108 108),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R Z268 u14 14),Z3841,(R Z7780 u116 116),(R Z268 u14 14)⟩,⟨(R u54 Z1095 54),Z4870,(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨Z1788,Z5571,Z1788,Z1788⟩,⟨(R (R Z2691 u20 20) u56 56),(R Z7085 u28 28),(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩⟩,⟨⟨Z450,(R (R (R Z4080 u14 14) u78 78) u102 102),Z450,Z450⟩,⟨(R u121 Z1270 121),(R (R Z4984 u14 14) u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u71 Z2013 71),Z5767,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3029 57),(R (R Z7287 u44 44) u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z615,Z4338,Z615,Z615⟩,⟨(R u84 Z1437 84),Z5229,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2233,(R Z6738 u28 28),Z2233,Z2233⟩,⟨Z3372,(R Z7466 u116 116),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3635,(R Z7694 u28 28),(R u1 Z39 1)⟩,⟨(R Z941 u20 20),(R (R Z4736 u14 14) u78 78),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u1 Z1666 1),Z5441,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2535 121),Z6964,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z318 71),Z3885,(R (R Z7812 u44 44) u108 108),(R u71 Z318 71)⟩,⟨(R u7 Z1135 7),(R (R Z4924 u14 14) u78 78),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1819,Z5618,Z1819,Z1819⟩,⟨Z2843,(R (R Z7154 u44 44) u108 108),Z2843,Z2843⟩⟩,⟨⟨Z490,(R (R Z4099 u14 14) u78 78),Z490,Z490⟩,⟨Z1328,(R (R (R Z5004 u14 14) u78 78) u102 102),Z1328,Z1328⟩,⟨(R u120 Z2073 120),Z5821,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z3069,(R (R Z7349 u44 44) u108 108),Z3069,Z3069⟩⟩,⟨⟨(R u7 Z722 7),Z4396,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1495 u125 125),Z5276,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2321 u61 61),(R Z6783 u28 28),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3427,(R Z7486 u116 116),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3719,(R Z7734 u28 28),(R u65 Z71 65)⟩,⟨(R u84 Z1008 84),Z4778,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1714,Z5492,Z1714,Z1714⟩,⟨(R Z2584 u58 58),(R (R (R Z6997 u28 28) u44 44) u108 108),(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u7 Z340 7),Z3998,(R (R (R Z7838 u44 44) u108 108) u116 116),(R u7 Z340 7)⟩,⟨(R u71 Z1172 71),(R (R Z4944 u14 14) u78 78),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1857,(R Z5662 u102 102),Z1857,Z1857⟩,⟨(R u120 Z2914 120),Z7199,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R Z540 u79 79),Z4230,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1368,(R (R Z5024 u14 14) u78 78),Z1368,Z1368⟩,⟨(R u121 Z2117 121),Z6102,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3231,(R (R Z7392 u44 44) u108 108),Z3231,Z3231⟩⟩,⟨⟨Z804,Z4466,Z804,Z804⟩,⟨Z1557,(R Z5341 u102 102),Z1557,Z1557⟩,⟨Z2401,(R Z6839 u28 28),Z2401,Z2401⟩,⟨Z3491,(R (R Z7553 u44 44) u108 108),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3763,(R Z7754 u28 28),(R Z166 u20 20)⟩,⟨(R u117 Z1056 117),(R Z4827 u102 102),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1759 u102 102),Z5531,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2655,(R Z7025 u116 116),Z2655,Z2655⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4060 u14 14) u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u120 (R u84 Z1221 84) 120),(R (R Z4965 u14 14) u78 78),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R u54 Z1934 54),(R Z5723 u102 102),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u121 Z2955 121),(R (R Z7255 u28 28) u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z575,Z4282,Z575,Z575⟩,⟨Z1390,Z5193,Z1390,Z1390⟩,⟨(R Z2185 u108 108),(R (R Z6586 u44 44) u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3321,(R Z7442 u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u65 Z849 65),(R Z4534 u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1586,Z5376,Z1586,Z1586⟩,⟨Z2429,Z6860,Z2429,Z2429⟩,⟨Z3548,Z7599,Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3608,Z7661,(R u65 Z27 65)⟩,⟨(R u84 Z903 84),Z4667,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1638,Z5422,Z1638,Z1638⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6920,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R Z294 u78 78),Z3860,Z7786,(R Z294 u78 78)⟩,⟨Z1110,Z4882,Z1110,Z1110⟩,⟨Z1794,Z5586,Z1794,Z1794⟩,⟨(R u117 Z2761 117),(R (R Z7103 u44 44) u108 108),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4084 u14 14) u78 78),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u121 Z1277 121),(R (R Z4990 u14 14) u78 78),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u71 Z2021 71),Z5777,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3033 57),(R Z7292 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z644,Z4348,Z644,Z644⟩,⟨Z1447,Z5242,Z1447,Z1447⟩,⟨(R Z2237 u108 108),Z6749,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3382,Z7471,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3647,(R (R Z7708 u44 44) u108 108),(R u1 Z43 1)⟩,⟨(R u84 Z945 84),(R (R (R Z4740 u14 14) u78 78) u102 102),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1680,(R Z5457 u102 102),Z1680,Z1680⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6970,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u71 Z325 71),Z3939,Z7818,(R u71 Z325 71)⟩,⟨(R u7 Z1143 7),(R (R Z4928 u14 14) u78 78),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1825,Z5632,Z1825,Z1825⟩,⟨(R u120 (R u117 Z2854 117) 120),(R (R Z7163 u44 44) u108 108),(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩⟩,⟨⟨Z497,(R (R Z4104 u14 14) u78 78),Z497,Z497⟩,⟨Z1338,(R (R (R Z5010 u14 14) u78 78) u102 102),Z1338,Z1338⟩,⟨(R Z2078 u102 102),Z5838,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7364,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z764,Z4418,Z764,Z764⟩,⟨(R Z1499 u125 125),Z5286,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2332,Z6788,Z2332,Z2332⟩,⟨Z3437,(R Z7510 u116 116),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3737,(R (R Z7739 u28 28) u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R u84 Z1018 84) u116 116),Z4794,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1724,Z5498,Z1724,Z1724⟩,⟨(R Z2611 u118 118),(R (R Z7005 u44 44) u108 108),(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u7 Z344 7),Z4014,(R Z7846 u116 116),(R u7 Z344 7)⟩,⟨Z1184,(R (R Z4950 u14 14) u78 78),Z1184,Z1184⟩,⟨(R (R Z1868 u108 108) u116 116),Z5680,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R (R u120 (R Z2928 u118 118) 120) u128 128),Z7218,(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R u120 (R Z2928 u118 118) 120) u128 128)⟩⟩,⟨⟨(R Z545 u79 79),Z4251,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1373,(R (R Z5034 u14 14) u78 78),Z1373,Z1373⟩,⟨(R u121 Z2125 121),(R (R Z6334 u44 44) u108 108),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3254,(R (R Z7407 u44 44) u108 108),Z3254,Z3254⟩⟩,⟨⟨(R (R Z808 u78 78) u79 79),Z4478,(R (R Z808 u78 78) u79 79),(R (R Z808 u78 78) u79 79)⟩,⟨Z1562,Z5353,Z1562,Z1562⟩,⟨Z2407,(R Z6843 u28 28),Z2407,Z2407⟩,⟨Z3503,(R (R Z7563 u44 44) u108 108),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3799,(R (R Z7761 u28 28) u116 116),(R u84 Z186 84)⟩,⟨(R u117 Z1067 117),Z4837,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1763 u102 102),(R Z5535 u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2659,(R (R Z7033 u44 44) u108 108),Z2659,Z2659⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4065 u14 14) u78 78),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u84 Z1225 84),(R (R Z4969 u14 14) u78 78),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u7 Z1984 7),(R Z5732 u102 102),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2962 121),Z7262,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z583,Z4294,Z583,Z583⟩,⟨(R u84 Z1422 84),Z5202,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2189,(R (R Z6614 u44 44) u108 108),Z2189,Z2189⟩,⟨Z3326,(R Z7447 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z856 65),Z4570,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1594,Z5385,Z1594,Z1594⟩,⟨Z2435,Z6869,Z2435,Z2435⟩,⟨Z3566,(R (R Z7614 u44 44) u108 108),Z3566,Z3566⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33018 ok33018)
