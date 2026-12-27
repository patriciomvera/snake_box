import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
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
private def s34141 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408193) (lf 101166210727974) (lf 57349)) (node (lf 12013887651) (lf 98967589650476) (lf 12013887651) (lf 12013887651)) (node (lf 13624713411) (lf 1116992771199549494) (lf 13624713411) (lf 13624713411)) (node (lf 7047258211) (lf 936849886690279432) (lf 7047258211) (lf 7047258211))) (node (node (lf 1188989885118226438) (lf 3506547) (lf 8191246185913173721150) (lf 1188989885118226438)) (node (lf 90067113590792198824411146) (lf 123159530176596) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14698537163) (lf 963875879145504832) (lf 14698537163) (lf 14698537163)) (node (lf 1648386740300070958) (lf 7305658327697637818380) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 11879456905) (lf 17046683659) (lf 11879456905) (lf 11879456905)) (node (lf 1450129) (lf 8265006121918684200988) (lf 1450129) (lf 1450129)) (node (lf 14698569923) (lf 9371981942711529554020) (lf 14698569923) (lf 14698569923)) (node (lf 16712130745) (lf 7674638249566820237332) (lf 16712130745) (lf 16712130745))) (node (node (lf 120407060603027) (lf 123151745236999) (lf 120407060603027) (lf 120407060603027)) (node (lf 16711622837) (lf 8412670155297269645356) (lf 16711622837) (lf 16711622837)) (node (lf 14832853149) (lf 7305577260705321746440) (lf 14832853149) (lf 14832853149)) (node (lf 3293455) (lf 8560172038198548529174) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1335429) (lf 3162443) (lf 828759099868315690) (lf 1335429)) (node (lf 15369347237) (lf 12080185396) (lf 15369347237) (lf 15369347237)) (node (lf 125908377182403) (lf 8265096208204882935862) (lf 125908377182403) (lf 125908377182403)) (node (lf 1892455) (lf 8191246156226359771144) (lf 1892455) (lf 1892455))) (node (node (lf 9887652997286160605194) (lf 3441023) (lf 8560226107782356140102) (lf 9887652997286160605194)) (node (lf 103915728511147) (lf 125359358771296) (lf 103915728511147) (lf 103915728511147)) (node (lf 120960239304844) (lf 8412679173491640680512) (lf 120960239304844) (lf 120960239304844)) (node (lf 811091) (lf 891813890684928012) (lf 811091) (lf 811091))) (node (node (lf 10403111059) (lf 1116978478823964700) (lf 10403111059) (lf 10403111059)) (node (lf 1482805) (lf 8412697168098940895260) (lf 1482805) (lf 1482805)) (node (lf 52232641470535) (lf 1103490770289606676) (lf 52232641470535) (lf 52232641470535)) (node (lf 1720444884563509310) (lf 8560172037099036901396) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 121506572230797) (lf 117653516124167) (lf 121506572230797) (lf 121506572230797)) (node (lf 1564735) (lf 819754093060210740) (lf 1564735) (lf 1564735)) (node (lf 69825364451359) (lf 8191029983444245594120) (lf 69825364451359) (lf 69825364451359)) (node (lf 3326235) (lf 7305676349792728727578) (lf 3326235) (lf 3326235)))) (node (node (node (lf 2483101701) (lf 3359063) (lf 7453376415266868084784) (lf 2483101701)) (node (lf 12282355879) (lf 125356540198966) (lf 12282355879) (lf 12282355879)) (node (lf 98531217821735768159698950) (lf 9372062982216054931510) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 135805189808295) (lf 828743704692031500) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 385055) (lf 12080021515) (lf 385055) (lf 385055)) (node (lf 4228259887) (lf 8264916049926136627228) (lf 4228259887) (lf 4228259887)) (node (lf 14966972619) (lf 1144030862041055304) (lf 14966972619) (lf 14966972619)) (node (lf 2007269) (lf 1044912086746726412) (lf 2007269) (lf 2007269))) (node (node (lf 117110136283283) (lf 1116987274916986924) (lf 117110136283283) (lf 117110136283283)) (node (lf 9002857885867424645268) (lf 8264952087519248678956) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122609976533143) (lf 1103490773510832196) (lf 122609976533143) (lf 122609976533143)) (node (lf 17248821441) (lf 828747003898052630) (lf 17248821441) (lf 17248821441))) (node (node (lf 4228112407) (lf 1144031961552699403) (lf 4228112407) (lf 4228112407)) (node (lf 140200686117023) (lf 8412580087702768582708) (lf 140200686117023) (lf 140200686117023)) (node (lf 140202699612367) (lf 7674584199774221926408) (lf 140202699612367) (lf 140202699612367)) (node (lf 3260711) (lf 8560181047596826542106) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13221666949) (lf 3539297) (lf 936857586492899398) (lf 13221666949)) (node (lf 11879620745) (lf 117660629778496) (lf 11879620745) (lf 11879620745)) (node (lf 44535120437257) (lf 1144030862041055290) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257893) (lf 7453160222693544607756) (lf 15638257893) (lf 15638257893))) (node (node (lf 1695919) (lf 14362402902) (lf 1695919) (lf 1695919)) (node (lf 11215908654132681342992) (lf 7896026204447548293148) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1728595) (lf 8412697198885266473044) (lf 1728595) (lf 1728595)) (node (lf 16712130775) (lf 7674584206371291693076) (lf 16712130775) (lf 16712130775))) (node (node (lf 118209782145171) (lf 100059450884107) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015642841255) (lf 1144008871808286764) (lf 105015642841255) (lf 105015642841255)) (node (lf 1558297154224209946) (lf 7231754255613330292744) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3178761) (lf 7231889371298733047830) (lf 3178761) (lf 3178761))) (node (node (lf 1297089471254331408) (lf 1144039658134208523) (lf 1297089471254331408) (lf 1297089471254331408)) (node (lf 106115557171377) (lf 8412697181293080428596) (lf 106115557171377) (lf 106115557171377)) (node (lf 15101305041) (lf 7231889363602151653384) (lf 15101305041) (lf 15101305041)) (node (lf 3424565) (lf 7674737337554715590692) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 548869) (lf 3547567) (lf 7674728331454972461094) (lf 548869)) (node (lf 55528894275619) (lf 11543314476) (lf 55528894275619) (lf 55528894275619)) (node (lf 14161600707) (lf 8043645207327418089526) (lf 14161600707) (lf 14161600707)) (node (lf 7047258149) (lf 7231979435594699227144) (lf 7047258149) (lf 7047258149))) (node (node (lf 106507) (lf 3408249) (lf 8560289153779092930622) (lf 106507)) (node (lf 11611234467) (lf 139652204838996) (lf 11611234467) (lf 11611234467)) (node (lf 14027415693) (lf 1035933474257174592) (lf 14027415693) (lf 14027415693)) (node (lf 13503584176538181550126) (lf 747674511339733004) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1204243) (lf 85765799510027) (lf 1204243) (lf 1204243)) (node (lf 3959857203) (lf 981870486714122268) (lf 3959857203) (lf 3959857203)) (node (lf 186922681647172) (lf 1103478674856214536) (lf 186922681647172) (lf 186922681647172)) (node (lf 9445854497302812360888) (lf 891813891221798932) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 981871590655615114) (lf 126452897726522) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 32439015923739) (lf 8412679162496524402732) (lf 32439015923739) (lf 32439015923739)) (node (lf 1810645) (lf 8559955857719852957704) (lf 1810645) (lf 1810645)) (node (lf 3277077) (lf 8560181045397803286550) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1335431) (lf 3293515) (lf 8560181056392919564330) (lf 1335431)) (node (lf 125906229436549) (lf 123157382692916) (lf 125906229436549) (lf 125906229436549)) (node (lf 125908377182341) (lf 8412679167994082541622) (lf 125908377182341) (lf 125908377182341)) (node (lf 61029808365607) (lf 8560199052099731406856) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 11611021453) (lf 105562176487435) (lf 8560289163674697580624) (lf 11611021453)) (node (lf 103915460059277) (lf 126459138850916) (lf 103915460059277) (lf 103915460059277)) (node (lf 6376005711) (lf 9150566950839874437184) (lf 6376005711) (lf 6376005711)) (node (lf 2023669) (lf 101164465897484) (lf 2023669) (lf 2023669))) (node (node (lf 14161240211) (lf 864785690750451723) (lf 14161240211) (lf 14161240211)) (node (lf 1387137825643986964) (lf 8486511165991677591580) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 65426780905495) (lf 1103509463061299236) (lf 65426780905495) (lf 65426780905495)) (node (lf 1153061708849987774) (lf 8191246162823429537812) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 990895282651873428) (lf 981901276059746388) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 35738356211743) (lf 8412535051706494795828) (lf 35738356211743) (lf 35738356211743)) (node (lf 105785658223678075989245982) (lf 828747002958528520) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3490077) (lf 8560054946807259938842) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630618117) (lf 3391835) (lf 891817192172601406) (lf 4630618117)) (node (lf 8486322024707295297670) (lf 12885426234) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 963883583311200390) (lf 981890277923356730) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 9076843046387410583718) (lf 7453151215494289850380) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1187975) (lf 1105978) (lf 1187975) (lf 1187975)) (node (lf 7449468971) (lf 7084360458003596869660) (lf 7449468971) (lf 7449468971)) (node (lf 53331750363153) (lf 1026940568519524424) (lf 53331750363153) (lf 53331750363153)) (node (lf 8523817079) (lf 7453160227091591118868) (lf 8523817079) (lf 8523817079))) (node (node (lf 117110136283269) (lf 864790088797028363) (lf 117110136283269) (lf 117110136283269)) (node (lf 65425170161687) (lf 7084369473998944649260) (lf 65425170161687) (lf 65425170161687)) (node (lf 16711950551) (lf 1103509465343000646) (lf 16711950551) (lf 16711950551)) (node (lf 3219847) (lf 6125057705276382412822) (lf 3219847) (lf 3219847))) (node (node (lf 12819095707) (lf 1144034161180262490) (lf 12819095707) (lf 12819095707)) (node (lf 1144019871287656622) (lf 1008905279020531764) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 9371954918371161194702) (lf 6272640657369000624136) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3195179) (lf 8560036937906308562980) (lf 3195179) (lf 3195179)))) (node (node (node (lf 188423) (lf 3228009) (lf 936859785516154954) (lf 188423)) (node (lf 15637717129) (lf 126456722931776) (lf 15637717129) (lf 15637717129)) (node (lf 12101532530700077023240) (lf 1144031961552699450) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 16712016101) (lf 675616917301673996) (lf 16712016101) (lf 16712016101))) (node (node (lf 139277) (lf 14630871130) (lf 139277) (lf 139277)) (node (lf 11879702701) (lf 8486322014807327686684) (lf 11879702701) (lf 11879702701)) (node (lf 6107619411) (lf 8486511196778003169364) (lf 6107619411) (lf 6107619411)) (node (lf 17114783927) (lf 7231871355800711905300) (lf 17114783927) (lf 17114783927))) (node (node (lf 963870385950048390) (lf 963870384875814966) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 7010591510958326464662) (lf 8265006130714777223212) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510733373595) (lf 8190984947447971807240) (lf 121510733373595) (lf 121510733373595)) (node (lf 3293449) (lf 7674638250666331865110) (lf 3293449) (lf 3293449))) (node (node (lf 1335331) (lf 100066027552796) (lf 1335331) (lf 1335331)) (node (lf 1153027620231151800) (lf 9150593965840568942644) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6913040483) (lf 8560054936911655288840) (lf 6913040483) (lf 6913040483)) (node (lf 3408183) (lf 828755801064947750) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 548875) (lf 3211591) (lf 7453376409769309945894) (lf 548875)) (node (lf 10773348923200854310916) (lf 123156845821996) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1613893) (lf 9150449851752004452406) (lf 1613893) (lf 1613893)) (node (lf 128108474425541) (lf 8560145008904202862600) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 1155211) (lf 3506553) (lf 8560181070686570725444) (lf 1155211)) (node (lf 26941055131685) (lf 126458199326806) (lf 26941055131685) (lf 26941055131685)) (node (lf 14832771269) (lf 8043735284817523802176) (lf 14832771269) (lf 14832771269)) (node (lf 17181769936) (lf 7453250294686092181516) (lf 17181769936) (lf 17181769936))) (node (node (lf 5570207763) (lf 963856091224653852) (lf 5570207763) (lf 5570207763)) (node (lf 3959840803) (lf 1144000075715379228) (lf 3959840803) (lf 3959840803)) (node (lf 186922681532436) (lf 1103496267042521096) (lf 186922681532436) (lf 186922681532436)) (node (lf 2007261) (lf 101165002768404) (lf 2007261) (lf 2007261))) (node (node (lf 1946378261) (lf 963875879145439243) (lf 1946378261) (lf 1946378261)) (node (lf 1414162721943142426) (lf 8486484153190006341676) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 53332690034775) (lf 6124994647185017716744) (lf 53332690034775) (lf 53332690034775)) (node (lf 3277079) (lf 8560289131788860375062) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597579) (lf 3244369) (lf 891813893100847152) (lf 1597579)) (node (lf 56628540137507) (lf 139650057355316) (lf 56628540137507) (lf 56628540137507)) (node (lf 56629748359235) (lf 8412697182392592056374) (lf 56629748359235) (lf 56629748359235)) (node (lf 108203214782563847118798918) (lf 8560289124092278980616) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 6346382602072256233604) (lf 10469212167) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 846773498580123812) (lf 139654620758136) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 7449731147) (lf 9371954901322555981888) (lf 7449731147) (lf 7449731147)) (node (lf 2023651) (lf 7305793435686459179020) (lf 2023651) (lf 2023651))) (node (node (lf 46732801122323) (lf 981879282806915079) (lf 46732801122323) (lf 46732801122323)) (node (lf 103916265447589) (lf 9371972895929856196636) (lf 103916265447589) (lf 103916265447589)) (node (lf 14430134471) (lf 134702523875376) (lf 14430134471) (lf 14430134471)) (node (lf 2105599) (lf 8191264177221939052564) (lf 2105599) (lf 2105599))) (node (node (lf 1302559) (lf 1008922874092453972) (lf 1302559) (lf 1302559)) (node (lf 69823216705583) (lf 1008905279020417076) (lf 69823216705583) (lf 69823216705583)) (node (lf 123710025195679) (lf 7674539163777948139528) (lf 123710025195679) (lf 123710025195679)) (node (lf 3244321) (lf 891813891624452122) (lf 3244321) (lf 3244321)))) (node (node (node (lf 9463472261) (lf 3162463) (lf 1044939579503476798) (lf 9463472261)) (node (lf 15637733541) (lf 14630469690) (lf 15637733541) (lf 15637733541)) (node (lf 8486466157489704943750) (lf 1116998268757737530) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66527500755045) (lf 666609718046916620) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1302667) (lf 12886007872) (lf 1302667) (lf 1302667)) (node (lf 11879702699) (lf 8264952078723155656732) (lf 11879702699) (lf 11879702699)) (node (lf 12396644407632502259728) (lf 1117015860944044104) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8523800679) (lf 675621315348185108) (lf 8523800679) (lf 8523800679))) (node (node (lf 954862087049461892) (lf 981883683873701940) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 11437512784544503578646) (lf 8264961094718503436332) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 136354475983060) (lf 5460866824533992112136) (lf 136354475983060) (lf 136354475983060)) (node (lf 3285391) (lf 7674584207470803320854) (lf 3285391) (lf 3285391))) (node (node (lf 14966841503) (lf 1035951068658057312) (lf 14966841503) (lf 14966841503)) (node (lf 1144019320927797406) (lf 8265096207105371308084) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 9371954918370892693662) (lf 7231871349203642138632) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3326251) (lf 7231916400593078714404) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1237127) (lf 3260783) (lf 1044957171689521246) (lf 1237127)) (node (lf 15637880969) (lf 14630469704) (lf 15637880969) (lf 15637880969)) (node (lf 1486230763019452426) (lf 1026943867054456890) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 15235375275) (lf 7010456379322219577356) (lf 15235375275) (lf 15235375275))) (node (node (lf 3288473609) (lf 15301640199) (lf 3288473609) (lf 3288473609)) (node (lf 12953460909) (lf 963856087936090140) (lf 12953460909) (lf 12953460909)) (node (lf 6107586579) (lf 8412724221582542372950) (lf 6107586579) (lf 6107586579)) (node (lf 9372063017957162926262) (lf 8191102047635353419796) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 50031738724379) (lf 1116992771199516683) (lf 50031738724379) (lf 50031738724379)) (node (lf 9076653869361651826838) (lf 963864884029227052) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 999920078253867210) (lf 5682263782215928414216) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3244301) (lf 999900282413105174) (lf 3244301) (lf 3244301))) (node (node (lf 3422871587) (lf 116558702215196) (lf 3422871587) (lf 3422871587)) (node (lf 1597507) (lf 9371972909123995729972) (lf 1597507) (lf 1597507)) (node (lf 15369789635) (lf 7674638242969750470664) (lf 15369789635) (lf 15369789635)) (node (lf 3359035) (lf 7305703377987562766374) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342663) (lf 891803993067012134) (lf 77978150488493595035746308)) (node (lf 15369281699) (lf 139649520484396) (lf 15369281699) (lf 15369281699)) (node (lf 11953940559313576148996) (lf 1008906378532159542) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1099005867797004484) (lf 8560172030501967134728) (lf 1099005867797004484) (lf 1099005867797004484))) (node (node (lf 1155085) (lf 3416479) (lf 8560289157077627813956) (lf 1155085)) (node (lf 3020251173) (lf 125358956118106) (lf 3020251173) (lf 3020251173)) (node (lf 120960239354052) (lf 9150539929242110165056) (lf 120960239354052) (lf 120960239354052)) (node (lf 140753059315888) (lf 7231916387398939181068) (lf 140753059315888) (lf 140753059315888))) (node (node (lf 10134659219) (lf 1026906486007955484) (lf 10134659219) (lf 10134659219)) (node (lf 12148170899) (lf 8043744272225569259548) (lf 12148170899) (lf 12148170899)) (node (lf 14832803989) (lf 134702523580428) (lf 14832803989) (lf 14832803989)) (node (lf 2089087) (lf 7305793440084505690132) (lf 2089087) (lf 2089087))) (node (node (lf 1279038238836817932) (lf 1035933476472012864) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12685058221) (lf 9150620983040286703660) (lf 12685058221) (lf 12685058221)) (node (lf 69825498701903) (lf 7231799291609604079624) (lf 69825498701903) (lf 69825498701903)) (node (lf 3195163) (lf 828753601236353050) (lf 3195163) (lf 3195163)))) (node (node (node (lf 7158066364012550996100) (lf 3391829) (lf 8560145030894435418160) (lf 7158066364012550996100)) (node (lf 10847144912193109417990) (lf 116560447045686) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 56630687883331) (lf 9371954895824997842998) (lf 56630687883331) (lf 56630687883331)) (node (lf 128108608643239) (lf 6051198665889813790732) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 647185) (lf 11543830572) (lf 647185) (lf 647185)) (node (lf 846773498580074636) (lf 7084324429206577840156) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14027448523) (lf 9372062987713613070400) (lf 14027448523) (lf 14027448523)) (node (lf 1859763) (lf 8560181039900245147660) (lf 1859763) (lf 1859763))) (node (node (lf 46732801122309) (lf 1026915282100977708) (lf 46732801122309) (lf 46732801122309)) (node (lf 9002857885867424759972) (lf 810742495758942252) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14967038103) (lf 134703463465030) (lf 14967038103) (lf 14967038103)) (node (lf 17249018081) (lf 8560226080294565445652) (lf 17249018081) (lf 17249018081))) (node (node (lf 778271) (lf 981902375571374166) (lf 778271) (lf 778271)) (node (lf 106115691372719) (lf 7822284277342989189172) (lf 106115691372719) (lf 106115691372719)) (node (lf 140202833862815) (lf 6493992579054663139336) (lf 140202833862815) (lf 140202833862815)) (node (lf 3227941) (lf 7305793443383040573466) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10000375941) (lf 3408225) (lf 999906881764573252) (lf 10000375941)) (node (lf 12416508041) (lf 16643981370) (lf 12416508041) (lf 12416508041)) (node (lf 57729796874311) (lf 125351037042746) (lf 57729796874311) (lf 57729796874311)) (node (lf 1621353597059760200) (lf 6493929530858903093260) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1433735) (lf 1105992) (lf 1433735) (lf 1433735)) (node (lf 12819226795) (lf 9371756723147742019612) (lf 12819226795) (lf 12819226795)) (node (lf 1843409) (lf 1144040757645852744) (lf 1843409) (lf 1843409)) (node (lf 7986798647) (lf 7674539170375017906196) (lf 7986798647) (lf 7986798647))) (node (node (lf 10256632915856606773254) (lf 1035926879402246196) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105015777091751) (lf 94562832302124) (lf 105015777091751) (lf 105015777091751)) (node (lf 1794139) (lf 6124949611188743929864) (lf 1794139) (lf 1794139)) (node (lf 3449251) (lf 7305658333195195957270) (lf 3449251) (lf 3449251))) (node (node (lf 6509797393) (lf 1035953267681312868) (lf 6509797393) (lf 6509797393)) (node (lf 106115691421881) (lf 8265105214304626065460) (lf 106115691421881) (lf 106115691421881)) (node (lf 193520556818512) (lf 8560036922513145774088) (lf 193520556818512) (lf 193520556818512)) (node (lf 3260721) (lf 936849888569327652) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1188959098322862084) (lf 3482023) (lf 7674728344649111994430) (lf 1188959098322862084)) (node (lf 1044936279761125512) (lf 16643981384) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1695947) (lf 1144039658134208570) (lf 1695947) (lf 1695947)) (node (lf 15168258218) (lf 693631315811188748) (lf 15168258218) (lf 15168258218))) (node (node (lf 5436219409) (lf 15435874315) (lf 5436219409) (lf 5436219409)) (node (lf 12953460909) (lf 1116978477548388380) (lf 12953460909) (lf 12953460909)) (node (lf 14295916691) (lf 9371954915616207143002) (lf 14295916691) (lf 14295916691)) (node (lf 25233924214) (lf 828759098391920660) (lf 25233924214) (lf 25233924214))) (node (node (lf 85232590831888008332066826) (lf 105557411708939) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953526455) (lf 1144008871808401452) (lf 12953526455) (lf 12953526455)) (node (lf 999919527894007962) (lf 6493920521460625080328) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3162383) (lf 7305793441184017317910) (lf 3162383) (lf 3162383))) (node (node (lf 11476967587) (lf 125354795368476) (lf 11476967587) (lf 11476967587)) (node (lf 5570617411) (lf 963870381587251254) (lf 5570617411) (lf 5570617411)) (node (lf 15504007331) (lf 855785093397463048) (lf 15504007331) (lf 15504007331)) (node (lf 3522875) (lf 909828290939273254) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 90117) (lf 3440961) (lf 7305766428382346068006) (lf 90117)) (node (lf 15235113123) (lf 100067101294636) (lf 15235113123) (lf 15235113123)) (node (lf 14161584323) (lf 864791188845625398) (lf 14161584323) (lf 14161584323)) (node (lf 6778806341) (lf 999900281473581064) (lf 6778806341) (lf 6778806341))) (node (node (lf 9731907717) (lf 3539315) (lf 8560181067388035842110) (lf 9731907717)) (node (lf 10994466657705893576714) (lf 125358553464916) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14698504387) (lf 981890277923422272) (lf 14698504387) (lf 14698504387)) (node (lf 1648378493358686254) (lf 7453232280287582666764) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 14026940553) (lf 17046790270) (lf 14026940553) (lf 14026940553)) (node (lf 12953460881) (lf 9371810766343270563868) (lf 12953460881) (lf 12953460881)) (node (lf 14698569875) (lf 1103463281693196296) (lf 14698569875) (lf 14698569875)) (node (lf 17249018089) (lf 792714905660030996) (lf 17249018089) (lf 17249018089))) (node (node (lf 120407194820755) (lf 123151745237003) (lf 120407194820755) (lf 120407194820755)) (node (lf 16711688377) (lf 8486457131592242069548) (lf 16711688377) (lf 16711688377)) (node (lf 15101305045) (lf 7453151213295266594824) (lf 15101305045) (lf 15101305045)) (node (lf 3326223) (lf 882787997719232534) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1597573) (lf 3195211) (lf 7231916403891613597738) (lf 1597573)) (node (lf 12148056197) (lf 116560312827956) (lf 12148056197) (lf 12148056197)) (node (lf 15369674949) (lf 8412670160794827784246) (lf 15369674949) (lf 15369674949)) (node (lf 61029942616135) (lf 8560181037701221892104) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 9731940485) (lf 3506559) (lf 8560289158177139441734) (lf 9731940485)) (node (lf 97318390292621) (lf 126458870415456) (lf 97318390292621) (lf 97318390292621)) (node (lf 1695823) (lf 9371909865326282195008) (lf 1695823) (lf 1695823)) (node (lf 811059) (lf 909828289194442764) (lf 811059) (lf 811059))) (node (node (lf 12013723795) (lf 810742494416699403) (lf 12013723795) (lf 12013723795)) (node (lf 29140480991253) (lf 9150566931048665137180) (lf 29140480991253) (lf 29140480991253)) (node (lf 47834326425623) (lf 1103489670912180246) (lf 47834326425623) (lf 47834326425623)) (node (lf 141304358756543) (lf 882786898207604756) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 103914386137229) (lf 123154362794056) (lf 103914386137229) (lf 103914386137229)) (node (lf 35738356244535) (lf 7822239241346715402292) (lf 35738356244535) (lf 35738356244535)) (node (lf 105784551419033653416149022) (lf 8559964864919107715080) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3375389) (lf 7453250302382673575962) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630585349) (lf 3424599) (lf 7674737344151785357360) (lf 4630585349)) (node (lf 15503581351) (lf 126456051843126) (lf 15503581351) (lf 15503581351)) (node (lf 127007486173379) (lf 105557948629050) (lf 127007486173379) (lf 127007486173379)) (node (lf 1108013067185963206) (lf 7010429357724455305228) (lf 1108013067185963206) (lf 1108013067185963206))) (node (node (lf 647199) (lf 12080734260) (lf 647199) (lf 647199)) (node (lf 7449485359) (lf 9371720694350722990108) (lf 7449485359) (lf 7449485359)) (node (lf 14966972615) (lf 981902372551442504) (lf 14966972615) (lf 14966972615)) (node (lf 2007253) (lf 6124994653782087483412) (lf 2007253) (lf 2007253))) (node (node (lf 99516339626117) (lf 1144008871808172039) (lf 99516339626117) (lf 99516339626117)) (node (lf 1499191) (lf 8486313016404165951532) (lf 1499191) (lf 1499191)) (node (lf 9076798001593970114710) (lf 1103492972668338246) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3162371) (lf 7231817313704694988822) (lf 3162371) (lf 3162371))) (node (node (lf 6375596055) (lf 1008926172627337306) (lf 6375596055) (lf 6375596055)) (node (lf 140200551833775) (lf 9150449850652492824628) (lf 140200551833775) (lf 140200551833775)) (node (lf 140202699612319) (lf 8191093033839028895752) (lf 140202699612319) (lf 140202699612319)) (node (lf 3309863) (lf 828753601907441700) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221798021) (lf 3375461) (lf 999907981276201030) (lf 13221798021)) (node (lf 15637815461) (lf 119859653066816) (lf 15637815461) (lf 15637815461)) (node (lf 57729259970569) (lf 981902372551442490) (lf 57729259970569) (lf 57729259970569)) (node (lf 16712016103) (lf 7674521151578461880332) (lf 16712016103) (lf 16712016103))) (node (node (lf 7600842271574581133446) (lf 14362001419) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1369121227842879504) (lf 8043600157037493141532) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 5839167571) (lf 9150566961834990714964) (lf 5839167571) (lf 5839167571)) (node (lf 16712130743) (lf 8191093040436098662420) (lf 16712130743) (lf 16712130743))) (node (node (lf 118209782210711) (lf 864791188308672523) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015642841239) (lf 864785691287486508) (lf 105015642841239) (lf 105015642841239)) (node (lf 1558295504352788506) (lf 7305541231908302716936) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3211529) (lf 7305676347593705472022) (lf 3211529) (lf 3211529))) (node (node (lf 10625756967207314882576) (lf 1117019160485757030) (lf 10625756967207314882576) (lf 10625756967207314882576)) (node (lf 141300197695665) (lf 8486484157588052852788) (lf 141300197695665) (lf 141300197695665)) (node (lf 17248821457) (lf 7305676339897124077576) (lf 17248821457) (lf 17248821457)) (node (lf 3506485) (lf 8191246171619522560036) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 548871) (lf 3195205) (lf 8191237165519779430438) (lf 548871)) (node (lf 29140078338053) (lf 116559775957036) (lf 29140078338053) (lf 29140078338053)) (node (lf 15235342531) (lf 8265006136212335362102) (lf 15235342531) (lf 15235342531)) (node (lf 57731139018789) (lf 7305766411889671651336) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 221195) (lf 3424633) (lf 7453376426261984362564) (lf 221195)) (node (lf 11745452195) (lf 119861129461846) (lf 11745452195) (lf 11745452195)) (node (lf 14832722117) (lf 1116998268757803072) (lf 14832722117) (lf 14832722117)) (node (lf 17248886993) (lf 828755799320117260) (lf 17248886993) (lf 17248886993))) (node (node (lf 1543675923) (lf 85770967253020) (lf 1543675923) (lf 1543675923)) (node (lf 3557187603) (lf 1008892084880998428) (lf 3557187603) (lf 3557187603)) (node (lf 186922681647124) (lf 134702523547656) (lf 186922681647124) (lf 186922681647124)) (node (lf 2105589) (lf 909828289731313684) (lf 2105589) (lf 2105589))) (node (node (lf 981870491076804746) (lf 136347495383051) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1414164371814629418) (lf 9371909854331165917228) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14832803997) (lf 666607519023661064) (lf 14832803997) (lf 14832803997)) (node (lf 3162391) (lf 7674755344256643710998) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597575) (lf 3342667) (lf 891806192090267690) (lf 1597575)) (node (lf 8412526040113556504708) (lf 125356405981236) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1026937276495052932) (lf 8486466144289054965814) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 56631493189671) (lf 8191291192222633558024) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 95118293049477) (lf 117656804573195) (lf 1044957166723465310) (lf 95118293049477)) (node (lf 97318390243469) (lf 136354743648356) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449747535) (lf 8412724209487914467392) (lf 7449747535) (lf 7449747535)) (node (lf 2007267) (lf 7305766414088694906892) (lf 2007267) (lf 2007267))) (node (node (lf 7748434236364146507923) (lf 954857684640038919) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 169328347742228) (lf 9150593952646429409308) (lf 169328347742228) (lf 169328347742228)) (node (lf 12618104422856248672326) (lf 134702523793446) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 140754602934462) (lf 8560181044298291658772) (lf 140754602934462) (lf 140754602934462))) (node (node (lf 990895282651873420) (lf 1008922871206674439) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 69823350956087) (lf 9371765743541136310324) (lf 69823350956087) (lf 69823350956087)) (node (lf 123710025195735) (lf 7231817306008113594376) (lf 123710025195735) (lf 123710025195735)) (node (lf 3522845) (lf 765696606430642202) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2483200005) (lf 3440987) (lf 909831590682116158) (lf 2483200005)) (node (lf 11879637157) (lf 589882) (lf 11879637157) (lf 11879637157)) (node (lf 1035941177349128326) (lf 1008911876090232890) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1108013067185733798) (lf 7674512144379207122956) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 1302673) (lf 475147) (lf 1302673) (lf 1302673)) (node (lf 4228243495) (lf 810733699665920028) (lf 4228243495) (lf 4228243495)) (node (lf 12396644407632502259728) (lf 1117012562409111624) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8121147495) (lf 7674521155976508391444) (lf 8121147495) (lf 8121147495))) (node (node (lf 810733704834072708) (lf 98965106786356) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 65424633159703) (lf 819749695013699628) (lf 65424633159703) (lf 65424633159703)) (node (lf 16711950549) (lf 134703462858822) (lf 16711950549) (lf 16711950549)) (node (lf 3227907) (lf 6493992586751244533782) (lf 3227907) (lf 3227907))) (node (node (lf 14966579355) (lf 1026943867054456839) (lf 14966579355) (lf 14966579355)) (node (lf 1144019871287656606) (lf 1026919677798449204) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 8265145767599913156766) (lf 6494001586253917896712) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3244331) (lf 828755800930730020) (lf 3244331) (lf 3244331)))) (node (node (node (lf 319495) (lf 3309929) (lf 111063023337546) (lf 319495)) (node (lf 12416589961) (lf 136352327729216) (lf 12416589961) (lf 12416589961)) (node (lf 12101532530700077006856) (lf 1008926169741606970) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 1908965) (lf 6125012663782550487052) (lf 1908965) (lf 1908965))) (node (node (lf 3288473613) (lf 15033491552) (lf 3288473613) (lf 3288473613)) (node (lf 11879702701) (lf 9371765730346996776988) (lf 11879702701) (lf 11879702701)) (node (lf 5839151171) (lf 9150593983432754987092) (lf 5839151171) (lf 5839151171)) (node (lf 16577781975) (lf 7305658332095684329492) (lf 16577781975) (lf 16577781975))) (node (node (lf 963870386419851398) (lf 981884783385329718) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 9076653869361651925158) (lf 8486367059599694495788) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610245066955) (lf 8559919828922833928200) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326217) (lf 855785094336987158) (lf 3326217) (lf 3326217))) (node (node (lf 2617548835) (lf 10469457948) (lf 2617548835) (lf 2617548835)) (node (lf 1153027620231151792) (lf 9371954894725486215220) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 6778806339) (lf 828759097586614280) (lf 6778806339) (lf 6778806339)) (node (lf 3424567) (lf 7305676356389798494246) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 286739) (lf 3227975) (lf 7674737338654227218470) (lf 286739)) (node (lf 10773348927598900822020) (lf 125355869110316) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 46734143692867) (lf 9371810780636921724982) (lf 46734143692867) (lf 46734143692867)) (node (lf 128108474425509) (lf 7305793433487435923464) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 1269899) (lf 3539321) (lf 891820485741428804) (lf 1269899)) (node (lf 26941055131661) (lf 136353804124246) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027366541) (lf 8265096213702441074752) (lf 14027366541) (lf 14027366541)) (node (lf 17181769904) (lf 8191120057635816423436) (lf 17181769904) (lf 17181769904))) (node (node (lf 1812127763) (lf 963856087935844363) (lf 1812127763) (lf 1812127763)) (node (lf 3959840787) (lf 8265096193911231774748) (lf 3959840787) (lf 3959840787)) (node (lf 14295916741) (lf 1103503963624030216) (lf 14295916741) (lf 14295916741)) (node (lf 2007229) (lf 7305766418486741418004) (lf 2007229) (lf 2007229))) (node (node (lf 1946378253) (lf 981890277923356683) (lf 1946378253) (lf 1946378253)) (node (lf 12953559221) (lf 9150566939844758159404) (lf 12953559221) (lf 12953559221)) (node (lf 53332690034767) (lf 6272568599774962565128) (lf 53332690034767) (lf 53332690034767)) (node (lf 3293463) (lf 1044917584304865302) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1335443) (lf 3260753) (lf 936849889374634032) (lf 1335443)) (node (lf 56628540203047) (lf 12214288438) (lf 56628540203047) (lf 56628540203047)) (node (lf 47834058006599) (lf 9150566945342316298294) (lf 47834058006599) (lf 47834058006599)) (node (lf 108203214782563847118798886) (lf 1044909887723470856) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 139275) (lf 10470088732) (lf 139275) (lf 139275)) (node (lf 792728653582860428) (lf 6641602571436743295004) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6375989319) (lf 8486529200181396406336) (lf 6375989319) (lf 6375989319)) (node (lf 2023635) (lf 8560172032700990390284) (lf 2023635) (lf 2023635))) (node (node (lf 29139004465157) (lf 981879286095626284) (lf 29139004465157) (lf 29139004465157)) (node (lf 103916265447573) (lf 6715425585324827770924) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430134423) (lf 1103490772168654896) (lf 14430134423) (lf 14430134423)) (node (lf 17249067233) (lf 8560199058696801173524) (lf 17249067233) (lf 17249067233))) (node (node (lf 253979) (lf 1035944471588290644) (lf 253979) (lf 253979)) (node (lf 69823216672815) (lf 1026919677798334516) (lf 69823216672815) (lf 69823216672815)) (node (lf 140202833862871) (lf 8559982879317617229832) (lf 140202833862871) (lf 140202833862871)) (node (lf 3277089) (lf 909828290133966874) (lf 3277089) (lf 3277089)))) (node (node (node (lf 10000343173) (lf 3277151) (lf 104465953570878) (lf 10000343173)) (node (lf 12416589991) (lf 15033172026) (lf 12416589991) (lf 12416589991)) (node (lf 44535120453701) (lf 1144019866924613690) (lf 44535120453701) (lf 44535120453701)) (node (lf 57731273498697) (lf 6051207673089068548108) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1433739) (lf 12885426187) (lf 1433739) (lf 1433739)) (node (lf 11879702695) (lf 8412526031313100505116) (lf 11879702695) (lf 11879702695)) (node (lf 15101206735) (lf 1035953265466703944) (lf 15101206735) (lf 15101206735)) (node (lf 8523800663) (lf 6493947549655459119124) (lf 8523800663) (lf 8523800663))) (node (node (lf 7822230220957683957892) (lf 981883680853491723) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11437512780695877238806) (lf 8412535047308448284716) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 16644751572) (lf 5534653800828964536328) (lf 16644751572) (lf 16644751572)) (node (lf 3293443) (lf 8191093041535610290198) (lf 3293443) (lf 3293443))) (node (node (lf 4362330141) (lf 1117015861950873696) (lf 4362330141) (lf 4362330141)) (node (lf 1581121) (lf 8412670159695316156468) (lf 1581121) (lf 1581121)) (node (lf 9371950412022486253726) (lf 7305658325498614562824) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3178801) (lf 7305703376888051138596) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1368199) (lf 3285391) (lf 122058139615326) (lf 1368199)) (node (lf 828759099600830600) (lf 15033172040) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1486237360290619402) (lf 1035951066443415610) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 1851594) (lf 7305604284502109274124) (lf 1851594) (lf 1851594))) (node (node (lf 5435957257) (lf 15301927012) (lf 5435957257) (lf 5435957257)) (node (lf 11879686289) (lf 981870486714007580) (lf 11879686289) (lf 11879686289)) (node (lf 14430150867) (lf 9371954913417183887446) (lf 14430150867) (lf 14430150867)) (node (lf 2039929) (lf 8560036929110215540756) (lf 2039929) (lf 2039929))) (node (node (lf 50031738740763) (lf 1144014369970962486) (lf 50031738740763) (lf 50031738740763)) (node (lf 9076653868811560468630) (lf 981879282807144492) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 999920078253867162) (lf 6051198663690790535176) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3260685) (lf 7674701301061115166742) (lf 3260685) (lf 3260685))) (node (node (lf 6644097059) (lf 117658213859356) (lf 6644097059) (lf 6644097059)) (node (lf 4765294659) (lf 864791188308705334) (lf 4765294659) (lf 4765294659)) (node (lf 15369789603) (lf 8191147077034557440008) (lf 15369789603) (lf 15369789603)) (node (lf 3391803) (lf 855785095410728998) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1106053) (lf 3424585) (lf 936839989340799014) (lf 1106053)) (node (lf 125906229436579) (lf 100067638165556) (lf 125906229436579) (lf 125906229436579)) (node (lf 97926681115941660810297348) (lf 1026920777310076982) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1099005867797004452) (lf 882780301137838088) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 80999653353768227677749252) (lf 3359103) (lf 1044942873072304196) (lf 80999653353768227677749252)) (node (lf 26941055082509) (lf 126458467762266) (lf 26941055082509) (lf 26941055082509)) (node (lf 114362766885004) (lf 9371900858127027437632) (lf 114362766885004) (lf 114362766885004)) (node (lf 974947) (lf 7305703363693911605260) (lf 974947) (lf 974947))) (node (node (lf 10403094675) (lf 1035913685262712860) (lf 10403094675) (lf 10403094675)) (node (lf 12282388643) (lf 8265105201110486532124) (lf 12282388643) (lf 12282388643)) (node (lf 14295802005) (lf 1103490769752735756) (lf 14295802005) (lf 14295802005)) (node (lf 69826438225983) (lf 7453367392674450538516) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 86322065875085) (lf 1116998269764829248) (lf 86322065875085) (lf 86322065875085)) (node (lf 12685058205) (lf 9371981911925203976236) (lf 12685058205) (lf 12685058205)) (node (lf 69825498701855) (lf 7305586267904576503816) (lf 69825498701855) (lf 69825498701855)) (node (lf 3244315) (lf 7231871359099246788634) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1089541) (lf 3424597) (lf 7305793455477668479024) (lf 1089541)) (node (lf 88859811120685952352403462) (lf 117659958689846) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98530627489893313900199942) (lf 8486529194683838267446) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 135805324288199) (lf 6124985642184786214924) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 253963) (lf 11543085067) (lf 253963) (lf 253963)) (node (lf 1433647) (lf 774704902646890524) (lf 1433647) (lf 1433647)) (node (lf 14027448519) (lf 981901273039798344) (lf 14027448519) (lf 14027448519)) (node (lf 1728691) (lf 891789699415851020) (lf 1728691) (lf 1728691))) (node (node (lf 10182981046450943836164) (lf 1026915282369413164) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9002857885867424759956) (lf 7822230229749414133804) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16577650887) (lf 134704134553680) (lf 16577650887) (lf 16577650887)) (node (lf 17249018049) (lf 936830093736149012) (lf 17249018049) (lf 17249018049))) (node (node (lf 2080595991) (lf 1008923973335646294) (lf 2080595991) (lf 2080595991)) (node (lf 106115691372703) (lf 7896071253637961613364) (lf 106115691372703) (lf 106115691372703)) (node (lf 122610245099727) (lf 828752500516749320) (lf 122610245099727) (lf 122610245099727)) (node (lf 3162407) (lf 7674728324857902694426) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11074117765) (lf 3440993) (lf 1044942878038360132) (lf 11074117765)) (node (lf 15637880999) (lf 17046683706) (lf 15637880999) (lf 15637880999)) (node (lf 44535120453641) (lf 139646433034298) (lf 44535120453641) (lf 44535120453641)) (node (lf 1621361843598311496) (lf 828744804203675660) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 1695879) (lf 589835) (lf 1695879) (lf 1695879)) (node (lf 12819226791) (lf 819740897981153308) (lf 12819226791) (lf 12819226791)) (node (lf 15101206673) (lf 1144050653250650184) (lf 15101206673) (lf 15101206673)) (node (lf 7986667575) (lf 8191048004439824875540) (lf 7986667575) (lf 7986667575))) (node (node (lf 10256777031044682629126) (lf 1116991672695062580) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 105015777091735) (lf 954857684640153644) (lf 105015777091735) (lf 105015777091735)) (node (lf 52232909840411) (lf 6272523563778688778248) (lf 52232909840411) (lf 52232909840411)) (node (lf 3514795) (lf 7674593214670058078230) (lf 3514795) (lf 3514795))) (node (node (lf 6510092317) (lf 1117018060974129252) (lf 6510092317) (lf 6510092317)) (node (lf 106115691421873) (lf 8412679166894570913844) (lf 106115691421873) (lf 106115691421873)) (node (lf 15101321437) (lf 747672312316477448) (lf 15101321437) (lf 15101321437)) (node (lf 3309873) (lf 1044936279626416164) (lf 3309873) (lf 3309873)))) (node (node (node (lf 9740205138888510980100) (lf 3359091) (lf 8191237178713918963774) (lf 9740205138888510980100)) (node (lf 1044936280432230536) (lf 17046683720) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 14698504387) (lf 1144040757645852730) (lf 14698504387) (lf 14698504387)) (node (lf 827437) (lf 828752500785184780) (lf 827437) (lf 827437))) (node (node (lf 9731940489) (lf 16644104312) (lf 9731940489) (lf 9731940489)) (node (lf 11879686289) (lf 1144000075715264540) (lf 11879686289) (lf 11879686289)) (node (lf 14698602707) (lf 8486529214475047567450) (lf 14698602707) (lf 14698602707)) (node (lf 25233924200) (lf 7231916391796985692180) (lf 25233924200) (lf 25233924200))) (node (node (lf 85232590957989897410068490) (lf 116553870163979) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 136902151184567) (lf 7896161321232462676012) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101305051) (lf 828743704423596040) (lf 15101305051) (lf 15101305051)) (node (lf 3211535) (lf 7453367393773962166294) (lf 3211535) (lf 3211535))) (node (node (lf 12013838499) (lf 126454307012636) (lf 12013838499) (lf 12013838499)) (node (lf 6644359235) (lf 1008906378532044854) (lf 6644359235) (lf 6644359235)) (node (lf 1859779) (lf 882806691161735176) (lf 1859779) (lf 1859779)) (node (lf 3244351) (lf 936849888703545382) (lf 3244351) (lf 3244351)))))) (node (node (node (node (node (lf 155653) (lf 3506497) (lf 8560145025396877279270) (lf 155653)) (node (lf 8338730055520019054755) (lf 11543199788) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15235326147) (lf 7822284278442500816950) (lf 15235326147) (lf 15235326147)) (node (lf 6778806309) (lf 1044936277747367944) (lf 6778806309) (lf 6778806309))) (node (node (lf 79174032212100) (lf 3252619) (lf 8191291221909447508030) (lf 79174032212100)) (node (lf 10994520702000933650442) (lf 126458065109076) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14027415749) (lf 1008911876090298432) (lf 14027415749) (lf 14027415749)) (node (lf 1648386740299874350) (lf 8191102043237306908684) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 14027202705) (lf 774704900767711239) (lf 14027202705) (lf 14027202705)) (node (lf 1466419) (lf 954848888547246108) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 1103464381204840456) (lf 1744981) (lf 1744981)) (node (lf 17249018041) (lf 855785094202769428) (lf 17249018041) (lf 17249018041))) (node (node (lf 711654513434574986) (lf 125351036928011) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1116998273120780468) (lf 9371900847131911159852) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1843421) (lf 7674512142180183867400) (lf 1843421) (lf 1843421)) (node (lf 3195157) (lf 7674737329858134196246) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1138823) (lf 3244363) (lf 7305766430581369323562) (lf 1138823)) (node (lf 15369412773) (lf 117659824472116) (lf 15369412773) (lf 15369412773)) (node (lf 14295801989) (lf 9371900852629469298742) (lf 14295801989) (lf 14295801989)) (node (lf 61029942616103) (lf 891787500392595464) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 95118293082253) (lf 3539327) (lf 999907976310145094) (lf 95118293082253)) (node (lf 103915460059301) (lf 136354475212896) (lf 103915460059301) (lf 103915460059301)) (node (lf 5436465227) (lf 8265123235300205346880) (lf 5436465227) (lf 5436465227)) (node (lf 679987) (lf 936849886958714892) (lf 679987) (lf 679987))) (node (node (lf 14161207443) (lf 819749693805658123) (lf 14161207443) (lf 14161207443)) (node (lf 169328347856932) (lf 9371927859933582409756) (lf 169328347856932) (lf 169328347856932)) (node (lf 65427317907527) (lf 1103490770423824406) (lf 65427317907527) (lf 65427317907527)) (node (lf 140754603131102) (lf 7453376399873705295892) (lf 140754603131102) (lf 140754603131102))) (node (node (lf 846763051944411276) (lf 125353654517832) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 69823350956091) (lf 8043600170231632674868) (lf 69823350956091) (lf 69823350956091)) (node (lf 105785658228184424664121374) (lf 675614718278418440) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3391773) (lf 7674611231267590848538) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1409392645) (lf 3490135) (lf 8560181059691454447664) (lf 1409392645)) (node (lf 15503646887) (lf 136351656640566) (lf 15503646887) (lf 15503646887)) (node (lf 127008023044291) (lf 954868679756480570) (lf 127008023044291) (lf 127008023044291)) (node (lf 1108013067185963174) (lf 7231790286609372577804) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 81605370723245044590002182) (lf 12214919222) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3154468903) (lf 6715425576528734748700) (lf 3154468903) (lf 3154468903)) (node (lf 1712209) (lf 1026938369496236104) (lf 1712209) (lf 1712209)) (node (lf 2007221) (lf 828744804740546580) (lf 2007221) (lf 2007221))) (node (node (lf 117108525670533) (lf 819754091852234763) (lf 117108525670533) (lf 117108525670533)) (node (lf 30239992635415) (lf 9371756731943835041836) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101255893) (lf 1103496271203270726) (lf 15101255893) (lf 15101255893)) (node (lf 3187075) (lf 7305604289999667413014) (lf 3187075) (lf 3187075))) (node (node (lf 6375858207) (lf 1026940571136852058) (lf 6375858207) (lf 6375858207)) (node (lf 140200551833759) (lf 9371810779537410097204) (lf 140200551833759) (lf 140200551833759)) (node (lf 140202699579599) (lf 8560027915313891016712) (lf 140202699579599) (lf 140202699579599)) (node (lf 3326247) (lf 7231871364596804927524) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1105927) (lf 3391845) (lf 1044943977549987910) (lf 1105927)) (node (lf 12416491657) (lf 123158187999296) (lf 12416491657) (lf 12416491657)) (node (lf 57729796874249) (lf 1008923970718318650) (lf 57729796874249) (lf 57729796874249)) (node (lf 1908967) (lf 8191029985643268849676) (lf 1908967) (lf 1908967))) (node (node (lf 1187857) (lf 14630838362) (lf 1187857) (lf 1187857)) (node (lf 11215908654132681342992) (lf 8264961085922410414108) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6107603027) (lf 9371927890719907987540) (lf 6107603027) (lf 6107603027)) (node (lf 17114783975) (lf 6494001592850987663380) (lf 17114783975) (lf 17114783975))) (node (node (lf 819742003734659206) (lf 100064618414134) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015642742935) (lf 7822284272944942678060) (lf 105015642742935) (lf 105015642742935)) (node (lf 12765570287405265141786) (lf 7453115184498247565320) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3227913) (lf 7231916392896497319958) (lf 3227913) (lf 3227913))) (node (node (lf 1297089473536049168) (lf 94568469331996) (lf 1297089473536049168) (lf 1297089473536049168)) (node (lf 869299194305118384) (lf 9150566944242804670516) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1153045214564942032) (lf 7674611221371986198536) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3522869) (lf 8560181053094384680996) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 155659) (lf 3227973) (lf 8560172046994641551398) (lf 155659)) (node (lf 55528894341157) (lf 117659287601196) (lf 55528894341157) (lf 55528894341157)) (node (lf 14161633475) (lf 8412580088802280210486) (lf 14161633475) (lf 14161633475)) (node (lf 6778560549) (lf 7674701293364533772296) (lf 6778560549) (lf 6778560549))) (node (node (lf 352267) (lf 3449251) (lf 7674737355146901635140) (lf 352267)) (node (lf 783720904639398026) (lf 123159664394326) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 13624713357) (lf 1144019866924679232) (lf 13624713357) (lf 13624713357)) (node (lf 15638077617) (lf 7010528436916257636364) (lf 15638077617) (lf 15638077617))) (node (node (lf 1812111379) (lf 85771235688476) (lf 1812111379) (lf 1812111379)) (node (lf 3959873587) (lf 1026906483658915868) (lf 3959873587) (lf 3959873587)) (node (lf 1531270608053633044) (lf 1103489669972656136) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2105565) (lf 936849887495585812) (lf 2105565) (lf 2105565))) (node (node (lf 981871590588432522) (lf 139646432919563) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1414164371814629402) (lf 8265123224305089069100) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1810589) (lf 5682272789415183171592) (lf 1810589) (lf 1810589)) (node (lf 3211543) (lf 8191291199919214952470) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1204363) (lf 3178833) (lf 855785096081817648) (lf 1204363)) (node (lf 1368103) (lf 126455917625396) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 9371909859828724056118) (lf 1630279) (lf 1630279)) (node (lf 61029808136231) (lf 8560226073697495678984) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 10537246853) (lf 123154362793995) (lf 10537246853) (lf 10537246853)) (node (lf 103915728511117) (lf 139653278580836) (lf 103915728511117) (lf 103915728511117)) (node (lf 5302214727) (lf 8486511185782886891584) (lf 5302214727) (lf 5302214727)) (node (lf 2007251) (lf 7453340366678639755276) (lf 2007251) (lf 2007251))) (node (node (lf 1220629) (lf 954857688062918700) (lf 1220629) (lf 1220629)) (node (lf 101716973740181) (lf 9371954881531346681884) (lf 101716973740181) (lf 101716973740181)) (node (lf 12618104422856248672278) (lf 1103490771497566246) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 140204243140798) (lf 891794097462362132) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 8117414155484147122316) (lf 1008922873824018516) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 69823350956079) (lf 864790088797077556) (lf 69823350956079) (lf 69823350956079)) (node (lf 123710025195727) (lf 7305604282303086018568) (lf 123710025195727) (lf 123710025195727)) (node (lf 3178785) (lf 7231916395095520575514) (lf 3178785) (lf 3178785)))) (node (node (node (lf 4630683653) (lf 3490139) (lf 936853188446388286) (lf 4630683653)) (node (lf 12416508069) (lf 14227767354) (lf 12416508069) (lf 12416508069)) (node (lf 1035945575395639430) (lf 1026926274868150330) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1108012517094375590) (lf 8191020978444014092300) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1433745) (lf 1138746) (lf 1433745) (lf 1433745)) (node (lf 7449468967) (lf 7896017197248293535772) (lf 7449468967) (lf 7449468967)) (node (lf 1513254010252492816) (lf 1144034160575987784) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 8121147479) (lf 8191029990041315360788) (lf 8121147479) (lf 8121147479))) (node (node (lf 954848892909928580) (lf 954862082686615563) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11437260579116744491030) (lf 7822239236948668891180) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 136354475983060) (lf 1103509466953613406) (lf 136354475983060) (lf 136354475983060)) (node (lf 3252619) (lf 7231862349700968775702) (lf 3252619) (lf 3252619))) (node (node (lf 12819095703) (lf 1026943869403299936) (lf 12819095703) (lf 12819095703)) (node (lf 1144019871287591070) (lf 1144013269854912564) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 9371954918371161194654) (lf 828753600028393480) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3260715) (lf 7305676355290286866468) (lf 3260715) (lf 3260715)))) (node (node (node (lf 581639) (lf 3162479) (lf 999913478834339920) (lf 581639)) (node (lf 15637881009) (lf 139650862661696) (lf 15637881009) (lf 15637881009)) (node (lf 1663051) (lf 1026940568519524410) (lf 1663051) (lf 1663051)) (node (lf 16712016101) (lf 6272586616372495335436) (lf 16712016101) (lf 16712016101))) (node (node (lf 5435957261) (lf 15033171979) (lf 5435957261) (lf 5435957261)) (node (lf 1450159) (lf 864776894657544220) (lf 1450159) (lf 1450159)) (node (lf 5839151123) (lf 9371954912317672259668) (lf 5839151123) (lf 5839151123)) (node (lf 16577781943) (lf 7453232284685629177876) (lf 16577781943) (lf 16577781943))) (node (node (lf 7896026205551422750854) (lf 1008906378532012039) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9076653869361651925142) (lf 9371810775139363586092) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610245066907) (lf 630578722004631560) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178765) (lf 891813891356016662) (lf 3178765) (lf 3178765))) (node (node (lf 2885984291) (lf 105563585773596) (lf 2885984291) (lf 2885984291)) (node (lf 1153027620231119024) (lf 8486529193584326639668) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15504023779) (lf 7231916385199915925512) (lf 15504023779) (lf 15504023779)) (node (lf 3473719) (lf 828759099599880230) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 548883) (lf 3260743) (lf 8191246172719034187814) (lf 548883)) (node (lf 11611185315) (lf 126455380754476) (lf 11611185315) (lf 11611185315)) (node (lf 55531042054213) (lf 954863182198407222) (lf 55531042054213) (lf 55531042054213)) (node (lf 125909316706469) (lf 7674728314962298044424) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1400971) (lf 3187075) (lf 8191291225207982391364) (lf 1400971)) (node (lf 3288703019) (lf 139652339056726) (lf 3288703019) (lf 3288703019)) (node (lf 14832771213) (lf 8412670166292385923136) (lf 14832771213) (lf 14832771213)) (node (lf 15570960560) (lf 765688909849247756) (lf 15570960560) (lf 15570960560))) (node (node (lf 3422740499) (lf 981870489734168604) (lf 3422740499) (lf 3422740499)) (node (lf 12282405043) (lf 9150539909450900865052) (lf 12282405043) (lf 12282405043)) (node (lf 14295916693) (lf 1103509461182251016) (lf 14295916693) (lf 14295916693)) (node (lf 1810621) (lf 7674701299961603538964) (lf 1810621) (lf 1810621))) (node (node (lf 15944730714125) (lf 1008911876090232843) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953559213) (lf 8412724198492798189612) (lf 12953559213) (lf 12953559213)) (node (lf 69825498701915) (lf 6493929528659879837704) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326231) (lf 7305649328194964455450) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1597587) (lf 3342673) (lf 1044936280431722544) (lf 1597587)) (node (lf 10846928735012479320070) (lf 105565330604086) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 56630151028807) (lf 8412724203990356328502) (lf 56630151028807) (lf 56630151028807)) (node (lf 108203214755541699262988326) (lf 5534689831825006821388) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 253969) (lf 10469212171) (lf 253969) (lf 253969)) (node (lf 846773498580123788) (lf 6715389547731715719196) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 7449731143) (lf 9371972915721065496640) (lf 7449731143) (lf 7449731143)) (node (lf 2023603) (lf 7453376395475658784780) (lf 2023603) (lf 2023603))) (node (node (lf 46731190509573) (lf 1008900883591462956) (lf 46731190509573) (lf 46731190509573)) (node (lf 101716973625493) (lf 810742494819418156) (lf 101716973625493) (lf 101716973625493)) (node (lf 14967038151) (lf 134702926594110) (lf 14967038151) (lf 14967038151)) (node (lf 17249067201) (lf 909808495971876884) (lf 17249067201) (lf 17249067201))) (node (node (lf 253975) (lf 1117009263874179083) (lf 253975) (lf 253975)) (node (lf 69823216672799) (lf 1144013269854797876) (lf 69823216672799) (lf 69823216672799)) (node (lf 123710025162911) (lf 6125057697579801018376) (lf 123710025162911) (lf 123710025162911)) (node (lf 3326241) (lf 936849887898239002) (lf 3326241) (lf 3326241)))) (node (node (node (lf 11074084997) (lf 3318163) (lf 891820490707484740) (lf 11074084997)) (node (lf 11879637129) (lf 15301640250) (lf 11879637129) (lf 11879637129)) (node (lf 57729259987013) (lf 119852807815226) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500755017) (lf 6124994649384040972300) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1695883) (lf 12886040640) (lf 1695883) (lf 1695883)) (node (lf 12819243183) (lf 8486313007608072929308) (lf 12819243183) (lf 12819243183)) (node (lf 1712335) (lf 1117018059967332424) (lf 1712335) (lf 1712335)) (node (lf 8523800631) (lf 7010456383720266088468) (lf 8523800631) (lf 8523800631))) (node (node (lf 954862087519248516) (lf 981883684142137396) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 11437512784544503480342) (lf 9371765739143089799212) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 16644833494) (lf 5682227753418909384712) (lf 16644833494) (lf 16644833494)) (node (lf 3318163) (lf 828753600967917590) (lf 3318163) (lf 3318163))) (node (node (lf 6510092319) (lf 1144037459715145824) (lf 6510092319) (lf 6510092319)) (node (lf 4362592305) (lf 9371900851529957670964) (lf 4362592305) (lf 4362592305)) (node (lf 1843297) (lf 7674593206973476683784) (lf 1843297) (lf 1843297)) (node (lf 3211569) (lf 855785095276511268) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1630343) (lf 3309935) (lf 127555697754216) (lf 1630343)) (node (lf 1044936280432230564) (lf 15301640264) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 12175256455500754599946) (lf 1144037459110920250) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1851562) (lf 7453178237092054122508) (lf 1851562) (lf 1851562))) (node (node (lf 401425) (lf 15301640203) (lf 401425) (lf 401425)) (node (lf 1450157) (lf 1008892084880883740) (lf 1450157) (lf 1450157)) (node (lf 14698586323) (lf 9371972927815693402198) (lf 14698586323) (lf 14698586323)) (node (lf 206716307161192) (lf 747678909386244116) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 50031738707987) (lf 1144014369366392843) (lf 50031738707987) (lf 50031738707987)) (node (lf 106115288719541) (lf 1008900880974020652) (lf 106115288719541) (lf 106115288719541)) (node (lf 999920078253801626) (lf 6124985639985762959368) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3293453) (lf 8191210135125922136086) (lf 3293453) (lf 3293453))) (node (node (lf 3422904355) (lf 119857237147676) (lf 3422904355) (lf 3422904355)) (node (lf 5033730115) (lf 100060390441014) (lf 5033730115) (lf 5033730115)) (node (lf 1892579) (lf 8560081958509419560968) (lf 1892579) (lf 1892579)) (node (lf 3440955) (lf 882806693175001126) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1138821) (lf 3457353) (lf 8560289140584953397286) (lf 1138821)) (node (lf 12148121765) (lf 12080070708) (lf 12148121765) (lf 12148121765)) (node (lf 11953940565910847266820) (lf 1144014369366540342) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 1099004218327990436) (lf 7453376393276635529224) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 9887580933094851559428) (lf 3383707) (lf 8560199086184591867974) (lf 9887580933094851559428)) (node (lf 3288703013) (lf 136354072559706) (lf 3288703013) (lf 3288703013)) (node (lf 120960239353996) (lf 8043744292016778559552) (lf 120960239353996) (lf 120960239353996)) (node (lf 974931) (lf 855785093665898508) (lf 974931) (lf 974931))) (node (node (lf 12013707411) (lf 1116978478555529244) (lf 12013707411) (lf 12013707411)) (node (lf 12282388627) (lf 9371909845535072895004) (lf 12282388627) (lf 12282388627)) (node (lf 9003002017000365523092) (lf 134702523645972) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1720444884563640414) (lf 7674728321559367811092) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 103914386186389) (lf 1116998270033264704) (lf 103914386186389) (lf 103914386186389)) (node (lf 12684992669) (lf 819754092120686644) (lf 12684992669) (lf 12684992669)) (node (lf 69825364451415) (lf 7453160220494521352200) (lf 69825364451415) (lf 69825364451415)) (node (lf 3277083) (lf 7305658335394219212826) (lf 3277083) (lf 3277083)))) (node (node (node (lf 872488965) (lf 3490133) (lf 7674728336952530599984) (lf 872488965)) (node (lf 12282290339) (lf 119858981978166) (lf 12282290339) (lf 12282290339)) (node (lf 98531217785703672605851654) (lf 9371972910223507357750) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108608413863) (lf 6272559594774731063308) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 385035) (lf 12080021511) (lf 385035) (lf 385035)) (node (lf 3288719403) (lf 7822194192156302082076) (lf 3288719403) (lf 3288719403)) (node (lf 14966989007) (lf 1008922871206674504) (lf 14966989007) (lf 14966989007)) (node (lf 1108019663920054450) (lf 909804097925365772) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 99516339626131) (lf 1116987274648551468) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002839869819446395028) (lf 7896017206044386557996) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14430036119) (lf 134705745166440) (lf 14430036119) (lf 14430036119)) (node (lf 2105569) (lf 8560289130689348747284) (lf 2105569) (lf 2105569))) (node (node (lf 4228112411) (lf 1026938371845161046) (lf 4228112411) (lf 4228112411)) (node (lf 140200686117047) (lf 8043645206227906461748) (lf 140200686117047) (lf 140200686117047)) (node (lf 140202699612375) (lf 7231862342004387381256) (lf 140202699612375) (lf 140202699612375)) (node (lf 3211559) (lf 7453376403172240179226) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221601413) (lf 3490145) (lf 107764488454212) (lf 13221601413)) (node (lf 15637733513) (lf 12885491776) (lf 15637733513) (lf 15637733513)) (node (lf 57729259986953) (lf 981901273039798330) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257893) (lf 7231799293808627335180) (lf 15638257893) (lf 15638257893))) (node (node (lf 1433759) (lf 14228185172) (lf 1433759) (lf 1433759)) (node (lf 1450033) (lf 7084369465202851627036) (lf 1450033) (lf 1450033)) (node (lf 1712273) (lf 8043744303011894837332) (lf 1712273) (lf 1712273)) (node (lf 17114800375) (lf 828752501322055700) (lf 17114800375) (lf 17114800375))) (node (node (lf 10256777044239291965446) (lf 1116991671687872523) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 101717107859607) (lf 981879282807029804) (lf 101717107859607) (lf 101717107859607)) (node (lf 1558297154224275530) (lf 6493884492663606050824) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3547567) (lf 8191102048734865047574) (lf 3547567) (lf 3547567))) (node (node (lf 6510092305) (lf 1117018059967332363) (lf 6510092305) (lf 6510092305)) (node (lf 106115691389105) (lf 9371909858729212428340) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101321425) (lf 6494019600652427411464) (lf 15101321425) (lf 15101321425)) (node (lf 3375413) (lf 8560145024297365651492) (lf 3375413) (lf 3375413)))) (node (node (node (lf 9740205138888510980100) (lf 3391859) (lf 8560172060188781084734) (lf 9740205138888510980100)) (node (lf 1044936280432214152) (lf 117661971955796) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1663171) (lf 1144050653250650170) (lf 1663171) (lf 1663171)) (node (lf 69826438291535) (lf 828753600296828940) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 11879456909) (lf 16643981323) (lf 11879456909) (lf 11879456909)) (node (lf 12953460881) (lf 864776895194464284) (lf 12953460881) (lf 12953460881)) (node (lf 14430134467) (lf 9150612001129799385178) (lf 14430134467) (lf 14430134467)) (node (lf 17249018103) (lf 7305703368091958116372) (lf 17249018103) (lf 17249018103))) (node (node (lf 87421711769747) (lf 119852807700491) (lf 87421711769747) (lf 87421711769747)) (node (lf 16711622839) (lf 8043735273822407524396) (lf 16711622839) (lf 16711622839)) (node (lf 14832853205) (lf 7010429355525432049672) (lf 14832853205) (lf 14832853205)) (node (lf 3244303) (lf 7674728322658879438870) (lf 3244303) (lf 3244303))) (node (node (lf 15235063971) (lf 136349911810076) (lf 15235063971) (lf 15235063971)) (node (lf 6644392003) (lf 1026920777309962294) (lf 6644392003) (lf 6644392003)) (node (lf 1859747) (lf 891813890416492552) (lf 1859747) (lf 1859747)) (node (lf 3350935) (lf 999900283486847014) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 286725) (lf 3522881) (lf 7305793449980110340134) (lf 286725)) (node (lf 1351717) (lf 105564659515436) (lf 1351717) (lf 1351717)) (node (lf 13624729795) (lf 7896071254737473241142) (lf 13624729795) (lf 13624729795)) (node (lf 7047258181) (lf 101164197462024) (lf 7047258181) (lf 7047258181))) (node (node (lf 1138699) (lf 3375481) (lf 8560226103384309628990) (lf 1138699)) (node (lf 11745468587) (lf 136353669906516) (lf 11745468587) (lf 11745468587)) (node (lf 14832771275) (lf 1026926274868215872) (lf 14832771275) (lf 14832771275)) (node (lf 13503584176538181550126) (lf 8560036924712169029644) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 936845489248239752) (lf 810733698323546123) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 3691421747) (lf 963856087936204828) (lf 3691421747) (lf 3691421747)) (node (lf 46734814781461) (lf 1103473177297993736) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712016057) (lf 882806691967041556) (lf 16712016057) (lf 16712016057))) (node (node (lf 8043492070650799079562) (lf 125353654517818) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 34638576050203) (lf 8043744281021662281772) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101304989) (lf 8191020976244990836744) (lf 15101304989) (lf 15101304989)) (node (lf 3227925) (lf 8191246163922941165590) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1204359) (lf 3260747) (lf 7305793452179133595690) (lf 1204359)) (node (lf 15369281669) (lf 119858847760436) (lf 15369281669) (lf 15369281669)) (node (lf 15369543813) (lf 8265105215404137693238) (lf 15369543813) (lf 15369543813)) (node (lf 57731273252903) (lf 7674755336560062316552) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 10537279629) (lf 1105931) (lf 1044943972583931974) (lf 10537279629)) (node (lf 95119232770189) (lf 139653010145376) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436465223) (lf 8412697187890150195264) (lf 5436465223) (lf 5436465223)) (node (lf 1666396739890462770) (lf 1044936278015803404) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 12013756563) (lf 94561892663307) (lf 12013756563) (lf 12013756563)) (node (lf 169328347856916) (lf 8412724189696705167388) (lf 169328347856916) (lf 169328347856916)) (node (lf 52232641372183) (lf 1103490770692259866) (lf 52232641372183) (lf 52232641372183)) (node (lf 140754603131070) (lf 7674737328758622568468) (lf 140754603131070) (lf 140754603131070))) (node (node (lf 990878240020267148) (lf 136348502523976) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 35738356211759) (lf 8264961099116549947444) (lf 35738356211759) (lf 35738356211759)) (node (lf 105785658228184424395685918) (lf 6125012661583527231496) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3440925) (lf 8191120065332397817882) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2483134469) (lf 3359067) (lf 882809992917844030) (lf 2483134469)) (node (lf 127005875298467) (lf 139650191573046) (lf 127005875298467) (lf 127005875298467)) (node (lf 127008023109831) (lf 963875879145439290) (lf 127008023109831) (lf 127008023109831)) (node (lf 1044962122311188646) (lf 7305577262904345001996) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 1187979) (lf 12214951990) (lf 1187979) (lf 1187979)) (node (lf 4228243499) (lf 810733698726395932) (lf 4228243499) (lf 4228243499)) (node (lf 53331750412361) (lf 1008926169741606984) (lf 53331750412361) (lf 53331750412361)) (node (lf 2023543) (lf 7305586274501646270484) (lf 2023543) (lf 2023543))) (node (node (lf 117110136348821) (lf 98959939239947) (lf 117110136348821) (lf 117110136348821)) (node (lf 34638307581975) (lf 819749694074175532) (lf 34638307581975) (lf 34638307581975)) (node (lf 16711868629) (lf 1103503967784779846) (lf 16711868629) (lf 16711868629)) (node (lf 3195139) (lf 7674539171474529533974) (lf 3195139) (lf 3195139))) (node (node (lf 10671579287) (lf 1117012562409111563) (lf 10671579287) (lf 10671579287)) (node (lf 864796144030826654) (lf 981883680853655604) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 140202699579551) (lf 738665113061720072) (lf 140202699579551) (lf 140202699579551)) (node (lf 3162411) (lf 7305658340891777351716) (lf 3162411) (lf 3162411)))) (node (node (node (lf 73735) (lf 3457383) (lf 108864000081990) (lf 73735)) (node (lf 15637880997) (lf 125357211287616) (lf 15637880997) (lf 15637880997)) (node (lf 12101532530700077023300) (lf 1026938369496236090) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 16712016103) (lf 8559964867118130970636) (lf 16712016103) (lf 16712016103))) (node (node (lf 1140957193) (lf 14630469643) (lf 1140957193) (lf 1140957193)) (node (lf 1369129474381430800) (lf 8412535038512355262492) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 5704933395) (lf 8412724220483030745172) (lf 5704933395) (lf 5704933395)) (node (lf 17114783959) (lf 828753600833699860) (lf 17114783959) (lf 17114783959))) (node (node (lf 963857191810515078) (lf 954863185621057590) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 135802505322663) (lf 8043645201829859950636) (lf 135802505322663) (lf 135802505322663)) (node (lf 122610379350171) (lf 7674476113383164837896) (lf 122610379350171) (lf 122610379350171)) (node (lf 3260681) (lf 7305703369191469744150) (lf 3260681) (lf 3260681))) (node (node (lf 1297089473536032784) (lf 98966515908636) (lf 1297089473536032784) (lf 1297089473536032784)) (node (lf 9445602264933595545776) (lf 9371927873127721943092) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1859683) (lf 8191120055436793167880) (lf 1859683) (lf 1859683)) (node (lf 3359031) (lf 8191291207615796346916) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 286731) (lf 3162439) (lf 882796793812254758) (lf 286731)) (node (lf 55528894275589) (lf 119858310889516) (lf 55528894275589) (lf 55528894275589)) (node (lf 15235375299) (lf 8486367065097252634678) (lf 15235375299) (lf 15235375299)) (node (lf 13134550210374361710628) (lf 8191210127429340741640) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 614411) (lf 3473785) (lf 8191246189211708604484) (lf 614411)) (node (lf 1417261) (lf 125358687682646) (lf 1417261) (lf 1417261)) (node (lf 14832722061) (lf 7896161332227578953792) (lf 14832722061) (lf 14832722061)) (node (lf 17248690353) (lf 7305676342096147333132) (lf 17248690353) (lf 17248690353))) (node (node (lf 3422724115) (lf 954848891969896476) (lf 3422724115) (lf 3422724115)) (node (lf 3691405347) (lf 1116978477548503068) (lf 3691405347) (lf 3691405347)) (node (lf 1531270608053633044) (lf 1103490769484300296) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2105533) (lf 1044936278552674324) (lf 2105533) (lf 2105533))) (node (node (lf 1286173) (lf 105562176553024) (lf 1286173) (lf 1286173)) (node (lf 1414164371814563866) (lf 8412697176895033917484) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1826911) (lf 6051207670890045292552) (lf 1826911) (lf 1826911)) (node (lf 3227927) (lf 8560226081394077073430) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1335435) (lf 3211601) (lf 882806693846089776) (lf 1335435)) (node (lf 30239724199971) (lf 136351522422836) (lf 30239724199971) (lf 30239724199971)) (node (lf 47833655337027) (lf 8265123229802647207990) (lf 47833655337027) (lf 47833655337027)) (node (lf 65427854647335) (lf 936823496666382344) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 11611119757) (lf 126452897726475) (lf 11611119757) (lf 11611119757)) (node (lf 103915460010125) (lf 139653412798566) (lf 103915460010125) (lf 103915460010125)) (node (lf 6375989323) (lf 9150593972437638709312) (lf 6375989323) (lf 6375989323)) (node (lf 2007219) (lf 8560145011103226118156) (lf 2007219) (lf 2007219))) (node (node (lf 29139004465171) (lf 963864887317676076) (lf 29139004465171) (lf 29139004465171)) (node (lf 103915996995733) (lf 8486529180390187106332) (lf 103915996995733) (lf 103915996995733)) (node (lf 14967038163) (lf 1103509463195516966) (lf 14967038163) (lf 14967038163)) (node (lf 17249067257) (lf 7674755343157132083220) (lf 17249067257) (lf 17249067257))) (node (node (lf 990895282651824268) (lf 1008922871206674443) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 69823216705591) (lf 981883680853540916) (lf 69823216705591) (lf 69823216705591)) (node (lf 140202833862875) (lf 7453178234893030866952) (lf 140202833862875) (lf 140202833862875)) (node (lf 3211553) (lf 7305703371390492999706) (lf 3211553) (lf 3211553)))) (node (node (node (lf 4630814725) (lf 3539291) (lf 999903583229689918) (lf 4630814725)) (node (lf 11208532105) (lf 14362001466) (lf 11208532105) (lf 11208532105)) (node (lf 1035945575865442438) (lf 1035933474257109050) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1908841) (lf 8559955859918876213260) (lf 1908841) (lf 1908841))) (node (node (lf 1695889) (lf 12885426183) (lf 1695889) (lf 1695889)) (node (lf 7449600047) (lf 8043591149838238384156) (lf 7449600047) (lf 7449600047)) (node (lf 1513262256791076880) (lf 1026943867054456904) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 8121147447) (lf 8559964871516177481748) (lf 8121147447) (lf 8121147447))) (node (node (lf 954862087519248530) (lf 963869285364187188) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 11437512784544503578662) (lf 8043600165833586163756) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15034138836) (lf 134705744560232) (lf 15034138836) (lf 15034138836)) (node (lf 3260675) (lf 7305649325995941199894) (lf 3260675) (lf 3260675))) (node (node (lf 14966579351) (lf 1026943867054456843) (lf 14966579351) (lf 14966579351)) (node (lf 9371810785588483047582) (lf 8043735278220454035508) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 9371954918371161129118) (lf 7010510420318724866056) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3309867) (lf 828759099465662500) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1122439) (lf 3244399) (lf 1044949475108126800) (lf 1122439)) (node (lf 15637815433) (lf 14227767368) (lf 15637815433) (lf 15637815433)) (node (lf 12175256455500754599946) (lf 1117012562409111610) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2040041) (lf 828747003226963980) (lf 2040041) (lf 2040041))) (node (node (lf 139273) (lf 15033524320) (lf 139273) (lf 139273)) (node (lf 12953460911) (lf 85766739279900) (lf 12953460911) (lf 12953460911)) (node (lf 6107586627) (lf 9371972926716181774420) (lf 6107586627) (lf 6107586627)) (node (lf 16577650871) (lf 7674593213570546450452) (lf 16577650871) (lf 16577650871))) (node (node (lf 1269787) (lf 1026920777309929483) (lf 1269787) (lf 1269787)) (node (lf 9076626847213796245654) (lf 954857684640268332) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610245001371) (lf 5534689829625983565832) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195149) (lf 936849887629803542) (lf 3195149) (lf 3195149))) (node (node (lf 2886000675) (lf 10469572636) (lf 2886000675) (lf 2886000675)) (node (lf 1153027620096901296) (lf 9150611980239078457396) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1876195) (lf 7305703361494888349704) (lf 1876195) (lf 1876195)) (node (lf 3522871) (lf 7231916401692590342182) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 548899) (lf 3293511) (lf 8560181054193896308774) (lf 548899)) (node (lf 12148056227) (lf 136350985551916) (lf 12148056227) (lf 12148056227)) (node (lf 11953868501719538221060) (lf 981884780365283382) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 128108474179749) (lf 8191237149027105013768) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1663115) (lf 3219847) (lf 8560226106682844512324) (lf 1663115)) (node (lf 24741897609229) (lf 123159932829786) (lf 24741897609229) (lf 24741897609229)) (node (lf 14832672909) (lf 8486457142587358347328) (lf 14832672909) (lf 14832672909)) (node (lf 17181573296) (lf 828759097855049740) (lf 17181573296) (lf 17181573296))) (node (node (lf 5570224147) (lf 1008892087498440732) (lf 5570224147) (lf 5570224147)) (node (lf 12148170915) (lf 9371900838335818137628) (lf 12148170915) (lf 12148170915)) (node (lf 14832804037) (lf 1103463281961631756) (lf 14832804037) (lf 14832804037)) (node (lf 140753864720572) (lf 8560145015501272629268) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 1946329101) (lf 1026926274868150283) (lf 1946329101) (lf 1946329101)) (node (lf 12953559197) (lf 9371954890327439704108) (lf 12953559197) (lf 12953559197)) (node (lf 69825498701911) (lf 828744803935240200) (lf 69825498701911) (lf 69825498701911)) (node (lf 3162395) (lf 6272640667264605274138) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1597603) (lf 3375445) (lf 101166881816624) (lf 1597603)) (node (lf 10847144907794593103878) (lf 12214403126) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 56630687899719) (lf 8486511180285328752694) (lf 56630687899719) (lf 56630687899719)) (node (lf 128108608643271) (lf 5682263784414951669772) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 385041) (lf 10470121500) (lf 385041) (lf 385041)) (node (lf 846771849111306380) (lf 774704901707366428) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7449862223) (lf 9371981922920320254016) (lf 7449862223) (lf 7449862223)) (node (lf 1859795) (lf 8191246158425383026700) (lf 1859795) (lf 1859795))) (node (node (lf 46732801187861) (lf 1008900880973791243) (lf 46732801187861) (lf 46732801187861)) (node (lf 103915996881045) (lf 7084360466799689891884) (lf 103915996881045) (lf 103915996881045)) (node (lf 16577716439) (lf 134703329247300) (lf 16577716439) (lf 16577716439)) (node (lf 2105593) (lf 8191291198819703324692) (lf 2105593) (lf 2105593))) (node (node (lf 516127) (lf 1144030862645379156) (lf 516127) (lf 516127)) (node (lf 96114251522628260181950494) (lf 864790089333997620) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 140202833862863) (lf 6272631650169745866760) (lf 140202833862863) (lf 140202833862863)) (node (lf 3195173) (lf 7453340374375221149722) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221568645) (lf 3342687) (lf 936856486981271620) (lf 13221568645)) (node (lf 15637815463) (lf 15435874362) (lf 15637815463) (lf 15637815463)) (node (lf 40136939708425) (lf 123151745351738) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500738633) (lf 6272568601973985820684) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1302663) (lf 589831) (lf 1302663) (lf 1302663)) (node (lf 11745452199) (lf 9150395794262824747036) (lf 11745452199) (lf 11745452199)) (node (lf 15101206735) (lf 1144039658134208584) (lf 15101206735) (lf 15101206735)) (node (lf 7986798679) (lf 7305604288900155785236) (lf 7986798679) (lf 7986798679))) (node (node (lf 47832447049751) (lf 1026919677798285323) (lf 47832447049751) (lf 47832447049751)) (node (lf 101717107957927) (lf 864785690750566444) (lf 101717107957927) (lf 101717107957927)) (node (lf 16644833492) (lf 6051162634893771505672) (lf 16644833492) (lf 16644833492)) (node (lf 3350935) (lf 7231871356900223533078) (lf 3350935) (lf 3350935))) (node (node (lf 4362313745) (lf 1144037459110920203) (lf 4362313745) (lf 4362313745)) (node (lf 175926223028272) (lf 8043744285419708792884) (lf 175926223028272) (lf 175926223028272)) (node (lf 6510338129) (lf 8191102041038283653128) (lf 6510338129) (lf 6510338129)) (node (lf 3244337) (lf 891813892295540772) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1122313) (lf 3342703) (lf 7305793463174249873470) (lf 1122313)) (node (lf 1044931881714614408) (lf 15435874376) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 14698537163) (lf 1035953265466703930) (lf 14698537163) (lf 14698537163)) (node (lf 1654954) (lf 8559982881516640485388) (lf 1654954) (lf 1654954))) (node (node (lf 663569) (lf 15436144742) (lf 663569) (lf 663569)) (node (lf 106114751766673) (lf 1026906483658801180) (lf 106114751766673) (lf 106114751766673)) (node (lf 14295916739) (lf 8412724223781565628506) (lf 14295916739) (lf 14295916739)) (node (lf 206716307161192) (lf 7231889370199221420052) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 85231410240267290920763402) (lf 105557411708935) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12416639157) (lf 1116987273641525292) (lf 12416639157) (lf 12416639157)) (node (lf 990912328639266970) (lf 6272559592575707807752) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3326221) (lf 8560145016600784257046) (lf 3326221) (lf 3326221))) (node (node (lf 11208532131) (lf 123155772080156) (lf 11208532131) (lf 11208532131)) (node (lf 5033746499) (lf 954863182198292534) (lf 5033746499) (lf 5033746499)) (node (lf 15504007363) (lf 792708308590264328) (lf 15504007363) (lf 15504007363)) (node (lf 3506491) (lf 891813892429758502) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1204357) (lf 3490121) (lf 999890384124100646) (lf 1204357)) (node (lf 11611185285) (lf 105565196386356) (lf 11611185285) (lf 11611185285)) (node (lf 14295802051) (lf 8043735279319965663286) (lf 14295802051) (lf 14295802051)) (node (lf 1099005867796758692) (lf 7674737322161552801800) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 9887652990688889487364) (lf 3408255) (lf 8191291226307494019142) (lf 9887652990688889487364)) (node (lf 97318390292645) (lf 139652607492186) (lf 97318390292645) (lf 97318390292645)) (node (lf 120959836651660) (lf 8265105220901695832128) (lf 120959836651660) (lf 120959836651660)) (node (lf 974899) (lf 882806691430170636) (lf 974899) (lf 974899))) (node (node (lf 14161191059) (lf 1116978477548142603) (lf 14161191059) (lf 14161191059)) (node (lf 819754100241744018) (lf 8265123215508996046876) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1761367) (lf 1103489670777962516) (lf 1761367) (lf 1761367)) (node (lf 1720444884563640382) (lf 8191237155624174780436) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 103914386186381) (lf 1144019866924613643) (lf 103914386186381) (lf 103914386186381)) (node (lf 864795044384964764) (lf 7084369478396991160372) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 69825364451407) (lf 7674521149379438624776) (lf 69825364451407) (lf 69825364451407)) (node (lf 3293467) (lf 828755800259641370) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1409359877) (lf 3539285) (lf 8191237171017337569328) (lf 1409359877)) (node (lf 15503515811) (lf 123157516910646) (lf 15503515811) (lf 15503515811)) (node (lf 98531217821735768226848774) (lf 9371981917422762115126) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 127008828350631) (lf 6493920523659648335884) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 647179) (lf 12080701492) (lf 647179) (lf 647179)) (node (lf 3288719399) (lf 8043555121041219354652) (lf 3288719399) (lf 3288719399)) (node (lf 13893198023) (lf 1026937269984591944) (lf 13893198023) (lf 13893198023)) (node (lf 2040053) (lf 999876090472939532) (lf 2040053) (lf 2040053))) (node (node (lf 117108525670547) (lf 1116987273641295883) (lf 117108525670547) (lf 117108525670547)) (node (lf 9002857884217955877012) (lf 8043591158634331406380) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122609976631495) (lf 16443179118) (lf 122609976631495) (lf 122609976631495)) (node (lf 2105537) (lf 1044916484793237524) (lf 2105537) (lf 2105537))) (node (node (lf 6375596059) (lf 1117010364392734806) (lf 6375596059) (lf 6375596059)) (node (lf 140200686117039) (lf 8265006135112823734324) (lf 140200686117039) (lf 140200686117039)) (node (lf 122610245099679) (lf 7305649318299359805448) (lf 122610245099679) (lf 122610245099679)) (node (lf 3227943) (lf 7674737332057157451802) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11074183301) (lf 3514795) (lf 909835988728627270) (lf 11074183301)) (node (lf 12416589989) (lf 116561118134336) (lf 12416589989) (lf 12416589989)) (node (lf 57729796874309) (lf 1008922871206674490) (lf 57729796874309) (lf 57729796874309)) (node (lf 136904835916005) (lf 7305586270103599759372) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1695903) (lf 14227767307) (lf 1695903) (lf 1695903)) (node (lf 35737416622125) (lf 819740898920677404) (lf 35737416622125) (lf 35737416622125)) (node (lf 15101206673) (lf 8265123246295321624660) (lf 15101206673) (lf 15101206673)) (node (lf 16712130791) (lf 7305649324896429572116) (lf 16712130791) (lf 16712130791))) (node (node (lf 84023517546408279781031942) (lf 1144013269854748683) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 135802102669479) (lf 1008900880973905964) (lf 135802102669479) (lf 135802102669479)) (node (lf 1558297154224275482) (lf 828739306377019400) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3383707) (lf 8560036930209727168534) (lf 3383707) (lf 3383707))) (node (node (lf 1297071879068286992) (lf 1117018061242564708) (lf 1297071879068286992) (lf 1297071879068286992)) (node (lf 141300197744817) (lf 8265123228703135580212) (lf 141300197744817) (lf 141300197744817)) (node (lf 17248821471) (lf 828755799051681800) (lf 17248821471) (lf 17248821471)) (node (lf 3391797) (lf 7674728330355460833316) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1188989884648439812) (lf 3424627) (lf 7674737351848366751806) (lf 1188989884648439812)) (node (lf 1400875) (lf 119860995244116) (lf 1400875) (lf 1400875)) (node (lf 1794251) (lf 954868679756546112) (lf 1794251) (lf 1794251)) (node (lf 69826438291503) (lf 7231871351402665394188) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14026940557) (lf 17046757502) (lf 14026940557) (lf 14026940557)) (node (lf 1581233) (lf 8043645193033766928412) (lf 1581233) (lf 1581233)) (node (lf 14430134419) (lf 9371972933313251541088) (lf 14430134419) (lf 14430134419)) (node (lf 16712130793) (lf 7453277320681902964756) (lf 16712130793) (lf 16712130793))) (node (node (lf 120407194837147) (lf 119856096297018) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953526453) (lf 8265096202707324796972) (lf 12953526453) (lf 12953526453)) (node (lf 1810651) (lf 7231790284410349322248) (lf 1810651) (lf 1810651)) (node (lf 3260687) (lf 8191237156723686408214) (lf 3260687) (lf 3260687))) (node (node (lf 11476983971) (lf 139648446742556) (lf 11476983971) (lf 11476983971)) (node (lf 13356277955) (lf 1035927976698921014) (lf 13356277955) (lf 13356277955)) (node (lf 1876069) (lf 909828288926007304) (lf 1876069) (lf 1876069)) (node (lf 3375425) (lf 1044936279760633894) (lf 3375425) (lf 3375425)))))))
set_option maxRecDepth 524288 in
private def p34141 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48e61a183d0a46f18b43c05235807a027a3c0c0c50f02215443a8686a46703c42569220a463019c22d843ca45f137407147838f060312916c0c50ef222543b0807ca457146c2ab522980ce056a913c3a303bd48962eb90d8a4474724418522188ba468e03391a2a43f1de4062521da2ca08da43ec89910fa1a9a90dc09b0eeb1dd43e1521580ce485290cd1c90fad485e077808180ce020290ac04100f1484e07782bf22e54846033917ea41f019c021846300f548362eb84d0a2e7019c8c988550f8608d4009800722e5464e03387690f26464a8c3d1870471482e3c7879a8e93006406287490e8d1f3e42a87cea41307341b5520780e2073c29c8166901b2214406520583f20ad240cc7fd1031460e8c180c48ef71dec06250d9818a134486c8778a407472c0ef5201a3921dc28ffc4e90b22157a8fec2d507990a060468280a3f70e941eb51f9913e1fce44c87f2a3ef019c07781b503be05643c787b08f9b21cc3e651af906a1ff43bb477590aa1dd2155c09101fa0aac8d751f590aa1d4a8abc4e522ad1d6e3ad883ca3e71b2437b51f1913e212644c88489117223444551ef8f02031241cc899107147b61848326a3d70e34895c3d70fe344ac3f851e984960daa8f3d1450649479626c8696a3c71b4c2cb8720a3c30c2419251df83920f428eec893216d476e3f2880911261be28ecc30d075e0e3244dc89d113645223c2c785112e1d8a8ebc309071a1fc444e88870ded1eee07d87baa2bb032c068915ca3870c248e151d580d61dfc3e080c50cfa08ea8e9c283018a1d243e451d183a2038a8e7c1ef0c5a08ea8e6c8850f7d472e3d891c9910a1d928e3c19103bd46e603591b8a38b01a4062918902bd1d1606287790e8a1f4c17351c3864a448c1c651c1913a1fc23a6c7bf0e9a21be4378682852b0a5414151bf864a46ee8a286f68edf46ec3b751bd8f9246ee8c782e2a37300fc03c51b78612451e8a386f6a36b03d48cb51b3912e1dba8d8c66f0d2546be02d80b0a35b1ef48d5c8970f91461e8c387bea33701ac8cd51a98366064c8d3c0c5013a460e3bc88950ed91eee048805101611d5e40c80c50eae1e0a3aac7bb0f861d143aa8761102e460a8d2c77d0189468e06287790efa1d143a687611026460e8c1807ca3432214409519f8f86215440b519d8fb60b8a8cdc1ef046d46661fb85270881465e06287790e8a1f4c1715195822646128c9c079000a05628c8c09b05c21dbc8c7c8970fa9463604b84b901c5462e8c480c4a30b4614062478f910a1e3a8c4c78f230f22143be51858efe43b40ac47db8eaa1f6a8c1c00908791e2e44a878aa2ef01a48bb518180d20104077917f80f2457e062915f0ec145f6439879ca2df45bc3dd482783760562407c8950f751e6644b87988ea322544074749912e1dea237c1790f321e743a487510ef6209c062800b08dd45ee3ce8873104d45e63d681e08313024c0c45177822603143bc877b0efa1d143a4874d0f5a1e643c781e102f216440ad5175823205923c8c79110e61f028b9c15900f245c63c5916f912a1d828b6c7af22d7225c3c2516985fe0fba8b3c7550f8545963e180c50eaa1e020c6c0930319458e0f78234831b04840c6516185c203143e9915f912a1de28aec0590161456e85f86f4a2b3131424c50c3812606321e5c6c921850f261e580dd07911fbe39887268ebb1d743f75123a2461fc2886c3970b1a44328abc50b107a1be43adc75b11211d7e3af9126a2ab1b248a4875f8ebe226a8a9c2ff0e7e1a628a8c38d0d4a157a8a7c0a70941453636586550de9452e41e83090eb61f8c19351498d921c8288ad1150fe1451e193914591121f7e44c87dea287222437c51378d8a44da3acc88b0eb2200c1eb475f8ebe221c37c514185ba0f5a89fc745105a133289ec4e30a1544ee1cd8716a2731b5c21b852aa26f0c5419d5135825a0c9a899c6bf0e6e19bc38451318d4a0c9a897c6c90df144b60fd8038a2571d7c3ff512989ca157a893c6d50e411f9e44e87e6a24b226c891c89d0fb944861838326a23f15fc38b487f90fe1a9a88ec4dd0d2d20ee446883aa2371b743935119909a217c3fb5117906e211e44e8846a22b227444351138eb21fac1a851118abe1a9c425888d10fd443e29588371083227442047e1911a1f82177c30305de038a886c0a70355432e35590caa2170e5c38b510985b20a32883c57f08fe1262882c5d91116223442d46198d821862881c72f0e11440636a83ab069d43fe2718508a1fb07e4152828ca1f7150429f812aa1f30b8c87bc7bb112a1f4a87ac73521e70e5438b50f180ea112c3758448a1df2054876c8730f2143ae22590e98c6e18ec35e50e781aa036c01c41fb83f607f435e50e580ea12fc22450e38dba1b842e450e18b0a127286fc4a5099d0216037808490a3225442850dd8232053286dc5850941436644a882ca1af1b14112861ea1ab12ec2e6c07507fe112a2e4c5cd01be1722869c06f0976112a868c06f02060212867c4bb0891086e114821b007143362c6839d0e2d432e1cb90c98b1a1c5a863c1ff0519219644c8864a18b161438b45658b3e1594258871ca1871bdc860c71f217f221c85ec89d113542ee36686f8a17304a40c350b78d9e1be285ac4f709f200e2859c30d07460e2a858c1ff05ae0922857c59109d21572856c43708cd) (ReplayFast.packedGroup 6 0x113a97dc53d25614be63628716a5ef162c38b52f58816102435e52f387360ce2978d1ab05094bbe2c28498a2df45bc11b52ed8976112a975c5b725d31ccc3924d6581d23592973c4e50ab94b960f5921522de08d2971c31506714b862618450a0d712ac83552df8952217a96ec3ff0a7a433a96dc071039a038a1f0c3e10e2d4b6637387330b661ca296bc03d08c24b5603d92d3a4020272968c3dd078d45e63c59178a59f17bc30c52cd8c5a4b2e3a6919aa4fb0b140f7808d00d646948e6927ca5931e4c8b39248a58f1a3c38b52c581ce00f403c52c38e6a1c9a960c1d1078d4afe2c48716a57b0e7415b52bb85aa074492847cb83da0a0c3e58210a57307843d9874ea56f05340aa811d06714ad62fa8678a5670fcc21d52b182ce00d422452af83c24ab604e92aba3661eba954c237002e10f2953c2bf0c4a1a0a952c5ef0cf14a8e3c38770a543472c0f0529f86120e2a94ec3250fbe20041eb529b8d161c5a94cc761231d4a5e1578716a52b14d422452938e1e1a62948c2bf0c4a4a3e87c8236a51b149c0af528b90be45e2944c03304554a1e0c78152a417056c9058178a50b21543425283839a4a0629c816a8f1304ec3c4874ea4ff19e42f785fd045549f611a927b86860f1a93cc1fb045549de36286bf070949d642f9162a4e71b9c3925271a4921e4441351bd857a46f2937c61708552116422887aa4db044c0d987710ee61e3c3d9815903be0d0c935c3d3078d49a69328770a4cf47240405265a39201e2931c61724b70ffc2155253a2e201e2202c40508061af2927c1bf10bd492e03c9171104d490625584cca4771ccc91ac6e70b661c92919c7e70fb948c615e829103da46f68de82828f971ee43e5522990ba17628c8c0eb008e0a6c8c8521da43a059a90fc03d0edf03ac3b7809aa43b1bbc1b5521b8a7a11221b8d1cd04690da61b486b506e1467e8cf843ca2ef06fc8bb446f811e11ba8c8c0892321484e044921aa41b022492751d780d648728c3c06b230d475636791d6a39f0b348ea51a981d246a2875c07521d546660298084a313023c919475580da1d528c0c1b523010ede03583b6913b03cc92048998952483244bc08f2495225625b9188911b0b2c91d488580da473a441c4af233122060da925a90ff01d49294879836a48a243bc1b5242521d6253923090e7022491a407980ce01e203fc06700fd01ee033807a82ef022c0bb423580d608d204fc089013d0a0e046828282f3022c0bc417b811605ea21ec06d0879026e044809a88e3023c238443b80da10ea220c06d088110fe036843e847701ac11d423980d608e20afc06902bd056e034815a82bb01a40ae415980d20562239c08f08e50276044809c814302240504285811a0a1223ac08f08e921b6446887e90872234421481b911a206a3f5c88d0fd51e9644c87a48e9722143a54869910a21a23dcc8850f711e1e442878690bf225490f4743912a1d0a410c89510d9202644a8820900f202440347f990121fe23f2c8090fc91eae40487aa90bb217c42e484d90be2132422c85f108920f642f883c903f217c40f47a990be1ea2433c87910cd207643c881c8ea722743a947fd8ffa21da42bc7fd10ad20d63fe883490ab215443a486b90aa21aa429c87310a51ece43987b28e8f225c3a3480b912e202a3dbc8970f6d1a9e44186a690f72204353475390f61a9a00cc75300311d3e3a780188e971d2c00c47478e8e00623a1c7430031480e0778067240549260359248904f044c0348826a37306cc9315109812a4422881c6bf220543f604a90fca19f01d4867461b8d82186a19ec6c506790cfe362833e849301cc124428d812a0a32863c095218d112e03a844a82cb01c40b2416b80e205aa0b6c07102d902c604880b082d301c40b4416780e2059a30fc6c10c3d1876360861c8a3b1b0c28e433b8d8a0cea1a0c6c506810ce636283388e131afc38450b9812642e20c3c093030d061604981848317024c0c5444d80ea1132227c075089d112603a8448a1cb101c87250b180e642c214ac0f503de022c15f82952371480e9018078a2eb01c48ba5263811604340c88176a4c317ec01c47658eca22143eb82e6a4bf0f5416082e6a31f03c48dc41a78e7a1a620d2c1a70e2a06923e3c2c101ea1f1a3e4d18f0f9149763a083952189014602880fb01091f1e1ea82e4852b1d8444a87c70529458e41684ce8ff7009c01a844a88a301d422847cd8b9e17443dfc4fb0aed1e76398872a87db1f343ce43b7859606f41c39163076e1efc44287fa87cb0fb438783e4970f165c5c3482b8ffa20aa3cbc8950f2d486e15f80eb22c60a4c90d51f5811203ac14d804701351f0e00c91f50f85496e0858158a4b3024c0e59250a4af1994349525580ae434211bc06b046d1dfe25e8696818b1dfc0625253820a12ec0715251820a12f4071524fa306027a576cadb07562bb23c4c8730f1148fe03a923ea27f1d443b04779818a44fc3bc524d85da038a925c3f708e9461e8c380c4a4930b148b152479022208e44b8822a48b025416880e2a47f14f40b3407d80ce03143bc88950ec201f4003921c85f70bec07151898e3616a2409c0c52312056a3bec0c50ef21df444a88850ec2204c91f843aa48701cc16980e2a4831184265523b837a022c91d523f801201f291ec34722e548ee08983472389)) (q (ReplayFast.packedGroup 6 0x429611d879102bd407e038806f1b420d1c707501d8702054280ad0a5203a4054311901ea14b42ac8518625214942ae313862d215521863378860a45301d4831486190c2036c06b88eb11fe51bca4488c5291650a437085d1291a0e84914548da09e0ebc464548b918a23ac43088ff11a20eac914d1272452228aa44c0d901ae01cc03883690dc650a41e6546f90c223fc380946ea90f0eac893948587ae520e40388a4a8df01cc0378381286e0df445f88d1118a0c1c1d586d50e42227c45287df100e0c94a4083d690c31b74a378707070250dc1be88eb11a2218446253a5873a4e92430c8bf060e01cc03785d910b221843ef8807064a081c13b82dd07ae0e8c4645481840e0b7413b547f868e0f1c83b547d80ea01cc325478582761e1403c547ba8e210aaa3cd47111e543261cd90c8a8ef22fc8f088c8a8eb160438b547391ee236421b88e0a8e301d403985ed0c9151be36e866f2205211636b8845227100263b3881508b610ec004807aa8db0afc993546b857e475a3aac755046d51a60e3923ea8cf07aca32c2cd046d20364068824a8c71cc439254618bea190aa2fc6e90e4d517616180eb234915b62b690c2905311c434188551051516e0dd811302bd516603481c323dd515e20786bca8ab0b1411d545383360552a28c1c102bd513e2bf84770b75482e0dd81130322482aa26c74d046d512e214805f0c3951260ce8154a88f28ac4fc81371505511645988dd026e22faa21c07102ce00b40715111861a05c488854418dca1c92a1fc6cb0de950f627986ef0d79502e3a090f28d3b1a7434f940aa877161c2f2543989f615c49c98542a86f0e0ca14543588fe127aa19c5950ab950c61ce80af056950be053849ca85b025c04a92b4a0bb4174703845720cd50ae6e68ff508ae3fdaa14c73b0e110ace0488095056545be8b7807aa84f210429654258dca1fba4efc67b13bd508e14d8e8aa8231614a08542190f620f428454198b160e5ca0c541f8b1a1272a0ec097012a4a92a0dc8890fbe47b2a0cc6c326a9505e8ed8326a82b12c43c0541391121f7c8f05411812e024426c849ca81f13942855403812e024c2be9402a81b1f8c41e913ca817142ca04c327280f1f9441f54058122025415a540389ea15daa00c091012a0ada159c2f105654fee1ca93faa63312b498c53f586a24fd437b53ff8e2a4fee048809527f54ff604b80950ced4fee17882b4a7df02440498e71a7de39c29fbc6cf27ed444e88988a0a7f34fd41a853f786a21be49fac75d11254db6362936ca7e7025c04987bea7e31d6c285539f90da228276ac395273d39c676a81971ce14fbe0c881931c854fb68b881588d371a6c350852aa7d7080410186bca7d3023415e91eea7cf1104923d24708e94f9603581eb0e854f8e25883f70c5a11029f0c11310254f7e04784af10bd4f7616581c523494f6e0e48184a7b31b4438f53d785a20a7c9eac1f9051910e608981bb00d21dec8d291c50e8e473421c823aa7a701540424b998cf62e6244dc89b110d47c689f843a86ab47c42af434d869a1a7c1aa4ef5857e0b0c77a53d18a6a1c929e7c03d01394f362ad8474a7971ff43e853c980be05429e3c7390e2d4f160dd811302ed4f0e16a83c6a783494c0ad53bf812a0b6407153bd8216044c71b53bb8e8e1d8a409c06910254ee60318038a76f17dc9dac6ed0d791f261fa83f320810a0615e82e10f920a029d9c4b50c4610f29d8c535275f130c2275393897e4e4a8c5c1b5231605729d6c31507360cea9d5c1c905b20f1a9d4c5d910b2216c41c888b0a22142c22a869d0de94e9e3f088028ebf0ebc3af53a58b1a02bc0d753a385aa0f429d0c83b11414e7e17883eea73b087419c539b8e761c5a9ccc5830e2d455e3649156a72f13ec2b94155823606120a7c155003e053a9cac6bf27194e4e203844aa72302bc15c538f84424e2a9c6c7370e2d4e2e3349338a71311fc9805387911244ba9c2c4e3107214229c1c4f50a394e061d2838ea6ff17bc9bec47f0ce54dee211851ca6f31bbc2a153778dde0db29bac73f26e70bfc349537185fe0f929b7c30707560d429b6c3930e2d4dae18a833ca6d3108c30e53678fea1f848f653658b1e15ca9b1c73d0e2d4d8641d87f4a6bf17bc339535d8afe11fc2b8535b90b217629acc70f0d2115862ca8560a2d31cfc8b4535785b20f329aac73f0e2d4d4e0a2851ca6a317cc2f88038a69f1a7c37c534d898a17629a5c50b025a06ba9a4c4f50ae14d1e360871685f70bac17d534589b217929a1c147067d4d063fa933f911642da0ccc13703314cf64268560a6770b6487e53398bde186a99bc30907214cd617883e6a66747fc997884aa6631fd4997c88b0df14cb625e84df01c54cae2728562a3bf0b648ef53298dce1cb2993c06b102e46848b39325a34a003c11b5323811e12c442f53218e2a126298fc57f0aed4c761ff8448a63746cc408531987ee1174987531780d2149c44190ef02bd4c562fa8672a627161c0d753118086115c987c43d227f44fc03d4ebd9d7a18b475a4d6581de3592986c0930b6e16bc0718027030d16ee2dd84fb0ae14c2e0e3812103094c263118682a557026c95581e0a60f049c0c2530587aa06dc901530383820d1c0ac530189f615ec2d58570a5ff06140c481290ae146768ce8792a4c317f493052fd8c42) (ReplayFast.packedGroup 6 0x484c7b14ef781de21dc9258fae9ddb03bc327807500e23e1447d92150df61d843358665110e1e2c47988f710f217a43658115022e1d4a774c64b1e0e20a41728eed08ae099c91485570a321b0c03a807300e2009c00d8f4f1fc23f1c346929b1dd23f4a776c64b24523c1c2ab8519245620a41728eed1e0e099c4144eed8d8648a40398071004e006c7a68fdf1f8a1a3494d8fd11dd30ccc43b814b0686529a76fd3230ec13b0e41187bc93330b2c91e4829905201cc03a864690530b94414922911f6195447b4829a45223dc47d9105287d206ea6d89e28c970b94039881b0c96115c22e8f391de63c842428f33095a0fdc4148f3e90b70fdc25680db01ae1884a3e85d10b9e147c2ac93e68c97206c17280751e4e3cac2318f19090a124c7928e47007a039c796808f00ea3cac0388ec700e63bac03282cd0c4a12c432393751332076c0da91a68c8f192c358864690373c1c17292291d863b7c32794db0cd6276c2ec885b103618342334ee58912391a76fc0751dbd3b0e78382e508ae347c3ba8ec31da7099c7704ec39aca01cc77782bf01e207ac90a8761101e08dc3168f3a9acb09b47804d1f8056006c36186c10856347a3bacd6500e63ba4791862d059a12d43ba94a11e351dd60398ee90d1a3bec0788f23059a0364014848709124a6c72280891da60a3477b829323361dd44394d658d1a12142498d651d853b4e06b8065004e0a3c1ce81851dca38fc7818ed3007a0b348d44ee580e2019407882bf232e0b8c3ea91b310e63b460da8e349d8701cc03880651dca3b0c7768e3b01e23bd4256803d1da20a3c0da920c9da303640148ec9851a19da6b2c07100ca35947688f031e6a394407882bf036a023c256803d22fd3596038806f00ca12d4a598d651d923bfc72481b5011200f403c91c928b93c1e172807500e653747868f091dce115c78384851e163c44a59c4ad296520a6166862d10515376172922900ea155c47d851b20b6193ca6dd1050df5416e82d846308ae419282dd05508ba416aa6cc07500e601c4032845700863fdc7b69031059a03bc0da80790ec21d8c3b4932323661f6c82f82e70912076c04e8ea0a9af4184a6ac45720ad49be015801b24dd534ea3694d180221102a67c1a30161527e94d92c704f5343606b944885cb48a403a806f1a1a527c6fe948d05ca48ac78454cd8a3e1532172cd0d00de01d4a4f8dfd025a48a417285549dbf099c76f54cb807a49a404e52a3832e4a8aa64c185298f065c0c88e72a98b1cc438b53478e624d1aa4fd49f298748a42aa54bb8d9a1bec38b8889110e0ccc3ef8841117e0c9c352852aa93f527ca5d82e4a98315fca5742e588c2119468684c7099248a447d86fb1112223c432886705ca23cc2ab937b89e616249bd54bd8cba1baca3842e585ca52f447b54bf8d921c72172c8a700ea01c403286cb0bd218d4318860f242a0b3433d87610ed2460445c885f0fb60bd40ea82e51ecd52f603a80730dd617d432654bba93e11842328d0d098e132491488fb0df622244438839217a229c096851f098a01d4039807100ca144446e851b1ef2424480394bb229223fc39894a4a9770d1c165918aa96f01cc03a806f2976374aa4fc06f1a1a01d40388d9b036a48a42aa851f0aae01cc6e984c709921314a5b8d810216527ca5dc2cd1c4952de28d8519296d52e639f910aa96f01bc03a80711b3606d40398dd31c42343c91480db01ae009c00d8499094252dc0a583330e2e1cc42e78e250ade0b3491b8daca96f01cc03a806f1ba601c46cd8d0f028e068c0cd87171b5a1cfc0458113070a38941a182cd2389524e05784a0a8df07aca354d0d898e3434914946f0aaa147c06d80d729261cc42e7845908b601bc91484531c3248ac6c4949528de06d42ac810b2416056c6d9878d0ade208c44b8e28a8fb1b94a3e501f81b2035c1a183cf203d3436686873f0e62116491488d111f623fc37d8887217a2324a5ac3a5229152ce166862d29430fdc4145237811652c2686c45308b6131c264922901b6035c0378027294237ec70b85571a1a173ca59871900de01c46cc80731ba2019404581bb1c360b3491b4d0d80de343470b80711b3201cc6e8922901b2035c27a857d0a3a155428f85bd296a36ac4468e090e2e0f641e654b580de3434013801b0e2e0ccc0ce814aa967430c6d554b183764f82a57c0d7004e430aa56c19f03095286015801b294219ac21554ab81b2035c1ec83cea94f0ccc1cb8384a943529ca50495b927a256c10689daa9531f7c19254a7898a52961368696a837506c37d54a3832e06446aa54a188a6116c0378dfb0a36131c264922900e601bc6e6949d00de01c46cb8d7b0216155428f81b5293d4a8e04e92a30275527e4538812a93b0b34703549ba91a37f2914c66f2451526603a806f1bfa1164702549780ea01bc6c484591b014c3e00b8007261d525603a807100de368c22c8d9aa45348a4382886129271314348522991b21cdc91451038dba440aa48c57f26d9523e03a948f08b6118478c548f80ea01bc6c084531afd523622d846120a950a63b0875108750dee371837b285151be03a806f2916428c2328e20a4532184037870928de48a4a45c45b08b238c2a44d2150ec208cc42f529d860e4a72988c3f3262151be06d80d70dc21b742e850ab804e006c0a6839b02a1))) (q (q (ReplayFast.packedGroup 6 0x23ec84c8f7f20b2402c21b84330d9a148c37a888703e20fec15f89bb84da40fa4d9d0ab0e2d26b60778071004e006c84a8f8d2152146c0da926f029a3f9c0c7895ba542485249ac3330e2d223670284551bf5218e1ce893490b722243ef912087f30fe434dc11511d50fe61fc807500de360442d8f2708ca1184079948f00de01d46c08f291e563c2438380731dd623ec34d855311ba16cc47f91f3111220e4288469b914e01942a2842311c223cc36686f51112221c43288410d3614ac30784eb09da01040f593bb2429216e03a83f91e52177442d464b80ea3b5c0d2864b1c8d216e08a83f910b6193c262866b0cca27344e8922913a61b2c37a888f110e20744208467082210544d685890a3a138427991391375216e03a8f2901b6035c79585dd2452274c32a865713a22734a3e94bd0ba10fe608a807307f2116c22b845d10c63ce47908ef31e7a17742428f3310b627443168f3e90c7045447583f908ae117422d8863111a1774786870701de01cc77780711d96238445388fb086e148c29484330dea221c0f883fb059a3cea446cf371e3e17840778485111a3cc476d84ad07ee52bc2ac857108ea144c412926f23924854771488d81de124c72681932995218e039807100ca15144318f371de23b3478f926f090a3b8c0779215114e4c04798804103d61d8ca5783f71db6044c3a348638a8a147c03885ab0bba3b2c78e926f1dc252bc76c80ef022648548b888788c97064c45943f987f201bc6c381150a3e01bc0398d7500e235bc6818d7b11d616cc2d585db0bba177c6c281b501ee525c2538757295e1c5c6b8808b022622348e28d7d068652aa1fcc06f1b0e530c03780731aea01c46b78d7b036a17746c2948f292e129c22c845301ee1c1c1fc84370a4614a4325875707f62056044808f1aa212346c1475780de01cc6ba82bf04da35e2325c06f1af61c1c0398d7503d607cc0f88d7310c6221c30b860f0dea276a1fdc1b523ad07c60f981f10ea50fe603780731aea01c46b78065115626fc1fc806f1b150fe631682cd234a4684220801507f60fe48e2834b068a11a637a8753110d045603785d505ca192c91481151b0a11a46c3462f902a468487691a5001a056a234c06f00e635d40388d6f00ea360403285570aaa16249bd851f09e614742428493036a360c6a8808f095a03a4234868d1af2362c77a875727c511a603780731aea01d46c08d8910b6189c4ec89e2822b1754914864b05ca01d4039806f022a387c6878dfd0aae155428c851f115e11a4317929b1b6518be039807500de374c0388d9b01b2009c00d80290666052c1c2839d033a0d0c1468dad1bc64b24a2d446980de01d468785d51c3e155c28c88af004e006c317814b1366193c133929b0cd611a46df839d103a256c447914c936701cc03a806f1ba6388c3128e248c5f01bc03a8d0f0666051c94d862f0caa388a457c02700361cfc40dc71726da0e5c0a54115822a192c4d98d6d1b8222bc316881a9b8301d4039864f0c4636ce32388f69adb48a40378d6d2456369a6d8c4551c29369e71984551c3535b603782671b8d22be039806f1bb2099c6da481b896a26cc172864b022a22bc91482e500ea01cc323881a915f01bc45782671b8122be166922900e201bc032802700361a34345899b0d86162494d83330296068ca53834304ce199411c8d8f1b72355c45791cd036a51724d9d22905ca192c039807100de38046e68d97136606d42ab85551c0a146c28f868d1bf6381c6f583f3096a18b407a946d088126ce037864b05ca01cc6e692290056006c22a86271bf6146c2a6842b297a278c9d489b292b323ec37c914d0df61b1c47b864f0cae51e208ac64b12b20452347c5ed0c35045608a820700e601bc6b6868f04f201cc03a8647040e48a40378065004e006c915861f0aae1b0c28c87170666052c17a819d0346256c4ec8dd91c6636cc6b584b5059a022c02391a893b3195432b89d89adb01cc103806f04ed2566325811505ca48a434685570d86146494d8e2712b12626103807300de09ca4acc64f00e601bc03280270036052c1ce819d034619ac3328db112b6013c37d88890fbe256421a89891ab2376c6e58f031b4d2626038806f00ca18b46d28df71ada06d415f80f5053648324acc95923da2622713c20700e601bc19982729b63051c1ce881f12b5266e013801b02a20534414c6c52191207e37d846b103e2242317c91d03b6266a08ac06f05ca38ac7009229245638541f9804f08aa38b4453811504da37c208ac07100de367c0da80731baa07ac07a8829057e01943bd946b0e8e18bc3158115022e1d4c44386f511f520a6039806f1baa0afc0388d9f01ae019401380bf086a12b411b8e270f7a1d1c0898db10ade430a325c2e5245201cc0388f070c9620a491585570a323ba4776845701de39fc8048f7d03d64854453876104da203c81e82bf230210d411b4e7f80821b0c91480d900e60194013801b00521a3494d83330296068ca53839d033a0d0c1468efb201e3e6c73f8fef096a3c0e1618eff811646a277dc0711df63d9481192711f593bee07782bf25c93bb691485570a32155428f80410d8648a406c807500e601c4013801b005203bc776868d25360ccc0a5818f0346529c1ce819d06860a3477b8f5924963e7277bc07500e2019477b8e5f1ece) (ReplayFast.packedGroup 6 0x254424885130ae2124c32549518426124c03884910056006c21585570e0e1c04a38854f2872192ea57864a842748ac38289cc82bb0c84208811500ea01cc037802b003626e40ae89b7085612141098f0912a23434a4f495180de01d482f858f00e63ec42ba855b135219ac13c8207044a14444a8883f0fca0caa109c15d136e26e40378115042635ec03784851bfe0c844df8e0524de1a344c48dba937f0fdc03780711b2e070c0398dcd0966019431388831022208c23a855b1b5234349638deb01ea51b2109c15d136e084c4df89cd0e6e155a4dfc5e31335084e22e815d136e124c08a807300e201947628ee71c823c3c0e1803d01ce49bc76e869b042526de0ae806f022a01d4038851b1af63c24762845d0966070c2938f0f00e63b9c0388ec500de35ec03288a71366084e3468ef882bb01d4037815d0a3635ec784845b1e190576037811500e601c40328213096626dc7008f6f1ff611740e1852720de49bc7ec804101de01e43b087510f16057443c800d002a522422049b7822a084c00d89b900de163c03a8071004e116ca4c8d7b24de26fc2f2870f0e0605442a989b7067126fe4df899a8427045403a8f0920c2175c10949bf8e06155a109c06f00ea084c6fe49b980ea1c3428b89bf1372266c78449bf80de145c386899b1af526e600d85170afe52bc245858d09221c5408a858f00ea01c4013845b08ba3c347b790691f6a41bc0a985270ab649bc19c89b9136f1aec35a85428eb71d6c28449b381e20afc42f88130ec2001403c49ad9a8a11846a04973804e006c1cc839d029525ae316946692d307bc8eb49678c4a519a4adc2c5233521ce078807500e63f1c7408041053649a443948a9857e06d4032834707aa08d445491649137226c8f949358c5a23da455c1851b591f563db87d48d370afc0f5829b0d35206e064801b299d1a6e906809f086a1dc429bd1cd046d14ae039806f057e0af46e4437181b201bc014828f051a0dc46ab82911ab50fe636791bb22410dc6149829b1b6d0d2e14b8ddc864300ac00d86c30d8210aa08ac69b07f201d40378115064217742f085e31c0638841a58e3108aa273470b434b80de0d2c1368df2869701bc68980270036206c383806f00e6375c68980d900ca009c00d8029139a385c38b833302960e140c7839d03460d0c6b4828d0092484c6f34321822a1a6c1fc807300e201bc032832106960dc47158e031c62375c6d08453094e1c1c70b851b04ce154c4cd8dc30a3e1d0439981eb203e06d407b826d1be60afc11a87c1239a43b48d2800d02bd0dc61fc869b022a0c841a585db0bbe14ac229806f0a6e0dc44e68dfa8a6f01cc03789cd1ba10dc625385370006001c4e688bf00e201bc0328027003638646cc87170e0e06d407b83331192052c16294a7234a0d0c1b84537917e14dc38b87071156232245fc02700361b1445f48c981b201bc013801b00520ccc855814b0a360e741468de08a6f01bc68a85371c3122ae464826d1155232625380f9087310e43628934887307bc162808d00e201bc013801b02a2052c361851b0e2e36640ce94a71b560d0c21c48bf8d860542455c06f1bda342429bc51b136514ae34d85df0bb60fe408a832106960364039806f00ca009c00d80291a2237547008e2d0e0e14ac28d8e150e2e0ccc0a5818f073a529c0d1828d0686359c6f2804904da484c6f8452b80de34442ef85db13650d2e037845908aa3854715851b0bbe266a190c1150d360fe403a806f1c3e38842ef832108be2734709432186960c8408a806f00ea37f4711870711f61b3437a8887108214ac27488e48697045403780751bfa388c383869b1c42177c2ed83f91a1e0d2c4df854513650d2e190811500de01d434d8e2107f201cc6e980711b3614dc1a583470dea22244438839217a452447085450b6626dca0789c88a6f01bc03a8dfd01ee01c46cd81b501b6036406b8027003614dc70588ab0ba615140a8837706fe0f3a455c06f00ea01c46cd80d7004e16cca5b88ab1c4a12ac86191c5022636b229bc06f00ea177c6fe83a10a6e16cca2f89688a6f036c06b807300e2009c00d85d30a8a14dc0a8832d06e6259c4b9915712d50c86037811500ea01c46cd80731ba637f434d8e21036a03dc71187070b5e16ac19044ed879a382a190c065114e23ec47088ff0d9a47cc44390bd10821c8438e852b05960d1c25584ed2309045634d83f9022a01d40398071117e1184231845706421b0c2a2854b0b06232484f90131f0a03bc0da88fb11c21b3437a8887217a210429584e911ca16bc47f89990e41232603a85dd0bc6418c47d94bb11c10c8622b8461082201d419085dd0bc2178c6a389b2864301d403880270036535c7c28151029a0cd40c780ef036a256c7f042138056006c21585ff01de01d40398071004e116c2328f6d20ca3fdc0da926f1fae01040f592150ec61d9c3db87b3042607841909286917f1a6c08a83f9135a177c2ee8075117e2734a469056917f0fe434d8115135a177c2ed89db0d8615142a588e111f61b3438b8333117e23244f1d1db23d9276e013801b21564be40a849d981de01c47be8fdf036a256a4e6c51b133526b603a8071004e006c07789ad211e418c7c3851b036a05440a68335031e256c7f149ad81de01cc038845b08ba26b42f1899b0a8a152c28d88e1114e)) (q (ReplayFast.packedGroup 6 0x178c38b48b980ea01bc22f8e1f0bc622e46b18717119325cc40d48b980de01d422f8e1f0bc6036401480e900921c5c19990ab12e622fc2a5818f294e0a341a18de3058a07bc11a87bd115f46cc04e434b82ba084c43b834a8c9301d403986eb0c9121de013801b0bc2160c2c3814d08711d5e038806f1b32114c6cf44e788b236c21a5c15d04260dc408a83e106964d8a21cc06f291e36121b8c06f004e006c36286c302a2340a1a5c4b303720364038806f00ca00a41b8834b1b3235bc6d18333117e1c1c1338973031e068ca538d8f04da0a346a98343009e36549098d9286e301bc31384551afe0ccc45f90ab1192068c1cb854b011a0b146b0838501d20cd21a5c52701b201bc014834b06e2099c6c48d6b2156097c4b985451bea0a3449782931bd10dc603782af1036099c6c4434b8a4e163c38a870f0bca12cc0dc8371069609b4244843909ce0ccc0d188be89cf06e403780650eae35e46c180f5011e465a21cc0d900de00a4147881b1ae635e414682911aed0dc60378d891c32371430f8333215625cc2a284e7129e08344de434b8e0e0dc413680d900de00a46bc8ded1b7235744b984e7051a0d2a1b8c7150e1e01bc07a82bf06e221dc6bf8d611b7a2324023843890ef035c037802709ce0e741cc88bf030a35446b8808927c1139e49789510a8a1874496841512710f86109815d022a01d4039807100de374c6e68d911aea3744293845308aa37546ec85e10bc60f84855897304ce151440d826d125e0dc46e543e180de01cc6838716842704542c7807500e6084c273846108c60f847fb8eeb202634b480b87070a1a27342f1871700e601d44b98267103609b445c8fc71d020a6c7f843e189ce010c2318213022a035c03a89ad115e17542f085e301de06e41f08f091a721c5c43b88bf0732512440d89d91f62064c75048bf804e006c0a5487781de21da1f0c0ef0bc617842ea8075004e006c1f08d491e561c5c199814b10ef063c4ec43e181de178c2f080d901ae01d403888bf1a423b1c4d4871710ee34841f083d91dfa3424789487784da3bf443b923d06860f1c78948bf8e0e0364013801b005222fc38b833312e6052c40d826d031e0674a53828d06863bda457c9ad09ce010c231821302ba045403a806501de06e4457905b0d1a01e483394d90ec212dc16688ad10bd22be0dc80ef00ea01944578f2b13523cb425b80790ec24f7c42f8f2501123b92457c58f004e006c45f88eb115e1c144cd85150a32151c38b88e1066616440a588e5033a15ca457c8eb117e01d403889cd0aae1554457851511a2150c0ed86ef1166051c1c249ad89ce118c230821302ba04542c780d901ae01d403890611e4e3e144d690a103861c1c1369043139a276c2ab85550a2a150c37786e7115e0f3c83f8d09868e21da4edc2bf01e201c403a8f8501b2035c2f288770e821ccc91e8343079e41fa4ecd2a100f12736013801b0a3205342c38556937f1d8403c47758536027a273c21302ba045403a8775211a11944df807520aa4244383908d09523c640388f790b1e139c28f85530a32272639e85e4937f01d484688c58bae23aa3bac07502ba084c82a8f19022a163c3ba850d00ea4244039900700e23de406c80d7102a23ec380943706fa51fc462477580ea057410990551e32009c00d8775102a23ec2a5901c902b193c32a865711ee23cc2f686188eeb05741098075098a415484884670e0e207447d888f0df5192e15f91a88a1b1c1c3ba85548427117422d8457022a12cc0ae807500e601bc032864b0386149c10994d720b63fd4346905d205e18b407894d31365084e08a815d08ae116c22e864b0a4e070c259858f11c2143426c82131e391436453807300ca143440a9009212e26cc4c4c26d20792056470807500e61dd48068647126a426a3bac8bf00ea01c438385570a2a14642a188af25361bbc19983848a1b347c78e87751e41139e47081c30baa15242a288fb11ba1bec44488390a1a139c272815b0d37168c42b87948c9701c47c0807100e63d5c7c1862d0cca23da1f1c66528e50cd61a191868427116c22b815d20ae009c00d85d50a8a05340a8818f066a27620aec15d0426146c013801b02a20cd4015842b022a163c1f1861b0e0e48ac39e89cc87c7146c4a889cd0e0a154a109c64b00de084c1908411022a01c41f185271ade3b2c22e87751d9d0f8e3258115042612cc0ae8321082201cc038881508ba26243ba8ecb1dde070c1f18e4b091a3cbc1368f01011e01944d943e3864210443ba869b1ac90f861f183e08d37039c01e80731dde019434d8ed2931312cc0398f391de6121479983f713124f8c79f49899022220e4118470902b01bc259807300e201946c28d6f1aea205424284930386360c6a883f71312362431388831022208c23a85590ab652bc6b8498980de01cc6ba80650d1a362c6bc93e323425172325c21308b6057422c81150966192c0378d890eae01c46b781c300ca03dc267882d27be217c6c18089091a3542325c5d70229084e0ae811500ea192c1098f270bae01d40378d8108ca3cac4d480711d8e070c25480f300ca262493a49b9906a133a4dbc1eb046926a603980751dd60afc1368efc931301d4044808f1c8e1234792421382ba273439e821292a301d403886b70d62150a325c4d9022a163c0ae8213090a) (q (ReplayFast.packedGroup 6 0xe2603a807100ca124c244849507121b0c35f8d251a82350c231808f1a921534346851f1a66352c25889b2871303bc01f807500ca4a6c963892d059a0e24231908b1dbe01e21c4c2cd01de01d4032909d208a4c8c94c433382ba01d408a80731a5a3fdc1998e8109261254803929b08c6405a199c07100ea01cc7ac810b1a5a03bc01f81970f364a8c3b887730a0a1e3c3d9887903c2147c2a692290e0a164438b911f0b1a245214ac15d022a01d4039829506661a341c48ff71fe2099c43943898d1a03bc01f80d901ae01d4038806500f21d843b187690f1646cc3ed879b1cbe3a6c440925f057e0b9c1a1926b1d550cce14a815d022a03bc01f80750666118c1a28eb886670a540ae811501de00fc03a807306663a041a2d2690f350cce14a815d022a03bc01f807500f21d8c8d9879b068a3ac42428332868b0364039806f00520a3487e82a104ed0cce077803f00ea01c403280790ec21d8c3c5880f23661e6c72f8eb51d1e042c43c8881058a22ac8cd834527be13ac1fe8844852b03240ae811501de00fc03a80d900e601c4032801b0052124c244833300f21d843b187670ed21e2c3cb880f22d61ecc3ed81df052a0abc058839b033e0a34115866b20b6186412f85e70f923de48038fb92076422c813810b10f20afc9e2838927be466c09d84e310891f2601f807500e601c40328463202e3e2484e90290216231214ac0ef00ea03640328029052a0bd4346828d11921f2449693232116118c84e492da126118c85347c9859a0b14815429581de00fc03a807300ca1f2414a901120320b0c991429581de0364064801b00520afc171828f0162067c14682948f9301d4820808f0f910a561e980ef00ea0f5415f82e3125a3e5414a8fcc925b0afc06c80d700ea0a44972927b2049232603a807300e23d648088feb1f8e406404782c9096246023e4c07500e601c47f88f6720763f4c08587c927c921de0ae811501de00fc43b88bfa4ca1ec243bc5d502ba045407780d700ea009c0f0818f299206440c780d7004e16142498489066621dc0c384890b0a22a435685dd0ae122a62c2892c90ef01d4693892c866703240c7801b01620644077803f01ae01d4039807100ca009c15482af030a3ef47ca8fa11f723e747a283f5242a042c455876282bb01d403781151bfa057443b833309b2387a199c5d500de01d40388d9b036a042c0ad878f0f621e5442b8d0f01ae009c07b81e10666063c0c88dad030e16142ac87170bbe388425485a290ef01bc03a80711b3604540ae81b50216056c3c787b10f261f6c3c688a91c3e03dc17281e1031e065c43b8d6285cb175c172487780de01d40388d9b036a042c0ad87930fb621dc45f8de290ef03dc037807500e2366c0da810b02b61e3c3d880731ba6035c013808d058a204c263887703c122a6037807511522324022804d1ac6124c70948c9a36601bc03a80711b36042c0398dd300ca1e6c6b184931c26122445f8e1d1bc623161fa88aa917f032400d80b1051e01cc03a806f1ba60a8c6f782bf01ea0b8a3cdc1970f3522a68d9806f00ea01c46cd810b00e6374c09680d900ca00a40c793a51152358c24984891c26387402683f511560a346f148ab811a07bc3a348a9808a1e6e074809c832b01140ca813a86971e1c3cd415d80de01d41a58e1f02ba175428f8dfd022a03dc19988ab0b061cf445448ab80de01d468785530e724312454c11500de01d46fe815d0baa0d2c70f80f70666343c38b433380de01d40388d9b036a042c0398dd301b2035c03288a903c21ec43c7888126060d0c19948a981ae01d40378027031e21de0c888aa8a1b065c9574439808a03a4951434b89b205760ae81148667382c1ec83c684271adc28e415d8a3e01bc03a8555245205744628e1e82bb147c2aa92290b1e153c096858911d6164447284f50ae2121428e411580ea01bc08a858f02ba084c1998439069621dc6c0850d00de01d471180731ba63894312807500e636ca43bc06f10ee22a470c8dc11b4d22e631382bf01ea4c9c2208011002e51aa454c87700e601bc22a8dd900ea01cc0378647126a369a43bc58f0e0e143440dc5570aaa13b62c484f30a390d2e21c821302ba045403a807300e201bc0328d0b1af637f46e68d971bf612cc44681c30a4e0fcc346949d20ba37ac316844110320d2c6af84952536206c96682a91bbd10e6109815d00ea01bc21c8dfd1bf6114c700443984260ccc08a807500e601bc03281b9087238946e98e1f096e0b3407b85d7115a49d221cc15d042610e42768707022a163c03a8071066615542ab85150a861bac039806f10ee114c2eb8dd11c3618b44e8487780e601bc6ea89351c5d13b603a806f07c2384c70f845f1c450f862738e1908a638b21a5c089057e03ac3c1433387c2084c0ae811500ea01bc0dc83331a1635ec6fe8dfb0966114c1f98e010bc20d2c2768d5f119224b2276c06f00ca0224074949d0f050dc69ed8da8869701bc03a8dfd00e2365c29384b3103211043168e0686670f84109815d022a036403a806f00ca00a41b888770696384c6c088b91c461c1c2768d63009222a41998973117e09b40c794a71bde0a341a192131bc522a62c7892d139113b6037807500e2366c2c780d901ae232449685e51c3e1d0439984a901ee099c1368dbf1bde07ac45484ec925b) (ReplayFast.packedGroup 6 0x52bc41f87e506621c5c2488497111a178a198c207045e0cc4a3b4433845e0574015801b11d610cc38085490a9651eca394433822a23ac0da841102160574015801b11f610cc215855311ba147c0ad879510ae148c28686f909661d6c2d145238d8e1b2ca3888f68a1b045447d84330aa6147c46e88a7036a0fec208810b02ba01d403986f91112223c4438839103a42f428688ff0e421c7425a82cf0c8e204c47b80ef0c4611aa286c07500e21b9c2d9854309c21422219c15d00ea01cc2a2864728e50fee08a82e5114e03dc0da815d08b2116c117807300de0ff41fd8d6b1bb21234714850d1bea10cc025825f1b89143615f89ba886705741fb806f08b611640398dd9022a03dc17288a7094e042c1178df504be37149f2916287fb011428643fb845e1c1c08a82e501ee06d40ae84a702160fec21185530a3e056c4dc879487f70454117870711f60b9447588a701ee06d40ae8459094e116c08580650056006c2158371086e10bc29385290a461bd44438893100e099c1fd804b07fa10cc9f289a90f5a0b2c1eb81e4886701cc037843287fb16140da832101b201cc037802928de35646eb83fd0bbe1c5c29589cd85520a321fdc07300de36d413681f11b720afc1fd49c98f7a08d24dec76d07ee4f92219c26d1b950ff60da810b00e601bc0328433230a07941a183d307aa0ff46e749bb81ee06d4253806524e926b63ac86fa8f6b07844dc87b4935303dc0da84a7086646140f2834707ad266e04e818f27b525ce2ee85590b950a561368294929f15bc0c3492d836a03d4409491d8116022404680d901ae01bc0138029123a35546ad828d073a061248ec08b011e01bc19984891b5d24661a193aa88671ec43d6878f10be10cc0ad490f836a042c487878f0f6207840cb8eb304da3a6248bc0ef0926494c487c93913764262459c1b501de042c8c782bf0ec247243c5880f10f210dc2199324911b057408a810b111a145c459893910f248a4a6648b381de00fc929488d82ba117422d8457045e045406b8027212e1c1c2c6857f0b12061c2a68fbb0a3e482c0c8891d121e220637d875b89ca1d6a2f1c12d00de528c0d288b286e31514470422f8bc601bc4468e0129320574253811500e2365c08580731b9a036406b80c900ca229c0da80f705ca23ac1b8878f260622040ad8df9068610bc2938e03045e03143d981e503c20f4c0c78191079e4c346d4422f914e01bc0388d97021601cc6e68065057e08bc6f5874b0096098c6dd437180de01c46cb81b500e6373403280270f6246940f082cb031e06441b88df8911b178c48c891721da229c03780711b2e06d40ae888d00e6373403a8065293a1a3482e8deb096a03d4062491780de178c0ae811500e2365c08581b502b6147c29389172985246608a806f00e2178c6cb80731b9a057403284931abe12146ff84ad07ee0114044810b036a1e6c07487710eda1e3c3a5885f045e056248bc06f00e2178c6cb815d11c2149c2ee8e028bc703bc08a803f00f201d448b85e320b5245e2f1891690c3149c47045e38bc6045403888a70ec21e2c3b1815d08b600fc03980651ede3fec44081b50216056c217843312321d1a2f1c11500e20c843b191b302ba116c01f85e311d6124c4a7892d0b1e21848828958929f1e6c72d45e38ece1ecc08a80710baa178c2f085dd0e2e24b47b881b903c2065c0c88e5b06663d02496c8a7125924e60e189358a4e056a496c11502161d843c58763007e0574039806510f222040da842f0a4e10cc3a38ffd123308bc42f491782ba115c0398ff508b6415c3b0882100ea01bc346905d205e12d431682c30d05231614d809a90ef21dc2308463214121de846846521210a5612f861a82bb04540ae807500e601c40778295118a21dc48b80c3036a3d647c28f6705ca463c4dc876a922f057408a80ef007e01d403980711232404c7c290430216245c8c7491982ba0454077803f05ca276243bc8c502ba03bc08a803f00ea01c448c82e5125a21dc7b6492d92320b940ae8465118a0454077803f10ee24b2172c5d505c924b603a807104da3e2248cc8c5052a057408a807100ea3e140da810b01de00fc03c891793b21d843b185d50f1645ac43c813b0a3e14142a7491581de01e2462c295022a035c03a8027031e064446281851f7d2316013818f01ae04540ae846108ca061446248c98afe1272462c19101de01d4039807100ca531c7ce8fb11e8a3ee47e081b5091a3ef4136808f094a3ebc455d18f057e457a43bc1b513b121ce172891687fb036406b83c6871306d407789d88667035c01394ac852b036406b807500e2009c0148295036a06cc0dc8f451f0e0ccca57856f030a0e747644333852a06d4038807503663d140ae811500e201d469280ef007e0ccc7c484631ef201e424987631cbe46cc3cd4333a9824a6a14ac15d022a03bc01f80d700ea009c43b829506660e241fe88730b1216342bf8491030e531c48788ab08c6105448c88c50ee21e6c3358eb8918b03bc01f92649157036406b807500e23ac47bc8fb90f36042c936877120ee1e3c981487381de00fc03a806525364b1c439846300f21d843b191b30f363a6c75d8eb1057e12149918eb490e700fc75c9045108b1e6c3e4d201231d0ff6096807500e21b0438883211a4a350468d81af0216065c95184151231))))) (q (q (q (ReplayFast.packedGroup 6 0xcc47ad8f8f091a09b438b8f8b1ed2023c25683f7057e463c3b0880910be11d40db81b90ab23dcc7c687230b9d00ae08a81f100e201bc0158d53032e0114014801b02ba04b43cd876d10120b944398d9f061e12442438d991b3a0fcc2568470861f01bc03880731b22341403a929b1b46191c313891a85cb16340d7402b80de07c403880731b223414014801b045e057401583311b3e125c2538459292a0b94383826d13a6365415f8717115a03dc032873124ea2754060c1b9036e226a015c06f00e2341424984951b324a6c22a8da28053006c0f8822f02ba045406d80d700e601c403780650182104422b804d08aa1d5c6c880291b4609b46ca8da501ea0afc25a862d00560ccc2448d8d1b3a04340c881b308de156ca0a85591b421c642e7402b80de01c40398d9104da365415f80f500521c540328d53093e065c8d4802b1b1a06e4a57856f1b410306117801b00e201bc0f8815d022a03046cc830f1b3e124c2428d531b3a011425683f70f360c863b6880908e10c3e03781f100e201cc6c8822f02ba0454253949501ee099c6c7804b03d609b46ca82bf061e10cc6a9430f85ca04540cb829b10c621ca060c071007e116c22e80c11f1e099c7a880ef242a1d843b191b307c6203c03880731eb607ac15f82370862043c73183331e8e022c08693e4821f065c46240c188ba0304038849308ba00fc077810f068a399a087c49304da099c08780ef007e01cc03880790ec21d8c40791b30f3639544b58e68821f00fc03980711ca63d244228f4a818301c406c80731eae3e041368f651f060afc8c7862d0ec2203c8cd94671ec243f47a6401b83e208bc0ae81150036043c22b80c1115207ce03883211a45030622e85dd01b2035c039807103e6030405a81b703723e447ba8f5d04ce0f641e38f5306864b920f9c45d08ae1774039807100ca03bc0f9830f1efe3d5c7c08e5d096609b41998f651e860afc8c7808b22bd0c3e038807300ca124c2428e671caa3994730826d0966023c4558e5883e703bc01f85d5032e2762087c01b0bba01c403781f102ba04546828da1037222a40f9891d021e354a0f9c4b300e201bc24983331b3212246c683f31b3a04340c8855b08ea45ec0bc410f80e201bc0f8801b02ba08bc2ee8da1037212cc2ea8115008a03a40cb802b1b4601bc0f8807100e636440ae86270966043c6c781eb23ae0b346d2410f80de07c403880731b22057431384b3045e019412f8d9511720afca3585250a4203148c3830f03e61a9c3d9875d03c60f541a8402b80de01c40398d9100ca09b46ca82bf0ef646cc46282671b1d006e03881f100de043c6cf822f02ba0cc41908585292a1c1c08a826d1b2a03e40398d91057e129c06b80270e7a1c5c014801b28160e741cc8185288a0e146c68545068606440d99187086e244200dc1f1021e057419883210b0a01c40378d9f08b208bca4a8707022a09b46ca80731b22099c6c781eb0e7a1c5c014804b01f20afc25380650056006c2198d53053624f4217892f0a8a10ac3ba85ff0ee21ee41084433805201c4037806506663634246810d1b3a0fdc0d9874880530364038806f005202340448d93139a354a217c2bf086e10bc366946b046e1bd43de88870e8e210408881b90a59043e0ae81f100e208bc22d845d1f1e1c1c07781f102ba1174038845b1f1e08bc47d810f07c709b47b4410f914e07c4038815d08b601cc7ad845d1f1e045401f822f00ca0afc8c7876104ce203c7a881eb25ca08dc36784310c561bd43a188890222043c43e433180e21d5c22b845b1ef907c6117815d03e2115c22d845d07c60cc484b80732012045403288b313110dc636186bf0aad0cc608a81f1114e057422e845707c6042c117812d00e60dc4198851f09da155c3839229201a070c25980ef10260b3484d4371822a07c40ae845d08ae00fc1f1810b045e01cc03285d50bba06d40778371201622cc48b890e86e3175408a81f102ba117422b810b0966149c49c88e106e21e542a488dd10ae23ec44085a287c31ab4354854283e30f8c117815d022a07c419884330aae48a41f0858f12a110ce09684ec87f7162428e43e180de1c1c2a3864911ba23dc30c88f3082a194c70c43318a1a15520f8c3e3045e057403781f111f61c1c2a483e111c217742938e1708aa38c20f8c3e302ba0454096807500e61bcc0f894730aa6160c28e86b30d6e19320f8c3e3102a0454085815d0a8a237437d8889107207c422984a70a52147c2ea806f11ca16ac70b81c30d3624e20f8c3e3102a1bec447881d11121f7c44381150a8a2374453810b02ba01cc037806508d60fcc0268507082a23cc36083fb11fe1b240f88dd51152177419841f1a17a07c43a790ed12724c0c39043fb8a8a237420a88f30d8216141f187330b661c5c198c951066218721f1c22f08220fec219864f0e0e23ec40f822f08661c1c08a81b5021600fc07783e30a5615521f1c43302ba178c2a283e28bc703bc08a803f045e10cc38381b50216154c295c51f278114a627285088a1b2184914443387f6104408a810b025a06d421985d50a1a15542ab88fb12b2147c447815b103a43b43b3937b11e6195c2358523807e2452286c4330baa04541908411045e057403a80710056006c38087052452163c29388e10a8e25442a1842b11ba186c27084fb0a12) (ReplayFast.packedGroup 6 0x22846934ec7a35e133a75ac4d90e820bfc34b4eb3819e174a5bdc4e516f53ac633d8b9289b7136c26980e287b31bac35e85f707b13aae20f851c8ef303dc3bc4d53a3c6354c4504e9ba84e221a74cc217044600e2436c3070daa21b2747c4fd276d39fe1838da30c0a18044ec4e698e621d3c34992bb0d213856404876c9b471b3c6d1472b8b2235143958e148db71b5436d8cf286ab1b4c274859d06aa1c82733c16f0351399633794369cc717a443e4b878b2a2e1a730c757224a35ea72fc5950b2e2a2a72ec4150a51396e26085ca9c2b38548944e598702440a72ad2f508a1394e06785d09c5f430437c4e298d9a4cca395c41122b114ae07087350a56172c3954e27824a05a270ec6e50e4d386e27e86bc9c2f1c24370854e9c2b212c41d85289bff01740d64df7882214a23c4c58d272913c627784f10f1137d688286f89be71b042f693b49be319ac113861e9bdf0c1c367834e9bdb18b4a354de98982174246cc01b11b1379e36486cf0d9630fa6a2d1ff0b2235126f2c4c113752f766f28be70b222f726f2c5970b2a2f5a6f1c0cf0b95378604980910359377e36786cd180d37762748c269baf03842e54dd5827645b40f04dd18d92505a6e7c0692329371e27086a51b8d372ea42871e9b93349c1d594849b8f44d428e4dc58cce1c226e1c29d1af5370602c80b09b7f108c6b64dbd85da09ca6ddc20d172136e61d591e29b6f016407e80b09b6b16240568425094136ce2f982190c3536c637586bc9aef1cdc6bb4b7b89d22dea3acc7590ded36be16e86969b5b44148f94dab841a36a61d5929c9b4f16348a74d619ac21bd2284c4150a113696031842a9b470c1c43e91429b435024288481790d6205a6cfc5970e3918c621b86550df2223c43386309b3b0c1c36c87529b370e848a04d99992a19ec5b24d979af60a741eb4d958dda0dba6b3cd67216d362e39b8d8a9b270bfc1984d9189b21a426c7c301249936360ed8a289b171b8c3378d8786fa1c226c1c4c50d2d35fe32793749afb08346bdc3070649103620694569af31c2412986929aef19bc3484d75896e465a6b9c2dd056135c6328943e9adf04dc681c69d1a05103e20784011adb19ac30c492f8bda24ba6b5c4b90d2d178e33185e29ad344c428749d58cc627524d1c01b1345359e18391e69acb0f5438d899e9ac71b9c35e4d61911221248574d5d83b62a826adc6eb0c99252e1ca894a9ab305c458642a185421a5a6abc0df079d35562c4842526a5354e364932e9a970e544ac48f38e5e23ca4d3c01b134d263e00d898e9a9305c499b4d4783920f326a2c84926b5350e01a802302a13496057839d1a4a1bea6a0c033218534ce35f93c69a5b0bd415c4d278daa0eac38f4d258b1a222441c934a9a471ccca204d2189b21cf44e64d1f85f61a5a68dc7350e49344e891929e9a230e948f99115253d343e8f6914523e53436372864c9a0f449438f4d05838e04840c34d038df2337644487df107222e24edd0af222e44f24ecd1e70df523fe33688fe93ab1b7c32149d38b2a165c66e49d1826e27fa4e6c2f50d2d26f627f86bc93771b74a3149b989fe05849bc49a9826e27b24c4c0f90ef125ae354871692b31afc9cd4951a66e448c8f0494b85e20ae249ec39526a924be330861a90b7216c85b491d907e1f94890491b85f20cc248bc6c926612456034918a922304dc4fb490f874a470a485c01b129523fe110861e91f7088430d48f78036242a479c6dd0e5123ae335861a91cb12dc90648e1875e476446ed1f90e3d2316335861e917344c428548b38d921b3c5d548ad8a764f423afc6d50ebd22ae07492aa821f03d408743fd81d20ff2004c0f30011229e07c82e6913301ac9ee489783864c5a44ac4b5261122360819198891713142454195821a06523bac0470ee9139e22e84e6910b15fca1a48818d8650f2439c0ed0139218e07692d690c303dc44c484581ea497a40fc4ad112d20560e288948f930b24442430f894a0c3a172c1cb05c91f1e0e5894e822b03f408a479b808a1e6a3dcc58d29251df639f8ed48eb70484a3447578756449a3aac62d11f115b639a856c88d7072c235474f8e6251023a1c72f22351c1616b90c68d4f016c115464b8c562612324c62d0a4118ae045808d266d18762618535263917e633391028bc71b7ca1b456d877a517a296c77d000600448f8452b8dce4b0a292c2910f8d148698787548a1b07bca2a44918b7a4e5a245c45b10ed11be5e58cbf026e2c32235c1290ad910ce0f582cb046910be02990dc87c713d42b94155839605521ecc5f900710d16364915b0e390cce1ff90ce86631cfc34b430f87ea11d2172c4c10ade173a117c5fb03e711f433941f18b0e0e749b1415d839a0f3a08ac2a301b70174058406580ae0212015c5e90ca211a2014c62d28c9006e014801b00e207c4117815d022a04b4039802b007e115c22d845d03e6036c1728065061e3d6c7c78e6304da1e6c3e48f68861f01c403a80732536399c7af8f930c8e065c316891a80cb01c403980650afe52bc1878491090e3d5c7c08e5d1e863dec1368089095a192c7b2430f8b1201cc03883311eb63e3c7318f47091649bc044879b021a3e2c4de8f5081b7036c24b84950661036e22b81f308ba01c406d849325363e0206dc45703e603bc22e845b00e2036c06b807300ca)) (q (ReplayFast.packedGroup 6 0x32de3139122989f02340458fa8981f32dc62783af181d192625a8648a30b039c03d517b836e03dc3c151778976113a895d0b3074644aa737c1911cdd1f660f187b30fb13bc61cb8ef0a2db0e5c0d5516ba7d60a3245fc37926e1079e45f81e6a2d300f41c446178c2e42728b2d3eb22110b8690c82e0a2bf0c341c6515b839606128acc1cf02d5455e046808b1cd9453e30a909c8e8b0b0c3a2428183da0a44140514582021a628a1cb1116161654584465f8bda197c30d4f5982423d628a0c05302a105a60b58169019644d600f8084a26312fc2038450a2474c9c21e911b8022445e00b91d69aeb0af46ba51138b2e441653081db13e543f65368aa703b627fa86ec4b70956176286bc4b70d110d4e034806b06a50bc61ca82f1056143260288272a18f1e3c3a584eb1bb9430623f931ea15715ec2d78572a15304640b444918afa1242853c4a509994276031822aa13717d435e5099a73e1c8284bc5f50c89424e6b58672a11713748e84af58726422a572cae515e92cae39f82ff0cd61a4a572cae5164e2c0459588890fbe4244103822521252b965728b008907120c2b84ae5965622243ef837f15a22b94103909695cb2cac444867b15820dfc568839505fe1fcc158827f0efa0de45729099075e2bd284cd29f15e9425e8f08af4a12319ac99c4b2ba1222ca484a8b2b23e61954585509585fe1cfc8d85093a3c22b42848c5e3165635fc8f9508f8c9e4ce2846c375226d422e1ba92e2a0d70e5417c873f07d5417e0318f509e7f1b5479f505b8daa444c893505981f2133282ac0672459411601f810d032203bc0bc8f8100f5410e25683f70875410608681b302f1080e14682030ce540fe0e1928c87c715f41f1503d872e1b0c97b503ba81a47b26e8c3091ba140ae1d1901c9fc312d40f58fe0a0531bcc2aa502788da19ca812c6f30aa1408e0b891fea04304dc890501f822e042c285501d86120e3280cc0ef03be472c03d501782de4762809c457212d40461848752a01f37343168dfca01b15f438b500ba7e21bd2804c73128bd401e18683a3069d3fc639f82f90d251f0e0f587c30865043e022810e914f0b0c4534eeb815e3baa1bfc39306fd3fbe3a0943a8eeb03ac3ba4edd8b023b727f5c06923093f9e252906a9fc7022c8bb462f80d218ba7f0c62d233e00a27efc1b51bb93f5e230804300f53f4e3e0876700f2001c11b40098012116c8768879002a00148f84fd185ea087413e4fb18e6615ec7d845f78bee11227e6c39d1de13f2e10e82b89f8f0e649ce4fc58e9e509432e92bb0d253f0609b91ec9f7f0e6438b4fbd8b7217927ddc73327313ee61e083bf01c53ec62d785e49f2716548934d918cea1c1432640718d8219ac038839b21ae089430d86b91e2248ac19f490b812602440d540d9873a02bc1108d2c80e319ac03880d78e7a3642038c4270b1a19ac6d98f930aae108c210861f0c32081c35b86b90d62147409f8faf007201c406b80d9079a3e744854faf8122025c24f4fada7264bb424c4f9d86da09341b94f2d9e423cb27cdc6b30d6a04aa7cac4230c31109e2138df09f2716347c8c6c129713e3e1109338884317c421086188b7716042dd4f8d8cd63e2e39e86929f1310a46f84f8784a60dca7c2c6b90d620db27c1c36f06da09041e64f818f321d8a7bfc39726253ba63758552934f0e94519496583a20f322ddcee90aee16ec0e580e29217242c4d3801b1ace25927bec4f509f2430a7bdc1af0356046c9e44f4580c2054270dcf45197108a63778e1a843708a410d4f69873606bc0d5813d1ed1341e1d28d0723c13de62948b669eeb0a441eb4f73884213dc28e469f8d3e1c827b8d1e11edb0a4494f49bd8dd626f27b4c09300713d9e3828ed89ecb4084a118fca9a8335041464f51812e3d427b1c70f0d252d1e1d583a5168d3d861d2838c9ebb12f42e84ed98c8e3b648724edd83023b723e6c7cd0ae93d6e168828c9eb3071c0b34f57a05a3a7414d8fd490e701244394f53838e04840b24f51880200e26eec10b02b530be6ee8c2e9e9f0dbc1b581cd02cd3d362f786749d67032c759421b8736086a0b1c16306dd37a66f485769e97130c225417d82fa06a27a4c6d526dd3d1e29394b09e8b31f41d18c4086d348741b44f43981216546054f41a5da1a5279fcd7b24664dba0bfc17f0ae53cf636493f9225d086e10d83191e793c7e3768f210d793bde77b8f1e9e7b04f419d4f35874a2fd2799c36f024a1af2798c0cd01960f32797c45908ca37f2796c6ef13793ca609e80389e4b14a45c64319862e0c6401c4f2186363c82791c4fb1dd13c8618e80389c5f1b2471749b380d626ca78fcc51075e304278dc3a50e4247e41c74f198dde13fc18e86bc9e2713a42ce91389e23161c9b14f0f98c247845ea4f0b815e507a784c6bb06d523761d288dd071d2fe61d283ab17f13c1e1d2838a9e070e8c52d4e5f9cbe2a5c2ce8a8c9dfb2a7c77dc591152914b6036852c9def0eac1d28c009deb058c9bc4ef38fd62282778c5871a653bb608e811f0d793bae2c6849e9dd316042b84d13a3c20e946894ee586120c1c5fd4ee3a82647ca76fc0a503553b7628185729db7161ca0543238646143a76cc6eb0c890f3e06680cb079d3b5e1ff844c86ff0dfc8b44ed38e824db2767ce9906713b361d583d6993b13942718c9c9d93) (ReplayFast.packedGroup 6 0xb8615e829124d60b82961c51f0a4e5122912c4a9244939562558e4a8acf4b0c2e9436188d6074416c8d170e0a0d841e883c721ea16342b343618986345c1b083670d7a18fc29a8e54a8f34b4472054779c82093471c5473a2de38e2a38c013046d51b6037810101c551a60c78184a8cb06dc160885e858f023416391a4a773101c8674405880a4ee2a30c0731a2e485403c8e39007607dc0218039080a3912a2ece4106ba38d2a2bc1b1036a06cc71a8e370a7204840b35455839e059aa26d3c11c9d51260b68e34a88b09bc71f543f81e601eaa1ece3f286f09ac720543581f21342a13c29105c5508e1ae8e40902f188c72292c908aa4ecc40b8658a7970b2414193cb0d05507e1ac8e4092d302344b454159c7a50369d58e36a7cb4fe49f25409802e00a29fcc0f9059a116c32453f18c4a0afc9f3800f28994f9e15f806b23ae465c0f481ef051e442471e53e59aa245be1328e40912b000c007916e90df4804724407d811e129403e48698586188c253886f058603e444a82e30c461164434867b0cb1225616188950fa54f7671f82c301f2116c3248e3b27ba4f861268e40a7bb38fc9ee8e4f08b60b0c07c8e39008201ec3b08895904222529eec2c301f2116c3248e3b27a3096c72053c98a7239329e3c1b31ea638da9e2c0291c8d4f061388e40a77718b41f984b5088149be9b3901c8fb30f540db87d8814b0e7405281ae8eff1cc4071877f28c546f61808699020609f263dc2f524dd30fe5a391bd0cf632d2607cc0f18f60e8c61f4cb5987a32d41d18c78a37b19ec626d1bd181a0ebc62651bd87560e945fe4bff981e0eac5ff4b618a7614c435e4b47968e2d245ab83af16d92d1e5a38b5507462d82781c0f92379291e4d38f0314d9269e4d38a469c373bdc70d53b7a16e30f29dacc0b075e312a9d4c3af134d4e8607781dea73f3c849bb417f8b0205fa8f3c73123cd3be62c684989cdf0f547378ef8a73b03d4918539b87e64eca3e6c4b710bd054e0308152856f1f3415b51afa35e1332919c05d24654cce36f9096a65f204c31792d7802a10ea2b3c1cb0ace06224d3c9a71469472e4e88a3094731cdc349933314721cdc35f8717090e19cc33b85fd05ea3d6a655c2030ced28e68e593330b1e470c39b932f0e1217746c5943707024e6c6558a8915022a0c52f81db1472288c4f88e61073a08345054caba7361cdc99793330bba1c241c08d8b098a163c8e18cab25ad4e6e39b932f0e124d4e99c825f0d254b5e55692d7154e176442c87df14622744523839d1afa286296bd2d710b2176455352d78fbe20e428585110d4a10541938bcc99571cdc99793330bba472c384854f286e362c38a84bd098a163c46c91c325ae0b74082825f05ea0bb49b893390b7e4d4c9cd8cab0bb2216441c8a671ef319ec20a8f7899572da433d8caaa737521c501867b14814dee1d283ab17f54dc62e780d501c54dbe23f8676a6b719ec5b1532fa666470c2ee935a9e6b0eac79a4ca3984a31841d18c9a98d331a461683a31945472e99991c3097a152c2a3932f0b92072c8e5535b8dc21acc25e90e30ba2072c860535394f62974a438a36a6974e8429452278cf62d2a5ffc3a517fd05de08987710eda1dcc3c787970f66209c9138176a6671cdc3484e1988b6114c70c532f8a96151c2e85325804200dc215509f9c56117484f52298b1e17928e1c73727fa470c4dd86910b1e1774914531789e636c26f0c1470736162c6f0530fa16e4454859530d8de6155a984c58908463eba95ec091012a4af23e6c01d005e1f32981c39b0d8a3c427b4c73f26d90096a018025012200c4016801d005e05340a885811ed11f3617a822a81ab0354068809701261f3297cc70d0e1e242a97bc2f50d25277e35a86b90c8525064ef894090ef193c22e88769c4b189c71252d78e6e1a4a966c01d018e0212964ce390c163912961c5d10af615da957c097012a19e2955c19303c14a8e28f8166a543146c215529d872a4cd294cd1c120394a36372946085431c3c1508674a50f4e4c976849c863f00dc01a831ea4f7091417a866504ee01447b182b884271624211821326d149c601a850122b74c7c8ad8570a4df0e6410e82b0861716f4939412f861604bc193526d8d7e1b0c2a952698216070c0ad51bb8d9e46ec6bd525f85fe324a929c2bf046d49368d9879a961732f409b8b0aa47b17a46ce4fd781e63f5a2e2c5c528c548ce36086c324b53bf6517820d155529f651289f3026e29f272fce5f1dfa2a9a3a2c0f90e89470e397869123861a4a6b9c3a321660f5c13f8d72a45b029415c521d83a2172a90cc2d92581484e361839d25ed480629a90e4a3e31b0c1b5836f039a3ccc44081669f8b1cd41ca83bd2669055698f81550ae1268e7e28aa111de268c33d8a110bea4c5433a87310e9e509423c81d1277e0bec88e4fc591de268c7e24f2d9e5a00e27e2c7310cba3f143484d878dc6361a8f3c6e70b8e1ca28edc4c126294746372864483c7175c0f1519187aa0b048c842e185c248528e5c4f521814036361900ca38726ec95d8742a3531654a5f4dd5821606d46ea480d87ea11c44068418a21f43fc271910ea34f0ebc186838aa33f17d433a50f9853603ac87c519b8fae0b8a8cac11b023e15ca8c7c58b0a39462e1bb92e29f5313649774e6f832e39ba784c6b31e11))) (q (q (ReplayFast.packedGroup 6 0x4b94a2694991aa218e425a80f701e2392c71f84b9097a095c7248e4d1c9e0fdc2ad845d248e10f231cd4990c723542a26ce51004e00b402780e3289a3544a4e81031c9551360168027009e038c0728125024600cc12481211c6e4b9431c51a384a238e231ccd171ca212d4310808b009e05ac37586bd0c72393c22e93c723454b969728e50a88b492c08352e5a5ca0b0c7a354378a3e4c7472352e5a1a638ea964c7250d6219ca94ac71907a148961618e50a40707149e3835b1c8508fe0dc922480fb189416682370f8a20d43fe807c83d300cc027926b0c4207a411f8e3a83d306d407b81e9005e013c1669203011a023c71e8e4905a207e425f8e3928da354411b880f0ec24852901c2cd095603dc0f491d6a2470b34293862d28b51f5625584b50962392c7238e49012e21fa3e6c1b5021200149de94692405196625582cf234918be317843a8597130c94a4211a2ce1432027c04f1c9a1f346a882111c8e037c065808500464a52027c7cd1aa20b2c0278e4b01ee084472386591c7606c406f80cb09524f4c0428e390046015c2258e450c42117c3ea946f28891f36165804f1c9603dc1088e470cb238ec06f84611c8a173498e861d0c42147c29e8e4d1ca238d4a4b82cd047648dc72181c91c6d0b2e0278e4b0596129472484a91c9a08449008e4685971f346a8804f1c9603dc16587d50cb238ec0d880cb27a638e40f591d721a70b3472847d5809e392c07b82111c8e196471d80df011e022c05e8e491c6e101c0e381c91c6a390c11d851f08911f360278e4b01ee52bc72680810f6f1dac41a8860859718841658d510422391c06f80cb089610ce0118084859718841088e470362037c165844b27260ffc7248e45011e10ca165c6591c760b2c1198e43298252c2219c04320a908460278e4b042238d407b81c71c6e022c0d886591c7601ac0e68e430596073c72684331aa2116c91244338cb238ec035804f1c96084471a80f7094e071c71b808b0362073472182cb234a47348d080cb086602141a1805702d2391428f861f88a64aca108c04f1c96129c32c8e3b036203dc10885271c9a07440e58e431c6e4ef4165834701163faa219c6591c76032c9e984328423013c72580f7094e187c72181c91c6e48dc32c8e3b057e38fc0278e4b094e03dc00482108c3f013c72584a701ee00246a886591c760b2c11d86272899013e0278e3f0f9a0846a1b8d50809f1f346a891231c9e45bc02792552592187c53a404f8f9a354492a91231c9e4b2432c8e3b1c7207ac89187cd1aa203d415f8e4f019639143ea804f08aa38f472380850042008c8698621046e1ef48e687b70fae0844422828f2212390a219c4331c71448e3e68935a78235423e6c6591c7601ac0d889351c9e1f3472181cd0392074471a8e37277a3934077808b25ca391ca4b912321da21e4720851f04da0ccc71f8e45057e529e021917ea24724d472787cd1c86074472681c901de525c71b808b0cb238ec03581b10ece485471c91230189525e25b8e50a247196471d82bf22454b963e68e43039238dc04580ef03a239340e68e35277a24d472786591c7606c42598527127226cc8768e3f0ece4854a6147cd926a393ca4b92e51c6a03bc0e38e370116073c72686591c760b2c03581b1108a39443e687d2a5cb196471d8347059624d472780ef1a124b94a5354c384c638e2a53ce392247098c71f493581de52fc32c8e3b0362529c723862708ba448c1658e43126a53068b88080a94f5304724808f0cb238eca5f81b1294e3942a60c4070cb2193c06f939321e2425aa5fd4b71ca152be32c8e3b0362073c0e88e351332390a32cce4104b252bc0e68e350cb2394249ac1b1039a07240e88e35277a24d472654bd85860b9aa58c1cd039252c471a5445a88a393aa5dc5830a394bf697e8e46a96f12d425b84b11c8e21be4378e4ca93f149c21f46598cb2527aa59d4991aa1527ea4c94ae9e8f492c71f4659a932074472684b7039238dc04581b101be35440778f4705861964a4f54b1904e38daa57cd5101de390c9258e3f108a1f5c9f091c9295b485471c524b84a639027a3cf47295a391a32cc0df01ba354405b82c9059e0b0c71e8e431c7e07fc0e681c903a238d471b93bd1c9a092c71c804100f2492c3b0876906861e2c435824910f224e4310851f1c8e4c7472292c908c61962a56c08b246e484428f804329574c7472254a780ce0b3431294a3a3ae26fe42f8007137d4a9e03a93fd01c64efc15d82db05aa38f471d8e3f03de4f9411b87c50ffa4a9a03ec2cd0946130c25d84bf0d0e39347258e4908ca03cc03e859b09a152860e6816ca93f393c12b8e3e902f39141f98816a93b095412e8e3f10d2393aa4cc2591c811f560f782c51c8a38e4964804f0522509c3ea8210a92f38fca4ac26d1c81524e231948f88960ffc72253e58c4a394290dce51095603e431082bb01c2147c90d8e3500d2070411d8e3b05ae38f49f488550d0e1c6ca3f423b838201a41a390a5234a47148e6801304754296006800f214943de07c82bb05b60b6471d8e3d27ca38e44ad90f7284d486e222921aa8d702340f7946aa9130aec16982d51c76390c0f7834728b708ec3c8945aa90b394425a84b71c8e51fe29a8e4ca8f706d40db83659c6a0d9472154578372515c72654498baa0792935c1651c69) (ReplayFast.packedGroup 6 0x488229bc4bd0bba172a19ac16b1c8e0b2e25a8e50848705bc05c816b27a23e6c4ef86430d6e04aa0b5c0b91c6a01a49728d1702d60cd431085a5059638ec72885371c6e022c0dd868923de1f6c42a82431c86492c71f94bd07561a1a121c0b91c6a01a42d28d17066a0b2c71d85371c6e06ec972808b1ca2090c320862102d60d0c013802d009e18f2344c335059638ec1218027005a013c07280f701c612ec725463d878e0f4438c8d1b0d0e130c3fe80e301ca1e0a29bc127025218fa165c0b91c6a00d429b81c30596393229bc0b91c6a05ac1a38e4325ca0cd431085a50c720d0c0278e410a6e4b4471f4537a5ca03d42d283350c4225a471e80b91c6a05ac1a38e4306864f9c29b808b07a6503229bc0f527ce0b9c00785370fad18e616a82d91c7e38f407a89688b53526471d45a5806a521472890cf1ca915e672193bf1c79159e05c8e35004e00b40278566866b00d419a844a8acf4aec0828e4324860d1c71d4451a5ca42c471e808d20a90cd605c8e3525ca042425184c3097e12ec7268e491c96070c04780f7102600d428f844c82d702e471a92e5021200d40b584a3098612fc25d8e4d1c92392c0e1808f01ee471428f844d02d6130c72680b91c6a128c0e184bb1c9603dc08492e5097e392404791c500d21e0c41a91ef10aa459c72880cf003e18840428d51066a393c31e82391c750cd623284d10b2e1a1a0b5c01f066a392c0b590d11aa105ae0b58e3f006a112427f851f089602e471a81090a6a39340e1815f21da03d431080b91c6a4b9468b8fd31c7618fc0938e511c6e12dc91b416b806a1124a42816a866b00d4224947f01ee00d42258621089213fc28f80b91c6a4b940848d17038612a48e2808b214a38dc71d81270c7d0a0644a918682d702e471a8109006a05ac16982d505a238ec7218e3d0892112c28f862128a2093e3c8850c82d702e471a92e5021200d4013802d009e345c071887f28da03947258d51036a05647f590ed0116000c3b38e3700f6049c094846521d6393a092d24b1c7502e672880b9024a38fc16882d31c7a38ec0b587bd049e18844ad424f82d61ef405c81251c7e0b4c71d82d11c7a07bc9e280b901c21fea0b5c1211c6e02e40928e3f05aa390c1688e3d070e0b4c71d81ef25ca4bc2092c16b1c8e049471d80b901c200d4121853d08a105ae0928e3b02d6354403381211c6e02e416d8e4301ea0cd404592e5096a47bc3ed83d501ea52f20b5c1211c6e02e40928e3b05b6390c16b8e3d070e390c1ea80f50502093c71c412581ea049472684b702d50d6e07a862d28de51ca0b5c33500d6048471b808b25ca46948d091ef22ce013c1ad8e470c5a00a48c380170686110428f816a86b702e4070804f25f506fe021948e824b00d40df84ab096a392c0928e46837f03d419a81211c6e022c97280b901c200d402781bf1c8e18b48c3834325010cd609081b31c6d06fe2a08448817306fc7238e51006a02e425b84ab1c9a392c092c541219d02e60908e3703660494728802d004e013c19a80e301ca18e471d806b01164b948f7885501721a22092c1bf1c8e049472486210a7a44c205cc1211c6e06cc19a81bf1c8e00d438c80b90c42112a05cc6391c76048471b808b25ca00b4013804f066a038c07280b906b6390a0dfce51005a009c027833501c6039405c8e430c7238ec03581211c6e022c972862d096a06cc8f7918710aa0d0c94a8688824b39440168027009e0cd407180e50c7238ec03581211c6e022c97284b10ace1c640928e470c5a06cc3c041258ace0cd40928123006a345c0df84510dca426a0dfc5670e323944258802d004e013c19a80e301ca18e471d806b024238dc045812325ca147c87d8e4d037e156c06288530b51159e02780b91c86159c0b083d08acf16947238e51096211b40168027009e0cd407180e50172390c31c8e3b024238dc09292e5006a114431085790ace39322d2ce510c7238ec316802d004e013c19a80e301ca02e472186391c76048471b92e5095a15e472681b30116461c1a192828af3022c0df835ba472461a19ac3350c72048409280f71c9612f425c857906b611ce0778d5086b738dc07b8e4b0972392425e8e4d0ab612ec72880f51c7e0d6c137864686b738ec07b8e4b0976391c3168a9a866b02e472183351c820d6c9e34335894618e471d806b024238dc04592e5003e47bc8d291672342394419a84bf0972391c725862d2812033c43a80851aa10cd60908e370c7238ec7248e510946022c972806b0f0620ac8f78855066a156c72684c31c8e18b43414335894611ca05cc1211c6e06f431c8e3b25ca0424013802d009e394419a80e501ee038c72584bb097a391c726862d0e3602e443890d6817303dc72584bd1c9a12e4724855b017245f4429817903b2169219ace51024238dc0de86391c7601ac04592e5248e51348d291a1066a147c29e8e470c5a445c2204335824238dc04592e5037a18e471d806b289a47bc42a8035066a3934970862d089a391a970c71b25ca435a19ad44d006a4b8472391590c7238ec31681211c6e022c97281bd066951360918121096e12d42588e4d1c8e392487d9130a48f013c92386eb0dda05aa923c1250246345c84d4639a846049409180331a2e092431c8e470c7f18fc32086bc8c73049409180330492394431081211c6e)) (q (ReplayFast.packedGroup 6 0x38e21b2c45d0a410d5e037847285a30b0c8d2406fa87a45bc72893fd00de0b447258103009e0d5c25d80e31c7216a49e08e4f057603d431281eb046e4a448e682910fae38f442282d91c850d7e1a1835b868e49aa1abce511c8e0b4472593c11c9e45bc92a881685a316a49e08e4f016a013c1ab8e3505a20d6c91f8e4686b70afc25384590c4e50d441891a1239a4aa21abc2bf01ea4f0472781b506ae391c2538459196d0d5e0da82bf00d64f0472780f506ae0d6c8f787db108a390c9f88e5086b71294254886e86af023c724808b1c6e023471e80bf036a0afc07a920121ca4e4c28f8621214a08ec1a183671c850b4605a85d7240e3932163ce3b1ca24fe4434863c849f38fc07a824f03ee07fc71c92311c79093e25f8e49098639347288249048652cc108c4650421090e0e181c506c90846033808f0586128c4c44029a8f60d0c71f80f5016a013ca0f8e4307aa00a4720835d06be0d5c71a94610f9a4fb2014ce431c7a024c71b83871199005e40787510052005c9d9417ba92a393a0b5c0b5009e059c0b2851f0a820d0c726871b102a0edc2ac90c31c6d057e0dc93de8173266471d40b582d6391c1658e5102d6391c1b68e3b0c5a093c72680b5058e05ec05c8e3525ca06d412140b582f60db471d816b1c8e02e471a92e5016a3944316823b1c860b5416c8e3f1c7a43dc4ad8e4b0f8a20649f193bb06b502d6070817b06da38ec1278e4d02d6391c05c8e35021202d407b80f51c9638fc2b382d102be394471e87930c5a08420bdc36d1c76093c726816b1c8e013c28f817b01ee03d41638e4b1c7e03842ee856705a2172c7288e3d0c5a1434761844082f702e471a81b506da38ec0b58e470c72390c0bd82d505b238fc71e8e51011a07bc6f6417b8a3e05ec2968e5082f702e471a836d1c7611441a186391c8605ac723806925ca46948e4864106da38ec0bd8e37017238d403492e5006625a48eb8e3d03d644249d58e3927ae0a3c1e991611c7d19063138437010218f649a8e4e88a3147c2284639817238d428f836d1c760d1c228ce5108a20db471d816b1c8e4b9431691870a5b05ac723836d1c7618b41278e4d02f638dc013802d009e023404788f91c7a3924260856f01c63acc3388d0c88a30db471d824f1c9a05ec71b816b1c8e013c0708451011a023c71e8e490ade39442e986710c5a343447c445186da38ec05c8e3500d24b948d291cd1ca205ac72392e50c5a08e21b6c24f1c9a0db416b8e3d011a4b941698e3f01ea02e471a806905b6390c0e087831056110442f87ad01c2042402783d51026070428f94490b9511060bd8e3702d6391c2ac856f103e39221b6ce5106da11046a8816b1c8e492c9ee444182d65274723436d849e3934163817b1c6e05ac72380b91c6a01a49728027005a013c72584bd01c606d40818d5106da147c2ee85cb0ab215bc724808f07ee1dec21dc82308e90db60b58e47017238d49728109102614b4047845706b7392419ac4851c890b1e013802d009e039407b80e3097a392a127c24f1c760b1c07a8f46858f05ec71b858f058e0cd41a18033049e38ec16d824906ce38f4046835a86cf4eac8ef873528810cd61278e3b058e0b6c05c8e35038605ac723852702f638dc094812725ca04240198d17207e1e5440c8335238a023404780111c7a39242208621049219c41b386bc866b05ac72380f5066a38fc1b68e50858f093c71d816b1c8e114416380f51c7e0b4c728833506db188c12b8e4e858f390c21d816b1c8e042405c8e3508a240fc3ca88190f1e093c71d81c30a4e05ec71b812700d24b9401991c5058e004471e844105ae18841248e5106da4ddc374871b138110ee228816b1c8e042405c8e35207e1e5440c824f1c76070c29392e504a618e471f843b01ea00448e24451849e38ec05c8e35038605ac723852725ca0d0c9258e3f1c8203d412c824d0c72354471c804100f61dac228905510321884a68463984b60964727845d1aa1093e3208e3f02d6391c728862d049e02e471a804f0c720cd41a1863c849f05ac72380b91c6a042416882d51c7a390c1a3824f207d190e31682428c8303d431cc0b91c6a070c0b58e470a4e4b942d2c243097318b4728435b817238d497281c302d6391c29381091025090e993911b088105ee72882431c7602e471a81bb02d6391c972862d096a0d6c0bd8e3f01ea16941a386391c8505ee1ad80e102d6391c1218e3b0c5a02e471a81bb0212013c16882d51c7a390c0f79489070e0d1c891851f0f92169472687bd01ee1e64725897302f50d6e0b58e47048638ec31680b91c6a013c25c835b01ea0cd471f863d868e51e4721435b82d6391c25a82431c7602e471a81bb011601a497291ef22ce18f471f835b005226fc6a8463d817238d41218e3b1c8205ac72384b503764b94045806923de459c316825f28ce38e22d2c16b1c8e12d405c8e3503764b9404582431c7618b48c344b982d6391c25a82431c7618b405c8e350376022c9728343230e0cd60b58e47017238d40848027005a013c07280f701c6392c25e84b91c9a225c724424382d6391c05c8e350212009c0168033009e090c19a80e501ee03d47258e3f05a6490c928824909723944726834304ae39247278623112d0cd619a80b91c6a06ec045816b1c8e4b947288e4104b609647278d510c46) (q (ReplayFast.packedGroup 6 0xd0c1ee8073011a022ca0a4073803638d400b81b5020a392c07280cf00de3544033885f22fe1d8400280430102204c722845b286d003600d8e35002e03940378d511c86070405c8f47002e03940378d51003638d472181c10172003400d8e351c8607040378d5100ce005c072807310be1d8403a8e45024a00ec0208e39019307dc00b80cd0192031c0378d51016a092431080391ea20ffc72482511c8e46247274125803638d472181c100de3544033801701ca01cc8bf407580de3544021801701ca01bc03c8d5080e7390c0378d51011638dc00180b5009e51a4982400d803638d472181c1002e0394064806f1aa202d41a180731c7601d4046808f001a38f472481ff024a391482f8e3902cb05648b89214824b01d400680030686006c71a81c1002e03940378d51024a38fc0828e4b08c24fb403d412580ea022c71b800d0686006c71a806f1aa202d402783d528d247da03ac343003638d40e0801701ca01bc6a8806710be46943d6878f00ea006c71a81c1002e01bc6a880b5009e392c0828e3f104e0f5471b9469274101d60378017098a5112039c01b1c6a390c0e0801701ca01bc4cc8d508037006c09280170036041472582110a3e14f429c8e471c9a129c0dc92e500e5006e10881bf1c7e006c71d82110a3e4f2415f84b3037201ce00b80e50b49006e05a804f2846059200bc01b1c8e05ec00b84c303d1005e00d8e47002e01cc71d817b02d638d40e08e43297e013c03a8e51254e393c9df8e3d057e03d40b687690fb6509c72082671c71084605a804f02cd05b6108816d1c96006c723806f1aa23f5ca55421182f6006c72382111c6a070ca3f4211803606fe29e8e4682f705b472594bf0036391c03a801700e638ec15f806f1aa203d405a804f02f638f40df8e45008611847eb90550ec2023c007880f1c9208d425f8343277e0d6c72141bf8036391c1ff817b1c7a02540b68e4b0036391c03a8017009e06fc22593bf01c6112490d8e42837f01bc6a88067002e03d40398e3b057e006c72384bf1c92130c72693df0fa60b9c1e9817b1c7a013c0df8e4304221c649ab4211802e01cc71d82bf01ea01bc6a88067297e006c72384bf1c92023c3c187fd0d0a39420dfc01700e638ec15f80f500de3544033801b1c8e12fc72484c31c9a4f7c3e9884482f705b472594bf0036391c00b80731c760afc0378d5101ea019c027808d03de25a49f491a50c421f3c42a91c91fae39141ff844b1ca203843a282850d0a0f4c1d2927d1c8505b600d8e4702f618848bb816d037e07a60dc8e4c837f1504768417b9ca2006c72384bb009e01d40b6817b277e38f40398e3b297e005c15f92ca82db05b4724808f0036391c25d94bf00ea005c0398e3b057e03d402781e912d206fc2bc41e9802e01cc71d82bf01ea05b4724808f00de354403394bf0036391c31090d5294e39120dfd4bf002e01cc71d82bf01ea02d4027835f230d05ee0db8e4282db006c72393930c4201cc00d8e47002e05b472194bf1c760afc07a90e50a3e08ec29e8e3482db006c7238407097652fc03a801700e638ec07a804f277e38f486793930c4251ac29e92011c6a070c726416b8036391c05a804f247d006e05a804f02d6030c00d416b816a013c0b6834324d606d40b5416d802e01cc71d82bf097239443a6823882d702d4027801b80364a8c0b684ad02d639220b6c01700e638ec15f80f50b4905ae0b58e4b00de35440b68457066905b600b80731c760afc0378d5101ea1924728401b9ca205b4310806f1aa2005c0398e3b1c6a05ac72582bf01ea013c32484b50c86006c4b4851f0a4e38f472685dd097a17449df942482db005c0398e3b057e01bc6a880f500ce394431684b511f2528a0b5c017058e01ce03982d71c7a005c07a93e1246238e2039c073009e05ac725918d1c9205ec0b68e4682f705ac7258073009e12ec0bd416d82d6392c039804f02da393425e817ba7fa038a0b6c01700de354405a804f02da11747278e5102f60b0c07a806f1aa2019c991876104a252b20b6c4ad011e005c07a806f1aa205b47278e51058606e482a8041234505ee12181c324d505b600b806f1aa2394431182c3231205ec720416b80e6005c16e804f27a2393c9fe80e302d6093c0df8e4682d701bc6a88e4f002e02d402781e91c8e130c25f84471ca23934724824502da05ac10841e9802e06fe4348e5082f7480c0b5c1c31c69005e00b8e3e80fb116ca1f401782f604949f2806f1aa201f4039807501de38ec723845d1c82097c71c804100f61d8400b8e5080fb39449fe864f00de354402781bf03d238ec32382cd00fa49140718e3d08e60b54046895b1c861f048e68853048e05ac71a81c1068e52dc140424780de35442318e450c3a52dc44c8e4c83d306fc72893fd00de3544027924303d2391c1258e3901de0d5a0f4c4a305a64ff405a804f10fe110c2238e4b06ca00ec873824703d10d960378d5105a64ff4027887f1c96119407b943f0ed21dac43588350cb6134437985d50aa906fe0df812486af01bc6a8845d0082128c05a804f263201ec724876109821d44726843f293e517496141bf9ca201bc6a8804f059a01f49228e3d08e6256c4078761037e391c25a8364837f01bc6a8949300de35440df807a80fb0b340378d5109460d5c1b28e4700fa07bc71e93d703d6) (ReplayFast.packedGroup 6 0x455437c858f11124e5c3f9901688a30e541cc839d00120bcc27d871508a20e541db8a6a8b7b00242d58557092319bc51c445188a22b746b78c0488a31b3c37c89e31112221c2e187f3217a0ebc8ec895b224d0bce38a898914920bcc52983df83b627aa179c3c90a920e141798b9d17ee30041a4c2e91a050bce50e814f060e0ba47628f0506920eac48c8c7c85d327ac09b8a4c804f0e8c18684510ead00262a3839d09f61c3c00480270b7a124498588ad26f1009e38a839d00121bbc27d8395004e11fc2b8857722b626241794027801213ec38a839d13120bd4377944f072a11fc860915b004e049c7b1825b06e63cc41ef867680130e641ca8385072a1c3c18583c9289e141427d851f073a1c5423f81550ae215dc980915b07f616fc29a930b004e0ba44e08029137e412c7b5902d209237e424984ad01ea002482649c180a2495446449bf879200a47828f6b1d3a042c21c42f38b7e049c7c142e985d20bcc9b849b38822030a4d3c3a522a926660e49306931314e4985939692e733bc6b78b3092d3313465a495b82de4d9249ac3a5203924be09194a09233505c5da48fb824e062a44cc3af23c5225e1d79126912b1b3c3648c2c8f8b06cc3e243b78cde0eda43ac1b3208921c63698d9e90df116470c486b8d864c5a23dc47b24e121a625590588faf1f5ca12452b81ba14aa165c73f0595187e253861e90a7198c99948458b123aaa413c3791f8920862fa91d083fb07f48a74819807a461240bc191208120562be93488b8b1b9c2e247fb8112455a0c6c1c703191f6618e8f328c631b34318402b8d9600aa3ebd47d1cd114ae1df852a8fab0ffc204851c8d371a6c6ee47cda1ca0ccc24e41658ade05923e4c05f22591f1607492aa8f830e747ad47bd83f244221efc1c9277d0f6e1ed83df0e2d1e0622a939a838b071438d87808f2b526c83047918e9e0b6ca12455d8bb21574262846d1df11d962c68577033e23223a6c7eb069d1d1644487f322bd1cb64458d708b831704a314689873a4e52343c6d3074a47eca4187208d0b3a6c37a4681825a399a32dd0e50931190e1d1819122bd08d636182348c831cf42c2934487db03d41f6463d872a1cfc99a46398856017487045c3993604dc58145bb8b8616ec2ba857103921acc39645b181c617042d885bb8e1a4b222d8d2ff0ae905fe2dd848101c616fc0bf45a98cd63e3a2d2c66b11f50d6e28d835a8af302348e9456980c24a822b3c5ed1b61150618f92f48a5b08b416e827486530c24194437b8cda0dea292c17122bd05b61de816c8a430e848af450d861a21f2263c5bd097f13ec9ae432390720c8c43e44b98bce19d2239c0750d6e4302228d05b113e1f7c3f991ed24163d82223d413225d110e1d291e288833df40d2443f8a723d621f6c7d910890bf617e83ee87d74d8480e43e9894e00221eec1b503c10f3e29c9158876f1cdc97b438789ea11fc0aa851c86db131c2cc8dac86cf194436591be86cb1cd41f44361a2920d7e44f87f3109245420c2c1850316072c2b8435b80c2350c215435781320a4c7b24033a5ea1122010c0210066053216dc2db25810d1e8a28084866b27ec542813714590b9e1d183af19190b8625793cc80fb01f4253942885af017c02d81ac85a344fc82142cb872a4032163c11b030d0a1697a844c85031b9c3f7424f97f2301a123cef71881090e2d8817e8477125494d42398b920744a1242378e7a431211ac73d2731084610f8d2c83ff1cc4176869283ef35ec8928d2683d310941fd41c18e1a12820dfc39315ea017c846417b873208748c5416d87260c5457a837523d20f9a0b5c0350046052a0b2c1cb1cb504960e590c281930b144b440c3826e452c28840bb8afe02e63628fbe816b0e6c9a1408187da05e203cc1d10ba101d623f867880e703fc058406f844224ba027c0f505a100a64d38a4707560ebc524401b872e0faa00bc0f725bd00361c9908c800f01747a84005800e38ec9258005244a38fa003d0d3000b001c03780171c920b2c723801b1c6a35440068e3b000a1d843c5880f21ca4e4c28f862128e221e200bc4b11ca100160068e3b003638d40378d510052005c08380070596391c072807900ea001472290d50666188428f8fd321da21e2006d47700de35440148e3f001a005c07280cd009e48543b487db00e638f429282e11c8501ce3b487db0ec220840148e3f001a005c07290b10c423944a5e884507a6390c1e787190d0100a60038017019a013c3ea8e50801b001c061801b1c6a005c072806f1aa20d0c00691731c7500361a180c3003638d400b80e500de35449f08e39001a392c0828165232600a49de87db1ca2005c0068e4b020a38fc1658e47096e211472683611c8500362558e50800f006c71a81b5001a001c71d808100e638fc00d8e35002e03940378d5100ce45fc01d8005008601047f58e451c720d0c0644081802e02d4027808d011e022c71e8e491c6e07fc9ed9109218615a40524007802e039405c8e3f01020f4c3b2801701ca01bc6a8807928ae000c0034081801a006c71a80bb036a001e05c8e3f003638d400b80e5019e01bc6a8806710be46948bf89b30ec24734003851f010208dc21b92fc8177006c71a801701ca01bc6a8808d011602ec71e8e37123245ca05cc00d003638d400b80e500de35440da91731c82)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2922468c9a9281d233ea03940e917b05c4193474584fe0e3a34dcbbd159205c45d64129831606246828129006a037c225854287bf0e6401583df0e8a1a6c1ca8bc302e6076c5f448ad839606223a2c39500560f7c3a28c510d360024654817102e632bc4568cb9233e4c5413f846d266e44642b048ad872a00ac1ef874518a21a6c0048ca902e21bac3879425074240743fb8725262a163c236933c90d717d443547458d3600ac1ef81730d3f076c55243df87be0d8434d869f072a1d1445681370f5522b62b287ab8a8e297a3a2c69f0d360f7c1b08173073a0e543a281db23da05c43ee91c1126a268c87e47458d360d840b981370a8e2a040ed869a8d3f1a6c0b98009073201bc2a3869f0e8a076c5ef47458e8a076c635474594fe2a640618a708d3f0e641ca8c49177a320c34f80c319211a6e1ce802b076e27f2015c36107be00ac34d941a8d3f01bc653469b8c9e1c3c97b463f83b627ba2e1cf3518b50d861b0817307320e5451481db143d0d861cc839d13cd0a8633287d6848f062c0948035048d00ae1cc839d02e600ac51483950b86287a123c6ef11f6062468280df03963bd40e4824708950a0e79080390bfa2202015c283025a00241ce83950e2a00ac150836109e614747b9842911aa263c51a84f31e4222046f993510a16062406f81cb08963bd21b0c39500560d8452f44f188da09fc9524361872a0e7401589a8854300ac1ce8395135200ac1ca84f114ce0e540158a5d0cae0a840b98009072a29945318a6d05ea0d82150c395073a00ac38a812d09e61474004870f0dce0a849fe87250d7217ec2fe85c70a72062409588d103d200e2278c3950056297a1b0c5951b5a13141b042a58b2a269a015c39d054a23dc1ef8309050604b400483990e2a1c4c4fa89e913de00ac4fc84f113e218fc03783348c7f19548a689d91112081c41c8df7118913c637788b709e618fc28e402b873a27bc45888b50cae1bec4ec8889040e012c3068209107214a493d89fb09e200aa152c1db07be0a0c0b98009073a1c3c51f8a9714e627dc0b882a5154e268c551914d11121fcc80e83a128bd18fe2148f731e4217bc35e43df82e6294c1ce839507be2922141c39d050627ac1ca8283149205cc0ed8a528b6707643a44283872a0e740b982830b650a8615084850ce516ce2d983a1075e0a0487e45b38d9e27b437c81910e890a0e18686cf0a3e0a3c1d190b727ee22244438fdf0fe61f9c3c690b3069e46ac0f7c2c503de0a0a2d0d3ef1241167e14386768a171ae435b841382c204aa1f5c1370ac90ec60319262871b0ba457643618e1e1a5a179c215043e00e2174c2f316060ebc56e41ed94fe04dc51341758c6e17320b9c5d500120e741cc85490a8a0ec40f6871905d20d841c686c90df2222444989f513e227ac45a88b113de18fc3f98839100e1594294813906120e9422391fb02ea104c07a8172871b2c8c2df8b150aca2be21b0cad7158e269c1a4c58f0c810ba60f683b10a920e642a28009073a0a3c1748a27143a28bc1d2817106c216842cf86c9074a22f437c8e2f03ae22243f98f61071e0c44164857885d30d242df813705d20a940b88a7e86930d245438dd114990d266818a9d14b2503c1848171106e47047b041ed8a8a1524004839d07321c3c0f68349071a04dc6818ab10dce16cc39483a1153a2964a07817107d50e361c683a125b22a221c6ca7f150e29345448a6f02e216cc80e87f50fc2222c28591ec8693288c1a4923523950d2650e8a310dce16cc39483a1145e289ca078171106e20f48e08891269e0e320f6c39d0732279c1cc8549073a0ec42a280090e1e27c44fa81ed06922be20f6c56503da16fa2b2d14b281d07b618485d51a06274409c81310dce16cc39488b5116227bc1d0850b1112224c3ef8839100e0c9429483d7082603d43f98173871a0e2c0b981ed2571142e8a6874f06690ec62a2854900120e741cc8395076227b42a28a1f0a1635bc52f450b8a8a15243878ca9193216fc65c8c51281e1b9c2d9872902e220dc1d0929887630e541cc839d051e287c53589ed0d92298c4678a5f149205c427281370a1620dc41f90bd108e47043d587e50abe159480e8199065216841d8804701d2483231fc9ff13ce0a944f545bf950e27f409b8a2e8b7b2eb48ec8b9e88a30e9434f8f60813f03a404f43278746457a179c3a507462baa004c5bd0011030e20a80c2854b245c49a400980121c541ce939726161bbca1c919f054a49ea123c7130c7e0dca013c4d90d310026387830b00120e741cc839505e611442df802707460e945758ca3026e340c1238c1d0186104420a88ff12d1009e1ca8399073a00241e4871513121c3c01385d5260216ac2a485e5070a053c7b58f05036a0ff42448e9c804f0e541ce90fd0b7e11441ca8399073a002417984fb0ab2147c38a869b03b607740ea8327203a05bc2b9858f004e27a2193c28f072a0e641ce800905e616fc18484510a3e27a43f988010ff222943fa87eb0fc23d248808d27064e0f5c6ee82cd23391a6e18485590a3e28fc013858f03724e5c0b7902b0fea1fe43f087eb114a0c9c7a48d27096e1a6a2dfc39914360e541cc839d00120bcc45685bf146122b61cc88ad1233152451748ad873228a41cc839d08a2170e0ed89e688a30e541cc8451143d16fe36a83af0e2a) (ReplayFast.packedGroup 6 0x2364790460191b23a622e0c8d9277d0bee46c82fa8b77236495d45b191b24962177c8d905dd038e46c80e28073236401c459391b242d22b2cabb1ade2ce22aec2630d2d138e09b8a20826b2fdc09a430b89c61b5c2f49420826b04d4185846f91b21cc49fe847f26de11bc10185bb050e0bec88e85b0840711fc9b7937d04061ac4295c2d90fdd0c2e09a830b11b20e5c2c0873127fa1c5c35486ab0b821fbc68d86731f7215bc181916d09121a5a237c8d901c2033c06f8c00861704d4398830b0a9a0fae2d78c4119221e7435986e90cea4eac85543618d9a138c18683610c02181ca1043618d9a138c37a88891072143430190fe86530f5c13f82dd286102ee05d8ba082db19bc72c413597ee2c1c09a8b05197d04d65838acb0aba2c1c4f1852b065204d423788cf07d619ec59c413594f21cc40b681351ed2489c18686cf06c10e4e35a86b9062e1fbc884867486c3139468b864f0b261bd209acf69072613945868ccf06c205c460d86cf1a2e193c09a43298aba2c1c4f1852b0e6216149b6856519922dcc5848bc7041a04dc19487e3107a44f491d8cc28acb157458389e30a561592467c67b15751596398858526da233a237cbcb08de1592295cb0715961574583852b19aa269633d8b768a57139439888290a5619ec59c856d1cfe2d2a295c8d90e6216341cb87170d52432c4d28b0b0cea1fbc39286730a560f0426080e31a8244324f1c9e318b12c2e46c8731072e163438b86a909b24bac7f785b905de0cc2583c55d0e5723649fd82f91aa20cc487a84dd09aa121c7dc8c9b0ce515762ae8cbf0e562c1633d8b6e8e57157463f8d2d160a32d40ed8cbc8abb32dc395855d160e4d6c33d8abb03b62dd2583cc8719be333a2aec72b0aba2b2e664867b16e515763958cb70aba276e33d8a088abb236439889a519aa333c2ae8cc50dce1714140872503a2163c6c781730d2e19942628cd30d9637d22aec4e52176164444488911072212442e852908221572395ccb7149633bc68f8d2d0e56332c5e38d6f16111cae46c873127fa354439582f50d2e137424386770ce64b2414386b10efe07443f7472b8e2e00245658bb7190a2bf4640813702e21cac23689da95972b2c66881db161d2b2e56581db17922c2c6814acb89ca2b2c58383090d9a42ec2c9c8891072164c43e4d5191b24ff439886a90d560bd43f787250cea424c34b81d105b248ba696c8d9073a1cc486682f5280a50c435586a90fde424c143869721161c9268fc3990e6202e43628d1705ea1a5c11d8fca9a2f1cc465184870d2133be66a8c87199e33bc5e58d6f1a062c34686c12d274933be398882919bf076c5864cb791b250442c284d90e621a5c65b85b90b6e363a663c5f51b2132de39885e4996b1364646c731139925661cb858d12b1233e5048a2113de323409b88cf0651203628685938c0614a20b6c6e902d904d680586f5026a222441c88490a5244a49958593101932be46c873125d64cb468f4ca391b21cc4348817327fa4b2433992bb19371ac43f744298852512c28e46398c72441a241c8d911ee120c01c4c918d623102646ca21041a29d263ec6bd189b23649304c418b5e4ba2616c8d91d9d23ee46c82171d3217ec47d4c01890216c25fbc66f23852fa646c81431e512f7608c8166871b0b341c64bd987e6105a5e1c74107df0e5c1f74b9d8d863eea58ac147231d2c4e2be938296071c3434b4af98d761472576c5ab28712b5e1d18f7521652b261ce939094bf1ccc70e446989c611a2523d37d0d6e4d724f6c0611bfd21be27a90b88917122c71690132141122e245886f1c45278e33d8b5893bf0c341848ba693b30f148f349d19f720a024e0c1d128820f224dfc58d094126ce58f8b1b0b3a2cb24d4c70b0d21169e5ee85a717bd0a461488e7a8d1f1a3c21549a7878e346c1e8462f95fa05c46414011a65e004431749a38112023c73a498f8116373a4adc0d10799196607b8658912b1b3444a4911a16a1472114c2291e59106e408880b083523fe2748c9091f71af447bc5030a0200e246ac4ab09a1234626f869690a3205c7c08522907f17f41448674906f022c92747ab81e2019c16184b522fd0e36073864885d30e341748afa8b4f2fac2ce8bd88a1f504c37a43df8d864afa1ded0b7217e349a1b2c08d057a46921b0c3bd06ea0d92102c73d0b0a136434c849d01fa030a0b9c7310d2504e61bb93ac81b71aec27b84f91d3202d2061c49d01b6126204fd1db0b9500ae2fe820480130e74015800913fa05cc015800901862a92004c7ab013e076c004839d07be151c3d58361051e143c4f889eb13f627bc27286d90aca04e42d38837107e1f9c8e08d9d0fca401c85985e91af608cc3e545a789ca14a4284841111fe27e2287cd8b13d1142e123850a801300241ce89f5013e030e0ed87aa813f00240b9839d0a8e1eac1b0828f013e2c7c66f8c6b198e030c4688cf6813f151c529809f162624442b2409f950205c428f84e5026e3f040e987dd0fc6211c8e087a9107a4cac2af89350332143c2578049013e169c428876c8f5700241ca839d06c200ac3d58ca915fe31242a38c9111aa329c0618c8291ab1eac0048395073a00ac65485471922312457f836111a326cc47f47ab8f5600ac1ca8a6a8f5723441ca87aa91a30e541ce836111a220fc3f289a923da)) (q (ReplayFast.packedGroup 6 0x1dbe15f876e8b8f171c9394c3b8d9e1b2c61d4c0f873a02ac1084bff97fe303a615c6cb185516f634d85bc97d3346c111821717d1346e1cd92f30682050c18c4be987362fa418c833a9a2f19ec5a341c5896e0712677c67b156921de1cc8c7b043a0bd48588877057130ae36686cf1855337e09b8da099ab4d1c03840bb8de602ea63fc6c318fd21de028827689cf21dc2738e1308be387a669cf2f1c0211748304ccf890a1a520c1c8f703064c7a666c6f30cae02ea3ebc64f0fad332e85b8893100e0ef425b8ecd037246d25bac02701752d6606e8dd6804f2d6401386f30aaa1ccc39486e927fa193c66492eb16ea038a0d7c05b00be06ba661cc810d312d666618b5899930f0c8044cc58b0e1d048854cc38c9e2b2e2f79339259e33046d98acb0ce5089e1138219007117ce2f885f30c8d326e1cf8234804f2d643278f8f16b2326c37980710c9e1cf436080270b0a0bfc99c9363044a0e7a660c6c10bde3c6265fc1d10b9d32ee32792ce996f27ec0ed8aa299371bcc5ac864f0aae108c9674c89a72643547a0869106020bd438680c29903137426a80e28e531ba41e285b90e512dd65838b74888f44bc449880711121fcc1d284471eda47ea5accb590caa320453a4c87982e030a5accc8116b22aa2640cb590ca2195c53b4c598af61c5a60ec6551a01055627a857d02a9306e06580cf0b9d305e0658e52982b1b0c27a86bc97eb4e1444f49a580b20ae22ddc5bb0d21191e0a489a48aef17440e585768bef191c32284c30bed2f2e5f481ae96f31b242ca8df496ef1c343494b7589be1a624e7c67b139d2dce379855296b3193c3768245212d2d2e33d8a0c95df07440714a718236062a4f7c59d296926960a0803891b347849d391fa919f04fc46c48578b1212623ecc7d91e9d1f46410877f8e0a467a27ecdaf1d990f6627e83d88c5f046c0a643db858646d21afc3af1f2616540b8835e86c329e405dcb730c5e02ec4d283db06c1168e2ca83071f26226c5bb889e87b744bc44488870fe627bc1ed83af22be2bf453843dba25e221c85e8c5907b6315c33d8b59059631547c984b9874241aa1edc5830d861cfc33d90f316b10d864d280bb0c5e2dcc3bf8a4b0aae44bc44487f3234e09fc8ec817102de0c3444387e70d9e0ebc1a7875f1c5e12dc9fb81c30b1e17541ed83610af615cc27084b90a190d8665d867b06c207bc2d188570fa10f6e3ef8cbf07b640842bd8ed317951dfe09a8b0d15de1d7c4678ff11622193c3bf91429623136448d49a5817618bc5b9813518b6335c4d286c30e7e19ec5bc858921e5269609a8b1119ae1b3c39f8cc10df222243ef883920422f34a488ccd101b139440640bb8c5e2dcc09a8c1d183602ec4d28135190e30724d2cb730c5e04d460e8c1b0176160c3618c1b0cf6502c5a540bb95be2fd439f8c15134a44bc60b88890cf61f7c5a58fc10175269656f8c1517ea1cfc89788890cf61f7c5a58fc10b0a02e45d0462f96e632245ba8c81026a0b9c8978889110e1fcc5258afd22be18bc89788890fe6457c4438afd134a29c60b88a7099132dcc64081350d9e0b9c53d912f22aa38bc4448887112612dc3f988390fce201c525830d23b2469c1a8834f0116044c1628a5d23f627bc537892d032244f2640c13505ce307456f8c0322aa163c0ed864118312dce5b994191901321e60d8c170596489a60bcc190d92305c2ca867b1bea2d2c642c4c5123532062ab8b7319022dd2641c27f05e1320662183a100370bfc00d40db9bc2036a5b9ca37149604d41738b7516e62972621c34922a92dd609a8a7a96e7063c4d2c30d216e1d7c1de93f71112224c25b87f3100e469c7b091fb057a26925b8c0af0b1a06aa57ec3af217a4704893858f22be05bc1f14abb8b06502a4d2c0f51fc5006e3a0801a8eff47cc44487f323b2469c0b7827f08e503261d7830d0d920ef485b8889110e224c3af81b90fe61f9c40384b7234e0d3c8fd80f50191170e2c280b887b7356466443c18856100487042e787820b9c601438980820e22173c3c105ce310a1e0c5c307463cd460e43bf8fde0efc1e087310d86162418183db0efd1cb697a90ea826b2fdc09a8cd519062692181c303223904d63968731026a29d433d8abb1902080c5b94abb8e5a29d433d81350e6240f455d86c319062d642c4856d02e23da45a58b391d6a2dd47148afd16e1320e39681350e6232061ca83de95771cac55d4afd8502326c1d091d48e5b29e43988135196e321c621867b07be2d8c1ce8009196a11bc57e8c81190a027c641902319121cb4425409f8e9e08e404f4cb78e6204d465b8a09242627bc65a81db14e532de33d8a7499374ff432786e70e620a0438b81730e4a16ec9ac4c9189d248f263fc4f307b1310609581e9007130069fe86d696ef1f7c304832484eb09e413a8b6f820202120d4cf5303512c2e0a38138863f0c7c0194b09839206a24e8c58b0d8644ea271c4e313dd24462e289d091b3236448848f791b223da114c8d904510a0e46c82828f9323643e440db91b2036a179c8d905e505fe46c817e960f23646c743d991b20f624e8c8d913a12c1646c918c800f2364003440591b21012565c8d920bd278e46c939e8eff23643bf483d91b23c7a3f1c8d926e11b5e46c8fb88c0f23647a8421b91b2086a18cc8d90631136e46c84da8c07) (ReplayFast.packedGroup 6 0x15c1e042e584920c5c0d3837f004a0e640c184e70736175461f83c90c82154c29c85b50b560624623805d045e10aa0d3ce3d0307092418b84e715f20dfc012839907361c3c27b84f90cde44cc2a5834719121a4c0d3827d05da0aac9eb82170c0200a431f83c90a0a152c0848c87034e1ac435a86e10a2613dc4fc8c410306438c17285b11191060e0d384250306121433c41838e2a27940c18e5e990f3c5c21c8eae93f33d4c1e78c871ce2397c4fd89f90ca6422227cc4e70492109427b80250e1e13e4a0884d90632157419e4d8f92162ab227cc37f004a0e6412483170736069c27c8c3f19ae07cc2c7935d11d10c5e11288eb0d720cf213ec33d062e09f26acc8151cbd355e11290908a871b14202833c89cf363c124802507361c5438784e70cde44cc35986b50a3a0cf470b84d921b60aac7c544e786fe00941cc8af909ce0e6c71e85430f76268a2a1c361187e0f2426c8fa92726382a273c249004a1c54273424984920184012833715f20e6c38784010a363742200c66b1b6646f4042827c849300941cd840100420cdc57c870f049219bc8de919904f909266ab8025073610046f08337118a2be41bf83c907321c543878361049222342f28f4b187e41348238453209109261bf8025066e23146ab839b080200846f08af907920e6461f8553066e23141b0839904fa377c705868d0bba09cc85882490cea037435b86b10a85355e71e840195f210042a280250a961bc40a48141065e1b1428a86bd1be602546264401804a052419b840102822be413a90b11be51006012870f080222341378696880305240a080250736069c6268af90cde0cdc4628361073237cc3398705272609cc34683d0840b0894111842b0802081257cc025073232da1a3c05724aa0d1a273caf90a3a085c11184e6990f3d4c1e783e295f32be419e4c479ce2311a0c1c47f26ba060c7ae8c869a671eec44684a098d30e246fc4c479bf23dac8b48e9c97d303846ab490b8cf62862012c025045e2fa42c6890a97f3189431190028e9b31d465883a31871093e1278c688e3f1b5438f874d1141093e12783af17f2311a647ccd919b6194449749e5a13e1194a458e2092073844843845b21050b4e3628c5884fb09f416982788abb157434848ef8dbe44ca0f9c1f30d3f29ac34f89fc91d319ec4f248c7955622de33d8a168f23226c87e44e78d6e4abc2c9433b87921e420f9d15521f9069ea0188b6804b009419d8e1f0202020c08181f309ce09a40d3433b86760074016837f079238fc0f9814c8677356419d43418b0a34ca19dc8c70682088c71d833a918f231c01287390d8a4312463c1f3118e089495b8c8f1be1231e0f98dd106c200943629363196e17841e885839bbe4e4c205c40b0ce507ce01285830d8a4d8a012c37f03e6034c71f8025116f231c4778903119a22dc1af88e89c7f024404980291ce222da31fca5d0c7e29ca6acc21d1ab219947e841f383e638f62a785570dc244ca71dc22f0631377e225939301c232aa65bc665233e17d47b3931483e707cc10b8223045e377a323ccb714d107ce19c86b503e644cc2ab41f386720d0418b86470d7207ca71cc67b155538de95782289c6b11f433c4de99bd215ca716cb050ce5389633d8cfc93cb280c4f28a051422283c1af8a189c3f4f4c042805306810f66a1683d88a8745d42a1433fa456155c4ad833e96c318dc5b04e0b9c3e382c22b846120fd387e83c8e0908b641da1ecc5f5137a0f6401c4e1da7264d7a70cc9f713fa27d45bc89fe9c2700d42154e0b9c16114c7064dfb9bf637326efc3191bbd37b62c4849e9bb7376c312862720cd376e7fb86232001374e6f68dd30c46376a6ffd0e507a137ee7fb845b1ff537ce33a8677012e31326f6c6251c4937ae818902f08ae37aa6f0c03500460532273d2b7068100ce31d803283cb03bc0f2448b89ce122a669c4c326390bf63a082fc8f2b334c6f043d18f2a0f44a6a8e008f8707ac3e192529bc33814837845b20c9377e323833a9baf4ebc4dd43d1a91a114c6fd407983a201e407083d09ba301842b480350299323e64783409b9f24d46d8c19123d920366028ddf15ba1bd409b88891072301489e8c06875320e440642b7812a024415b82b486a34af417d922d01c5055e1d4815706a11d262758748993b2c1c34b48ff993a23fa6d7c12d228d181e3dc86071e1501f61f9807c9b431cc44144d9f8e6202e26acc2f51ab1367685882729b231cc434b42d385a609226c7c22511892c56533867b140d036e06d8b1493cf36344f34d5d8e62484a6acc2b1057242c486445f388462312109d369261217cc1094cd793f2357453348d18e7a234246ac3951dbd03e607c88d483c703dc0f143e981de0fa24d1c4d921b511ee2bf847a925f04d466b47298e661ca2422c08b13450d8e1b1892e89ef13dc4224117822e431a3e1c2bf21f1079e03587c2837b03bc0f34177837a05da0bfc4fb02fd01f622d807c86af0b741ab43878afe0e1a68dc0f528c9005e0dc80168c930b3432441e38372078a10dc21b1a35323e03092b6888b1bac35c84450631256e35d832d191d13e635d84f909ee180419e4791987e41422fbc6650dca1d3c3c885f681a7034c4ad4445888a19326a0c3150dda0ddc122836f0d8a05847478600991f211418b864703d20c6247fc8ff191d))) (q (q (ReplayFast.packedGroup 6 0x408c5f9407389d2398a012c6770ce61ac42954021804a008405a8073285a008418a86eb06ee09146ca81611a8204e4150842e8273052463f40b5804201cc012831506ee1b149b5821704460f62012c0b5004a0082039c13900421bb418a8073048a1b142fa87d882730dfc01085f70169034e399919f2882297c143863e80e700841bb80b5004b0dfc33294250e6227040ff83c6804300846c5802102da02d2010c073016a0ddc010802501a50086010839b06fe01cc05a83770272462c0a1813d042e1802012c0211616368405a402180e602d4012802106ee034e319833c804b154c010c0250292050410e8073016a1bbc109817b062a0ddc01086c51282139a012c21d00e602d4377831506ee00841bf86c5226e4dac01284ed042e0dac20682470a86092c04880d31242267473785a0843b01cc05a817b0b120c541bb837f043a05040a4850b0c0200dc10b823d185a09d43878272843b01cc05a837726d644dc387859284270894109407380e6090410e83991f8e0bd435c85c3057109060398241062a0f0c19b89d90b8a0dbe39893fd1902327219bc40100e6090418a83c30dd24ff43f783c5066e32048c584f917ba0dba200c07304820c541e1936b040610044ec83378e624ff419b4401848201cc9b582170e6216ac2ae4241804201cc39888c7044a109c20040738d8a0ddc039821d0732367c17a8877057208ec2478497078101ce120822500e514ae29582da84834244039c021118d009601291370e2a4fcc9b58223042e1bbc18a837f0d8a0dac47d824102c201cc9bb42db8e620b6c3f7474d98e2076c57b464d8b8e2c1a31fc5b9078d170e3988697091219ca19cca5907462912010c02102f6347c05a432d8e621fbc33a92190e490b6e96087248043355c010407381a623dc19c402180e6088c01082db065a170c1b5824b04a21c14319863f028237ca31fcf63226d18ce1b5825104963e2c71e45c380e6088c10b802105b60cb41bf8b730c0205042e146018a160e4a2e1c2db00e60cb489b870f0de6164e2aa84d90ab90dae1118217062a0dfc36286ef1c6e0dbc1b585fb02c2034c300407380420b6c18a832d0d8a4dac8c592f30b261bbc19e8149028201cc14180951be50cf6377918b085e0cf427c459385b6462c38a870f062a0cb4979936b00420dfc5b981490282142c1c9823d0b8510be18a92f306de482421744f98e1e1a5c12b9358872708bc01c43399a8e25942b9402185b61ba4664873127fa1fbc1e28021066f32042ae4021a7fa0cb416d83150d8a4dac97980210292050427c40218dd21fbc1e287310e4a4ff46648021051a19dc26080e3160e234471e42db816a1cc416d855d0446085c9fe86c506720e4c2c983df0b560cdc373828107f64594242867687270cb416d80b50e62157419ec4d91c790ce610180b485b702d41bf8731065a0e4c19e92f306721c5416d8149028237cc38285c384ea09ce1398db70d1a146c25042738d2e223413942db8e622dcc37382810b8e1c9416d83c71b7a374469945ab8e62136426a85ab0cea1ac43f7921d0e4916ae9ea91090a1b03742e5879c8a17034406992af02ce3e12217c31506d60dfc9b591fd085d0f0e37483c304820daa217c36f085e09ca206c50b1e3101ce20f840d1bda01cc99044f98dd2139e62686bd23e208f42c943478bd218ca19fc6e50bea348c52f877f247616e432683c721ca0b6495a432d86ee02d41a38731067e27441bb80b527fa1cc41a386f30d8a139c2aa86e7050213cc19685c70e4a45940f4895b03120f3c0958df289cf0ddc05a84c70aa90cb627986c5065a05040a48c4d1ac50e06372931521ca331a1a3d30d067f0ddc05a873105cb1364a5280d6840b17a428641f384ce097c0b940b59aae0dfc01480b50d8a07cc1cc823683e700941c088c7016a1cf42e18d8f188602d61bf8029004a0e040f98aa503e602d463d827f06fe08141728c75261e30e2172c37f016a31ec13f81f3040a0a3c8aa8e2f225e12dc44488930fe6201c1eb80f505860b8c3e982e5261e0e3c4b6883685cb2fec4c08983199508166588c4b18161b2499891a683e700941c081f3016a31ec13f82f5043a08141bf82e5015e076c4fe42e5982232e462886d5234e1fe44528f930e4209f465441f3816a31ec17a821d040a00941c0837f04fe02bc0f990fd22aa163c52385d703b638620f9c1f305ca314c6099341071507ce8aa912f0b1e16544448a470fe631248d38c0882ff1d349bd93b4828f24dc8cb40db8b1a11fca17817e816b00941bf81f30702036c70d8cb710524be41b08583016a2aac3298b9881b70dfc61f80db004a07cc65b882925f20e041b085830cae02d206dc02503e632dc41492f907020d842c180b50caa2aa205ac0b506fe00941c083610b1a0e6c1e48347028e036c27b833f042e09944818493179502d60128267068e256c05a41f386fe00941c084f91c36139c23f8557102a163c0f944f989ce11fc1bf802507020d8466b8657068e20542c78c3f0f21139e1bf88e919ad0f065818498868f00941c08556862f19f48cb42e598a60c34609427d8b1e291a124d3930ce508161cc82b8834f439498a4183a2ee1a42012c4e704922be4012839907361c3c0c181a70cde385c1a3820504f9069e0c18249062e139c01283990736069c26c82e50f76) (ReplayFast.packedGroup 6 0x2de41da89790b250d167a18bf32752226a19ec2e915fe3e4c56e42e3a3e6224c40388890fbe050c0bf8ee511360f2c19284b7067a0f5c07a82c3037248c41718d110fa6260c4c0885e867b312c6058b01194a093e0b891d4848f22cc37b8887217a22243f9833d049e091c5f38bb515b222f45d5424783b6091a127cbdf02fe2e9c56885251761091e1748ac51f262b3a06ac1430de609cc06085ff0afe11fc98a8de70dee222443287f301aa13d41c388152182456c05d84110b1e05bc0e5810901521bc42e882470946179c33b860f04fe0dac1078209266e093c6298afb03b631d2127cde70dee221c420889b068a05fc5ff824f05d20b3c6d681db227213244bc8977036e1d221b5c36b17d62f140ed8ad886d700a444d40d5818209cc81280a988fe15fc06a84fb289e1efc9ae81cb06d61274054859f0fc50dae2cf8c8084fb09f43ab43238bd218c213ac6f7110e22240a188ff04ea20348dd860d0c0a0c8a19ec5bd178909d664b923d180909ce39e84d9139a0302125c893100e222441c824b04e639745e68ba109fa2eda139c893100e2f545dc84fd1745092e449880717ce2e9427e8bbc828f136439e858508fe14ac24e82ad0d2d03060a180c10e620cf40a380c108de17fc09a867b0df6222441c824b04ea46ec36785ff026a1bec444883904964ff4306860504e6368c1b6836b16f62df21b6c7310dce17142e387250b1e37d42628c9c84972cec72e8b3e828f03040a18147073e2e720a3c0c1018748ec5b940c19216092c0a18381018619ec21781430dee224c40383bf110e1f9c85e88890fbe159421383f923760c1c097804b0c0a08243a9835301823d243ab8ecd1a4e076c0e184b7058603d40a340c196ce2d8c4948b69235213bc1b685a3059e03042d9456596a22ad40ed8b48877f0efc559442f89ea4d742c78b471135109e55c8ac1157e2acc1d585a2877f2cdc0ed8b408497092c0a1838101861bdc44488390cf60efc2138b6516fe076c55e44278aca105472e8f7904e6076c55f43bf828617fc61f83a984fa226a1c0c6c90d9e18f2061c0c30286326a19ec39f07bd092e33d84271689030e5b9941109b21cf42c286970602030c23c8b070b6a19020a1c14303db195c2ff80ba828700840f686c30286162449e41ed82860e0439583950e7e14ac0f6824b0d9e0cf2125caeb0496309219ec1ed0dee222419e824b07510cf63f987df1e1e0cf41038c8287532bec58b8aeb07522c921c0c143072a07b439f872b11662eac5ea86f711122ed43f9830d07522f9c88f86ad0d56430403a816f04fe0e42039cac7158a2b3c56a8acd061a01ca0a1c143070216dc9fe842f077e1acc35886c7060619cc23c86d70f3a163c33d8d93098a12141fd812d1bea46dc5af45b7a7fa0bbc217c1ed12150e060a183810b6e11bc1df86e70cf62acc59a8b3f02e210ba2dbc1ed0c7d0e069fe81ed0701109e3428ac287030bbc31f414383da16dc21393fd03da17fc32c86cf0d3a19ec342830312220e0412586f516b6050c444469d83da11bc33d86859ade2e1232cc67b04e918f633d8b54884f07b49fe863d0d9e18fc1818911070219ec213463f8cf62d1231ec67b166516de677863d0d9e19ec37b8ab7157a2afc1d4888885df190426c85850662139c2db82ee8c7b19ec2378ac289c3409ca1941ed804207b213acab504962d320f6c4e11d6a07b439f83950a560f7c17c8eb523e6222441c87f30fbe0f4c31e91bb040e1834178827f234e09d42008c5d20422bca31ec63d08022b941258c208c7b307c6b78ae283db1cfc1ca852b07be0be40f68bd108022f3a0f6c73f072a0f7c29582f923e6222441c81ed080239745e441ed978e10540f6452ba23e1426355937c89c319ec39f8eb523e6222436482ff0a12280c8dd83070c0a21f4270863d0a561004507463da3e622243f990c102de4764502450985fe1cfc8f9888910722ccc5a08b3908022cfc31e84e109ea142459d463da3e622243f990c102de476459a46338b2e2c62300c05f2512052a09cc139233d17de44487df0fe6373a2e1c1db19fd16e600482348b5b00241cf45ab878a2c1a2d0d1151ae1164e3a586588a871cf4374872927fa150a2bdc137065618346b445758bea20f22a1ccc9195e1c92297c2d90ce914ae33d8a108a2319949ba450b97a6448461144f98de6323c32b8c1c89cf1ccc7de43038e7e0c0a241c5fb1c69045e034811689030e6c5e54469804249e20e2c2cf038908fe07b823e877f4ff41df43d987b2120a0ddc1bb131d10be5a08b3d1c522cfa213cb33166a2d0c59e8b3b061a17a4234440d8d862aea200cd8316f10f6604980970ae90f0e1cb9474873316b4240881486ef13a4808436b8a5243fc5eb824b16310cf66308bd519ca352458b42c58dde15ec4c482c483db144429481ed13e90cde1bc863c848f13d42be824718290c5629785e485d70dcc0b0855485cf3d7434b42c58af62bb2150c5811f2109d6635852918bd09ce7928b7e849704dc34e8cdd0de9091e9838de8848312742f284790b72038a112c24f05ce10dc5ff4223858a1f2a10ec74118b1085e9428792842715ec2b942058d9a1a120bdc0cb1bc505b692491ad03dd05269c9867682872e045be8b8316f608120a0c6cf061a4fd209ec2eb05b20ad424a8696827309fc98740b5980e)) (q (ReplayFast.packedGroup 6 0x3e1c7c2424b93ee27cc4ff824b13e107fe036808f095a46920fcc1a3033e085206ec1cd17b9017e3618d550ae9016e2fa92af262a162c3328cb705ea1a5423e8ac9090a093a02ac1f900aa138400f806300be016c442828d01ba430c0d240558b1a015409984ff03f201c466a86130e624dfc3e0933b21260a34140850c80ab04cc3358587026613fc0fc8207012a138400f802300c6015402f805b1efe1ef40d2848126261f04332825104ce0a342c180dd0576430c0ff83eb0baa063c2ee82d707b20d841c68369060a0fb438d892f179a33641b38cda87db0fb481b438d9fe637e48248e9d071a414a16bc41320ba109c6f5840f011203a41f6928b0372413a0ffc73d0ab904ce27f81f900420a349eb84fd01ba07fc7b1870d00e2138484e86a7003e04cc16b450fa5da1a4227fc7370cde13f69eb869289c307e4010822a863f0c7c22443c7819a032c1e344dd9112212427044d78dde1ba42e944d5894a2272243c78b0ea2149c25992d7127101fe021807e8907121c38b4469a20a2a32217c01f1c25109e7508d5f08ae3a7a0fdc1fb0899104e033806d1bf9103e25b84b520c50f667018ffd20e6418c0778648877f3bf450b4331917e0db417f83bb0772234419843819fee12cc7fe436d9b1615521b5c02707950ad69ab91fd05690d162ca8632842b0c7410a433181c6135c198433da26245dc76b8ef8847b197411e432d8cd62b2a180c57f08fe456a179d09105e6103c2f8867285e7330411342e98dd21fbc8848f4c8453186430d8063045108f6376919f0e0a425a0fdc16b0fa9041e0718d6b1955028e2c5814513da463a041c0830146041a015c31b047a07ec9f5802a84972fd443842458dda091412542e38da210dc2cb910e858343943e6849e851311e4655424b8cca425a120c28903dd085627f8412835b1ba466487ef06be0f1464040d58b12120c20f847d054e127a05dc7310d2e1fbc39281d11901009600c8025015e0e74147858d025e063c37985ff00420bd46078ac91a5a0f2406a84dd0176195c0d68385010a381481a8ea720a20b0490f41ada536099c1348d3f1a62342c68c8d35059e487a06ac025003202bc17a8ac9042a081c6078021073a16342ff87b91e16181c208846d08fe11f434a864f0cca1bec6d28889027e219442481ad0c1e05bc35086a30bd2158ca548be2804b17fc66680d509b200940978cb7004217fc05d90290de60e1426a822f08960f2426e8019068a4c3419e904909e61a346aa80851bf2115c82384850cee0b8c6ce402581aa136409780190b1a1bcc012848504821c4c125930d1aaa155428e82810dce04fc8b28df284971acc35b832c84831cc4a62896b0d560cb206ac36b01aa193c06b40d586d6008409780190de617fc1c2824101aa08d465b80bb0a8a092c23f84f50ec9092e37883c91b6a1b0c2ea818f0c824564759808505e6144c61f84691faa31a47b540d58bfe1bcc00c812f06d600841c2824105d217fc097836b0de600640108385045e09d43328ddf017609041e483810e7a1bd4444824b0fe620e433d80d5168e143c94f904d20920824781845b205a09bc6fc424180420e14a08873d0b1a1a5c91d813506be0bb4180826f05e60094246824086d717fc666812f00421bcc1b6838506d60cf21b6c665025e1bcc1b58021070a4c3400c818f0bfe160c1e480bb068a4134824845308b6411c6fc851b00a209bc134825d1e0a3a747ab902d1fe601143b7436b867615521afc7310d210d160978d16867b04bc17440c18fbe1fcc060433b8e621a5c2e293fd0c990bce6ff8ef885d317fc19d42e3845607e493f427588fe18e2139c47d0071093e10a821f119e0bca0f7c5811dba0f620f6c0af129616341cb8f7a825f00641cb812f0d86055e2c69354828702140818da682672214861412f9d6a4c3206acb5b1cba2d72060d1ed0d02407205ac67b16b5027e39f83950a550066010801881033a1c3168eb880e7420c3169004803307b40a180d508de1cc40608d51051e32d4123809f185601cc09786f711121f7c05a8133060e44848dd820f0412076c37b88870fce0d4c44487f30102181443e811109d213bc5788913003242cc80387cf03dd02065798b1921660c9c803815703de0434040413388de027c6158731025e1bdc44381db15b62b845718ae909d204ca05ac14308de32d46a88247013e30ac398812f0dee224442e888910921f7c13a8589016a0c1c8dd860510fa0bd46e38697098a12142ec858f259102d660480b515b904be61581431dca04bc37b91471112221c3f9824f04e6190c6358c65192231ca139cb1f1652324458d424f97f630dc61781338bd24042097cc4b18162c046528cad193e05c42f484e910f64444426858f0ac611b496440738286035423780c1196a3544123809f185604bc09986f71112076c03942478e62002414085c7298a04f41e34133977a2e7c34d8bad0d9e38a437b8bbb11120a043f98520825f2f7c5d38ad1177e2ec436781710dee445419340d58286030413980d5048e04bc0998a6d03b6050c1748aeb15f61b3c8dd81dd0eb248c49874133987205fc5968c75049e33e2097c143051e0b8c09781db05d2226c2ca89f4825f47cc44387e7217a22243ef86c902860cf4097834507f246ec183835302660824302887d14c646a47c9835f09de) (q (ReplayFast.packedGroup 6 0x15641638f98800709ec73e8003020a3fec0808fed02ea4004434882f0d2a46cc2584003800609ec0198ff7096b39f46e6803d020a3fec253817501ca12d41f48771104a20c426585d502f61564222c0e501961e6c04e881f088909ee0ba80fb1b9a485c0828ffb000600cc7fb823f1fea129c0ba80e50ec21da43b587db106a09ec26843e98a3e14e41f48f5484f703f47f681051ff60394800827b091a3fe213dc2c300da4c8c0ea88a6847f03ec6e68ff702ea0394021807b0ec21dac8e48835020a3fec3a8861f0a3e03f47f684a700da05d407290a709a23fe42ea81651f32022c0d9804f809e4002019c003019e34ac019823f1cfa03ec07e827a847f05d40828ffb01ca08fc7f681011b9a136c9209000847f000c0828d2b019e00cc16e8694806714d401993ae800704147fd8ffd0bae000a005c53b0a621cb2001cffd00163fdc0018e7d200208fc7f681011b9a05d40828ffb10c2136e41884b582ea136a11fc08900da04147fd8175058608fa001cffd020a3fec254817501ca134407d8dcd020a3fec0ba80e50a1a000a005c00b096a39f4286c0fd0a1912d67fe800b096a3734080850d89563fb225ac1051ff612a40ba84b51062136e8e48818801704147fd8ffd0952002c73e80fb096a37340828ffb02ea0394001c067106220b48e48017000601ea25ac175020a3fec07284d0801704147fd8ffd095205d4072808900163d5403481c321b1002e04481051ff63ff425484b50a3e136c404801700164394281c4711ff1136e0ba81051ff6039426d44b59ffa06e404481051ff612a40ba80e5096a436226dc82d099512d60ba853d1341111677381211ff105d60828ffb019e12d40ba8fff08ca117c6e68ff5020203ec98e861d1fda39f429e8ffd0bae06e47aa8069088a12ae1619000888b04147fd84a90112039493a4175896a04147fd80e5019e031c69590010956136c7fe85031fea17341ff931d02ea18845b0863b0a3e14f47aa8069038614346e685251fda03f473e80890bae1574773851b00c23bb4222852d02a63fcc0c782cf06f515760cb91791fbd14b606580cd018e180c4d3452580d23ff480080e50196033406382dd0a4a39f402e8603134e0f947f993291aca0712292c1051ff640041618ffd0956039404494590a432154341450d820a3fec25580e5020203ec7f68e7d058602248c184b08a07136c7fe81051ff612ac07284611b9a040407d8fed1cfa12c42eb8ec689b704147fd84ab096a039406780cb0c3a480429a8ff51ff21124230808f006a373408080fb247e3fb473e8f5509620b0c03481b5230512d60828ffb01ca37ec7fb810101f601b425384591fda39f47ff808909621db48d9900105861dec00b852089631dd41348fc28243063c0c98f990236253a082d0010206373407f8e7d007a039428684b1285601ec2588ff7096a136c7fe81051fda0b0c0818dcd00ce03fc73e808901ca1d84090885f03663e62258c4db1ffa04147f682c30206373403380ff1cfa00f429a90e51ff212c477f8f9902424b1226dc1051fda0b0c0818dcd01fe39f401e808901ca140a090c76323661d840828fed0586040c6e6806701fe39f401e808901ca136c68d885f1fe606d47aa81211335136e08280ff1cfa14943b191b3019e032c06680c71a5612d42588ff71ff2101c2b784db0f3605ec60d939321e23b9c29f88210c6e3bb43e445258ec646cc7f687751f8514362868ff7096a04147f682c30206373407f8e7d007a02240729211037214860d981b51ffa10fe7cc843f1ea914360828fed0586040c6e680ff1cfa00f404480e50c3a3ff4281c4b70372484223ec207212110160578885030211fc9be883f0cee1adc35c86ab0d620a1c860847d080a0ae2158c39d23e60e9444488930fe6201c5b883d705ba05bc3a294308483009c44d41818302140c86040ab873a0ae415880ab048113fe103908e89e31b7c774448189c629ba23ec58d1e1616c42b844279f821f7442391c1265613c499b4329a74a04b48f687dd0fbe47044008329253d104e2cc93ca881f0c0c48843ed8d8233121ecd34b1f250bce17f866b1f160bcc2aa437b81de4a2a1aece1b004a25a21acc3f505c2385404e4347897a2bba095c6b70d7204aa196c51b1e8909361269338862b144c21542fd804228c401086f305fa0c540138384862b008417e8253049a096c116831506b20d741968a1f00421b2437b888f10ce4ce41a18887217a28ac1a3867f0cfa1a4c39e837b14510e3633d8a0086f7230450e83a50886077448a8f76865b00845164315a6721b2437b88870fce08b40128bc11752401c5d942fd849a0de418a812f21220bf218ac021070628ba17ec38300422fbc1bc812f049a00848488a2a858b10b4162826f04aa09846ed8fdb1ffe3f8483a42c59c0e188c3168e0504ae37320c4c5590b91041e1bd8083065a1552041c2ff06f21df40108379178650441988545029e22fc1dd8511058a062410a86ef07721d0408382fd09be1c4c38a83150056020c1c94369840e14b21a7c6d5069e3bcc893436790721f7c2bd4305874a1944688867b0796226c3ac80f5037235d216bc3830ef901be0378cb6834f17d40d389d4851b1f943fc8dce85031f7c424832523c21a9462b8c552866316a133c6f723e61b2c66c42518e6e1542127c6b10d72) (ReplayFast.packedGroup 6 0x7840dc8ffc8087001c773848900831e6c73e403d8a3e149c7ac8f54802b00541ff803d00ae10ac76b866101ad00f67fd90e51ff2373407980071dce00fc2ea90df24ca20c200bc6df1b89005687292ee80173f5c91184d4800f005c0058d2b0086001c01e8ff500c2146c1ff801524b604742c282c1250e17b44de403d8002002c8cc8dcd000e39f401e80e700823fec2ee8ffd00fa3fe425783f500fe3e6405c80a1104902e608d8ff9002e11d42ac818a81434724962407f83260d6203ec00b0086005c87285450065010602180012332373405084a9094a3ff49008ff8800f00040058017233237346958dc1000e3f0c020807d1ff6177424488a91ffa3fe415682a901de06e4257808f1fda3fa415e921080fb002c2c28043098a01f42a2851b0cb501f60058001002e16146e091991b9a01f47fa80a109523ff42ef80b9029d01f6003801700b2010c1ff80150856387403e868e800f002c00080171b82010c8cc8dcd1a560aac15382af01ba3fb47f488a91ffa03d47fd84a90142001c7fa84650a360ec47ff40438002002c8cc8dcd0baa3fdc0218ffb1bf6129c07984cb00fe20c206ec5db0bbe4a5a021c0431fea005c2498e7d0a36018400585dd1ffa1784317814d090a3e648ca8ff90326156c4fa4043801617747fe81b9000246646e680ef07023fdc03685d508ae010c03d87610ece47243a884870f664acc7aa81e50a3e0464854816701ba236c3948ff3234a0eb453d40a1801617547eb92231139005e00b8e7d0016068c6958236802f063c00b8ff501f2373407e8f990126046c0828ffb014237ec1ff856904360cb2082c0fd1f3206740058d2b115103f607c8dcd007a039c005818f0baa4ab43e240f9802e3fd402ac00100c9005e00b80ed01ce03e47fd40178016000400b8f55233201240c785d51b9a218c7fd81b507ba22ac3d891c9241e3ffc34680551fd9005e0058587031e17540008d2b0232481c7fe91991b9a218c7fd81b903c21ec48e48819241e005c7ff839b253503e64468dcc818f206407392d2814303dc01e92d480070464029800280ff499c6e6400b801638f203ec11f023a0ffc695861121d23bb429d844c802b00840a9400b80163fec28d8ff500fa14140008a73233237340218fd70ec21d8c3c5880b17b2105c20e8ff7002a0fd42ff8ff9026a43949008a7b0a3e14f47fe859b02b63d5203ec00108c246646e6400b8b12141428d8ff5111a373469580ef00fa118ca158fff09764a6c34690011fda0b0c03f851f0a6a002c0048ffd096e028429e8f99246e3d52050c32f033a26641f2839e80ff1554331917680fb03bc021807b0ec21d8c3c5880b17b2105c7fb83f1002a12ec224851f0a7a21e47aa4055851e0a4c14d8fe900aa3f0a027c0ed235e0272023c001226a481c7fe8ee7000201947fa804d1f3206449e9805100423f0c73e81a501d20d647fc80471ffe09bc7f6919123ea3fcc3b681cd247e3fdc1c0806d095620da023cfc3240e3fd4305804721ca3fdc22a88c51619011e026851f0a7a3fdc1c083f308aa4acc271841a806700840a7401782320cb47fa803d00ee50ac230853d21ca3fec8678f591ff205ac7cc818f06b1000e01081508003000473e80fb1b9a000c7fe81051ff605d43db9216800f019c0dc84a906ca472490b400180063ff40828ffb0bae12a40ba80e50112132c417882d106646cc3d9820103c602740008047007a005c7e18dcd04c23fb416f80a08007000c0ba81051ff603940198123000e3fd40db8dcd00fe010c3b087630ece1e5c8d987b300fa3e6402788732032078473e85d501fa05ec7f6855907aa05e47f981130241013e0038ff502ea04140db8dcd00fe1dac41a80331ff6013c73e80fd1fda031c0bd85d501f24002063c04f1cfa01f47cc81911dce0164001811d000e3fd40db823f02ea04146e6807f0ec220241638ffb018e15641878ff9080e0c640a5407d800e3fd40ba8105036e373403f876110120b1c0018ffb0196049c0c387c700f9013e0038ff502ea04140db8dcd00fe1d8440482c700063fec0658193009e3e647fc8127030e156418741b7858e000c06580fb1cfa06dc13d42c7831e001c7fa81051ff60b1c6e68863014e39f2163c18f04f7001c7fa8175020a3fec08080fb1fda39f44398777106a21a48004007800600cc09181051ff603940038dcd020203ec7f68e7d011218747fb806d094e08041638ee7008a09ec04d876d0956217a100c0030196063c0dbc193260e3e62091c1b7036a3fcc090c3631ea9013e0cb8120800f048c7aa81b500ee019c00181051ff6039430e8ff7094e12d407e8fed07d247241b28fe90402013c047808b1ff23e640938006809f01dc30e8ff7096a03f47f6806702463d540da81051ff6129c1f491c9009d048e00180330246515203ec55900f909ee00186b50d760334695828f0526111203ec30f1ff100ce03e80330a6a3fda019c27b1fea03ec73e8049020a3fec28f861f1022208c8d9803280fb147c13d8ff5020a3fec6e685351fee010c03e427b820a3fec13d84a70c3a3fda222d16b1fd10fa60ba921684f7147c0828ffb0a6a14e47aa83e904f637321f4cff702ea03940808fed036a12ac00842c780420474196427b8a6a0fa47fb412182423b9a019c0fb1cfa1e6c77380e501960274222818f0326))))) (q (q (q (ReplayFast.packedGroup 6 0x3ffc25d80dd089e198c2a64017802e039a03bc0f503ae076492f8fec80c3011c020805513e1005e00080111ff2005425781b9011e001c77380e9032e22c400b4055800e21bc1fd4047808e00040038ee700823fd402680111ff2005425781b9011e37340779210808f0104008858d00a2127a018c34b102d000602a8dcd0062000428f803d1fee10cc867403d802a001c01e8527008d015603b80310a3e01040088055285612ec98a844e80ab0104018851f016e001c7738ff5009a005403d87670f6601547fb90cf081201f403094bb031e0084240407d89ee153a02ac0b700223fe4257842d2622376c04e8ffe806302dc0038ee700823fd402680111ff201547aa807d1b9a00c47fb942b05a100c615d8001097614f4867803125b603e203ec07d1fd20b24800407d80aa3d542558fed057601047fa80071dce025480082cf1fe6073443f8ff700a239f41378fff0f364c6c3c0405580223fe40208ff507ea001c7738015095e3f7c021c78d10460044281404180863d5400a80550142010202ac51f0a4e0152021c04324aa373403e8fff01de001c773803f00223fe400a84af0372023c908809da0020b0c3468fec80fb117496e8ff680ab0ccc7fb4043808602747cc809300aa071c03e80111ff2005425781b9000e3b9c0008067007e03bc03d87610ece1d44404815f0f660aec0f080e309763fdc1fb90430b2211d202ac015000e3b9c7aa92551b9a00fc077807b0ec21e2c2438054813b00540088ff9000e3b9c2ad887500fb49546e640559fbe3fdc28f83328087001c77381970083124c73e4017a49a1dea00acffd002a005c020804f01ce37ea020c0171ffa00447fc80151fee0fdc256806d011e01047fa8455018e3ffc3468fed200203d416188830ef501067fe80111ff200547fb83f7095a001c77384931cfa0c843cd40179ffa001c77380170086373401f80ef00f61d8c8d980550926010202acffd1ff600547fb80071dce010c6e6803f01de01ec3b5883500223fe425684cc809f001c03e8ee680870004032801780223fe400a8ff707ee12b47fa804f087a005c07780f5058a3fb200bc0f3097a00447fc80151fee12b41fb80171fea027402187af0f1a001c773806d011e0004063877b057603f47aa810b02b2015404880e3068e072c7f98f99074e471a02ac001002e03cc25e80071dce3fd40088ff9002a3fdc25683f7013a010c036808f018e1dec15d80fd1eaa39f424f819701721634486805481fb073ca2140f380223fe400a8ff7095a0fdc00b8ff5013a010c4178ffb01ee429a063c1b3036a10fa04ecff500223fe400a8ff7095a001c77385d50bba3fec07b800b0996373441791b30f36039a027c01700223fe400a8ff707ee12b440891a11062010c2ea85dd1ff603dc26540439016208c0038ee7009a00447fc8475083215642ff81350b91005e00a8ff700223fe40038ee70a3e14e482181051ea9005600380430a6a187426184490812005ca5d8014802f14d4261844908124ec4008804f002e17e404cc5770b91013e29a8554802f1c3400b40438a6a130c2ee84492762031c2bf87d511de1532008c0111cfa001c77381970086013a008c4891ff602647fe85d7095203dc00880f322c50046008809c813300449008ff6802300447cc81b3011603f408984891ff602647fa80970002047c15d80e303a203e607c8ff2823f114c253806d0ef1004607e811309123fec04c8ff508a6129c07b848f012e000469581cb01c60aec08f819f0e2e177c0b2851f0a723d540da8010823f03f42b788ac81fb12247fd80991fea114c25380f7000e3b9c7fe80fd0372175c0f084cb032220c47cc91a1007a187a089c4891ff602647fa8453094e03dc0038ee7098211dc7fe80fd0372175c0f084cb031e06444168f99090e34147aa4105a1de3f7a07ec7ad01e602743d680f301fa02647fa87b123923f5c6e691a11ffa001c30f803d090e011e0238f5481fb02647fa8453013903e6167900081e7147c04c8ff50ea21e2c30f8ff70a6a03747fe40e780a239f204ed0e51fed02660038ee7091a39f4242807d832e013a02ac069000e3b9c0228001013a3bfc0bb82bb15de3fca027cffb000e3b9c022800100fa015404c8ff7009e01947fa404f894e013a04cc0ed000e3b9c02285351ffa0374457878c80ab3fec07680071dce011404c80551fee43947fc84a5013a1ddc41a84cf01ce18742eb8ffc81cf439424d40c7a762130c11c85ca80ab3fec0038ee7008a129c02a8ff5009f114c027405580aa01f60038ee7008a37340638ffb1b9a218c7fa80ed1bf6119403e861d1ffe3f9c7fe93cf0ee21ddc3c78835099e175406e8ed70cc6155206ec0071dce147c29e92691ea901f69008ffd21ca147c2468e7d00fa14f47aa407d800e3b9c0e1807d1bb902e60038ee7032e01142628f55021606d4050851f01721e1c09d85050f360ff43b685d5101215346a2881f1fee23bc8bb40b9800e3b9c3b8879a8143001c773807f9fbe01f6926878c8087001c7738489008639f43b887732366022407487870f1e1ecc03f8f9900fa1d6c9dc8f550a3e3f7a03fc0e9000e3b9c0cb8061032a141471e407d800e3b9c03e81cb0ade14dc28f85391fbe3d5203ecff700da001c77380011ffa0e040dc803d0ef6377415d8f55038e2c12030c5d50bba) (ReplayFast.packedGroup 6 0x4120a9d3fd081d05462018314829b1b346b04129915a04a209ec39d06a104ee39e82e4826732ec6d74127824e29d403a866b1b1601c499c8107048a081c9af846d0266009c133888908fe0a02099ccd1161e076c645412794ea19ac0938adf00ea3064967935f090a076c8a98c02824f19ac0389339271e04cc7a64123804e47ca090c73f05e209fc94f83a106f24a7208fc055267104562e280090e621fbc2e3813d05f602ea089c6e9199204163f78d9b017503f636f873710a6198c6bc40f38e7e03ca07cc4f5162622141c3819b218103ce1bc82ff07dd029605288d5025a05bc93740e98e0e3c32040c0811d81037606e83ea81cf16fc00c944681bb037426f8fb081bb16bc06e8c010f3903762698fb081b74fec19840d1874a0ca2063c75f14a902e644390bd111221248578a510886298a050c0210083010400aca310142288c00a8a2b00ea28a405c8a2f0d921be42f7804726fe289a05cc015145601d439b8669007b4d4c70b4015817200f400a40b9802e28bc2a780b78cde035a050c0b7014228ba05bc0b71456108c33492ce816f16242a381a7016e352c1c640b7943e288405b8a25146228b4329843713ce0cf450e83a51b1619bc1e49082816f01d451580170a9628ba050c017145602762f78dbe802b005c517809d0b12005204ec017145e1cdc35f871700120e3200aca231452288420a809d145a0b8c51286e11446362c7328a1b002a287a04eca231442105451485e3143e362c2a78a1b002b0eac1ec8015144d00f648c8017871a005c0208a30802f027450f803d002e226c050858f144e16543208a28802f194400b40a1813a287c01e83a8813b027404f8a26813b04bc0138827146247cc4448839066e0e8444d8595144228a472e840d144501f639f852a802f005c516407b89020cd421b8a7c80ef1b446e540758d82161439e871709b219047c6802105ea19ac17f835f147201c41cf406182e2109a02ac4fd1e99013e3608566809b0e941d4404789ca1372021c4f503024df46aa8c4c8083010c3748cc90082230c05d4043808e01043378172808301043378043008f010451780250cd628aa021c0410c9e0b743988d8b0ada517c5178a1f074226b2020c0410086470c5174043804a28ac1af8ca3090a4b3a020c8c3035900f61d28a1c802f287c1228a1b233e09fc9878a1c802b131c51884fb218205bc9ae858f002a1fdc4518451143900569c484fb26ba163c51488c310ba279c9a6818108fe232406d80ad189a0e4c145807480230e941b5400b99d60044649800b16fe26c400a8ced0dd2332417a80ba802b009c62f83a5048206e41b591f31126201c1eb89ab001612dc4d783da8023317c675802700162dfc4138ced23e6222400a87f30fbe002c5bf830923c2081c178827f07160e8419b400b8022308400b8c930a2233a401e8ceb025e339c2f7800a807b005c6498035870638f200bc0110cf6339c00b8ceb0cd21cdc967935f090a1a6416e8034802f19ec67380110de600d416e866b002e05cc67640359842317c895827f1e99005e0108bd1002233ac610867b19ce17bc848800b040e33a46d48017262900460088c5e802f0b743358ccf1ad900466c58ceb002200560108bd08023009c14783090cf6339c11e8ce90d961bdc44487df08fa0c92005c02117a223ac10391bb0caa32f2003c0d1039604ac01c40018002013c73e800700ce011a003c01500023fec2eb80f700223fe425781b9011e49d4000804f1cfa001c7fa80151ff6175c07b80111ff212bc0dc900105860b247f68fe9022a063c3da40078002013c73e80151ff6175c0088ff90016011a000c0150372001c773805500f6000473e879b07fa1dc48d985910f1e01dc7ef8ff71eaa12ec06e81c72561000602080171fee0004028942a802f015400b850500223fe40208ff507ea00542578d2b006a010c06e40018002001c77380411fea013400a81b900223fe403081ff2342472401e407b80aa005c28280111ff201047fa83f5000e3b9c00a84af00fa39f404e8ff7087601da01ec07b208600f46e6409d80223fe42578d2b006a037421d878c80fb0fd43cd8e1508e900d68678409006a125403e819f030901f645482510e2d01de00080111ff2005425781b9011e01b4030877a80ab00447fc80411fea0fd400a80071dce3e642ad88170f4220ac1704017800e3b9c0208ff5009a00540088ff9002e3e6408681910ab600c6018813a802f00540dc80071dce34ac00b85d507fa39f403b80ef01ea37347f68055115101de0038ee7002a06e400b85d507fa39f403b8f5500a217842ea8001000e3b9c0208ff5009a00447fc8015095e06e42c7808f1b9a019c1bd91a5031e4724682807b260215c4a158501219d01de00b85e10baa00040038ee700823fd402680111ff2005425781b9011e042c6ea8813031e147c2938ff7219e00d4204818480c303a40778e7d008f01446e64017800e3b9c695801701be071c7aa810b087239f424a804701de03d46e68fed258e015617a819f0f75011e0038ee7021601a400080111ff201047fa83f5002a12bc0dc858f011e204c3bd851f0a4e208c7fb8475219e113c2c8859d09ee1d3c67640178002001c77380411fea01340088ff9002a12bc0dc808f008e01540308077002e373403391a523921e3c03d920f2856)) (q (ReplayFast.packedGroup 6 0xfb407f401b8036007e476801f01be23f207fc67b13b9037e010808b11ce03fc46f854711c60484274859123fe212c421913901bd03fe020808f01164cac42787f901f718ac465409fa6ce18aa00fc01f013d037e2f188f8803f1cec00f93728163022431286271d75007e16b873b0d7e0f0c33188f90b0611fc06f830326fa02c435b801f0601037e0478089011a3a443828ebd1d05027e06f89dd0cf6027c49f40df81be0a8448f40df81be00844ae40df81be24fc33d937f13b9037e06f82cb1369037e045808903321e8c8e0862b131502ae0108bb8814720fc1ce8581015606bc0f7409781c20a2202cc04123da015201cd3a5015200cc02c80390791016601c851b0012162c02c84f30146024c2a380a900661b0c037871719aa0d841ae90471bf21184231904d0d164142049c08501f606aa02cc2f5274a04fc0cd81450012016404b93a5028a04fc0498c4d0ce502a601986c3048e002436190f527fe244417b80a9057203fc6c840a983e61cd476a4059a40a0ae201cc73f242500ce02c8033063a0084054831b0d7200e206ac3d1024100e604b8679012a00e40b5841f1dd5025e04b827280b302a402c80d48153037c05440d580120842054c03306360c7400480a9280213dc01c40a980661ae4957803306360c7406a80388067052c019888110d6008437780090152162c2be8129042a087c2fd85ef0bfa0552054c14b0066151444085fb0bde17f443580210dde0024279851d00c602a49d28129042a055615b8038829700cc2a2886b0dde002427986c32802052c63e821501524e9409440a9898e02a20a5c03301bf13cc0f440338dde008401982f5001213cc361940518fa05140a540338a8a002436185190e2e037c0aa80330e4606b2019c86b137200cc0a44155804221ac36188810a32037c09f81610dde4ddc127837304b6069a06fc00926a900ce44085fb00660a1c43580090d8626e428c844b01be05549aa81610dde00241e6824f1f3a0ae20aac095110217ec4dc886b0896033c0c34033827e00cc44085fb10d605544dc85191f590556151813f0a8a22043388155036603fc6c88c1a83670a8c09f8033110219c4143809510d6008400486c30b120f7c24c83470e7e08ec0d341ad83a20f349ab82b501c2514c2398cbe834f1bbc36184f30012052c0b58f41034e26e20a5d40502d61f244d2814a834f1ae434a84c50dde1fbc09685450a8e163c29c837326ee069c013869e834f1a7c87e82fd0d92343c6fa8a528067146c01940e781ce347438b418b8a3e26cc2cb818a832b122c13683d083270084514418b8b222c920c2c737219905ee8f08a52817336c480e4055808e02e437f817b00aa29520bdc0f714b6011c05c86ff0dc61bf4519802100820edc3499375140a0b746d58a4882cf10dc09040b9817203f402340b9808e1cdc8d88a57045e011c0c5818525da21640bd815f14aa048439b80b90d1a1c2451c90a304d638c421b845702ce293a0c5c17b029a294c2ec84c5030b35dc023417b829a294c07b8a5b0b1e16545238a5082cf011c2a38a4d029a03dc41c85290cf629440548a04829b06140bd40f797ee011a05cc0b914aa011c525865301fa295a05cc64f00ab4ce4023873700a901be0108384808f010c5278a5900de011c03a8a5326be11b40a6937f14a1011e52a8193008e29540b38083008e0be439f811514b629645298401013e2942023ca5502ce01bc4668a490316294c0ed89eb03260e742028a49022a296c52c8043149e354c1d685970686011c52880b909d238a45bc84a5040a03dc0dd41938cf628120c5ca55030b19ec6908a0482cf009452c406f94b201bc0c28a5480df01bc52c4047822a296c8f98a588087010c52a8a59008e01be090865500de295a023c04314aa17bc0b38a4d022a296c52c91f30316294c023937d14a1062e021817a82cf010c04e8a548087008408a8a5b14b206148f98889008219ec5028009008627ac1b38a4d0d8616242a2935514a6076c524404394b2061408a8a5b008219ec50291f3111220e43ef8043149a02bc099c415024102be6868d688087296408a8a5b0bfe19ec50280af0b1a002446682350086294c5288b79098a08bc2508569274904560b38133022a29520c3c5c513b2332407141158cf6281400486e7119a04546a894c4830b195c090413394b20084099888b0082056c5198177804e1bea0adc6cf02ed04ce52c80210082061403a8a33060e1b3c0998a4d0df2359c444820710724dfc4628df714a104ce211813302b5061640181670dce23346648153020a29220b3c55502ce05ee03a8a5482ef1f844458d7b09fe1bda0b3ca590aaa009433d85431409049e2a3836c8243048453a85ef004242442d282190082059c51b82e9024d059e010812114ea4244103804102ce359c53c4167824229d40afc6690e6e047a090c9db02be29741bf80410bfe04d453d817714f2059c09791f31496222477187f3040e04820bbc15f05ae29720afc02113b6057c2ff813514f60a3c525804111b6235c1d288d923c2344c48787dd04fe0af40d980f5217a467c53b831727b1057e0af8a790042010410683b71411057e0b3815f014217fc09a8a7b23e6224c4038a4b02eb47ec9ce8d1082cf1bcc2ff8b7482bf17fc09a8a7b004201047718a4a82b7108c40d415985b2) (q (ReplayFast.packedGroup 6 0x6c535873f006e1b0c2c490f3116d00de2ab801b14d601d45558b11116d006e02a801b153a00840208037011a01c44fe809d00c22a1a046c03701171cc4335811e806f2aac01b8ab1011634b445b408b811a008402080550612006c54e89fd02e2022c16e91ea811b0e84804833881171cc41e991e50d3d00de02a801b153a008402083d3074a00dc4fe8171121e49bc1aa83bf0d3e16fc2dc8a92806f01541d28aab0042010419488b68037006c5588115006e2aac045842301f1022e010804100362ac4543808b2076131c549408b806e2aac01085bf01b2006c1018ab0806f006c55880370cf6285c6ae846e806f006c55880dd098e154200dc0470e32006c50b803700e238e201bc01b142e0f4c33d8aab00ea1a7a00dc021008203441e981470d3d003e08d832c801b006c047888902ee006c006809f001e258404788890d9e1bdc327898d100200dc1eb83a10e62509408f88f91ae2261201bc64f05ba05ca007c08f1112006c006808d01161b3c89586f705ba193c0078173006d003e046800d011642cc3fa87e1003644ac04788890d9e1fa480380b3001e02f40528d711afa4a3a052c08d0036003404590b30fea056c04788890d9e1bdc327912b05ba05cc4f0408b811e222400d86fb00422514046808b12a2081c84780a4813f006c9c3808f811e027a052c01b004a25ba04fc0210fe60034045808d128e4e04193838f12be25141d09008811f1fcc07d40898de6011a00fc6550269003600d800d003e048c0478900803f007c595801b003e04bc006896f0d9e35fc044408f8ada007a044c6f70035003600f8889017e023c01087f301120b2c04f87f30036003409740898fe602244bd862b1299022639f80890a120f0a044c7a50112029448340898fe61e9404580890c56029a047c88900421fcc00d808f013e04bc39f80e2813f192c4ab408f90921fcc045808f013e037c31580b081c70f7c3f98395001b19ec00640df90921fcc4bd862b013d02fe44480bf0042251c84888490fbe022c0478207064a1a942b1935f08fe25f205fc02111121fcc315804081634cac4be409f8116023c04f40a78332242204fc94d2656254a040c033066100362ff808b01120234493862b124606fc1ba8af5001a13847458f9f28a6066c8ae401f8036007c23e8997004a008423e89970036091447c85a10101007e04f88890042252400d8d67003d027e3f980210101007e37d802712c5006e00f801a810f1fc48fd4081929218ac4bc40378042257a00fc03703b6007c45a401b8036234a01bc8ed016e23f200fc01f1316007c010895d006e24fc686809e806f007c045808d004225744c58951040e083484889dc803f006c00f8087006e0df4045808f01123a8c0408fb2810f00dc043808b011e02241e480a7017e26344b083ab016102fe0438037014e0f2435f808b011e022405f897507463edc756819f03424e3205fc087006e029c1e4808b011e02241d280b19f6e020475640a78116023c4bc899f132a258c1d791d90fee1fe442688a50ac2449c44c89930b1e3c8c4c84037811600dc2c780a71b1602c44bc896323b247e444b40b18042362c05380370b1e022c04680b1128e037c4a240b1826e00dc2c780a71b1602c4465808b011a3c6c4a886d10daa081c10688f90cbe25ba058c08b011a038c49340a7810e240201bc08d006e029c05f808901023a4a053c0bf006e021c044808d010202c407f8e8d0296029a07fc089011a052c1e440b18112023474a408183420202053c71b133e26341d189748103067c9ca40379aee00dc09b87050112122407e88f9272603fa01bc0a7024a35dc09b80890e6e03f447c91b10e0a3d6c34680370f121c5494380810c4a188c74040a7824a022409b8087014e04a404480fd11f24e4c0588ec10e0e3aa2094c7051d1212242eb901a824b12246bb40bf817e04dc382808b011235dc07e866f11f212247358e790c4a39da05fc08b011a1fec7d384891f4a3d3409b85d7139e24da053c08b011a26544eb8a5311ba1b4407e88f8810f26ec0948137017e029c046808b1f56021c33a808b011a17d447c91311f4218b43118f97189e096c7cf4087814e1fec39786bf010e19d42fe858d0e2e02b41c981a30a7204aa053cde50dba1afc04580890e0a19c43a181d122ca17042b580a70b9639ac73c853f1ab61d5473940bf8dba04dc35f80bf13761d0c2359164817f04a40aa8719017e02f4044808d137615bc0b2818d024a147c72b811b000a3a5410b8fde82970df474541298e5e1afc094814b0e8604dc045808f011a3e8c16c8caa82ab1cbc35f814b833e068438b41298e860224047808d1d22211409493aa826f0e743c4412986fa3a8a00fcfcd003d03fe7428ebf0c5a3ada071c92501bf1b5478d401f917619ec03a88f48037007c00d854b11be0dfc06f8ef11169037e05287a70fc220ec02081371171029604580890332010200dc01b127e007c33d807513b9006e00f8395081a26d405287f713160e5400d801f0e82022c044808d0c560e3c1c8895d07420c343628971043a0dd4971800d14e20f9c155829f1cd9029600d891f003e1d04045808f01121ea442681992656257416989c68037037c00f8edb0d5600844ae801b0742161c1cb8741010e0be4849898b013e0294096852f1612038a06fc93f003e) (ReplayFast.packedGroup 6 0x6c0bb88890fe6054c54f80270cf631b459083091a1e3b8c0c882990721027604e8b3e802f005c05280a9045e027c507867b1531027ea0e80d2802f02a408380a5002e00d400d809f016219ec05940a58006005c05480350036054c54f86c9004e0e5401980a5040e1cfc17c87171296125c24784950781005e06b8021006a006c00b8be081af041c05440d3998217bc279858908520a0a04fc035013e006a05cc7190316165c7e08c6281532cac05480350172034c5918c3319fa338c1838121082a337a069c0b9165602a400c809e81732cac05c8019153102e6595803519fa02e41ca873f07bd02e601a8eb08153008401a8be500322cac5f04035816e02a42a3803481532a2c06c8a970e3217242a78597024200842f18383153610dc83181fb05fe19bc5bb401f803e0d0c00c8a66803f00840208003017202ec2c483430152007c1fc91bb00961b3c00c86f7110e1f9ca628893100e22243f980d309b2069c3a640d38042364417a839e8173008405c8889216d02e6073834300322fc459887df0fe625a405c8c788153039c1a1801901a6193c0548b3101ae170a054c0d30c9e039c07d80bb020202a43e84101a62a439494640fba7fa193c1a180191a0206840b986b105ba19d413f912b18ed034e1a180190d9e1bdc44487f301a60fe407d8b2f0c8631da07dc6cf0dee224c40380fb233e1b94a168159284903ee1a183f90d9e006437b88890fe6039c598864318f1034e1a180e7004200645f88ad317da3634069833e81cf1b3c1d580e701f61bdc1e5889b110e224c25b81b90fce201c1eb82c301ea040207dc0e70c9e04f407d822d0686006455485f51db24c5209ec3430032039c010813d05ba2b4c5f692570e7a076c0c9413d827a3b32080c1010d0504f699f880282031ff442a814702b601ac1a640e78686039c1d581210caa0d2444d40e781c2039a07dc3ab1bde1d748ee40e780320eac36786f71136221c85e80e703b6165413e8b2081cf1b3c37b8893100e0eac1e5867d0cfe2c9c1eb81d703a6272c36786f711121f7c0c98dc3023d038632a8120818706e408f400381861afc36180030bba155a001c0030e161a5a061c0c30d7e1b0c26c855681871c4438586bf0d8617942ab4003800649b2037c3af1765000e00186a90cca01bc129909680df000c33286a90e1634f498a90970d22048412a8d0b08c6121469b40038006030c03781010d561c2c1768e2d0d21030e137806e800701bc137806f0202030c38886c10e261c2c35f86c30d8a09ac07d813d00060384073413d86e21c2c2da83e1010a008c28740fb8d521abc0b1406f8d7e006c06186bf05fe03ec17682f50d5604f40b5802700de19d49ea827881f7098c13680fa82d734a412f8d3c827b0bfc06186bf040e03ec93b802704da34bc0358d1506861b0c4d48d4f059a26dc8e685570bba353425b81b901de04aa07dc71104f2342c3468d3b0242118422d8d371a724e4c919849c8187094c17f86bf0d86030c00d80bb079200a469a40e18e221c4c0d440c384a6095c35f8d3d004e006a006c6c902ee221c85e88890fbe009c8f094b51a2200440068209082502be68181ad0a0e02ba05dc153014e030c0d180bb00421cc43f782db0e4a0b5429782d90d5619dc0b5847f0b5a2d6205dc1a319921fbc9fe80bb078a0bd41448b06814f030c09e802502a6068c39887ef27fa068439281d10c9e163c04582db078e4f0c07082d91b22467c33b84c5187611b437b88891122212442e817b01f6176454092e7014d05ee0a9813d03461fbc16d82d926dd04f60cf81a30e621c942c787ef078a33240bb889110ba22243ef80c30042323426284bd0bb204f4103817a833f054c06181a30fde0f14398872527fa33240bb8893100e224442e88891092067c082803c833f32ac260846d0116163c97382030b1e172c053819f0bb106b60138d2483573324394836e834f4c3c56b8223200d068e36e86e70aa5023e7b2808f05223a5a0a9c6f327fa054c177855480c3374c030418b831626cc1a28b1c83431cc434987270b761c920bdc17b145105ae24186968157349c3ab84b707560c1c40387e50eba0f5c6bd910101ea06e40b5407397f201ca01ec03d0342155a01ec3b7004200f41038bb916ca08349c58c94807b02ac64a866903421cdc01e40ab8156009464c867b076e2d92055c0ab1b163262055c17711121f7c62291e10155068669080751b31067e262833a8297052c4e4400d801a0c120cdc00d1995066600687aa831b00340e24187801a45ea08bc00d022d05c600681e682d70034a374165801a24b20adc00d28b105560068812829700343a34147801a1e0a062c00d018904de006877a826b003442f412b801a4692094c00d23dd0496006874a824700348e7411f801a465a08ac00d230103fe2aa80330aad03ee2e086750d564332071cdbb17c5037e53181db152d03760e481cb11e503665fb8a9e81a34bac26c94111f16139c58340bf8cf62d9a05eca9f011604d2059cd6f157d027e04f8ce081632df433d8ce0814f33dc33d8b8c814b1bdc44487df23c22bcc6b78c5c813f35bc590409d8cf62f8204dc5331c4d023e7b28357052e3f3a046c00d036a042c7ef88130f1a1e3c8d987b101360b7c0ef40619bb2388c3168e32806f1b54470401b806e006c04e8aaa8037)))) (q (q (ReplayFast.packedGroup 6 0xca6240398afe0042009c0170cd6005c99c8039002e17bc12480750bde4ce40908695052a004a03ad2cf090a4d7a01cc221196d005e0128016803f000c0f84017802e299c5208039002e00d400f80751aba284a03ac6cf0072008437c888911261fcc40380411ace2b5c07b4039804200e403a8bf10d9e01f46b3885b1112221c449804b0fe61f9c40381a718f101d601c8021145601f44438893217a1f9c03a4039804200e461e8b531752111c5fe4039802e008401c801f15ce2ea461e8bfd0bee44ba01cc003002e00d401c807d110e42f40408c3d1852027c0f88c34813f25a48f140818242020432a8021013e01f4064888711262ecc85e80aa813f31e409c84f8810300d401c8895073a162c01086f71112221c44990bd100e02041eb82dd013e028c5f880c118f1028e893858f0b3a028c008409f97b603046334081802e25a203ac85b1ace012c18386cf06a6201c1de83ab22aa3cf40558ecd220212dc16181b90c5208c407a812b022e368a01ac017014200c605d8031006a0a3c03e8893100e221c3f390bd148223c44b48a670eae37bc76682bf033500d605d807d11121f7c4498807148225a45098d9714cd00c605d8aac802f0dfc01a8031025e054c03e88890fbe005ca238d030a1500c6018812f02a62ab2018c08100ea00440978031006a44bc44487df0fe602946bd8545013e1674063409f9712027c63340a5825e2902040c12f148204840978035006201d4008808102a601f4448885d110e1f9c85e888910921b3c1838353014e2ab42ca875f0149029e3ef8d7b0fe633fc5ca809f14a502962ca8f9323522de41da83b321ba13240c380c5105645f48dc85610abe13bc238408182a604bc03e88890fbe47b442d812f17f901f689793b680eb04bc0a98aad00ea221c89740758de6011c5208afd155901be0018cc4806300c40a9812f162200d41bf8aad154201bc00883950596054c097944712e644bc44487df1072142ca07807d002101be6428b788063054c0978aad162204bc0188aa080b7000c76d403586fe04bc17f873f175204848f28a2905fe1cfc0a98bf10a222fb432a80350802004201ac06f075100c600183970e7e0be420094750021005e001839702ad004e13087948023004c531801112b2005a009c03100260044010815f17c100c60018011002e0614009867b00422cfa009c01101b200c4507801100260d0402a8035041a236416e84d90cde4a4a01ac0350021004e008807500262a6451e85ef00b619b47ca4031802e0044018858b0d1100c600880171f9a00c402d8013147901d60018011002e19ec0c28a0e80b70c1c1d58a9714fe016c3f48801113e3d2488083d70eae36e415f859902ca407c085891c80b70eac00b87df0fe635ec89082070262016c1eb829d141e0e746b9805480b707740ea830710061ffc40287eb217a21747a491011a4e36e486e82cd02a900c606c80108027362c008c0750026004454f808b006230c40bb8893100e1ba46648081194e27140824031802201d400b8a9f014e357404080bf0062004405e80750d96195437b8893100e004c00b8a9f014e357433d893302262d3a018c01700222a7c03a80a71aba00c402d867b172100c6009801700222a7c03a80a71aba022c010808117c2329c6188b8f19f605dca12888911260e843ef87f3100e0f5c7b88c6c8027004454f808b27fa00c405280130fae33ea052c031002e004454f8075014e357401080bd0cae016c07191bb17c500c60088075068602f432a80250027005c0088a9f00ea029c04086cf1aba14140458021031e2f846538b8f18da0c248dd83a30282451c10591d5021600c2008c075002e1c640098071015e47cc00880e119f5004603a80130102004400b871900e230c4636830d194e0eac8cf827f122e0e2a009c011004a01d2008c07502ee224c4038887217a223c43388890fe6009c1a186c90102005c0c780a501662d9c4988b5d23f60044a5a81b9058603d425b80b1026e15e43cc801303ea05e47b040b380ea05dc00b871900e219ec057c8890fbe0204653802118da2f848f083090139029600b80a50153000c2c5839d26c603fa052c0a5004201d40bb888910721f7c00b8baf015e3172052c0a900420292058c3a51e0e0e3c3518313062205e43cf917d10aa048c062868300da18d2054c01700ea05dc44487df1a1a47b2052c075004e020400b82b1177902060528a990cf6283c0548075025e008400b808103d902a603a812f004e00840a98a9f12aa25fc33d8ee31266081c15940a580ea005c0a98070813f0a648d34075802e01d438c809f00e233f204fc003002e1634a5c8c6f00ea32a41d280170cf62e4c194802117c901d654f80171a5a2a7c5c9808b1c4900d60af8a98802f005c01a80b70035005e03a8019002e05dc050867b112600d453189f5141e05341468543153d0276449880711121fcc8fd939d1e0d01d601a8075153100d64fa80df002f005c04f80a9006a02745c6867b19ee270c179409f810602a204ec00324ba005c4e180a9066e0eec1dc8c811235005e001809d072a005c2ea80a9006a006c0bb88890fbe054c54f8021013e169c05c93550b12274a04fc09d015200d400d8153153e12e4120409d81ae005c01a801b02a62a7c0548021013a027c5c38241074222fa04fc0a9006a) (ReplayFast.packedGroup 6 0x2c548800d155e2a8c323800d0686484c5ff91e3113e1f7c5168d7d142902066c5815f1482002c6c58a4280fb29040058a4280eb152c003407180b241ba037c5530e72154c278870880c710c4090405f886a048202dc4590241016622d812080871184090403588ca0482019c45d024100be22f8120805b1154090402b88c60482008c5730021009e23f8010804b1604008401d8afa004200dc4fb0021005e8cc851d0a9d004e3378006801b2fdc003c0070035002e3298120800f009400985f3000e0074005800d19ad004e009800d80420034003801d19360092009c013002e004c00680070042180401380210026003484e831b03fa018c0a890290dde01f2013c02509da40a2009c66b259e009430a80130cd6108410c8f89283a180c0579028801b004c3798d2101fd001e00980070dde40a4012858b014a001c35980130dda1bbc374800d0c82004c358867308fe11e426b400d8e1e1364a1d858f04860044038800b0242004c0bb88871082003401386a119ea44e46804007804a00cc289802500261bcc0548025002600cc212841f005600b4301807d0bce00d40c080110086016400386771b221fbc23c85aa800f00340128425002600ac20f802d00be00d4301807d008605240c0813f0b161bcc02c800702fa00bc4dc8554805f025c2e74007804a04fc20f84250026162c81481f91372058424e84c1000e173a006c071004a004c0bb88870b16002c2a280a5004e00bc63c800d19e9010e0128425005a162c02180a50e7a1f048f24043804a004c212841f0c061bcc0214059804a10940168013083e180c379848509b219dc021c70522120baa016c095005a37ca019c0250026162c01984ed09e61bbc0a2813f1f5e00d60158392806740a4090873d09b2268c7d4805121ca06548f2403189ea0042017c071002605dc44390bd003a00840058bc117b62fc44f78bb2804f0094009824502420e743878177110e2104447881d004e00c40198035086e3c4c00884f52806090c1cc802f160e104434b84c508cd00be387802509ea500c1218399160e00bc34b403580260074010800b196602845f64033803a00840058bdb01022e22018c02500260914090800b0e1e05dc4438841111e2074013898718ce31dc789801109ea090c1cc8b070d2e13148568411005f2c4c2ee819d042500760129419005e004401284f5003a00cc009817711121fcc1bc815300421bcc39f82ff08f603e4860935d084a05bc98581cb05ce278c02183a1203a0052017c02f020e004a017c2ff0e7e00cc0a9800b15421004556401d80260de401880250042002c0178095003a0244984822b12760bfc04740338106004a018c013004a00cc06d4025804a16a4018402580b2002c53388f101762ab452a83a5004a002c01a4059a61a00c402d800b00ea2a0a012c0270d9200c4147836b04821d6425b81b9004900c6009817711121f7c018820700b247840444031a122002c541809d00b2002c018807500de4c3204ec07501e60272050c17711121f7c8f08893100e009c0ba409d801602ec02c81771126201c44487df14262ab452a8b1523c20a748fd4081801632842238c6680eb002c01094471a06016605d80210029012e25f8010808f2c4c008402581ea02e2005c00b1a42009400586f301fd002e050800b0e7e04bc0bb888900ea19ec041802106f20bfc36488870fe61f7c379804700b228448f0804b08021c149b7801080eb19ec00581531431012e0258343000205b499b929f02de04341d081711e1217ac860901109de0042026c571002100661f18010801b1b341bb400b80420134005867b013a013400580810032029c1cf858900ea19ec0598ab9120a003456140b3809a002c33d81db140d029e026800b0cf62d5c0ed8ab68103013400c8177111220e43ef800b0cf602d40408ab70af62cd2040c04d0032002c33d8177111202ec05a87df01022b0c7e08b448103013400c800b0cf602d4040809d966e076c5594081809a00640bb88890fbe19ec18491e106ce027455c404da7fa013433d802501022db43988cc928be0a241e2836e8103009433d804d02ee224c40381131431013637980470042020433d8025004e029c5148b37054a013400840a78cf600940bb80a70fbe0c248f0809d140d02060128177110e42f405387df031e175439e84d90166015433d80bd0d92020418491e1041e027412286410b062dac2c7871d0d221a5c12b813b04de06f480740bd804a02cc33d805509b208bc090930302ee223c4338887004e0d0c05388390fbe250c5a291e123da083c104824517361b2c2f49011022202f42a28b8b064610dc2758635059a052a05ec1210bfe09d45c28e5d0021029e2ff888902ee005a040c67b004a05dc44390bd0b0e1cf426c808107362cd459b8b45245252d2005c00b00420e7c053400b803202f4010800a817b19ec5608b6914a600640bb88890fe61f7c2c4802114520e7c6e78075172d02e6161811e801719ec0bb888910721f7c3798a29001615ec56040b5807a02ec59d892b170a003405a40b38dd24bac0d54087810e24d2045c6dd0cde161406840718de6022c038400380061502058c003063d00ae001802a815f000c11440ab80060a12053c003046d029600193628147000c866409f80063bb2040c0031e2101f600186bc80eb)) (q (ReplayFast.packedGroup 6 0xac8434091a0f2382401a907c8113016c0198e2a809f012433d80c114060124060804f0092003c0608d21014628fc02480c103b627a2036c23305861c7a035c5e900f2082410780f50112083418386d5012201ac03683530fda219c3048634812303d40618078811306e418386d5096e1664693889f11421f7c43e87eb22423d2408b87b107b901e62f483ab060e1b547308757069e416c84c8209041a083c44f8233036a03d43ef9121022e466a024c0bd009101c684480351c1d01260578048804b009404f404981a202dc2a780210082025403880b7002601245478a4100be2a842cb80908093004c0108041012a01c438c8049016e01e403e800b00ae02d40484079802602540388049016e01e45518a8d02ce02ea03cc0950e3201e404a90710112165c2c5809f169501e69d8807920ca02e48284071801a034c05380711529034e069851f02ce2ab400580bb801e004c05d40d3801a012455740d180e2029a048c30707563984a438369069d02260449071011f024404740c98b22167455340078922001a05cc0b9044902fe07e8006815b02e432340a9817205fa053d133000d027e3448006813b0edc00340979472001a049c0b912d100a605c8028812302e4889408f817243f2046c789000d022e05c815c8113440c003407b8e02001a038c6e1000d01be05c8a60807b02e401e406381720f2202fc0b914cd017605c8a6480af02e4534405381722d22027c0b91469011605c8b9e807702e460640058172281a000c001009e3c0402f8f39000a09641328eef1dc207ac02b4005809e3c046c280f100ce014c02f8045012e3ce404a802b0a7a14d478e8ecb1e6e0ffc92d81c31b4a00ec02e8ee1000a3cec14d82c311c9017e074800680a7001c00080530e0e3ce2029c05f000e018c79380531b0a00ac2a78f1d0152187479b89bb0165018e327842d00be025a029c00700a600041388739009e1a6202fc00104b23bbc1328ee103d6013c78082711e72015e028800501220a6c9488f3a80a7001c05c808b009e3c04000837d1b0a019c07887071e72025c0158f1d1dae187498e86211e6e2fa479d818d1e29013e00082531dde097c770826d1e72013c3b0880f12ce3cea027c04f000209ac6c2825f242a3b82027c00104d603bc6c24045808a14f404b4045812e0004022824d1ddd011679c8d8500563c741ff8f0127fa08b413b8221044e042400380b9057e3ce46c2802b1e3a0ffc765851f00020df468481651e2a128c1e487d10895006e05f89f08023001c1be8f53079e0042007c737000d000600380b90002006c39c808b0a92013c022943b27624184029800f1b0e01c40328f31044a4132007c0070002006c02287392876014c0c785d5001e3c34010866d085e4c9490393a51ede185c0da8fd907fa0e2475280511c01014e00380010036013c39c804528764ec406a8051137d013e00385490cce01ba022c00700361524000800f1e1a0084477807b0c824ec4830401b9c7a0006003800f1e1a02542a58049011e4184000804701aa006c0288ea5032e01148c781a501ba1102000c0070172012404790610a960254000818f08d2059c323400180023804077800f1e1a00fc282804f1f6a04343c2404f812a003c28280011c0203bc786803f1eb2029c7b74045817211a40b389fa8003001c0278049011e4184036854b012a003c786805104d209bc752825d1fb240cc02281270002043c0b481eb0f861dc47b7806302160492027c0070092023c830854b012a003c786910300e2006c028805700ca2dbc75280e5182e40cc022819720da006425980b51eb2059c0468f6e809323bc003401b81660272007c049001e025428d90e510ad003e003805f20de0124010814f1a86003c36f87090e72153c298801b20ae00ac70081c1015a050a00dc32d06b60474027400f800e017c837804900424ec49c98053089a033c37091990e123804386802b0036415c0078088811f001c04a90e50a964ec46eb8d5920d9017e003802101261bfc38180490cce4ec49c9906d0e4a017c04a854b1ab1017e77c814e80a7113c22580951a850126010906100da014c049905701aa0144064919904d209bc752825d1ede03947ec808f2066012400081b5057e1f0c02f920c81270cb404f835a80a7001c05c8021220641bc038802d00a6466482b851b065a053c08d858d01261c3c6c38029078e413204fc0070dfe184404f40c98232450404a8bdd01964662054c09519a602a2063d395000d02fe05b80b9017e2a0205bc0b7000d03162a4800681830df400340bf83b600f205ecd8b000d02ee00388ef0306419205cd095000d02d65518aaf0b2e2a42059c0b31df62a9a059c59d0b2a2a32057c15f000d02a6872801c814f042c3c240a58da61c842c7859d0031028634380870b1e16740b78018813b062483640278b12025401880270132009c00ec0310039012e2c78595009501c6038803300b63802038c0711c09025e6c28f3900663c9a04ac547000d022604490688023026c008409181da03ac780404d82660c2a00dc01b0099023e752903305363f62044d06d0ab63ed2041ce0f00664202040c00701fa020200ec01d00990206003864f0e6e151c0af800d01020d0c03a802124aa4dd40418a8f155a25a400a8a6715420c1c2cb834f1cc2521c11694808107) (q (ReplayFast.packedGroup 5 0x104183800d19be508427280250496002401c80c68033005433d800d013a286200bc003007a17a400581f7002e001c10684e9004a282a00bc00b10da3b2200ac003008200441838013001a02bc05e8aad00be024c00581f71b92349c38f820705ba227c11687df04ee4484028812d288e06940b7803700a9004605e80af009e2902003c01b0007003405e803b0baa018c04a80130006001c008888d24aa040c04280470046433c01480b3211241ec01690808023000c00b8081012a0ccc28d80070042004c01d85d500c600a402a8015002200748418f171c2201bc51d8a95016606e401f8851010e066401b4017800e000c03d801300c6025401480170032007200bc03b0baa02540598017011d007604190888033008402440178032011c0ce808c800f025401d85d50006062425e80268007001c04a807b002600ec2ea806300061adc35d85130a2a026c01880290056014404f8645015600bc75790891eee3c5c064807e8007004c031800f0006145c01480450055000e001801700521884009803b00c6003c019809100a200d404f8043005e4b3403280cd0196330a00bc07b00260254010803b0baa018c872801d0162033c014801700ca014c059908480a717540598070802f004c04a80170055000e03d80950042014c001844c80a7004c01d806300a600a4019c0330bae42240449080806741fc84380331c19014e009800f008b024434c403b807601d4054403b815e02fc04a803b152201d4010806f14a6309c6798a2913be33c436d80a300ee4f64683806d114a0a34035403b807601d45298063012a00845538a29002601ec0088045025a011c0c480c920f642240169081009312ec0584045a4de47b40b787dd217a0292008c0950a2e144c19980812106011484480c90a4e00447bb4045897a121404c403b80ea064c03a8a53154e017405082dd00261a52005c013004202f405180af0016013c5d4400b814602f4057800f001619f433f86210e32025c348869300920b74176809100b6018480a871b00e60f5c9d1808b100206c43ef807d00ce03bc094813522ce1d84291832b022a26dc7af400b8146029c05e8021008a003c057809d0d2600ec029805900b6002c1068fc90c5a3f92053c621001e012434840a3801e0d0c3108719000e004c34886930092016c80a871b00c601ca024c4bb2726102c22540118022012204fc259009101ee03d8048812309ac024405b84a6012202cc25f009100d613280488003000402c805b006a360202ccd8900b23caa017c091005e00b483f4091a0f2016c83b4043a00a3abc7ee87c3207100ae048802b005e010c708402b9c1a) (ReplayFast.packedGroup 3 0x21015e02fc0028003001a0014554804f001201040038005000239846d481f71e7e06e425b82c301ea01a4290812880030104002820d142a001c00483ab026600040028025003e0f645514009800a2aba001c0031509000605f8001000a02b2000c0bf0026003c00184d9000a03147c5818301220cd40a78000800f02fc02b8005808200441838015000a0134001800d002e2a22002c003002a00440068041000a00f433d8a89000e02dc505800b1b920094540859500f1001600c800b002a010400881330cf617a436c80b7001228340028a111b92012c03c40098006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34141 : (runProg 6 (evenMask 217) (s34141,get4 s34141 0) p34141).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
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
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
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
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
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
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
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
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h16 h28 h30 h46 h54 h64 h76 h84 h93 h100 h102 h108 h117 h119 h120
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u80 := (R u16 Z758 16)
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u44 := (R u108 Z2242 108)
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
  have good : Claims4 f s34141 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3615,(R (R Z7596 u28 28) u119 119),(R u1 Z3 1)⟩,⟨(R u65 Z854 65),(R (R Z4768 u12 12) u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1692 65),(R Z5429 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u54 Z2561 54),(R Z6843 u28 28),(R u54 Z2561 54),(R u54 Z2561 54)⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),Z3840,Z7779,(R (R Z166 u12 12) u20 20)⟩,⟨Z1044,(R (R Z4861 u12 12) u76 76),Z1044,Z1044⟩,⟨(R u117 Z1911 117),(R Z5589 u100 100),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R (R Z2847 u53 53) u56 56),Z6964,(R (R Z2847 u53 53) u56 56),(R (R Z2847 u53 53) u56 56)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4047 u12 12) u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u120 (R u84 Z1227 84) 120),Z4984,(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R u121 Z2126 121),Z5856,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u108 Z3107 108),Z7123,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z632,(R Z4393 u93 93),Z632,Z632⟩,⟨(R u84 Z1435 84),Z5271,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u126 Z2384 126),Z6741,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3388,Z7270,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3661,(R Z7633 u28 28),(R u65 Z22 65)⟩,⟨(R u84 Z903 84),(R (R (R Z4787 u12 12) u76 76) u100 100),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1746,Z5466,Z1746,Z1746⟩,⟨Z2613,Z6866,Z2613,Z2613⟩⟩,⟨⟨(R Z271 u38 38),Z3883,Z7825,(R Z271 u38 38)⟩,⟨Z1104,(R (R Z4883 u12 12) u76 76),Z1104,Z1104⟩,⟨(R (R u102 Z1976 102) u118 118),Z5619,(R (R u102 Z1976 102) u118 118),(R (R u102 Z1976 102) u118 118)⟩,⟨(R u57 Z2945 57),(R Z6994 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4116,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1288,Z5030,Z1288,Z1288⟩,⟨Z2200,Z6142,Z2200,Z2200⟩,⟨(R (R Z3234 u61 61) u64 64),Z7150,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z687,(R Z4477 u100 100),Z687,Z687⟩,⟨Z1553,(R Z5315 u100 100),Z1553,Z1553⟩,⟨Z2417,Z6761,Z2417,Z2417⟩,⟨Z3449,Z7336,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3716,Z7712,(R u1 Z38 1)⟩,⟨(R u84 Z948 84),(R (R Z4807 u12 12) u76 76),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1791,Z5508,Z1791,Z1791⟩,⟨Z2659,(R Z6891 u28 28),Z2659,Z2659⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z3987 u12 12) u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1137 7),Z4930,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2018 71),(R Z5671 u100 100),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7036 u119 119),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z476,Z4248,Z476,Z476⟩,⟨Z1340,Z5201,Z1340,Z1340⟩,⟨Z2233,Z6602,Z2233,Z2233⟩,⟨(R u126 Z3306 126),(R Z7178 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z722 7),Z4619,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1589,Z5346,Z1589,Z1589⟩,⟨Z2441,Z6801,Z2441,Z2441⟩,⟨Z3503,Z7381,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3764,(R Z7749 u28 28),(R u65 Z70 65)⟩,⟨(R u84 Z1008 84),(R (R Z4829 u12 12) u76 76),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1831,(R Z5550 u93 93),Z1831,Z1831⟩,⟨(R u84 Z2696 84),Z6911,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4014 u12 12) u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1203 u20 20),Z4957,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2083,Z5762,Z2083,Z2083⟩,⟨(R u121 Z3047 121),Z7090,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z535,(R Z4315 u93 93),Z535,Z535⟩,⟨Z1378,(R Z5234 u93 93),Z1378,Z1378⟩,⟨(R (R Z2319 u46 46) u61 61),Z6723,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3351,Z7230,Z3351,Z3351⟩⟩,⟨⟨(R u16 (R Z780 u12 12) 16),Z4691,(R u16 (R Z780 u12 12) 16),(R u16 (R Z780 u12 12) 16)⟩,⟨Z1643,Z5391,Z1643,Z1643⟩,⟨(R u108 Z2491 108),Z6821,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3566,Z7547,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3620,Z7607,(R u1 Z7 1)⟩,⟨Z873,(R (R (R Z4772 u12 12) u76 76) u100 100),Z873,Z873⟩,⟨(R u65 Z1700 65),Z5435,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u54 Z2573 54),Z6848,(R u54 Z2573 54),(R u54 Z2573 54)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3859,Z7794,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u117 Z1056 117),(R (R Z4867 u12 12) u76 76),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u102 Z1954 102),(R Z5593 u100 100),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R Z2851 u53 53),(R Z6970 u119 119),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨Z387,(R Z4067 u93 93),Z387,Z387⟩,⟨(R u57 Z1242 57),(R Z4994 u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5986,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3119,(R Z7130 u28 28),Z3119,Z3119⟩⟩,⟨⟨(R Z649 u93 93),(R Z4402 u93 93),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1464,Z5279,Z1464,Z1464⟩,⟨(R u126 (R u102 Z2391 102) 126),Z6746,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3417,Z7276,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3668,Z7671,(R u65 Z26 65)⟩,⟨Z910,(R (R Z4792 u12 12) u76 76),Z910,Z910⟩,⟨Z1758,Z5475,Z1758,Z1758⟩,⟨Z2626,Z6872,Z2626,Z2626⟩⟩,⟨⟨(R u102 Z289 102),Z3923,Z7846,(R u102 Z289 102)⟩,⟨Z1110,(R (R Z4889 u12 12) u76 76),Z1110,Z1110⟩,⟨(R u7 Z1986 7),Z5630,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2949 121),(R (R Z7000 u28 28) u119 119),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4203,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5037,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2209,Z6394,Z2209,Z2209⟩,⟨(R Z3260 u125 125),Z7155,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R Z701 u80 80),Z4558,(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1559,Z5321,Z1559,Z1559⟩,⟨Z2427,(R Z6769 u28 28),Z2427,Z2427⟩,⟨Z3456,Z7341,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3735,(R Z7734 u28 28),(R u1 Z42 1)⟩,⟨Z969,(R (R (R Z4813 u12 12) u76 76) u93 93),Z969,Z969⟩,⟨(R Z1813 u100 100),(R Z5513 u93 93),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2663,Z6895,Z2663,Z2663⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z3994 u12 12) u76 76) u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1145 7),Z4939,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2048,(R Z5681 u100 100),Z2048,Z2048⟩,⟨(R u57 Z3019 57),Z7047,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z486,Z4263,Z486,Z486⟩,⟨Z1360,Z5209,Z1360,Z1360⟩,⟨(R u108 Z2274 108),Z6646,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3320,Z7202,Z3320,Z3320⟩⟩,⟨⟨(R u71 Z745 71),Z4646,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1601 u93 93),(R Z5356 u100 100),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2448,Z6806,Z2448,Z2448⟩,⟨Z3519,Z7499,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3795,(R Z7754 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1012 84),(R (R Z4833 u12 12) u76 76),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R Z1843 u44 44),(R Z5558 u93 93),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u120 Z2703 120),(R Z6916 u119 119),(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),(R (R Z4020 u12 12) u76 76),(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨(R u84 Z1209 84),Z4961,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u57 Z2095 57),Z5769,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3057 121),Z7099,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R Z543 u76 76),Z4334,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1388,Z5240,Z1388,Z1388⟩,⟨Z2330,Z6728,Z2330,Z2330⟩,⟨Z3357,Z7243,Z3357,Z3357⟩⟩,⟨⟨Z811,(R (R Z4736 u12 12) u76 76),Z811,Z811⟩,⟨(R Z1655 u80 80),Z5401,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u57 Z2509 57),Z6827,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3574,(R Z7568 u28 28),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3644,Z7612,(R u1 Z14 1)⟩,⟨(R Z887 u20 20),(R (R Z4777 u12 12) u76 76),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1712,Z5441,Z1712,Z1712⟩,⟨Z2589,Z6854,Z2589,Z2589⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3863,Z7801,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1077,(R (R Z4871 u12 12) u76 76),Z1077,Z1077⟩,⟨(R u102 Z1961 102),Z5609,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u120 (R (R Z2925 u118 118) u119 119) 120),Z6976,(R u120 (R (R Z2925 u118 118) u119 119) 120),(R u120 (R (R Z2925 u118 118) u119 119) 120)⟩⟩,⟨⟨(R u1 Z396 1),Z4086,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u57 Z1253 57),(R Z5001 u100 100),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6010,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z3205 126),(R (R Z7136 u28 28) u119 119),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u16 Z653 16),Z4435,(R u16 Z653 16),(R u16 Z653 16)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5287,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2402,Z6751,Z2402,Z2402⟩,⟨Z3427,Z7290,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3691,(R Z7690 u28 28),(R u65 Z30 65)⟩,⟨Z932,(R (R Z4798 u12 12) u76 76),Z932,Z932⟩,⟨Z1768,Z5482,Z1768,Z1768⟩,⟨Z2634,Z6881,Z2634,Z2634⟩⟩,⟨⟨Z294,(R (R Z3973 u12 12) u76 76),Z294,Z294⟩,⟨(R Z1124 u118 118),(R (R Z4903 u12 12) u76 76),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u7 Z1993 7),Z5637,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2955 121),Z7009,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z450,Z4221,Z450,Z450⟩,⟨Z1325,Z5046,Z1325,Z1325⟩,⟨(R u108 Z2217 108),(R Z6494 u28 28),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u126 (R u120 Z3292 120) 126),Z7160,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨Z705,Z4564,Z705,Z705⟩,⟨Z1568,(R Z5333 u93 93),Z1568,Z1568⟩,⟨Z2431,Z6774,Z2431,Z2431⟩,⟨Z3471,(R Z7355 u28 28),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3750,(R Z7739 u28 28),(R u65 Z62 65)⟩,⟨(R u84 Z1000 84),(R (R (R Z4818 u12 12) u76 76) u93 93),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1817,(R Z5519 u93 93),Z1817,Z1817⟩,⟨Z2668,(R Z6900 u119 119),Z2668,Z2668⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z3998 u12 12) u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1158 71),Z4945,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2055 u56 56),(R Z5691 u100 100),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z3029 57),(R Z7052 u119 119),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z490 u76 76),Z4282,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R Z1364 u28 28),Z5215,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 (R Z2291 u76 76) 108),Z6713,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨Z3324,Z7210,Z3324,Z3324⟩⟩,⟨⟨(R u71 Z751 71),Z4654,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1605 u93 93),Z5375,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2452,Z6810,Z2452,Z2452⟩,⟨Z3525,Z7514,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3822,(R Z7766 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1016 84),(R (R (R Z4841 u12 12) u76 76) u100 100),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R (R Z1894 u38 38) u53 53),(R Z5566 u93 93),(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨(R u117 Z2764 117),Z6923,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4025 u12 12) u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1219 84),(R Z4970 u93 93),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u57 Z2102 57),Z5796,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3069,Z7104,Z3069,Z3069⟩⟩,⟨⟨Z609,Z4363,Z609,Z609⟩,⟨Z1392,(R Z5249 u100 100),Z1392,Z1392⟩,⟨(R Z2342 u125 125),Z6732,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3375,(R Z7254 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4741 u12 12) u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1659,Z5407,Z1659,Z1659⟩,⟨(R u121 Z2541 121),Z6834,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3589,Z7581,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3651,(R Z7617 u119 119),(R u1 Z18 1)⟩,⟨(R u84 Z894 84),(R (R Z4783 u12 12) u76 76),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1735 u38 38),(R Z5447 u100 100),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2607 u118 118),Z6861,(R Z2607 u118 118),(R Z2607 u118 118)⟩⟩,⟨⟨Z247,Z3875,Z7815,Z247⟩,⟨(R u54 Z1083 54),(R (R Z4877 u12 12) u76 76),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R (R u102 Z1971 102) u118 118),Z5615,(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,⟨(R u120 (R Z2930 u118 118) 120),Z6984,(R u120 (R Z2930 u118 118) 120),(R u120 (R Z2930 u118 118) 120)⟩⟩,⟨⟨(R u65 Z415 65),Z4098,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1271 121),Z5021,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 Z2175 108),(R Z6062 u28 28),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3211,Z7145,Z3211,Z3211⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4450,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u126 Z1544 126),Z5305,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2409,Z6756,Z2409,Z2409⟩,⟨Z3443,(R Z7322 u28 28),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3708,Z7703,(R u65 Z34 65)⟩,⟨(R Z942 u20 20),(R (R Z4803 u12 12) u76 76),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1779,Z5493,Z1779,Z1779⟩,⟨Z2643,Z6887,Z2643,Z2643⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z3982 u12 12) u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1128 u118 118),Z4924,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u71 Z2007 71),Z5652,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2962 121),Z7020,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z460,Z4230,Z460,Z460⟩,⟨Z1336,(R Z5196 u100 100),Z1336,Z1336⟩,⟨(R u108 Z2222 108),(R Z6542 u28 28),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u126 Z3302 126),Z7165,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),Z4590,(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1584,Z5342,Z1584,Z1584⟩,⟨Z2437,Z6795,Z2437,Z2437⟩,⟨Z3491,Z7370,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3759,(R Z7745 u28 28),(R u65 Z66 65)⟩,⟨(R u84 Z1004 84),(R (R (R Z4824 u12 12) u76 76) u93 93),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1824,(R (R Z5526 u93 93) u100 100),Z1824,Z1824⟩,⟨(R (R Z2689 u20 20) u56 56),Z6906,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4002 u12 12) u76 76) u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1169 71),Z4951,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u120 (R u102 Z2070 102) 120),(R Z5701 u100 100),(R u120 (R u102 Z2070 102) 120),(R u120 (R u102 Z2070 102) 120)⟩,⟨(R u57 Z3033 57),Z7063,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z514 u12 12),Z4294,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1372,(R (R Z5223 u93 93) u100 100),Z1372,Z1372⟩,⟨Z2295,Z6718,Z2295,Z2295⟩,⟨Z3333,Z7220,Z3333,Z3333⟩⟩,⟨⟨(R u16 Z773 16),Z4674,(R u16 Z773 16),(R u16 Z773 16)⟩,⟨Z1633,Z5383,Z1633,Z1633⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6816,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3548,(R Z7526 u28 28),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3830,Z7771,(R (R Z162 u12 12) u20 20)⟩,⟨(R u84 Z1020 84),(R (R (R Z4847 u12 12) u76 76) u100 100),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u117 (R u102 Z1900 102) 117),(R Z5576 u93 93),(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z6931 u119 119),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4031 u12 12) u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u120 Z1223 120),(R Z4977 u93 93),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u121 Z2119 121),Z5822,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7118 u28 28),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z621,(R Z4371 u93 93),Z621,Z621⟩,⟨(R u84 Z1425 84),(R Z5257 u100 100),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R Z2347 u125 125),Z6737,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3382,Z7265,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4745 u12 12) u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1674 1),(R Z5422 u93 93),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2548 121),(R Z6839 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3596,(R Z7591 u28 28),Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3616,Z7598,(R u1 Z4 1)⟩,⟨(R u65 Z856 65),(R (R Z4769 u12 12) u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1694 65),(R Z5431 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u54 Z2566 54),(R Z6845 u28 28),(R u54 Z2566 54),(R u54 Z2566 54)⟩⟩,⟨⟨(R u84 Z179 84),Z3841,Z7780,(R u84 Z179 84)⟩,⟨(R Z1046 u53 53),(R (R Z4862 u12 12) u76 76),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u117 Z1914 117),(R Z5590 u100 100),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R Z2848 u53 53) u56 56),Z6965,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4048 u12 12) u76 76),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u120 Z1228 120),Z4990,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u121 Z2128 121),Z5958,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u108 Z3114 108),(R Z7127 u119 119),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z638,(R Z4395 u93 93),Z638,Z638⟩,⟨(R u84 Z1438 84),Z5272,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u126 Z2386 126),Z6742,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3390,(R Z7271 u119 119),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3663,Z7635,(R u65 Z23 65)⟩,⟨(R u84 Z904 84),(R (R Z4789 u12 12) u76 76),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u102 Z1755 102),Z5467,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2619,Z6867,Z2619,Z2619⟩⟩,⟨⟨(R u102 Z286 102),Z3885,Z7830,(R u102 Z286 102)⟩,⟨Z1105,(R (R Z4884 u12 12) u76 76),Z1105,Z1105⟩,⟨Z1977,Z5624,Z1977,Z1977⟩,⟨(R u57 Z2946 57),(R Z6995 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4191,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1296,Z5034,Z1296,Z1296⟩,⟨Z2204,Z6202,Z2204,Z2204⟩,⟨Z3247,(R Z7151 u119 119),Z3247,Z3247⟩⟩,⟨⟨Z695,(R Z4486 u100 100),Z695,Z695⟩,⟨Z1554,Z5317,Z1554,Z1554⟩,⟨Z2423,Z6762,Z2423,Z2423⟩,⟨Z3451,Z7337,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3719,Z7713,(R u1 Z39 1)⟩,⟨(R u84 Z950 84),(R (R Z4808 u12 12) u76 76),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1803,(R (R Z5509 u93 93) u100 100),Z1803,Z1803⟩,⟨(R Z2660 u119 119),Z6892,(R Z2660 u119 119),(R Z2660 u119 119)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z3988 u12 12) u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1139 7),Z4936,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2021 71),(R Z5672 u100 100),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7040,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z483,Z4249,Z483,Z483⟩,⟨Z1341,Z5203,Z1341,Z1341⟩,⟨Z2241,Z6630,Z2241,Z2241⟩,⟨Z3317,Z7180,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z723 7),Z4624,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1597,Z5350,Z1597,Z1597⟩,⟨Z2443,Z6803,Z2443,Z2443⟩,⟨Z3505,(R Z7491 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3775,(R Z7751 u28 28),(R u65 Z71 65)⟩,⟨(R u84 Z1009 84),(R (R Z4830 u12 12) u76 76),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1834,(R Z5551 u93 93),Z1834,Z1834⟩,⟨(R u120 Z2697 120),Z6912,(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4015 u12 12) u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1205 u20 20) u56 56),Z4958,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u57 Z2086 57),Z5766,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3048 121),Z7092,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z538,Z4319,Z538,Z538⟩,⟨Z1379,(R Z5235 u100 100),Z1379,Z1379⟩,⟨(R (R Z2320 u46 46) u61 61),Z6724,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3352,Z7231,Z3352,Z3352⟩⟩,⟨⟨(R u16 Z782 16),Z4702,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1650,Z5392,Z1650,Z1650⟩,⟨(R u108 Z2497 108),Z6822,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3569,Z7549,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3633,Z7609,(R u1 Z11 1)⟩,⟨Z881,(R (R Z4774 u12 12) u76 76),Z881,Z881⟩,⟨(R u65 Z1701 65),Z5436,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2576,Z6849,Z2576,Z2576⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3860,Z7797,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u117 Z1062 117),(R (R Z4868 u12 12) u76 76),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u102 Z1955 102),(R Z5596 u100 100),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u120 Z2921 120),(R Z6972 u28 28),(R u120 Z2921 120),(R u120 Z2921 120)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4074 u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1245 57),(R Z4995 u100 100),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z5990 u28 28),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z3200 126),(R Z7131 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z650 u93 93),(R Z4415 u93 93),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5284,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u126 Z2393 126),(R Z6747 u119 119),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3422,Z7278,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3670,(R Z7672 u119 119),(R u65 Z27 65)⟩,⟨Z915,(R (R Z4793 u12 12) u76 76),Z915,Z915⟩,⟨(R Z1762 u100 100),Z5476,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2629,Z6875,Z2629,Z2629⟩⟩,⟨⟨Z290,Z3939,(R Z7852 u119 119),Z290⟩,⟨Z1114,(R (R Z4892 u12 12) u76 76),Z1114,Z1114⟩,⟨(R u7 Z1987 7),Z5632,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2951 121),Z7002,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z436,Z4213,Z436,Z436⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5040,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2210 u44 44),(R Z6410 u28 28),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R (R Z3261 u119 119) u125 125),Z7156,(R (R Z3261 u119 119) u125 125),(R (R Z3261 u119 119) u125 125)⟩⟩,⟨⟨(R Z702 u80 80),Z4561,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1560,Z5326,Z1560,Z1560⟩,⟨Z2428,Z6771,Z2428,Z2428⟩,⟨Z3458,(R Z7342 u119 119),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3737,(R Z7735 u28 28),(R u1 Z43 1)⟩,⟨(R u84 Z997 84),(R (R (R (R Z4814 u12 12) u76 76) u93 93) u100 100),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1814 u100 100),(R Z5514 u93 93),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2664 u119 119),Z6896,(R Z2664 u119 119),(R Z2664 u119 119)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z3995 u12 12) u76 76) u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1146 7),(R Z4940 u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2052 u38 38),(R Z5685 u100 100),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u57 Z3020 57),Z7048,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z487 u76 76),(R Z4266 u100 100),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1361,(R Z5210 u100 100),Z1361,Z1361⟩,⟨(R u108 Z2280 108),(R Z6650 u119 119),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3321,Z7204,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z746 71),Z4649,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1602 u93 93),(R Z5357 u100 100),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2449,Z6807,Z2449,Z2449⟩,⟨Z3521,(R Z7502 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3799,(R (R Z7758 u28 28) u119 119),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1013 84),(R (R Z4836 u12 12) u76 76),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z1844 u44 44),(R Z5559 u93 93),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u120 (R u84 Z2705 84) 120),Z6919,(R u120 (R u84 Z2705 84) 120),(R u120 (R u84 Z2705 84) 120)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4022 u12 12) u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u120 Z1212 120),Z4965,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u57 Z2097 57),Z5772,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z3058 121),Z7100,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z544 u76 76),Z4338,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1389,Z5242,Z1389,Z1389⟩,⟨Z2332,Z6729,Z2332,Z2332⟩,⟨Z3359,(R Z7248 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4737 u12 12) u76 76) u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1656 u80 80),Z5402,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u57 Z2515 57),(R Z6829 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3575,Z7571,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3645,Z7613,(R u1 Z15 1)⟩,⟨(R Z888 u20 20),(R (R Z4778 u12 12) u76 76),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1714,Z5442,Z1714,Z1714⟩,⟨Z2590,Z6856,Z2590,Z2590⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3864,(R Z7802 u119 119),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1079,(R (R Z4874 u12 12) u76 76),Z1079,Z1079⟩,⟨(R u102 Z1963 102),Z5610,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u120 (R (R Z2926 u118 118) u119 119) 120),Z6979,(R u120 (R (R Z2926 u118 118) u119 119) 120),(R u120 (R (R Z2926 u118 118) u119 119) 120)⟩⟩,⟨⟨(R u1 Z398 1),Z4087,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1254 57),Z5014,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u108 Z2164 108),Z6018,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u126 Z3206 126),Z7138,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u16 Z654 16),Z4439,(R u16 Z654 16),(R u16 Z654 16)⟩,⟨(R u126 Z1539 126),Z5290,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2403,Z6752,Z2403,Z2403⟩,⟨Z3428,(R Z7292 u119 119),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3692,(R Z7692 u28 28),(R u65 Z31 65)⟩,⟨Z935,(R (R (R Z4799 u12 12) u76 76) u93 93),Z935,Z935⟩,⟨Z1770,Z5486,Z1770,Z1770⟩,⟨Z2635,(R Z6883 u119 119),Z2635,Z2635⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z3974 u12 12) u76 76),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1125 u118 118),Z4921,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1995 7),Z5638,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2956 121),Z7014,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z457,Z4224,Z457,Z457⟩,⟨Z1326,Z5193,Z1326,Z1326⟩,⟨(R u108 Z2219 108),Z6506,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u126 Z3293 126),Z7161,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),Z4570,(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨Z1571,(R Z5334 u93 93),Z1571,Z1571⟩,⟨Z2433,Z6777,Z2433,Z2433⟩,⟨Z3472,(R Z7356 u28 28),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3754,(R (R Z7740 u28 28) u119 119),(R u65 Z63 65)⟩,⟨(R u84 Z1001 84),(R (R (R Z4819 u12 12) u76 76) u93 93),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1819,(R Z5520 u93 93),Z1819,Z1819⟩,⟨Z2669,Z6903,Z2669,Z2669⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z3999 u12 12) u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1161 71),Z4946,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u102 Z2058 102),(R Z5693 u100 100),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u57 Z3030 57),Z7057,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z491,Z4283,Z491,Z491⟩,⟨(R Z1365 u28 28),Z5216,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),Z6714,(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨Z3325,Z7212,Z3325,Z3325⟩⟩,⟨⟨(R u16 Z761 16),Z4666,(R u16 Z761 16),(R u16 Z761 16)⟩,⟨Z1606,Z5376,Z1606,Z1606⟩,⟨Z2453,Z6811,Z2453,Z2453⟩,⟨Z3545,Z7515,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3823,(R (R Z7767 u28 28) u119 119),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1017 84),(R (R (R Z4842 u12 12) u76 76) u100 100),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R Z1895 u38 38) u53 53),(R Z5567 u93 93),(R (R Z1895 u38 38) u53 53),(R (R Z1895 u38 38) u53 53)⟩,⟨(R (R (R (R u117 Z2766 117) u118 118) u119 119) u125 125),Z6925,(R (R (R (R u117 Z2766 117) u118 118) u119 119) u125 125),(R (R (R (R u117 Z2766 117) u118 118) u119 119) u125 125)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4026 u12 12) u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1220 84),(R Z4971 u93 93),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u121 Z2112 121),Z5801,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3071,Z7105,Z3071,Z3071⟩⟩,⟨⟨Z615,Z4366,Z615,Z615⟩,⟨Z1393,(R Z5250 u100 100),Z1393,Z1393⟩,⟨(R Z2344 u125 125),Z6734,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3376,Z7260,Z3376,Z3376⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4742 u12 12) u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u1 Z1663 1),(R Z5418 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2542 121),Z6836,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3591,(R Z7588 u28 28),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3654,(R Z7626 u119 119),(R u65 Z19 65)⟩,⟨Z899,(R (R Z4784 u12 12) u76 76),Z899,Z899⟩,⟨Z1736,(R Z5448 u100 100),Z1736,Z1736⟩,⟨(R Z2608 u118 118),(R Z6862 u119 119),(R Z2608 u118 118),(R Z2608 u118 118)⟩⟩,⟨⟨Z268,Z3880,(R Z7817 u119 119),Z268⟩,⟨Z1088,(R (R Z4878 u12 12) u76 76),Z1088,Z1088⟩,⟨(R (R u102 Z1973 102) u118 118),Z5616,(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,⟨(R u57 Z2939 57),Z6985,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4102,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1276 121),Z5022,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2177 108),Z6074,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3231,Z7146,Z3231,Z3231⟩⟩,⟨⟨Z683,Z4462,Z683,Z683⟩,⟨(R u126 Z1545 126),Z5306,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2411,Z6757,Z2411,Z2411⟩,⟨Z3445,Z7324,Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z35,Z3710,Z7705,Z35⟩,⟨Z943,(R (R Z4804 u12 12) u76 76),Z943,Z943⟩,⟨Z1787,Z5494,Z1787,Z1787⟩,⟨Z2647,Z6888,Z2647,Z2647⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z3983 u12 12) u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1129,(R Z4925 u100 100),Z1129,Z1129⟩,⟨(R u71 Z2010 71),(R Z5664 u100 100),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2963 121),(R Z7021 u119 119),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z462 u12 12),Z4232,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1337,Z5198,Z1337,Z1337⟩,⟨(R u108 Z2223 108),(R Z6550 u28 28),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u126 Z3303 126),(R Z7166 u119 119),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z716 7),Z4594,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1585,Z5343,Z1585,Z1585⟩,⟨Z2438,(R Z6796 u28 28),Z2438,Z2438⟩,⟨Z3498,Z7372,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3760,(R Z7746 u28 28),(R u65 Z67 65)⟩,⟨(R u84 Z1005 84),(R (R (R Z4825 u12 12) u76 76) u93 93),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1825,(R (R Z5531 u93 93) u100 100),Z1825,Z1825⟩,⟨(R (R Z2691 u20 20) u56 56),(R Z6907 u28 28),(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4003 u12 12) u76 76) u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1172 71),(R Z4952 u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u102 Z2071 102),(R Z5707 u100 100),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u57 Z3034 57),Z7065,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z515 u12 12),Z4306,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1373,(R Z5225 u93 93),Z1373,Z1373⟩,⟨Z2310,Z6719,Z2310,Z2310⟩,⟨Z3337,Z7222,Z3337,Z3337⟩⟩,⟨⟨(R u16 Z774 16),Z4686,(R u16 Z774 16),(R u16 Z774 16)⟩,⟨Z1634,Z5384,Z1634,Z1634⟩,⟨(R u108 Z2481 108),(R Z6817 u119 119),(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3550,(R Z7529 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3833,Z7773,(R Z163 u12 12)⟩,⟨(R u84 Z1021 84),(R (R (R Z4848 u12 12) u76 76) u100 100),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u102 Z1902 102),(R Z5580 u93 93),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u62 (R u54 Z2790 54) 62),(R Z6949 u28 28),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4042 u12 12) u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u120 Z1224 120),(R Z4978 u93 93),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u121 Z2121 121),Z5823,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z7120,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z625,(R Z4383 u93 93),Z625,Z625⟩,⟨Z1427,Z5268,Z1427,Z1427⟩,⟨(R u126 Z2377 126),(R Z6738 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3384,Z7266,Z3384,Z3384⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4746 u12 12) u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1675 1),(R Z5424 u93 93),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6840 u28 28),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3609,(R Z7592 u28 28),Z3609,Z3609⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3618,Z7603,(R u1 Z5 1)⟩,⟨Z859,(R (R (R Z4770 u12 12) u76 76) u93 93),Z859,Z859⟩,⟨(R u65 Z1695 65),Z5433,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u54 Z2567 54),(R Z6846 u28 28),(R u54 Z2567 54),(R u54 Z2567 54)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3854,Z7788,(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1049 u53 53),(R (R Z4863 u12 12) u76 76),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u102 Z1951 102),(R Z5591 u100 100),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R (R Z2849 u53 53) u56 56),Z6968,(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨(R u71 Z370 71),Z4053,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1235,(R Z4992 u100 100),Z1235,Z1235⟩,⟨Z2136,Z5962,Z2136,Z2136⟩,⟨(R u108 Z3116 108),(R Z7128 u28 28),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R Z646 u93 93),(R Z4399 u93 93),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R Z1443 u76 76),Z5276,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u126 (R u102 Z2388 102) 126),Z6743,(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,⟨Z3413,Z7273,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3665,Z7653,(R u65 Z24 65)⟩,⟨(R u84 Z905 84),(R (R Z4790 u12 12) u76 76),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u102 Z1756 102),Z5472,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2620,(R Z6868 u119 119),Z2620,Z2620⟩⟩,⟨⟨Z287,Z3886,(R Z7831 u119 119),Z287⟩,⟨Z1107,(R (R Z4887 u12 12) u76 76),Z1107,Z1107⟩,⟨(R u7 Z1981 7),Z5625,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2947 57),(R Z6996 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4195,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5035,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2206,Z6206,Z2206,Z2206⟩,⟨(R (R Z3258 u119 119) u125 125),Z7152,(R (R Z3258 u119 119) u125 125),(R (R Z3258 u119 119) u125 125)⟩⟩,⟨⟨(R Z699 u80 80),(R Z4492 u100 100),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1557,Z5319,Z1557,Z1557⟩,⟨Z2425,(R Z6763 u119 119),Z2425,Z2425⟩,⟨Z3452,Z7338,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3722,Z7716,(R u1 Z40 1)⟩,⟨(R u84 Z952 84),(R (R Z4811 u12 12) u76 76),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1805,(R Z5511 u93 93),Z1805,Z1805⟩,⟨(R Z2661 u119 119),Z6893,(R Z2661 u119 119),(R Z2661 u119 119)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z3990 u12 12) u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1141 7),Z4937,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2030,(R Z5674 u100 100),Z2030,Z2030⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7043 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z484,Z4255,Z484,Z484⟩,⟨Z1355,Z5207,Z1355,Z1355⟩,⟨(R u108 Z2269 108),Z6634,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3318,Z7181,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z725 7),Z4628,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1598,Z5351,Z1598,Z1598⟩,⟨Z2444,Z6804,Z2444,Z2444⟩,⟨Z3506,Z7493,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z88,Z3776,(R Z7752 u28 28),Z88⟩,⟨(R u84 Z1010 84),(R (R Z4831 u12 12) u76 76),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1837,(R Z5552 u93 93),Z1837,Z1837⟩,⟨(R u120 (R u84 Z2699 84) 120),Z6914,(R u120 (R u84 Z2699 84) 120),(R u120 (R u84 Z2699 84) 120)⟩⟩,⟨⟨Z334,(R (R Z4018 u12 12) u76 76),Z334,Z334⟩,⟨(R Z1206 u56 56),Z4959,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u57 Z2089 57),Z5767,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3055 121),Z7096,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4322 u100 100),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1384,Z5237,Z1384,Z1384⟩,⟨(R Z2321 u61 61),Z6725,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3353,Z7240,Z3353,Z3353⟩⟩,⟨⟨(R u16 (R Z783 u12 12) 16),(R (R Z4734 u12 12) u76 76),(R u16 (R Z783 u12 12) 16),(R u16 (R Z783 u12 12) 16)⟩,⟨(R Z1653 u80 80),Z5395,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R Z2504 u80 80),Z6824,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3570,Z7550,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3635,Z7610,(R u1 Z12 1)⟩,⟨Z882,(R (R Z4775 u12 12) u76 76),Z882,Z882⟩,⟨(R u65 Z1703 65),Z5437,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u54 Z2579 54),Z6851,(R u54 Z2579 54),(R u54 Z2579 54)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3861,Z7798,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1070 u93 93),(R (R Z4869 u12 12) u76 76),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u102 Z1957 102),(R Z5597 u100 100),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u120 Z2923 120),Z6973,(R u120 Z2923 120),(R u120 Z2923 120)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4076 u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1248 57),(R Z4996 u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2160 u44 44) u58 58),Z5998,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R u126 Z3202 126),(R Z7132 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z651 u93 93),(R Z4419 u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5285,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 (R u102 Z2394 102) 126),Z6748,(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨Z3424,Z7284,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3689,(R Z7688 u28 28),(R u65 Z28 65)⟩,⟨Z917,(R (R Z4794 u12 12) u76 76),Z917,Z917⟩,⟨Z1765,Z5480,Z1765,Z1765⟩,⟨Z2632,Z6876,Z2632,Z2632⟩⟩,⟨⟨(R u102 Z291 102),Z3947,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1116,(R (R Z4893 u12 12) u76 76),Z1116,Z1116⟩,⟨(R u7 Z1990 7),Z5633,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2952 121),Z7003,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z440,Z4214,Z440,Z440⟩,⟨Z1317,Z5041,Z1317,Z1317⟩,⟨(R Z2212 u44 44),Z6422,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R Z3263 u119 119) u125 125),(R Z7157 u119 119),(R (R Z3263 u119 119) u125 125),(R (R Z3263 u119 119) u125 125)⟩⟩,⟨⟨Z703,Z4562,Z703,Z703⟩,⟨Z1562,(R Z5327 u93 93),Z1562,Z1562⟩,⟨Z2429,Z6772,Z2429,Z2429⟩,⟨Z3469,Z7345,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3739,(R Z7736 u28 28),(R u1 Z44 1)⟩,⟨(R u84 Z998 84),(R (R (R Z4816 u12 12) u76 76) u93 93),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1815 u100 100),(R Z5515 u93 93),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2665 u119 119),Z6898,(R Z2665 u119 119),(R Z2665 u119 119)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z3996 u12 12) u76 76) u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1148 7),Z4943,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2053 u38 38) u56 56),(R Z5686 u100 100),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u57 Z3021 57),Z7050,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z488 u76 76),Z4275,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1362 u28 28),Z5212,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u108 (R Z2289 u100 100) 108),Z6702,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨Z3322,Z7207,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z748 71),Z4650,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1603 u93 93),(R Z5362 u100 100),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2450,(R Z6808 u28 28),Z2450,Z2450⟩,⟨Z3522,Z7505,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3818,(R Z7760 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1014 84),(R (R Z4837 u12 12) u76 76),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1871,(R Z5560 u93 93),Z1871,Z1871⟩,⟨(R u84 Z2707 84),Z6920,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4023 u12 12) u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u120 (R u84 Z1215 84) 120),(R Z4966 u93 93),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R u57 Z2099 57),Z5773,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z3059 121),Z7101,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z545,Z4341,Z545,Z545⟩,⟨Z1390,Z5246,Z1390,Z1390⟩,⟨Z2334,(R Z6730 u119 119),Z2334,Z2334⟩,⟨Z3372,(R Z7250 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4738 u12 12) u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1657 u80 80),Z5403,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u121 Z2535 121),Z6831,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3577,(R Z7578 u28 28),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3647,Z7615,(R u1 Z16 1)⟩,⟨(R u84 Z891 84),(R (R Z4779 u12 12) u76 76),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1726,(R Z5444 u100 100),Z1726,Z1726⟩,⟨Z2596,Z6858,Z2596,Z2596⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3866,Z7809,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u54 Z1080 54),(R (R Z4875 u12 12) u76 76),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u102 Z1965 102),Z5611,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u120 (R (R Z2927 u118 118) u119 119) 120),(R Z6981 u119 119),(R u120 (R (R Z2927 u118 118) u119 119) 120),(R u120 (R (R Z2927 u118 118) u119 119) 120)⟩⟩,⟨⟨(R u1 Z401 1),Z4090,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u121 Z1265 121),Z5019,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u108 Z2166 108),Z6022,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u126 Z3209 126),Z7140,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z657,Z4443,Z657,Z657⟩,⟨(R u126 Z1541 126),Z5292,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2404,Z6753,Z2404,Z2404⟩,⟨Z3430,Z7313,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3696,(R Z7695 u28 28),(R u65 Z32 65)⟩,⟨(R Z938 u20 20),(R (R Z4800 u12 12) u76 76),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1771,Z5488,Z1771,Z1771⟩,⟨Z2637,Z6884,Z2637,Z2637⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z3975 u12 12) u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1126 u118 118),Z4922,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u7 Z1996 7),Z5642,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2957 121),Z7016,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z458,Z4226,Z458,Z458⟩,⟨Z1328,(R Z5194 u93 93),Z1328,Z1328⟩,⟨(R u108 Z2220 108),(R Z6534 u28 28),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u126 Z3294 126),(R Z7162 u119 119),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u16 (R u7 Z710 7) 16),Z4583,(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨Z1572,(R Z5339 u93 93),Z1572,Z1572⟩,⟨Z2434,Z6793,Z2434,Z2434⟩,⟨Z3475,(R Z7357 u28 28),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3756,(R Z7741 u28 28),(R u65 Z64 65)⟩,⟨(R u84 Z1002 84),(R (R (R Z4820 u12 12) u76 76) u93 93),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1821,(R (R Z5524 u93 93) u100 100),Z1821,Z1821⟩,⟨Z2674,Z6904,Z2674,Z2674⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4000 u12 12) u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1163 71),Z4947,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u120 (R u102 Z2059 102) 120),(R Z5696 u100 100),(R u120 (R u102 Z2059 102) 120),(R u120 (R u102 Z2059 102) 120)⟩,⟨(R u57 Z3031 57),Z7059,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z492 u76 76),Z4284,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R Z1366 u28 28),Z5221,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),Z6715,(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨Z3326,(R Z7217 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u16 Z768 16),Z4670,(R u16 Z768 16),(R u16 Z768 16)⟩,⟨(R u16 Z1614 16),Z5381,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2454,Z6813,Z2454,Z2454⟩,⟨Z3546,(R Z7522 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3824,(R (R Z7768 u28 28) u119 119),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1018 84),(R (R (R Z4843 u12 12) u76 76) u100 100),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1897 u53 53),(R Z5571 u93 93),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R (R (R (R u117 Z2767 117) u118 118) u119 119) u125 125),Z6926,(R (R (R (R u117 Z2767 117) u118 118) u119 119) u125 125),(R (R (R (R u117 Z2767 117) u118 118) u119 119) u125 125)⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),(R (R Z4027 u12 12) u76 76),(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨(R u120 (R u84 Z1221 84) 120),(R Z4972 u93 93),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R u121 Z2115 121),Z5806,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z7106 u119 119),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z618,Z4367,Z618,Z618⟩,⟨Z1421,(R Z5251 u100 100),Z1421,Z1421⟩,⟨(R Z2345 u125 125),Z6735,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3378,Z7262,Z3378,Z3378⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z4743 u12 12) u76 76),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u1 Z1666 1),(R (R Z5419 u93 93) u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6837,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3593,(R Z7589 u28 28),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3656,Z7630,(R u65 Z20 65)⟩,⟨(R u84 Z901 84),(R (R (R Z4785 u12 12) u76 76) u93 93),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1738 u38 38),(R Z5453 u100 100),(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨(R Z2611 u118 118),Z6863,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R Z269 u38 38),Z3881,Z7821,(R Z269 u38 38)⟩,⟨(R u54 Z1089 54),(R (R Z4881 u12 12) u76 76),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R (R u102 Z1974 102) u118 118),Z5617,(R (R u102 Z1974 102) u118 118),(R (R u102 Z1974 102) u118 118)⟩,⟨(R u57 Z2940 57),(R Z6992 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4114,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1277 121),Z5028,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2187,(R Z6130 u28 28),Z2187,Z2187⟩,⟨(R (R Z3232 u61 61) u64 64),Z7147,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z684,Z4464,Z684,Z684⟩,⟨(R u126 Z1546 126),(R Z5313 u93 93),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2413,Z6758,Z2413,Z2413⟩,⟨Z3446,Z7325,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3713,Z7707,(R u1 Z36 1)⟩,⟨(R u84 Z945 84),(R (R Z4805 u12 12) u76 76),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1788,Z5498,Z1788,Z1788⟩,⟨Z2649,Z6889,Z2649,Z2649⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z3985 u12 12) u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1132 7),Z4927,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2012 71),(R Z5665 u100 100),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7026 u119 119),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z472,Z4246,Z472,Z472⟩,⟨Z1338,Z5199,Z1338,Z1338⟩,⟨(R u108 Z2224 108),(R Z6562 u28 28),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u126 (R u120 Z3304 120) 126),Z7170,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u7 Z719 7),Z4598,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1586,Z5344,Z1586,Z1586⟩,⟨Z2439,Z6798,Z2439,Z2439⟩,⟨Z3500,Z7377,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3762,(R (R Z7747 u28 28) u119 119),(R u65 Z68 65)⟩,⟨(R u84 Z1006 84),(R (R (R Z4826 u12 12) u76 76) u100 100),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1828,(R Z5543 u93 93),Z1828,Z1828⟩,⟨(R u120 Z2693 120),Z6909,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4010 u12 12) u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1182,Z4953,Z1182,Z1182⟩,⟨(R u120 (R u102 Z2072 102) 120),Z5753,(R u120 (R u102 Z2072 102) 120),(R u120 (R u102 Z2072 102) 120)⟩,⟨(R u121 Z3045 121),(R Z7085 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R Z518 u12 12),Z4307,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1375,(R Z5227 u93 93),Z1375,Z1375⟩,⟨(R (R Z2316 u46 46) u61 61),Z6720,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3339,Z7224,Z3339,Z3339⟩⟩,⟨⟨(R u16 Z778 16),Z4687,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1637,Z5389,Z1637,Z1637⟩,⟨(R u108 Z2485 108),Z6818,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3563,Z7537,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3835,Z7774,(R Z164 u20 20)⟩,⟨(R u84 Z1022 84),(R (R Z4859 u12 12) u76 76),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u117 (R u102 Z1903 102) 117),(R Z5586 u93 93),(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨Z2842,(R Z6961 u28 28),Z2842,Z2842⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4043 u12 12) u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1225 84),(R Z4979 u100 100),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u121 Z2123 121),Z5826,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u108 Z3103 108),Z7121,(R u108 Z3103 108),(R u108 Z3103 108)⟩⟩,⟨⟨Z626,(R Z4391 u93 93),Z626,Z626⟩,⟨(R u84 Z1429 84),Z5269,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u126 Z2380 126),Z6739,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3385,Z7267,Z3385,Z3385⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4749 u12 12) u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u1 Z1678 1),(R Z5425 u93 93),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6841 u28 28),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3613,(R Z7594 u28 28),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3619,Z7605,(R u1 Z6 1)⟩,⟨Z864,(R (R Z4771 u12 12) u76 76),Z864,Z864⟩,⟨(R u65 Z1698 65),Z5434,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u54 Z2572 54),(R (R Z6847 u28 28) u119 119),(R u54 Z2572 54),(R u54 Z2572 54)⟩⟩,⟨⟨Z194,Z3858,Z7789,Z194⟩,⟨(R u117 Z1053 117),(R (R Z4866 u12 12) u76 76),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u102 Z1952 102),(R Z5592 u100 100),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R Z2850 u56 56),Z6969,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R Z386 u80 80),Z4059,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u57 Z1239 57),(R Z4993 u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2145,Z5978,Z2145,Z2145⟩,⟨(R u108 Z3117 108),(R Z7129 u28 28),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z647,(R Z4400 u93 93),Z647,Z647⟩,⟨Z1461,Z5277,Z1461,Z1461⟩,⟨(R u126 Z2390 126),Z6745,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3415,Z7275,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3666,Z7660,(R u65 Z25 65)⟩,⟨(R u84 Z906 84),(R (R Z4791 u12 12) u76 76),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u102 Z1757 102),Z5474,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2623,Z6869,Z2623,Z2623⟩⟩,⟨⟨(R u102 Z288 102),(R (R Z3895 u12 12) u76 76),(R Z7832 u119 119),(R u102 Z288 102)⟩,⟨Z1108,(R (R Z4888 u12 12) u76 76),Z1108,Z1108⟩,⟨(R u7 Z1984 7),Z5626,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6999 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4199 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5036,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2207,Z6266,Z2207,Z2207⟩,⟨(R (R Z3259 u119 119) u125 125),Z7153,(R (R Z3259 u119 119) u125 125),(R (R Z3259 u119 119) u125 125)⟩⟩,⟨⟨(R Z700 u80 80),(R Z4506 u100 100),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1558,Z5320,Z1558,Z1558⟩,⟨Z2426,Z6766,Z2426,Z2426⟩,⟨Z3454,Z7340,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3733,(R Z7733 u28 28),(R u1 Z41 1)⟩,⟨Z958,(R (R Z4812 u12 12) u76 76),Z958,Z958⟩,⟨Z1808,(R Z5512 u93 93),Z1808,Z1808⟩,⟨(R Z2662 u119 119),Z6894,(R Z2662 u119 119),(R Z2662 u119 119)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z3992 u12 12) u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1143 7),(R Z4938 u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2035,(R Z5680 u100 100),Z2035,Z2035⟩,⟨Z3018,Z7046,Z3018,Z3018⟩⟩,⟨⟨Z485,(R Z4259 u93 93),Z485,Z485⟩,⟨Z1358,(R Z5208 u93 93),Z1358,Z1358⟩,⟨(R u108 Z2271 108),Z6642,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3319,Z7183,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z742 71),Z4643,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1600 u93 93),(R Z5355 u100 100),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2446,(R Z6805 u119 119),Z2446,Z2446⟩,⟨Z3517,Z7494,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3789,(R (R Z7753 u28 28) u119 119),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1011 84),(R (R Z4832 u12 12) u76 76),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R Z1839 u44 44),(R Z5553 u93 93),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u84 Z2701 84),Z6915,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4019 u12 12) u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1207 u20 20) u56 56),Z4960,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u57 Z2093 57),Z5768,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z3056 121),(R Z7097 u28 28),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R Z541 u76 76),Z4330,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1385,Z5239,Z1385,Z1385⟩,⟨Z2325,Z6726,Z2325,Z2325⟩,⟨Z3355,Z7241,Z3355,Z3355⟩⟩,⟨⟨(R u16 (R Z784 u12 12) 16),(R (R Z4735 u12 12) u76 76),(R u16 (R Z784 u12 12) 16),(R u16 (R Z784 u12 12) 16)⟩,⟨Z1654,Z5396,Z1654,Z1654⟩,⟨Z2507,Z6826,Z2507,Z2507⟩,⟨Z3572,Z7558,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3642,(R Z7611 u119 119),(R u1 Z13 1)⟩,⟨Z884,(R (R Z4776 u12 12) u76 76),Z884,Z884⟩,⟨(R u65 Z1704 65),Z5438,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2584 u58 58),Z6853,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3862,Z7800,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1076,(R (R Z4870 u12 12) u76 76),Z1076,Z1076⟩,⟨(R u102 Z1959 102),Z5608,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u120 Z2924 120),Z6975,(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨(R u1 Z395 1),Z4082,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u57 Z1250 57),(R Z5000 u100 100),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6002,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 Z3203 126),(R Z7135 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z652,(R Z4422 u100 100),Z652,Z652⟩,⟨(R (R Z1471 u30 30) u61 61),Z5286,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2401,Z6750,Z2401,Z2401⟩,⟨Z3425,Z7285,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3690,(R Z7689 u28 28),(R u65 Z29 65)⟩,⟨Z928,(R (R Z4797 u12 12) u76 76),Z928,Z928⟩,⟨Z1767,Z5481,Z1767,Z1767⟩,⟨Z2633,(R Z6877 u119 119),Z2633,Z2633⟩⟩,⟨⟨(R u102 Z293 102),Z3955,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1119,(R (R Z4897 u12 12) u76 76),Z1119,Z1119⟩,⟨(R u7 Z1992 7),Z5636,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2953 121),Z7007,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z446,Z4218,Z446,Z446⟩,⟨Z1320,Z5042,Z1320,Z1320⟩,⟨(R u108 Z2216 108),Z6442,(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨(R u126 Z3291 126),Z7158,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R Z704 u80 80),Z4563,(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1566,(R Z5332 u93 93),Z1566,Z1566⟩,⟨Z2430,Z6773,Z2430,Z2430⟩,⟨Z3470,Z7346,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3741,(R Z7738 u28 28),(R u1 Z45 1)⟩,⟨(R u84 Z999 84),(R (R (R Z4817 u12 12) u76 76) u93 93),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1816 u100 100),(R Z5516 u93 93),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2666,Z6899,Z2666,Z2666⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z3997 u12 12) u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1149 7),Z4944,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2054 u38 38) u56 56),(R Z5687 u100 100),(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨(R u57 Z3022 57),Z7051,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z489 u76 76),Z4278,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R Z1363 u28 28),Z5214,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),(R Z6710 u119 119),(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨Z3323,Z7208,Z3323,Z3323⟩⟩,⟨⟨(R u71 Z749 71),Z4651,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1604,Z5374,Z1604,Z1604⟩,⟨Z2451,Z6809,Z2451,Z2451⟩,⟨Z3524,(R Z7512 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3821,(R Z7761 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1015 84),(R (R (R Z4839 u12 12) u76 76) u100 100),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R Z1893 u38 38),(R Z5564 u93 93),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u120 (R u84 Z2710 84) 120),(R Z6922 u28 28),(R u120 (R u84 Z2710 84) 120),(R u120 (R u84 Z2710 84) 120)⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),(R (R Z4024 u12 12) u76 76),(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨(R u120 Z1217 120),(R (R Z4967 u93 93) u100 100),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u57 Z2100 57),Z5778,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z3060 121),Z7102,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z599,Z4347,Z599,Z599⟩,⟨Z1391,(R Z5248 u100 100),Z1391,Z1391⟩,⟨Z2336,Z6731,Z2336,Z2336⟩,⟨Z3373,(R Z7252 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4739 u12 12) u76 76) u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1658 u80 80),Z5406,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6832,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3579,Z7580,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3649,Z7616,(R u1 Z17 1)⟩,⟨(R u84 Z892 84),(R (R Z4782 u12 12) u76 76),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1734 u38 38),(R Z5446 u100 100),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2602,Z6860,Z2602,Z2602⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3868,Z7810,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1082,(R (R Z4876 u12 12) u76 76),Z1082,Z1082⟩,⟨(R u102 Z1968 102),Z5612,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u120 (R (R Z2928 u118 118) u119 119) 120),(R Z6982 u28 28),(R u120 (R (R Z2928 u118 118) u119 119) 120),(R u120 (R (R Z2928 u118 118) u119 119) 120)⟩⟩,⟨⟨(R u1 Z402 1),Z4094,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u121 Z1270 121),Z5020,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 Z2173 108),Z6030,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),Z7143,(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨(R u16 Z663 16),Z4447,(R u16 Z663 16),(R u16 Z663 16)⟩,⟨(R u126 Z1542 126),Z5297,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2407,(R Z6754 u28 28),Z2407,Z2407⟩,⟨Z3441,Z7320,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3707,(R (R Z7696 u28 28) u119 119),(R u65 Z33 65)⟩,⟨(R Z940 u20 20),(R (R (R Z4801 u12 12) u76 76) u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1773,Z5489,Z1773,Z1773⟩,⟨Z2642,Z6885,Z2642,Z2642⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z3976 u12 12) u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1127 u118 118),(R Z4923 u93 93),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u7 Z1997 7),Z5646,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2961 121),Z7019,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z459,Z4227,Z459,Z459⟩,⟨Z1331,Z5195,Z1331,Z1331⟩,⟨(R u108 Z2221 108),(R Z6538 u28 28),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨(R u126 (R u120 Z3301 120) 126),Z7164,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u16 (R u7 Z713 7) 16),Z4586,(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨Z1579,(R Z5340 u100 100),Z1579,Z1579⟩,⟨Z2435,Z6794,Z2435,Z2435⟩,⟨Z3489,Z7364,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3757,(R Z7743 u28 28),(R u65 Z65 65)⟩,⟨(R u84 Z1003 84),(R (R (R Z4821 u12 12) u76 76) u93 93),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1822,(R (R Z5525 u93 93) u100 100),Z1822,Z1822⟩,⟨Z2680,Z6905,Z2680,Z2680⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4001 u12 12) u76 76) u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1167 71),Z4950,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u120 Z2064 120),(R Z5697 u100 100),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u57 Z3032 57),Z7061,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z512,Z4291,Z512,Z512⟩,⟨Z1369,(R Z5222 u93 93),Z1369,Z1369⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),Z6717,(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨Z3328,Z7219,Z3328,Z3328⟩⟩,⟨⟨(R u16 Z772 16),Z4671,(R u16 Z772 16),(R u16 Z772 16)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5382,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u16 Z2463 16),Z6815,(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3547,(R Z7524 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z141,Z3825,Z7769,Z141⟩,⟨(R u84 Z1019 84),(R (R (R Z4844 u12 12) u76 76) u100 100),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u102 Z1899 102),(R Z5572 u93 93),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R (R (R (R u117 Z2769 117) u118 118) u119 119) u125 125),Z6930,(R (R (R (R u117 Z2769 117) u118 118) u119 119) u125 125),(R (R (R (R u117 Z2769 117) u118 118) u119 119) u125 125)⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),(R (R Z4030 u12 12) u76 76),(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨Z1222,(R Z4973 u93 93),Z1222,Z1222⟩,⟨(R u121 Z2117 121),Z5817,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7110,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z620,(R Z4369 u93 93),Z620,Z620⟩,⟨(R u84 Z1422 84),(R Z5256 u100 100),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2346 u125 125),Z6736,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3380,Z7263,Z3380,Z3380⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4744 u12 12) u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1672 1),(R Z5421 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2547 121),(R Z6838 u119 119),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3595,(R Z7590 u28 28),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3658,(R Z7631 u119 119),(R u65 Z21 65)⟩,⟨(R u84 Z902 84),(R (R Z4786 u12 12) u76 76),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u102 Z1743 102),Z5465,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R Z2612 u118 118),Z6864,(R Z2612 u118 118),(R Z2612 u118 118)⟩⟩,⟨⟨(R Z270 u38 38),Z3882,Z7824,(R Z270 u38 38)⟩,⟨Z1103,(R (R Z4882 u12 12) u76 76),Z1103,Z1103⟩,⟨(R (R u102 Z1975 102) u118 118),Z5618,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u57 Z2941 57),(R Z6993 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4115,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1282 u93 93),Z5029,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2189,Z6138,Z2189,Z2189⟩,⟨(R (R Z3233 u61 61) u64 64),Z7149,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z686,Z4467,Z686,Z686⟩,⟨(R Z1547 u93 93),Z5314,(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2415,Z6759,Z2415,Z2415⟩,⟨Z3447,(R Z7333 u28 28),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3715,Z7709,(R u1 Z37 1)⟩,⟨(R u84 Z947 84),(R (R Z4806 u12 12) u76 76),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1790,Z5502,Z1790,Z1790⟩,⟨Z2655,Z6890,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z3986 u12 12) u76 76),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1135 7),Z4929,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2016 71),(R Z5666 u100 100),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7035 u119 119),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z473,Z4247,Z473,Z473⟩,⟨Z1339,Z5200,Z1339,Z1339⟩,⟨Z2226,(R (R Z6566 u28 28) u119 119),Z2226,Z2226⟩,⟨(R u126 (R u120 Z3305 120) 126),(R Z7172 u119 119),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u7 Z720 7),Z4614,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1588,Z5345,Z1588,Z1588⟩,⟨Z2440,Z6799,Z2440,Z2440⟩,⟨Z3501,Z7378,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3763,(R Z7748 u28 28),(R u65 Z69 65)⟩,⟨(R u84 Z1007 84),(R (R Z4828 u12 12) u76 76),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1830,(R Z5544 u93 93),Z1830,Z1830⟩,⟨Z2694,Z6910,Z2694,Z2694⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4011 u12 12) u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1184,(R Z4954 u100 100),Z1184,Z1184⟩,⟨(R u120 Z2076 120),Z5761,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u121 Z3046 121),Z7088,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z519,Z4311,Z519,Z519⟩,⟨Z1376,(R Z5228 u93 93),Z1376,Z1376⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6721 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3341,Z7225,Z3341,Z3341⟩⟩,⟨⟨(R u16 (R Z779 u12 12) 16),Z4688,(R u16 (R Z779 u12 12) 16),(R u16 (R Z779 u12 12) 16)⟩,⟨Z1641,Z5390,Z1641,Z1641⟩,⟨(R u108 Z2486 108),(R Z6819 u28 28),(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3564,Z7541,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3837,Z7777,(R (R Z165 u12 12) u20 20)⟩,⟨Z1023,(R (R Z4860 u12 12) u76 76),Z1023,Z1023⟩,⟨(R u117 (R u102 Z1905 102) 117),(R Z5588 u100 100),(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨Z2843,Z6963,Z2843,Z2843⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4046 u12 12) u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u120 (R u84 Z1226 84) 120),Z4983,(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R u121 Z2125 121),Z5842,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u108 Z3105 108),Z7122,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z629,(R Z4392 u93 93),Z629,Z629⟩,⟨(R u84 Z1431 84),Z5270,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u126 (R u102 Z2382 102) 126),Z6740,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3386,Z7269,Z3386,Z3386⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4750 u12 12) u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1689 65),(R Z5426 u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2560,(R Z6842 u28 28),Z2560,Z2560⟩,⟨Z3614,(R Z7595 u28 28),Z3614,Z3614⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34141 ok34141)
