import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s39991 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3539315) (lf 8781505939988143390732) (lf 155653)) (node (lf 12148056227) (lf 1116976278928293912) (lf 12148056227) (lf 12148056227)) (node (lf 98531217821735768226848774) (lf 8855473083357955145782) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 69826572574827) (lf 1130496974353940492) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10268844169) (lf 864791188308672519) (lf 765702102512386084) (lf 10268844169)) (node (lf 97318390292621) (lf 1278078) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449862223) (lf 15033958464) (lf 7449862223) (lf 7449862223)) (node (lf 8121147479) (lf 1130496975964553252) (lf 8121147479) (lf 8121147479))) (node (node (lf 1543675923) (lf 126458468065382) (lf 13154058308) (lf 1543675923)) (node (lf 8855301943827497320592) (lf 117659287601196) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 5973401673) (lf 1080973870188331080) (lf 5973401673) (lf 5973401673)) (node (lf 3227913) (lf 1103512762401538096) (lf 3227913) (lf 3227913))) (node (node (lf 10268876937) (lf 819738703521300504) (lf 10268876937) (lf 10268876937)) (node (lf 69823350956087) (lf 9150548929844295155764) (lf 69823350956087) (lf 69823350956087)) (node (lf 130307497435301) (lf 1117021365079048298) (lf 130307497435301) (lf 130307497435301)) (node (lf 3440955) (lf 82472499068936) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1335431) (lf 3473791) (lf 90169885884436) (lf 1335431)) (node (lf 56628540203047) (lf 1080962877085319220) (lf 56628540203047) (lf 56628540203047)) (node (lf 1646665) (lf 1080969471201902650) (lf 1646665) (lf 1646665)) (node (lf 1080995317913796814) (lf 1103473178103300116) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 95118293082253) (lf 117653516009483) (lf 8781415882289246978086) (lf 95118293082253)) (node (lf 1433647) (lf 136354475507832) (lf 1433647) (lf 1433647)) (node (lf 12396716465226540187664) (lf 119859653361728) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 206716307161176) (lf 1130496976098770982) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1220629) (lf 1080989264223535204) (lf 7305793463174249873470) (lf 1220629)) (node (lf 29140480991253) (lf 8486529189186280128556) (lf 29140480991253) (lf 29140480991253)) (node (lf 1126021967331868826) (lf 15302656100) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3178773) (lf 16846274670) (lf 3178773) (lf 3178773))) (node (node (lf 12684861589) (lf 8633941001194523066392) (lf 12684861589) (lf 12684861589)) (node (lf 21475369022) (lf 123157516599350) (lf 21475369022) (lf 21475369022)) (node (lf 131407143526599) (lf 8634112179761805312100) (lf 131407143526599) (lf 131407143526599)) (node (lf 3227975) (lf 107761266884616) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4630618117) (lf 1080947480969019403) (lf 891794095985967124) (lf 4630618117)) (node (lf 11879637129) (lf 105563585773626) (lf 11879637129) (lf 11879637129)) (node (lf 14027399367) (lf 16643981370) (lf 14027399367) (lf 14027399367)) (node (lf 16175177937) (lf 1130496975025029142) (lf 16175177937) (lf 16175177937))) (node (node (lf 385055) (lf 13422362635) (lf 7674737338654227218470) (lf 385055)) (node (lf 12819226795) (lf 819749694074175532) (lf 12819226795) (lf 12819226795)) (node (lf 14430134467) (lf 1116998269160849472) (lf 14430134467) (lf 14430134467)) (node (lf 1153058959936815292) (lf 1130534359494672422) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 1237015) (lf 119857237655576) (lf 1237015) (lf 1237015)) (node (lf 11437512784544503578662) (lf 8855256909476329340980) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123160269340878) (lf 136355146301546) (lf 123160269340878) (lf 123160269340878)) (node (lf 3178789) (lf 134703328460868) (lf 3178789) (lf 3178789))) (node (node (lf 15101075609) (lf 128653061865496) (lf 15101075609) (lf 15101075609)) (node (lf 13624713411) (lf 9150449851752004452406) (lf 13624713411) (lf 13624713411)) (node (lf 1974473) (lf 1117024657439916144) (lf 1974473) (lf 1974473)) (node (lf 3490133) (lf 1071931485487562760) (lf 3490133) (lf 3490133)))) (node (node (node (lf 319495) (lf 136349911933048) (lf 882787996242837526) (lf 319495)) (node (lf 129204227498147) (lf 1080969474155085888) (lf 129204227498147) (lf 129204227498147)) (node (lf 129207314768067) (lf 1080989262411497530) (lf 129207314768067) (lf 129207314768067)) (node (lf 2023651) (lf 1130496975293464602) (lf 2023651) (lf 2023651))) (node (node (lf 3288473613) (lf 15301640203) (lf 114361021104176) (lf 3288473613)) (node (lf 11216124835161333678096) (lf 1053936877918699564) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 52232775720983) (lf 123159933681736) (lf 52232775720983) (lf 52232775720983)) (node (lf 3219847) (lf 1130534359763107882) (lf 3219847) (lf 3219847))) (node (node (lf 963853893275631750) (lf 7084360455804573614104) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 32439015923739) (lf 8855301945472603127860) (lf 32439015923739) (lf 32439015923739)) (node (lf 15772475619) (lf 1035945570495938646) (lf 15772475619) (lf 15772475619)) (node (lf 3440941) (lf 1103503968053215306) (lf 3440941) (lf 3440941))) (node (node (lf 15235063971) (lf 1080987066072694808) (lf 15235063971) (lf 15235063971)) (node (lf 125907571875973) (lf 8412679167994082541622) (lf 125907571875973) (lf 125907571875973)) (node (lf 131407411962027) (lf 1130507969201946632) (lf 131407411962027) (lf 131407411962027)) (node (lf 3457383) (lf 8191102043237306908684) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 286731) (lf 3424633) (lf 8191246158425383026700) (lf 286731)) (node (lf 12148121765) (lf 864785696924631084) (lf 12148121765) (lf 12148121765)) (node (lf 118211393167559) (lf 1053942376819408950) (lf 118211393167559) (lf 118211393167559)) (node (lf 69826438324327) (lf 16845471756) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1138699) (lf 12214919222) (lf 108862657576996) (lf 1138699)) (node (lf 130303739125925) (lf 1035945572509204566) (lf 130303739125925) (lf 130303739125925)) (node (lf 16040730831) (lf 131954281152576) (lf 16040730831) (lf 16040730831)) (node (lf 8523800631) (lf 1130507971080994852) (lf 8523800631) (lf 8523800631))) (node (node (lf 3422773267) (lf 131956026204272) (lf 13288276038) (lf 3422773267)) (node (lf 3557187619) (lf 128654404042796) (lf 3557187619) (lf 3557187619)) (node (lf 48934106505241) (lf 126458199326806) (lf 48934106505241) (lf 48934106505241)) (node (lf 3178765) (lf 16443277380) (lf 3178765) (lf 3178765))) (node (node (lf 1270031589404983306) (lf 119856968450072) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 69823216705591) (lf 8855464075059188760628) (lf 69823216705591) (lf 69823216705591)) (node (lf 61029808365607) (lf 1053967672163516516) (lf 61029808365607) (lf 61029808365607)) (node (lf 3244351) (lf 91268592222216) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1597579) (lf 819738704125280280) (lf 93468420816916) (lf 1597579)) (node (lf 10847144912193109417990) (lf 864791194482769974) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 48933703852103) (lf 119860189790266) (lf 48933703852103) (lf 48933703852103)) (node (lf 1080995317645164718) (lf 1130500273425743892) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 774698310208405636) (lf 126452897726522) (lf 108862791794726) (lf 774698310208405636)) (node (lf 7449485359) (lf 1080990364876013670) (lf 7449485359) (lf 7449485359)) (node (lf 132506252353737) (lf 1117015865776078912) (lf 132506252353737) (lf 132506252353737)) (node (lf 140754200477940) (lf 16845684774) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 86321931657363) (lf 126452293746699) (lf 7674737351848366751806) (lf 86321931657363)) (node (lf 103915996995749) (lf 8634112148975479734316) (lf 103915996995749) (lf 103915996995749)) (node (lf 1826911) (lf 16644833400) (lf 1826911) (lf 1826911)) (node (lf 3162391) (lf 1130512370872401982) (lf 3162391) (lf 3162391))) (node (node (lf 4228112411) (lf 109961363914776) (lf 4228112411) (lf 4228112411)) (node (lf 12953575601) (lf 1080963973643714614) (lf 12953575601) (lf 12953575601)) (node (lf 16175128805) (lf 9150639028225121796196) (lf 16175128805) (lf 16175128805)) (node (lf 3408201) (lf 122054918258696) (lf 3408201) (lf 3408201)))) (node (node (node (lf 10000343173) (lf 83572212875288) (lf 8191048005539336503318) (lf 10000343173)) (node (lf 1450149) (lf 14631010362) (lf 1450149) (lf 1450149)) (node (lf 114912455598217) (lf 117656200593466) (lf 114912455598217) (lf 114912455598217)) (node (lf 141303419117745) (lf 16845553686) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1187979) (lf 1026930675532202056) (lf 104465013653546) (lf 1187979)) (node (lf 16040583343) (lf 7896026213243641315372) (lf 16040583343) (lf 16040583343)) (node (lf 729171) (lf 125357748158536) (lf 729171) (lf 729171)) (node (lf 1720444884563509310) (lf 1130507971483648042) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 47830836387863) (lf 1080949682677350424) (lf 47830836387863) (lf 47830836387863)) (node (lf 105015642841239) (lf 12080070708) (lf 105015642841239) (lf 105015642841239)) (node (lf 17248821457) (lf 16644030584) (lf 17248821457) (lf 17248821457)) (node (lf 3162407) (lf 1130534361507938372) (lf 3162407) (lf 3162407))) (node (node (lf 123158188490904) (lf 1008923974476415000) (lf 123158188490904) (lf 123158188490904)) (node (lf 14161600707) (lf 8855337975369133785142) (lf 14161600707) (lf 14161600707)) (node (lf 61030076604459) (lf 1130485978969063432) (lf 61030076604459) (lf 61030076604459)) (node (lf 3277151) (lf 7305586270103599759372) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1368199) (lf 10470121598) (lf 93468823470106) (lf 1368199)) (node (lf 1053937981860438154) (lf 963880281889751112) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1053962173196812426) (lf 1080990361923141690) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 2056403) (lf 1130507970409906202) (lf 2056403) (lf 2056403))) (node (node (lf 5436219409) (lf 16644104312) (lf 8781505959779352690736) (lf 5436219409)) (node (lf 132503030849709) (lf 105564659515436) (lf 132503030849709) (lf 132503030849709)) (node (lf 103367511405016791359471638) (lf 119860190232648) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3293443) (lf 1130507971886301232) (lf 3293443) (lf 3293443))) (node (node (lf 1253401) (lf 8486313005409049673752) (lf 1253401) (lf 1253401)) (node (lf 1414162721943142426) (lf 8486403092794760036404) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15772442787) (lf 1080981566769725526) (lf 15772442787) (lf 15772442787)) (node (lf 3244337) (lf 138002668650576) (lf 3244337) (lf 3244337))) (node (node (lf 8338730055520019054755) (lf 8634103130781108699160) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1026930679425286276) (lf 963870384271835190) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9224444023324234301610) (lf 1130514566271811592) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3457387) (lf 765688908372852748) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 548899) (lf 3539321) (lf 8781559983183671934988) (lf 548899)) (node (lf 15369412773) (lf 1080958479038808108) (lf 15369412773) (lf 15369412773)) (node (lf 127007486173379) (lf 900825483422728250) (lf 127007486173379) (lf 127007486173379)) (node (lf 69826438291535) (lf 1130514566540247052) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 614411) (lf 123157517262902) (lf 130852890460196) (lf 614411)) (node (lf 103915460010125) (lf 117658214187094) (lf 103915460010125) (lf 103915460010125)) (node (lf 14966972615) (lf 8486466149786613104704) (lf 14966972615) (lf 14966972615)) (node (lf 16712130791) (lf 1103492970386636836) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013707411) (lf 125359359058020) (lf 13556711498) (lf 12013707411)) (node (lf 3691405331) (lf 1035947772606201900) (lf 3691405331) (lf 3691405331)) (node (lf 8120901657) (lf 14362329174) (lf 8120901657) (lf 8120901657)) (node (lf 3293453) (lf 16845979722) (lf 3293453) (lf 3293453))) (node (node (lf 85772310036618) (lf 83571339903000) (lf 85772310036618) (lf 85772310036618)) (node (lf 106115691372719) (lf 1035926878798266420) (lf 106115691372719) (lf 106115691372719)) (node (lf 13208400242012121219142) (lf 1080990369439416422) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3375425) (lf 747672310840082440) (lf 3375425) (lf 3375425)))) (node (node (node (lf 7158066364012550996100) (lf 10201653272) (lf 107762072190996) (lf 7158066364012550996100)) (node (lf 12282355879) (lf 119858982518838) (lf 12282355879) (lf 12282355879)) (node (lf 44535120437257) (lf 109959619084346) (lf 44535120437257) (lf 44535120437257)) (node (lf 202317723713616) (lf 1130512368053829652) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 139271) (lf 12886007872) (lf 122056931524646) (lf 139271)) (node (lf 4228243495) (lf 1117024659453182064) (lf 4228243495) (lf 4228243495)) (node (lf 1008921229322158224) (lf 8855464081656258527296) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2056429) (lf 1103490771497566246) (lf 2056429) (lf 2056429))) (node (node (lf 99516071190661) (lf 136348771008632) (lf 1071961172301512766) (lf 99516071190661)) (node (lf 1098981675319574692) (lf 1053936879261270060) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 12913288357382309134366) (lf 131956697071716) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3293463) (lf 138001460691006) (lf 3293463) (lf 3293463))) (node (node (lf 6375858207) (lf 8855337958876459368472) (lf 6375858207) (lf 6375858207)) (node (lf 1153027620231151792) (lf 105565330604086) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 16175128777) (lf 8855491124144743727206) (lf 16175128777) (lf 16175128777)) (node (lf 3244363) (lf 7674701293364533772296) (lf 3244363) (lf 3244363)))) (node (node (node (lf 11074117765) (lf 10469457927) (lf 108861718052886) (lf 11074117765)) (node (lf 1400875) (lf 131951865233466) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 131956025983034) (lf 1663051) (lf 1663051)) (node (lf 811091) (lf 1130514567211335702) (lf 811091) (lf 811091))) (node (node (lf 1433739) (lf 1080973870792310856) (lf 122057199960106) (lf 1433739)) (node (lf 62126769446959) (lf 819749698637578284) (lf 62126769446959) (lf 62126769446959)) (node (lf 679957) (lf 136352864600136) (lf 679957) (lf 679957)) (node (lf 17249018049) (lf 1130512369530224682) (lf 17249018049) (lf 17249018049))) (node (node (lf 84023517546404981246148614) (lf 774702702684110872) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 855784546461073558) (lf 7379562419573154644020) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 7181475939) (lf 1053965472469172310) (lf 7181475939) (lf 7181475939)) (node (lf 3309863) (lf 134703462678598) (lf 3309863) (lf 3309863))) (node (node (lf 2617548835) (lf 8855401009271242670104) (lf 2617548835) (lf 2617548835)) (node (lf 8338874188302428700867) (lf 14631223350) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1630363545428901930) (lf 1103473177297993736) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3391845) (lf 7231817308207136849932) (lf 3391845) (lf 3391845)))) (node (node (node (lf 79791760533807327459983364) (lf 1116987274916986924) (lf 104463939911706) (lf 79791760533807327459983364)) (node (lf 26941055131685) (lf 14362574934) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436465223) (lf 131949851967546) (lf 5436465223) (lf 5436465223)) (node (lf 1728691) (lf 1130517866014703642) (lf 1728691) (lf 1728691))) (node (node (lf 14026940557) (lf 1026938369496236043) (lf 107764890763326) (lf 14026940557)) (node (lf 11879686289) (lf 8855301941074556616748) (lf 11879686289) (lf 11879686289)) (node (lf 122609976533143) (lf 123158725115976) (lf 122609976533143) (lf 122609976533143)) (node (lf 3416479) (lf 1130512369932877872) (lf 3416479) (lf 3416479))) (node (node (lf 48929945329673) (lf 7084369463003828371480) (lf 48929945329673) (lf 48929945329673)) (node (lf 12685058221) (lf 15033860148) (lf 12685058221) (lf 12685058221)) (node (lf 195719848542244) (lf 136354476015736) (lf 195719848542244) (lf 195719848542244)) (node (lf 3424565) (lf 134706147213400) (lf 3424565) (lf 3424565))) (node (node (lf 29140078338053) (lf 8634112137980363456536) (lf 29140078338053) (lf 29140078338053)) (node (lf 56629748359235) (lf 1080983769551077430) (lf 56629748359235) (lf 56629748359235)) (node (lf 15906726117) (lf 137997836812296) (lf 15906726117) (lf 15906726117)) (node (lf 3408241) (lf 7674638245168773726220) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 1204357) (lf 3359103) (lf 6051225691885624573972) (lf 1204357)) (node (lf 125906229436549) (lf 119858848301108) (lf 125906229436549) (lf 125906229436549)) (node (lf 8486430125394151096454) (lf 123158187737146) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132507192090799) (lf 1130534357749841932) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1663115) (lf 105557411708935) (lf 882795692824231972) (lf 1663115)) (node (lf 8707655931444491223180) (lf 136354072854648) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1712209) (lf 963875881829974080) (lf 1712209) (lf 1712209)) (node (lf 16577781943) (lf 1103503965503078436) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161207443) (lf 126458870718566) (lf 130855843250256) (lf 14161207443)) (node (lf 12282388643) (lf 1026943871886327852) (lf 12282388643) (lf 12282388643)) (node (lf 122610245066907) (lf 15705260138) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244303) (lf 2056280) (lf 3244303) (lf 3244303))) (node (node (lf 10537361557) (lf 981890282084106264) (lf 10537361557) (lf 10537361557)) (node (lf 105565935550638) (lf 900819985864540214) (lf 105565935550638) (lf 105565935550638)) (node (lf 16040911047) (lf 128657893867626) (lf 16040911047) (lf 16040911047)) (node (lf 3522881) (lf 7231916385199915925512) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2483101701) (lf 1026904287253135384) (lf 9932832788) (lf 2483101701)) (node (lf 8486322024707295297670) (lf 1053942378832674870) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12101460473106039095304) (lf 15301640250) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 132507192107217) (lf 1130534358286712852) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 253963) (lf 123158188351552) (lf 8781505954281794551846) (lf 253963)) (node (lf 11879702695) (lf 98967589650476) (lf 11879702695) (lf 11879702695)) (node (lf 1080987069898621072) (lf 1035933475868033088) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 2105533) (lf 134701315194918) (lf 2105533) (lf 2105533))) (node (node (lf 810733705035423890) (lf 85772107989016) (lf 936857580050448454) (lf 810733705035423890)) (node (lf 1098981675319459988) (lf 7379517383576880857140) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 123710025162959) (lf 131956831289446) (lf 123710025162959) (lf 123710025162959)) (node (lf 3195163) (lf 1130534361105285182) (lf 3195163) (lf 3195163))) (node (node (lf 15100780689) (lf 14630977560) (lf 15100780689) (lf 15100780689)) (node (lf 5570601027) (lf 8412580088802280210486) (lf 5570601027) (lf 5570601027)) (node (lf 1974501) (lf 1117019159881777254) (lf 1974501) (lf 1974501)) (node (lf 3244369) (lf 7674728314962298044424) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13221798021) (lf 105563585773579) (lf 122055857782806) (lf 13221798021)) (node (lf 90067113590792198824411146) (lf 119859653607488) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12175328513094792527882) (lf 131956428636218) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2007267) (lf 1130525562327777302) (lf 2007267) (lf 2007267))) (node (node (lf 1695919) (lf 1835015) (lf 936842186887659562) (lf 1695919)) (node (lf 11215908654132681342992) (lf 963864884029112364) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 565269) (lf 8634040106774604464200) (lf 565269) (lf 565269)) (node (lf 1157561459784024256) (lf 138000118513706) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 118207768879251) (lf 8486276976612030644248) (lf 118207768879251) (lf 118207768879251)) (node (lf 1107989974220062870) (lf 1008911881727377460) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 7181459491) (lf 8855464093750886432854) (lf 7181459491) (lf 7181459491)) (node (lf 3244331) (lf 1103512763877933126) (lf 3244331) (lf 3244331))) (node (node (lf 3422871587) (lf 119856969007128) (lf 3422871587) (lf 3422871587)) (node (lf 6778560579) (lf 128655075131446) (lf 6778560579) (lf 6778560579)) (node (lf 131407546245291) (lf 1130500272620437512) (lf 131407546245291) (lf 131407546245291)) (node (lf 3539301) (lf 8781343810401557757964) (lf 3539301) (lf 3539301)))) (node (node (node (lf 9731907717) (lf 1116991672695062580) (lf 8191210137324945391642) (lf 9731907717)) (node (lf 1351106279510458404) (lf 15436316774) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 6375989323) (lf 1008916280579260480) (lf 6375989323) (lf 6375989323)) (node (lf 2007221) (lf 1130534358689366042) (lf 2007221) (lf 2007221))) (node (node (lf 1450129) (lf 1080981565829988363) (lf 12751405118) (lf 1450129)) (node (lf 132503030833297) (lf 1008916279237083180) (lf 132503030833297) (lf 132503030833297)) (node (lf 1108007568553951382) (lf 1035937873914544200) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3547567) (lf 134701986283568) (lf 3547567) (lf 3547567))) (node (node (lf 1261056275853246472) (lf 8486322012608304431128) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 1564735) (lf 131953475846196) (lf 1564735) (lf 1564735)) (node (lf 15369789637) (lf 1053968771272491110) (lf 15369789637) (lf 15369789637)) (node (lf 3424567) (lf 7231754255613330292744) (lf 3424567) (lf 3424567))) (node (node (lf 10773348927599370608674) (lf 8855491081263790243864) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 56630687948871) (lf 1080987068085960758) (lf 56630687948871) (lf 56630687948871)) (node (lf 15906676909) (lf 1130485979237498892) (lf 15906676909) (lf 15906676909)) (node (lf 3539313) (lf 9395961868) (lf 3539313) (lf 3539313)))))) (node (node (node (node (node (lf 286725) (lf 3252619) (lf 882782498684698636) (lf 286725)) (node (lf 15369281699) (lf 810742501396086828) (lf 15369281699) (lf 15369281699)) (node (lf 98531217821735768159698950) (lf 1035927978309894198) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 69826572574823) (lf 1103478675124649996) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 13490069641) (lf 864791188308672523) (lf 792723700276658212) (lf 13490069641)) (node (lf 130304007577771) (lf 119861130002518) (lf 130304007577771) (lf 130304007577771)) (node (lf 14027448523) (lf 125357211287616) (lf 14027448523) (lf 14027448523)) (node (lf 8121147447) (lf 1130500274499485732) (lf 8121147447) (lf 8121147447))) (node (node (lf 1812111379) (lf 128657491050503) (lf 122058944790596) (lf 1812111379)) (node (lf 1466419) (lf 15033794604) (lf 1466419) (lf 1466419)) (node (lf 8120901719) (lf 14631485526) (lf 8120901719) (lf 8120901719)) (node (lf 3260681) (lf 1130534360165761072) (lf 3260681) (lf 3260681))) (node (node (lf 84122707067016) (lf 864774695634288664) (lf 84122707067016) (lf 84122707067016)) (node (lf 69823350956063) (lf 123159933517876) (lf 69823350956063) (lf 69823350956063)) (node (lf 9003074083391570215076) (lf 128657491214442) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3473723) (lf 7010438362724686807048) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1597575) (lf 3539327) (lf 7010501419716539875348) (lf 1597575)) (node (lf 10846928735012479320070) (lf 1116991674104348724) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 44535120453701) (lf 1116998268757737530) (lf 44535120453701) (lf 44535120453701)) (node (lf 1080995317913796782) (lf 1130494775867523092) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 95118293049477) (lf 14630838330) (lf 96768163708966) (lf 95118293049477)) (node (lf 3288719403) (lf 1053967667600113764) (lf 3288719403) (lf 3288719403)) (node (lf 123709085573321) (lf 1026943873228505152) (lf 123709085573321) (lf 123709085573321)) (node (lf 25233924214) (lf 1103478676869480486) (lf 25233924214) (lf 25233924214))) (node (node (lf 3556941843) (lf 1117018061242564708) (lf 7674728344649111994430) (lf 3556941843)) (node (lf 169328347856932) (lf 8855464070661142249516) (lf 169328347856932) (lf 169328347856932)) (node (lf 1126021967331803290) (lf 15436873830) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3195157) (lf 1103489673596534846) (lf 3195157) (lf 3195157))) (node (node (lf 12684861581) (lf 8855301930079440338968) (lf 12684861581) (lf 12684861581)) (node (lf 175926223028272) (lf 1026920777309962294) (lf 175926223028272) (lf 175926223028272)) (node (lf 135805726941383) (lf 8855473108646722584676) (lf 135805726941383) (lf 135805726941383)) (node (lf 3260743) (lf 108860778528776) (lf 3260743) (lf 3260743)))) (node (node (node (lf 2483200005) (lf 1080947482781679640) (lf 1071938082557329428) (lf 2483200005)) (node (lf 1450151) (lf 109961632350266) (lf 1450151) (lf 1450151)) (node (lf 114912455614601) (lf 1032250) (lf 114912455614601) (lf 114912455614601)) (node (lf 132507057660081) (lf 1103478675795738646) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 647199) (lf 13422911560) (lf 891803991590617126) (lf 647199)) (node (lf 16040452267) (lf 7084369473998944649260) (lf 16040452267) (lf 16040452267)) (node (lf 14430134419) (lf 117661166649416) (lf 14430134419) (lf 14430134419)) (node (lf 69826438225983) (lf 1130500274902138922) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 30238247673875) (lf 1026906487148806168) (lf 30238247673875) (lf 30238247673875)) (node (lf 11437512784544503578646) (lf 819754096684089396) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122610177982670) (lf 15704506474) (lf 122610177982670) (lf 122610177982670)) (node (lf 3195173) (lf 138001863344196) (lf 3195173) (lf 3195173))) (node (node (lf 15101075601) (lf 131951596797976) (lf 15101075601) (lf 15101075601)) (node (lf 14161584323) (lf 864791192469504054) (lf 14161584323) (lf 14161584323)) (node (lf 2040009) (lf 1103458883646619656) (lf 2040009) (lf 2040009)) (node (lf 3359063) (lf 81373255860236) (lf 3359063) (lf 3359063)))) (node (node (node (lf 581639) (lf 136349911965816) (lf 891795195497594902) (lf 581639)) (node (lf 129204361715875) (lf 1116998271174115392) (lf 129204361715875) (lf 129204361715875)) (node (lf 981897982089117834) (lf 1117018059967332410) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2023635) (lf 1130500273828397082) (lf 2023635) (lf 2023635))) (node (node (lf 5435957261) (lf 15435874315) (lf 11811881008) (lf 5435957261)) (node (lf 11216124835161333661712) (lf 1080958476085575724) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 48934106488855) (lf 1053962172994764872) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227907) (lf 16443113520) (lf 3227907) (lf 3227907))) (node (node (lf 7896026202252887867526) (lf 7379508360984463310872) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1414164371814629418) (lf 864790092957876276) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15504007363) (lf 8855491115348650704982) (lf 15504007363) (lf 15504007363)) (node (lf 3457325) (lf 1130525565817438282) (lf 3457325) (lf 3457325))) (node (node (lf 11476983971) (lf 1117015863091724312) (lf 11476983971) (lf 11476983971)) (node (lf 125357748953282) (lf 8486466144289054965814) (lf 125357748953282) (lf 125357748953282)) (node (lf 131407411765419) (lf 1103489669972656136) (lf 131407411765419) (lf 131407411765419)) (node (lf 3359083) (lf 93467883945996) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 548875) (lf 3449251) (lf 7674755338759085572108) (lf 548875)) (node (lf 11611185285) (lf 900814493943660588) (lf 11611185285) (lf 11611185285)) (node (lf 127007486189767) (lf 9150666024534118629430) (lf 127007486189767) (lf 127007486189767)) (node (lf 61030076833871) (lf 1130507969470382092) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 106507) (lf 12214255627) (lf 111061680865316) (lf 106507)) (node (lf 130303739125901) (lf 1053959971018719318) (lf 130303739125901) (lf 130303739125901)) (node (lf 13893198023) (lf 136352327729216) (lf 13893198023) (lf 13893198023)) (node (lf 7986798679) (lf 1103489671851704356) (lf 7986798679) (lf 7986798679))) (node (node (lf 5570256915) (lf 14630838398) (lf 122059079008326) (lf 5570256915)) (node (lf 3557187603) (lf 11543756844) (lf 3557187603) (lf 3557187603)) (node (lf 66526426882073) (lf 128657222615126) (lf 66526426882073) (lf 66526426882073)) (node (lf 3195149) (lf 16443293766) (lf 3195149) (lf 3195149))) (node (node (lf 1270046982769172490) (lf 1026904284635545624) (lf 1270046982769172490) (lf 1270046982769172490)) (node (lf 69823216705583) (lf 1026919679543509044) (lf 69823216705583) (lf 69823216705583)) (node (lf 56631493189671) (lf 1080989269927788644) (lf 56631493189671) (lf 56631493189671)) (node (lf 3277119) (lf 7231871349203642138632) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1335443) (lf 83566776221707) (lf 96766955749396) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 900819991501799478) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535120453641) (lf 123158724673594) (lf 44535120453641) (lf 44535120453641)) (node (lf 1076488969238724782) (lf 16442884116) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 774704907479523466) (lf 136348770959418) (lf 111061815083046) (lf 774704907479523466)) (node (lf 3154468903) (lf 126454307209318) (lf 3154468903) (lf 3154468903)) (node (lf 123709085524113) (lf 123158188245056) (lf 123709085524113) (lf 123709085524113)) (node (lf 2056427) (lf 1130507971215212582) (lf 2056427) (lf 2056427))) (node (node (lf 99516071190675) (lf 1117021359777448042) (lf 891817185730150462) (lf 99516071190675)) (node (lf 103915996995733) (lf 8855473077860397006892) (lf 103915996995733) (lf 103915996995733)) (node (lf 69825364418591) (lf 1835134) (lf 69825364418591) (lf 69825364418591)) (node (lf 3211543) (lf 1130514569895690302) (lf 3211543) (lf 3211543))) (node (node (lf 6375596059) (lf 7896107267041817853976) (lf 6375596059) (lf 6375596059)) (node (lf 17248559295) (lf 1116992771199549494) (lf 17248559295) (lf 17248559295)) (node (lf 15504023753) (lf 1053967665586847844) (lf 15504023753) (lf 15504023753)) (node (lf 3457353) (lf 130851011411976) (lf 3457353) (lf 3457353)))) (node (node (node (lf 11074084997) (lf 98966516621364) (lf 91269531746326) (lf 11074084997)) (node (lf 1351817) (lf 15033663546) (lf 1351817) (lf 1351817)) (node (lf 13490495625) (lf 15034171450) (lf 13490495625) (lf 13490495625)) (node (lf 9445818464107209818288) (lf 1130507970141470742) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1187975) (lf 1035937874518523976) (lf 111062083518506) (lf 1187975)) (node (lf 8781505959783715651750) (lf 8486322023603420708908) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5973368901) (lf 126457259802696) (lf 5973368901) (lf 5973368901)) (node (lf 1720444884026638398) (lf 1103489672254357546) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 47832447000599) (lf 1116978479696379928) (lf 47832447000599) (lf 47832447000599)) (node (lf 100617327796375) (lf 1035926877187293236) (lf 100617327796375) (lf 100617327796375)) (node (lf 140752589668560) (lf 1053962173934288982) (lf 140752589668560) (lf 140752589668560)) (node (lf 3211559) (lf 1103492972668338246) (lf 3211559) (lf 3211559))) (node (node (lf 123158188490896) (lf 8412679151501408124952) (lf 123158188490896) (lf 123158188490896)) (node (lf 15235342531) (lf 9150485880549023481910) (lf 15235342531) (lf 15235342531)) (node (lf 58830516477995) (lf 1130488177992351752) (lf 58830516477995) (lf 58830516477995)) (node (lf 3318163) (lf 8781325796003048243212) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1630343) (lf 1035922481624170540) (lf 7305676349792728727578) (lf 1630343)) (node (lf 1053936882281627786) (lf 119860190478408) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8634058124478159274122) (lf 126452293746746) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2056371) (lf 1130511268944838682) (lf 2056371) (lf 2056371))) (node (node (lf 9731940489) (lf 16643981323) (lf 882802289893998640) (lf 9731940489)) (node (lf 12953460911) (lf 8412580083304722071596) (lf 12953460911) (lf 12953460911)) (node (lf 122609976631495) (lf 1026943873765376072) (lf 122609976631495) (lf 122609976631495)) (node (lf 3318163) (lf 1103489672657010736) (lf 3318163) (lf 3318163))) (node (node (lf 13745439023113) (lf 8855247886883911794712) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953559221) (lf 9150485879449511854132) (lf 12953559221) (lf 12953559221)) (node (lf 8634112179769926238370) (lf 125359359737956) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3309873) (lf 1130525566220091472) (lf 3309873) (lf 3309873))) (node (node (lf 1351717) (lf 8855464059666025971736) (lf 1351717) (lf 1351717)) (node (lf 125357547602052) (lf 123159933534262) (lf 125357547602052) (lf 125357547602052)) (node (lf 9224435015574619766954) (lf 1103496267042521096) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 3244399) (lf 8191120057635816423436) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3187075) (lf 936825694213242892) (lf 77978150488493595035746308)) (node (lf 15369281669) (lf 900818891990171700) (lf 15369281669) (lf 15369281669)) (node (lf 127008023044291) (lf 12885426234) (lf 127008023044291) (lf 127008023044291)) (node (lf 110620845065368920025317422) (lf 1130517865075179532) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1155211) (lf 1080963973643681803) (lf 7231979450987862016036) (lf 1155211)) (node (lf 130303739076749) (lf 15034171548) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040714439) (lf 8634040102376557953088) (lf 16040714439) (lf 16040714439)) (node (lf 16712130775) (lf 1130514568150859812) (lf 16712130775) (lf 16712130775))) (node (node (lf 14161191059) (lf 125359358771211) (lf 122059347443786) (lf 14161191059)) (node (lf 12282405043) (lf 1053962171115716652) (lf 12282405043) (lf 12282405043)) (node (lf 66526426767385) (lf 1835226) (lf 66526426767385) (lf 66526426767385)) (node (lf 3326221) (lf 16443375696) (lf 3326221) (lf 3326221))) (node (node (lf 119857237680266) (lf 7379562404179991855128) (lf 119857237680266) (lf 119857237680266)) (node (lf 105565935550638) (lf 9150666023434607001652) (lf 105565935550638) (lf 105565935550638)) (node (lf 13208400242012121219110) (lf 1117019166458445926) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3408193) (lf 7231889363602151653384) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1089541) (lf 963853892201398296) (lf 108861583835156) (lf 1089541)) (node (lf 15503581351) (lf 123157517402166) (lf 15503581351) (lf 15503581351)) (node (lf 48933166948361) (lf 14362001466) (lf 48933166948361) (lf 48933166948361)) (node (lf 202317723713584) (lf 1130514567077117972) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 253969) (lf 963875882433953856) (lf 130853024677926) (lf 253969)) (node (lf 7449468967) (lf 131951865348208) (lf 7449468967) (lf 7449468967)) (node (lf 1080978823360086160) (lf 9150611986836148224064) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 2056381) (lf 1130512369261789222) (lf 2056381) (lf 2056381))) (node (node (lf 99516339626117) (lf 774704908015599640) (lf 891820484265033796) (lf 99516339626117)) (node (lf 1098981675319574676) (lf 1080958477025542188) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 12913288357382309134366) (lf 136354743648356) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3326231) (lf 1103503967247908926) (lf 3326231) (lf 3326231))) (node (node (lf 12953297049) (lf 9150485864056349065240) (lf 12953297049) (lf 12953297049)) (node (lf 1597507) (lf 7896071254737473241142) (lf 1597507) (lf 1597507)) (node (lf 1974503) (lf 9150639029324633423974) (lf 1974503) (lf 1974503)) (node (lf 3342667) (lf 855758701897170952) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13221601413) (lf 10469457931) (lf 111060741341206) (lf 13221601413)) (node (lf 58827026571307) (lf 10470015034) (lf 58827026571307) (lf 58827026571307)) (node (lf 1486230763019452426) (lf 14630764602) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 811059) (lf 1130517865746268182) (lf 811059) (lf 811059))) (node (node (lf 1695883) (lf 109960223506504) (lf 7231979454286396899370) (lf 1695883)) (node (lf 62126769446957) (lf 864785690750566444) (lf 62126769446957) (lf 62126769446957)) (node (lf 729157) (lf 13422805064) (lf 729157) (lf 729157)) (node (lf 17248952545) (lf 1103492970789290026) (lf 17248952545) (lf 17248952545))) (node (node (lf 84023517546408279848181766) (lf 7379472332187444281368) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1107989974220161190) (lf 105565196386356) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 7181492323) (lf 1080987070233444438) (lf 7181492323) (lf 7181492323)) (node (lf 3326247) (lf 138001997561926) (lf 3326247) (lf 3326247))) (node (node (lf 2885984291) (lf 9150548914451132366872) (lf 2885984291) (lf 2885984291)) (node (lf 1613893) (lf 15033876534) (lf 1613893) (lf 1613893)) (node (lf 1630361895557480490) (lf 1130494775062216712) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3424613) (lf 7305604284502109274124) (lf 3424613) (lf 3424613)))) (node (node (node (lf 9740205138888510980100) (lf 94567329153068) (lf 114359544709146) (lf 9740205138888510980100)) (node (lf 26941055131661) (lf 1786012) (lf 26941055131661) (lf 26941055131661)) (node (lf 6376005711) (lf 136347898544186) (lf 6376005711) (lf 6376005711)) (node (lf 9224480056518695862450) (lf 137999044771866) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1187977) (lf 1035945571099918422) (lf 108864402407486) (lf 1187977)) (node (lf 16174686381) (lf 864785694911365164) (lf 16174686381) (lf 16174686381)) (node (lf 135804653068439) (lf 9150611991234194735176) (lf 135804653068439) (lf 135804653068439)) (node (lf 3449251) (lf 1130514568956166192) (lf 3449251) (lf 3449251))) (node (node (lf 1261056275853262868) (lf 100065759117336) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 12685058205) (lf 125356405981236) (lf 12685058205) (lf 12685058205)) (node (lf 1603336999258325028) (lf 15034171518) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3473717) (lf 138004682096728) (lf 3473717) (lf 3473717))) (node (node (lf 55528894341157) (lf 8855473066865280729112) (lf 55528894341157) (lf 55528894341157)) (node (lf 56630151028807) (lf 119858982273078) (lf 56630151028807) (lf 56630151028807)) (node (lf 15906726061) (lf 1103503963624030216) (lf 15906726061) (lf 15906726061)) (node (lf 3441009) (lf 792710506137124876) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 84672327663636) (lf 1335429)) (node (lf 8412526040113556504708) (lf 123157383184436) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8486466154191170060422) (lf 1026926274868150330) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132507192058031) (lf 1130485979774369812) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 9887652990688889487364) (lf 475143) (lf 891802892078989348) (lf 9887652990688889487364)) (node (lf 8707709976289488486540) (lf 14631010430) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1513254010252492816) (lf 1035947773948379200) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 16577650871) (lf 1130525563267301412) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013756563) (lf 131956428857456) (lf 14898937944) (lf 12013756563)) (node (lf 12282388627) (lf 1080987067414872108) (lf 12282388627) (lf 12282388627)) (node (lf 122610245001371) (lf 16107913328) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260687) (lf 16443490398) (lf 3260687) (lf 3260687))) (node (node (lf 10537361549) (lf 1008911879848329240) (lf 10537361549) (lf 10537361549)) (node (lf 12819284142) (lf 12214288438) (lf 12819284142) (lf 12819284142)) (node (lf 16040911015) (lf 1117024664016584816) (lf 16040911015) (lf 16040911015)) (node (lf 3547567) (lf 7674638242969750470664) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630585349) (lf 1035911486239457304) (lf 130851816718356) (lf 4630585349)) (node (lf 11879637157) (lf 1080963976596946998) (lf 11879637157) (lf 11879637157)) (node (lf 114912455614661) (lf 15435874362) (lf 114912455614661) (lf 114912455614661)) (node (lf 16175194321) (lf 1130488178931875862) (lf 16175194321) (lf 16175194321))) (node (node (lf 385035) (lf 1035933474257108999) (lf 7305793449980110340134) (lf 385035)) (node (lf 12819243183) (lf 8855247897879028072492) (lf 12819243183) (lf 12819243183)) (node (lf 1728595) (lf 8855491103254022799424) (lf 1728595) (lf 1728595)) (node (lf 2007277) (lf 137999850078246) (lf 2007277) (lf 2007277))) (node (node (lf 810731505810817156) (lf 900805697582202904) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1499191) (lf 100067638165556) (lf 1499191) (lf 1499191)) (node (lf 122610245099727) (lf 136354877866086) (lf 122610245099727) (lf 122610245099727)) (node (lf 3244315) (lf 1103490773510832196) (lf 3244315) (lf 3244315))) (node (node (lf 15101075613) (lf 15033630744) (lf 15101075613) (lf 15101075613)) (node (lf 5033746499) (lf 8486367065097252634678) (lf 5033746499) (lf 5033746499)) (node (lf 2040037) (lf 9150666053121420951658) (lf 2040037) (lf 2040037)) (node (lf 3293521) (lf 882780299661443080) (lf 3293521) (lf 3293521)))) (node (node (node (lf 7231862348606289805445) (lf 1278091) (lf 130851950936086) (lf 7231862348606289805445)) (node (lf 90068884478223274941366282) (lf 123158188490816) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 120410416439491) (lf 15033417786) (lf 120410416439491) (lf 120410416439491)) (node (lf 2007251) (lf 1130534358420930582) (lf 2007251) (lf 2007251))) (node (node (lf 927837190414745734) (lf 1835143) (lf 104465416306736) (lf 927837190414745734)) (node (lf 11216124835161333678124) (lf 123156845510700) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1531272257321074708) (lf 8855401035659521736776) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 3162371) (lf 1103503965905731626) (lf 3162371) (lf 3162371))) (node (node (lf 118209782161559) (lf 8633850929201975492632) (lf 118209782161559) (lf 118209782161559)) (node (lf 9076653868811560468630) (lf 8412580087702768582708) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15772459235) (lf 8634112172065223917654) (lf 15772459235) (lf 15772459235)) (node (lf 3260715) (lf 1130534361642156102) (lf 3260715) (lf 3260715))) (node (node (lf 3422904355) (lf 1026943870544150552) (lf 3422904355) (lf 3422904355)) (node (lf 6778593349) (lf 131953610063926) (lf 6778593349) (lf 6778593349)) (node (lf 130307900334283) (lf 16442785800) (lf 130307900334283) (lf 130307900334283)) (node (lf 3359079) (lf 738667310608580620) (lf 3359079) (lf 3359079)))) (node (node (node (lf 10268778629) (lf 1116991672963498036) (lf 8781505947684724785178) (lf 10268778629)) (node (lf 1351106279510458380) (lf 15704752234) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 7449731147) (lf 900825487046672448) (lf 7449731147) (lf 7449731147)) (node (lf 2023543) (lf 1103473179177041956) (lf 2023543) (lf 2023543))) (node (node (lf 1712273) (lf 117656804900950) (lf 130854635290686) (lf 1712273)) (node (lf 12953460881) (lf 8486403088396713525292) (lf 12953460881) (lf 12953460881)) (node (lf 1108003719927611542) (lf 8855491107652069310536) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3383707) (lf 138000521166896) (lf 3383707) (lf 3383707))) (node (node (lf 10268893333) (lf 8633895965198249279512) (lf 10268893333) (lf 10268893333)) (node (lf 35738356244535) (lf 136351522422836) (lf 35738356244535) (lf 35738356244535)) (node (lf 15906676933) (lf 1080990369036763238) (lf 15906676933) (lf 15906676933)) (node (lf 3522871) (lf 7674476113383164837896) (lf 3522871) (lf 3522871))) (node (node (lf 10773348923200854310916) (lf 1053925884144992280) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 98530627489893313900199942) (lf 8634103147273783115830) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1080994218402152620) (lf 1130488178260787212) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3359091) (lf 130851279847436) (lf 3359091) (lf 3359091)))))) (node (node (node (node (node (lf 548869) (lf 3375481) (lf 7453376395475658784780) (lf 548869)) (node (lf 99517413499043) (lf 819749700650844204) (lf 99517413499043) (lf 99517413499043)) (node (lf 113812943986883) (lf 8855491097756464660534) (lf 113812943986883) (lf 113812943986883)) (node (lf 69826572574799) (lf 1130500272888872972) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 13490135177) (lf 900819990092513334) (lf 104464611000356) (lf 13490135177)) (node (lf 103915460059301) (lf 123159664885846) (lf 103915460059301) (lf 103915460059301)) (node (lf 14027448519) (lf 126456722931776) (lf 14027448519) (lf 14027448519)) (node (lf 8523800679) (lf 16443015204) (lf 8523800679) (lf 8523800679))) (node (node (lf 5570207763) (lf 128657491288170) (lf 130855037943876) (lf 5570207763)) (node (lf 3691421747) (lf 125355869110316) (lf 3691421747) (lf 3691421747)) (node (lf 5973401625) (lf 15034138710) (lf 5973401625) (lf 5973401625)) (node (lf 3293449) (lf 16443228222) (lf 3293449) (lf 3293449))) (node (node (lf 1269787) (lf 10201022488) (lf 1269787) (lf 1269787)) (node (lf 34638576148527) (lf 1117012566435889204) (lf 34638576148527) (lf 34638576148527)) (node (lf 1892455) (lf 131956026097776) (lf 1892455) (lf 1892455)) (node (lf 3522875) (lf 675614716802023432) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1204363) (lf 85772108652568) (lf 738671708655091732) (lf 1204363)) (node (lf 10847144907794593103878) (lf 98966516514868) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 48933166964805) (lf 105561572507706) (lf 48933166964805) (lf 48933166964805)) (node (lf 8855513644349823500462) (lf 1130496974890811412) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 6346382602072256233604) (lf 14630871098) (lf 104464745218086) (lf 6346382602072256233604)) (node (lf 3288719399) (lf 125354795581540) (lf 3288719399) (lf 3288719399)) (node (lf 132505178595529) (lf 1053965470992777280) (lf 132505178595529) (lf 132505178595529)) (node (lf 206716307161176) (lf 1130500274633703462) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 3556974613) (lf 1053968765970890854) (lf 882809986475393086) (lf 3556974613)) (node (lf 169328347856916) (lf 9150611975841031946284) (lf 169328347856916) (lf 169328347856916)) (node (lf 1126020317460381850) (lf 15705309290) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3227925) (lf 1130511271360757822) (lf 3227925) (lf 3227925))) (node (node (lf 846763051944411276) (lf 9150449835259330035736) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 21475369008) (lf 1035927976698921014) (lf 21475369008) (lf 21475369008)) (node (lf 131407143297191) (lf 1035953267077333092) (lf 131407143297191) (lf 131407143297191)) (node (lf 3293511) (lf 114358336749576) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4630814725) (lf 1116976279532273688) (lf 6272586621870053474326) (lf 4630814725)) (node (lf 1368201) (lf 1278010) (lf 1368201) (lf 1368201)) (node (lf 13490512009) (lf 119861129429050) (lf 13490512009) (lf 13490512009)) (node (lf 17248952529) (lf 1130500273559961622) (lf 17248952529) (lf 17248952529))) (node (node (lf 647215) (lf 963880280480464968) (lf 936839987864404006) (lf 647215)) (node (lf 12819226791) (lf 7379517379178834346028) (lf 12819226791) (lf 12819226791)) (node (lf 14698569923) (lf 14631370824) (lf 14698569923) (lf 14698569923)) (node (lf 1720444884563640414) (lf 16443064362) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 47830433718291) (lf 1035913686403563544) (lf 47830433718291) (lf 47830433718291)) (node (lf 11437512780695877238806) (lf 864790088797077556) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101321425) (lf 136355548954736) (lf 15101321425) (lf 15101321425)) (node (lf 3227941) (lf 1130525565414785092) (lf 3227941) (lf 3227941))) (node (node (lf 105563586494608) (lf 136349643374616) (lf 105563586494608) (lf 105563586494608)) (node (lf 15235326147) (lf 109963377180726) (lf 15235326147) (lf 15235326147)) (node (lf 1117024664420122824) (lf 1130480481410842632) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 3277145) (lf 6124994649384040972300) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1122439) (lf 10470088830) (lf 936831191771381782) (lf 1122439)) (node (lf 783720904639398026) (lf 105563586281536) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1053955576127045770) (lf 125352782102586) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 2023603) (lf 16442933274) (lf 2023603) (lf 2023603))) (node (node (lf 3288473609) (lf 15704342539) (lf 7231979457584931782704) (lf 3288473609)) (node (lf 11879702701) (lf 94566456180780) (lf 11879702701) (lf 11879702701)) (node (lf 52232641372183) (lf 1080983770759037000) (lf 52232641372183) (lf 52232641372183)) (node (lf 3252619) (lf 16845766704) (lf 3252619) (lf 3252619))) (node (node (lf 963870386017198214) (lf 98966247473176) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1414164371814629402) (lf 109963242962996) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15504007331) (lf 9150639020528540401750) (lf 15504007331) (lf 15504007331)) (node (lf 3178801) (lf 1130534361910591562) (lf 3178801) (lf 3178801))) (node (node (lf 12013887651) (lf 123155503890456) (lf 12013887651) (lf 12013887651)) (node (lf 109964384813188) (lf 8855401025763917086774) (lf 109964384813188) (lf 109964384813188)) (node (lf 9224444023324234498250) (lf 1103490769484300296) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3391851) (lf 7305676342096147333132) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 286739) (lf 3473785) (lf 909804096448970764) (lf 286739)) (node (lf 15369347237) (lf 11544002604) (lf 15369347237) (lf 15369347237)) (node (lf 127008023060679) (lf 1080963974583681078) (lf 127008023060679) (lf 127008023060679)) (node (lf 61030076833839) (lf 1103489670241091596) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 221195) (lf 963870384875814966) (lf 114360215797796) (lf 221195)) (node (lf 97318390243469) (lf 1080981568782991446) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972619) (lf 12885934144) (lf 14966972619) (lf 14966972619)) (node (lf 7986798647) (lf 1103490771363348516) (lf 7986798647) (lf 7986798647))) (node (node (lf 10134659219) (lf 14630871166) (lf 130855172161606) (lf 10134659219)) (node (lf 3959873587) (lf 9150548925446248644652) (lf 3959873587) (lf 3959873587)) (node (lf 8120901705) (lf 131955757547606) (lf 8120901705) (lf 8120901705)) (node (lf 3244301) (lf 16845946950) (lf 3244301) (lf 3244301))) (node (node (lf 10404224882845061103626) (lf 1053925882802421784) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 96111964126363120197550110) (lf 8855473082258443518004) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 65428391780391) (lf 125359358984292) (lf 65428391780391) (lf 65428391780391)) (node (lf 3309887) (lf 7305658325498614562824) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1597587) (lf 864774695634010123) (lf 792714904183635988) (lf 1597587)) (node (lf 11745419427) (lf 12215091254) (lf 11745419427) (lf 11745419427)) (node (lf 48933166964745) (lf 1035937872303685690) (lf 48933166964745) (lf 48933166964745)) (node (lf 1974385) (lf 16845537300) (lf 1974385) (lf 1974385))) (node (node (lf 774704907278172292) (lf 9060728890) (lf 114360350015526) (lf 774704907278172292)) (node (lf 4228243499) (lf 1080992563899269226) (lf 4228243499) (lf 4228243499)) (node (lf 132506252353681) (lf 8486529200181396406336) (lf 132506252353681) (lf 132506252353681)) (node (lf 2056411) (lf 1103489671985922086) (lf 2056411) (lf 2056411))) (node (node (lf 99516339626131) (lf 1117024658312331376) (lf 909831584239665214) (lf 99516339626131)) (node (lf 99517816152213) (lf 1035922480751755308) (lf 99517816152213) (lf 99517816152213)) (node (lf 1576312102153994270) (lf 126459138850916) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3227927) (lf 1130517868430622782) (lf 3227927) (lf 3227927))) (node (node (lf 4228112407) (lf 1008916277894905880) (lf 4228112407) (lf 4228112407)) (node (lf 12953559217) (lf 100064014319670) (lf 12953559217) (lf 12953559217)) (node (lf 1892581) (lf 1080989263351119972) (lf 1892581) (lf 1892581)) (node (lf 3162443) (lf 7231979435594699227144) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13221568645) (lf 100066027552775) (lf 104463671476246) (lf 13221568645)) (node (lf 1450121) (lf 125354795368506) (lf 1450121) (lf 1450121)) (node (lf 14027399305) (lf 126458467762234) (lf 14027399305) (lf 14027399305)) (node (lf 974947) (lf 1130511268676403222) (lf 974947) (lf 974947))) (node (node (lf 1433745) (lf 1053952273028038728) (lf 114360618450986) (lf 1433745)) (node (lf 1450033) (lf 8633895976193365557292) (lf 1450033) (lf 1450033)) (node (lf 5973368853) (lf 128656283091016) (lf 5973368853) (lf 5973368853)) (node (lf 17249018097) (lf 1130511270018580522) (lf 17249018097) (lf 17249018097))) (node (node (lf 84022336846697872777953286) (lf 85772108546072) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015642742935) (lf 1080962874132086836) (lf 105015642742935) (lf 105015642742935)) (node (lf 1859683) (lf 119861129756758) (lf 1859683) (lf 1859683)) (node (lf 3227943) (lf 1130514570432561222) (lf 3227943) (lf 3227943))) (node (node (lf 123158188458128) (lf 8486466127796380549144) (lf 123158188458128) (lf 123158188458128)) (node (lf 14161633475) (lf 900819989488533558) (lf 14161633475) (lf 14161633475)) (node (lf 1630363545429098570) (lf 1103472077786349576) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3514795) (lf 6125012663782550487052) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1122313) (lf 1053936880133685292) (lf 7453250302382673575962) (lf 1122313)) (node (lf 1053937981793255562) (lf 123158725361736) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1695823) (lf 1080992560946430010) (lf 1695823) (lf 1695823)) (node (lf 1859795) (lf 1130512368456482842) (lf 1859795) (lf 1859795))) (node (node (lf 1187981) (lf 16644137080) (lf 891809489148756016) (lf 1187981)) (node (lf 16174686383) (lf 8486367059599694495788) (lf 16174686383) (lf 16174686383)) (node (lf 122609976631447) (lf 1080987069293920328) (lf 122609976631447) (lf 122609976631447)) (node (lf 3326211) (lf 1130511270421233712) (lf 3326211) (lf 3326211))) (node (node (lf 48929945346069) (lf 810731504266543128) (lf 48929945346069) (lf 48929945346069)) (node (lf 12953559213) (lf 900818889976905780) (lf 12953559213) (lf 12953559213)) (node (lf 1876069) (lf 128657894621290) (lf 1876069) (lf 1876069)) (node (lf 3375413) (lf 1130534362313244752) (lf 3375413) (lf 3375413))) (node (node (lf 29140078338083) (lf 9150611964845915668504) (lf 29140078338083) (lf 29140078338083)) (node (lf 125357748953220) (lf 1035947773277290550) (lf 125357748953220) (lf 125357748953220)) (node (lf 9224444022773874507946) (lf 1130517864806744072) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 3285391) (lf 96766418878476) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1106053) (lf 3219847) (lf 8781650055176219508748) (lf 1106053)) (node (lf 99517413499013) (lf 12080873524) (lf 99517413499013) (lf 99517413499013)) (node (lf 127008023109831) (lf 963875879145439290) (lf 127008023109831) (lf 127008023109831)) (node (lf 132507192090855) (lf 134699570364428) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1269899) (lf 1116992772475125814) (lf 8781505953182282924068) (lf 1269899)) (node (lf 6936768500368374268044) (lf 125358956576868) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16040845519) (lf 8855401031261475225664) (lf 16040845519) (lf 16040845519)) (node (lf 16712130743) (lf 1130517866685792292) (lf 16712130743) (lf 16712130743))) (node (node (lf 10403111059) (lf 125359359090788) (lf 13959364688) (lf 10403111059)) (node (lf 12148170915) (lf 1080983768879988780) (lf 12148170915) (lf 12148170915)) (node (lf 12691900403601495359512) (lf 15302606948) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3162383) (lf 16846028880) (lf 3162383) (lf 3162383))) (node (node (lf 981870491076804746) (lf 105563317338136) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 12886466742) (lf 1080962875072053300) (lf 12886466742) (lf 12886466742)) (node (lf 13208400238163494748198) (lf 126458870612070) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3440961) (lf 7674611221371986198536) (lf 3440961) (lf 3440961)))) (node (node (node (lf 872488965) (lf 119856969113624) (lf 111060607123476) (lf 872488965)) (node (lf 15503646887) (lf 1026920781068402742) (lf 15503646887) (lf 15503646887)) (node (lf 48933703852041) (lf 1785914) (lf 48933703852041) (lf 48933703852041)) (node (lf 202317723467824) (lf 1130517865612050452) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 385041) (lf 963875879145439243) (lf 7231979452087373643814) (lf 385041)) (node (lf 7449600047) (lf 7084360466799689891884) (lf 7449600047) (lf 7449600047)) (node (lf 1080987069898670224) (lf 1026926276613275712) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2105589) (lf 1130514568285077542) (lf 2105589) (lf 2105589))) (node (node (lf 6641530511650192507012) (lf 810733705034629144) (lf 936856480538820676) (lf 6641530511650192507012)) (node (lf 1098977826827436180) (lf 819754092120686644) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 123710025195735) (lf 15301853284) (lf 123710025195735) (lf 123710025195735)) (node (lf 3490073) (lf 1130525565012131902) (lf 3490073) (lf 3490073))) (node (node (lf 15100780697) (lf 900803496814116888) (lf 15100780697) (lf 15100780697)) (node (lf 4765294659) (lf 981890284097372214) (lf 4765294659) (lf 4765294659)) (node (lf 2040039) (lf 1053968765098475622) (lf 2040039) (lf 2040039)) (node (lf 3178833) (lf 8781505937789120135176) (lf 3178833) (lf 3178833)))) (node (node (node (lf 11074183301) (lf 10470121530) (lf 114359276273686) (lf 11074183301)) (node (lf 58827831877675) (lf 12886179904) (lf 58827831877675) (lf 58827831877675)) (node (lf 12175328513094792527882) (lf 125359358771258) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1666396739890462770) (lf 137998776336406) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1433735) (lf 14362001419) (lf 8781505956480817807402) (lf 1433735)) (node (lf 62125695672337) (lf 900814488306401324) (lf 62125695672337) (lf 62125695672337)) (node (lf 729109) (lf 1008923977697640520) (lf 729109) (lf 729109)) (node (lf 17248952513) (lf 1130514568553513002) (lf 17248952513) (lf 17248952513))) (node (node (lf 84023517546408279781031942) (lf 7895981166252251250712) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1107989974220161174) (lf 7896071253637961613364) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6913024035) (lf 1117015867252473942) (lf 6913024035) (lf 6913024035)) (node (lf 3162411) (lf 1103503967784779846) (lf 3162411) (lf 3162411))) (node (node (lf 3422855203) (lf 963853891597418520) (lf 3422855203) (lf 3422855203)) (node (lf 4899512387) (lf 125356540198966) (lf 4899512387) (lf 4899512387)) (node (lf 131407546245347) (lf 1130496974085505032) (lf 131407546245347) (lf 131407546245347)) (node (lf 3457381) (lf 7453178237092054122508) (lf 3457381) (lf 3457381)))) (node (node (node (lf 9740205143286557491204) (lf 12080021515) (lf 10335485978) (lf 9740205143286557491204)) (node (lf 24741897609229) (lf 1835164) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449747535) (lf 109964048269376) (lf 7449747535) (lf 7449747535)) (node (lf 2040053) (lf 1103503964831989786) (lf 2040053) (lf 2040053))) (node (node (lf 11879456905) (lf 1035945568885194763) (lf 111063425695806) (lf 11879456905)) (node (lf 106114751766673) (lf 109962706092076) (lf 106114751766673) (lf 106114751766673)) (node (lf 1108007568553951430) (lf 8634112164368642523208) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3482023) (lf 1103496269726875696) (lf 3482023) (lf 3482023))) (node (node (lf 10330573011789929414664) (lf 7896026202248525037592) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12684992669) (lf 126455917625396) (lf 12684992669) (lf 12684992669)) (node (lf 1603336999258325028) (lf 1053967671760863332) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3522869) (lf 1103512765488545886) (lf 3522869) (lf 3522869))) (node (node (lf 55528894275589) (lf 9150620972045170425880) (lf 55528894275589) (lf 55528894275589)) (node (lf 56630687899719) (lf 1026943872557416502) (lf 56630687899719) (lf 56630687899719)) (node (lf 16175177957) (lf 1130525561388253192) (lf 16175177957) (lf 16175177957)) (node (lf 3457393) (lf 104463000387596) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1597573) (lf 3408255) (lf 6272631656766815633428) (lf 1597573)) (node (lf 1368103) (lf 1026919681556774964) (lf 1368103) (lf 1368103)) (node (lf 8486466157489772093574) (lf 1035933474257109050) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 131407411994831) (lf 1130488178797658132) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1206973497100812292) (lf 475147) (lf 936838888352776228) (lf 1206973497100812292)) (node (lf 8707709974640019669132) (lf 126458870857830) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12396716465226540187664) (lf 1053962172457893952) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1117028512710705334) (lf 1130534359360454692) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 14161240211) (lf 136354475335800) (lf 15972810840) (lf 14161240211)) (node (lf 819754100241744018) (lf 1117015864433901612) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 120410684874907) (lf 16644784248) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293455) (lf 16846143582) (lf 3293455) (lf 3293455))) (node (node (lf 86322065875085) (lf 8412580072309605793816) (lf 86322065875085) (lf 86322065875085)) (node (lf 1581121) (lf 963870381587251254) (lf 1581121) (lf 1581121)) (node (lf 16577781959) (lf 131956428750960) (lf 16577781959) (lf 16577781959)) (node (lf 3162439) (lf 792708307113869320) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1409392645) (lf 1035911486507892760) (lf 7231979442191768993812) (lf 1409392645)) (node (lf 11208532105) (lf 1116992773615976502) (lf 11208532105) (lf 11208532105)) (node (lf 13490512069) (lf 15704342586) (lf 13490512069) (lf 13490512069)) (node (lf 16175194289) (lf 1130493676490096662) (lf 16175194289) (lf 16175194289))) (node (node (lf 647179) (lf 1116998270033264704) (lf 7674728331454972461094) (lf 647179)) (node (lf 16040468655) (lf 9150395803058917769260) (lf 16040468655) (lf 16040468655)) (node (lf 712787) (lf 1053947874377547840) (lf 712787) (lf 712787)) (node (lf 2007229) (lf 1103503965637296166) (lf 2007229) (lf 2007229))) (node (node (lf 810733704834072708) (lf 10470227992) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 30239992635415) (lf 7896026217641687826484) (lf 30239992635415) (lf 30239992635415)) (node (lf 123160269373654) (lf 15436071014) (lf 123160269373654) (lf 123160269373654)) (node (lf 3277083) (lf 1130514570298343492) (lf 3277083) (lf 3277083))) (node (node (lf 12953264273) (lf 125354526933016) (lf 12953264273) (lf 12953264273)) (node (lf 5570650179) (lf 8633941017687197483062) (lf 5570650179) (lf 5570650179)) (node (lf 1876169) (lf 1080992561886003306) (lf 1876169) (lf 1876169)) (node (lf 3342673) (lf 891787498916200456) (lf 3342673) (lf 3342673)))) (node (node (node (lf 73735) (lf 14631010443) (lf 7305766419586253045782) (lf 73735)) (node (lf 90068884532267569981440010) (lf 1026926278626541632) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 129206509461699) (lf 1035953265466703930) (lf 129206509461699) (lf 129206509461699)) (node (lf 2007219) (lf 1130493676758532122) (lf 2007219) (lf 2007219))) (node (node (lf 1187857) (lf 1835019) (lf 107763951239216) (lf 1187857)) (node (lf 11216124826914795126800) (lf 1026915279751823404) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1761367) (lf 9150548940839411433544) (lf 1761367) (lf 1761367)) (node (lf 3187075) (lf 1130525563669954602) (lf 3187075) (lf 3187075))) (node (node (lf 118209782145171) (lf 9150359763266782461976) (lf 118209782145171) (lf 118209782145171)) (node (lf 34638576115755) (lf 8486367063997741006900) (lf 34638576115755) (lf 34638576115755)) (node (lf 15369789635) (lf 8855473100950141190230) (lf 15369789635) (lf 15369789635)) (node (lf 3309867) (lf 1130517869235929162) (lf 3309867) (lf 3309867))) (node (node (lf 11476967587) (lf 1035951069798907928) (lf 11476967587) (lf 11476967587)) (node (lf 6778560517) (lf 12214845494) (lf 6778560517) (lf 6778560517)) (node (lf 130307900137643) (lf 16845438984) (lf 130307900137643) (lf 130307900137643)) (node (lf 3408231) (lf 91268860657676) (lf 3408231) (lf 3408231)))) (node (node (node (lf 110511187370117) (lf 98964502642699) (lf 91270471270436) (lf 110511187370117)) (node (lf 1351104630041640972) (lf 16107405424) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 6375989319) (lf 117660629778496) (lf 6375989319) (lf 6375989319)) (node (lf 8523817079) (lf 1130494776941264932) (lf 8523817079) (lf 8523817079))) (node (node (lf 14027202705) (lf 117656200593419) (lf 108864805060676) (lf 14027202705)) (node (lf 16174817457) (lf 8855337969871575646252) (lf 16174817457) (lf 16174817457)) (node (lf 1108007568553853078) (lf 9150639012831959007304) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3178761) (lf 1103503966308384816) (lf 3178761) (lf 3178761))) (node (node (lf 84122774184073) (lf 8855256894083166552088) (lf 84122774184073) (lf 84122774184073)) (node (lf 69823350956091) (lf 12080627764) (lf 69823350956091) (lf 69823350956091)) (node (lf 15906676901) (lf 126458467958886) (lf 15906676901) (lf 15906676901)) (node (lf 3359035) (lf 630578720528236552) (lf 3359035) (lf 3359035))) (node (node (lf 10773348927598900822020) (lf 9150666008041444212760) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 98531217785703672605851654) (lf 8855464076158700388406) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1957999) (lf 1130493675819008012) (lf 1957999) (lf 1957999)) (node (lf 3391859) (lf 7231979437793722482700) (lf 3391859) (lf 3391859)))))) (node (node (node (node (node (lf 286727) (lf 3408249) (lf 891789697939456012) (lf 286727)) (node (lf 125906229436579) (lf 94568469446700) (lf 125906229436579) (lf 125906229436579)) (node (lf 118210990497987) (lf 9150639002936354357302) (lf 118210990497987) (lf 118210990497987)) (node (lf 69826572574767) (lf 16442818572) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7379382255801213173892) (lf 12214255623) (lf 107763145932836) (lf 7379382255801213173892)) (node (lf 95119232770189) (lf 1026938373254447190) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966989007) (lf 128655746220096) (lf 14966989007) (lf 14966989007)) (node (lf 8523800663) (lf 16845668388) (lf 8523800663) (lf 8523800663))) (node (node (lf 1812127763) (lf 128657491320938) (lf 114362497499206) (lf 1812127763)) (node (lf 3959857203) (lf 126455380754476) (lf 3959857203) (lf 3959857203)) (node (lf 66526426882121) (lf 125358687682646) (lf 66526426882121) (lf 66526426882121)) (node (lf 3326217) (lf 16845881406) (lf 3326217) (lf 3326217))) (node (node (lf 10404224882845061103626) (lf 963853888912834584) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 34638576148511) (lf 1026943872423198772) (lf 34638576148511) (lf 34638576148511)) (node (lf 61029808365639) (lf 136354072608888) (lf 61029808365639) (lf 61029808365639)) (node (lf 3162431) (lf 738665111585325064) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1335435) (lf 774702701744422923) (lf 91269397528596) (lf 1335435)) (node (lf 10847144912192639614982) (lf 100066027585590) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 40136939708425) (lf 13422362682) (lf 40136939708425) (lf 40136939708425)) (node (lf 1080995317913600174) (lf 1103478675661520916) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 702640716170477700) (lf 15033524282) (lf 107763280150566) (lf 702640716170477700)) (node (lf 4228259887) (lf 1053968767111741542) (lf 4228259887) (lf 4228259887)) (node (lf 132506252353743) (lf 1080987068757049408) (lf 132506252353743) (lf 132506252353743)) (node (lf 25233924184) (lf 16443031590) (lf 25233924184) (lf 25233924184))) (node (node (lf 10182836929063844724740) (lf 126452897923174) (lf 8781532989073698357310) (lf 10182836929063844724740)) (node (lf 169328347742228) (lf 1026915281496997932) (lf 169328347742228) (lf 169328347742228)) (node (lf 9224371956382669815962) (lf 16107962480) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3277077) (lf 1103490773108179006) (lf 3277077) (lf 3277077))) (node (node (lf 2080595991) (lf 864774699795087384) (lf 2080595991) (lf 2080595991)) (node (lf 12953575613) (lf 1053942375476838454) (lf 12953575613) (lf 12953575613)) (node (lf 9076870067985174806694) (lf 8855491123045232099428) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3342663) (lf 9127526408) (lf 3342663) (lf 3342663)))) (node (node (node (lf 9463472261) (lf 83571944439832) (lf 7010456384819777716246) (lf 9463472261)) (node (lf 11879620745) (lf 117658213859386) (lf 11879620745) (lf 11879620745)) (node (lf 14027399365) (lf 1035945568885194810) (lf 14027399365) (lf 14027399365)) (node (lf 16174948529) (lf 16442900502) (lf 16174948529) (lf 16174948529))) (node (node (lf 81605370723245044590002182) (lf 1026930675263766600) (lf 792726998811541546) (lf 81605370723245044590002182)) (node (lf 16040452263) (lf 100067101294636) (lf 16040452263) (lf 16040452263)) (node (lf 14698569875) (lf 15034024008) (lf 14698569875) (lf 14698569875)) (node (lf 1720444884563640382) (lf 16845717546) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 30238650343447) (lf 1053928084913078296) (lf 30238650343447) (lf 30238650343447)) (node (lf 105015642841255) (lf 900818886352912436) (lf 105015642841255) (lf 105015642841255)) (node (lf 17248821471) (lf 16107159664) (lf 17248821471) (lf 17248821471)) (node (lf 3309861) (lf 1103512763743715396) (lf 3309861) (lf 3309861))) (node (node (lf 123155772539024) (lf 10201579544) (lf 123155772539024) (lf 123155772539024)) (node (lf 13624729795) (lf 8486403093894271664182) (lf 13624729795) (lf 13624729795)) (node (lf 1925227) (lf 1103463281693196296) (lf 1925227) (lf 1925227)) (node (lf 3211615) (lf 6272568601973985820684) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1237127) (lf 10470014987) (lf 91269800181786) (lf 1237127)) (node (lf 8633859947400709554314) (lf 13423050824) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1053962173398212746) (lf 1053968763756265530) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 2056419) (lf 16845586458) (lf 2056419) (lf 2056419))) (node (node (lf 5435957257) (lf 15704612970) (lf 855780692129726512) (lf 5435957257)) (node (lf 106114751783085) (lf 7379562415175108132908) (lf 106114751783085) (lf 106114751783085)) (node (lf 103367511432038939215151174) (lf 1117012567778066504) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3260675) (lf 1103486374122078256) (lf 3260675) (lf 3260675))) (node (node (lf 963870385950048390) (lf 7896017195049270280216) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1414164371814563866) (lf 1008916279773954100) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15772442819) (lf 9150666042126304673878) (lf 15772442819) (lf 15772442819)) (node (lf 3211569) (lf 134704133767248) (lf 3211569) (lf 3211569))) (node (node (lf 15235113123) (lf 8486529178191163850776) (lf 15235113123) (lf 15235113123)) (node (lf 1026930679425286276) (lf 9150548930943806783542) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9224444023324234498218) (lf 1130512367248523272) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 3441003) (lf 7453250294686092181516) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 548883) (lf 3506553) (lf 8191264172823892541452) (lf 548883)) (node (lf 12148056197) (lf 963864888726962220) (lf 12148056197) (lf 12148056197)) (node (lf 118211393151171) (lf 1116992771602710582) (lf 118211393151171) (lf 118211393151171)) (node (lf 69826438324303) (lf 1130512367516958732) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 352267) (lf 119858982379574) (lf 11006574628) (lf 352267)) (node (lf 130304007577741) (lf 1117010365802020950) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040714443) (lf 8412679173491640680512) (lf 16040714443) (lf 16040714443)) (node (lf 7986667575) (lf 1130512369127571492) (lf 7986667575) (lf 7986667575))) (node (node (lf 10403094675) (lf 125359358771207) (lf 114362765934666) (lf 10403094675)) (node (lf 3691405347) (lf 123159933452332) (lf 3691405347) (lf 3691405347)) (node (lf 5973286937) (lf 136353804124246) (lf 5973286937) (lf 5973286937)) (node (lf 3260685) (lf 16443326538) (lf 3260685) (lf 3260685))) (node (node (lf 120407060603027) (lf 1080947480969297944) (lf 120407060603027) (lf 120407060603027)) (node (lf 96114251527134608588390430) (lf 9150620987438333214772) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 61029808136231) (lf 1053968771675144294) (lf 61029808136231) (lf 61029808136231)) (node (lf 3350935) (lf 7674593206973476683784) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597603) (lf 10200743943) (lf 104463537258516) (lf 1597603)) (node (lf 12282290339) (lf 963870386285101110) (lf 12282290339) (lf 12282290339)) (node (lf 48933703852101) (lf 1053952271081603130) (lf 48933703852101) (lf 48933703852101)) (node (lf 62129856716849) (lf 1130507970007253012) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 139275) (lf 8456192011) (lf 11140792358) (lf 139275)) (node (lf 7449468971) (lf 128653330464874) (lf 7449468971) (lf 7449468971)) (node (lf 1080987069898670280) (lf 8634103152771341254720) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 2105595) (lf 1130511269750145062) (lf 2105595) (lf 2105595))) (node (node (lf 99516339658901) (lf 131949851967499) (lf 936853182003937342) (lf 99516339658901)) (node (lf 103915996881045) (lf 8855491092258906521644) (lf 103915996881045) (lf 103915996881045)) (node (lf 1576329145188204574) (lf 128658162139236) (lf 1576329145188204574) (lf 1576329145188204574)) (node (lf 3277079) (lf 134702925807678) (lf 3277079) (lf 3277079))) (node (node (lf 6375596055) (lf 8633977029991542095896) (lf 6375596055) (lf 6375596055)) (node (lf 17248559281) (lf 7379562420672666271798) (lf 17248559281) (lf 17248559281)) (node (lf 16712081639) (lf 1117018060370149476) (lf 16712081639) (lf 16712081639)) (node (lf 3195211) (lf 7305766411889671651336) (lf 3195211) (lf 3195211)))) (node (node (node (lf 10000375941) (lf 100066028216374) (lf 107762206408726) (lf 10000375941)) (node (lf 96768164659336) (lf 128653330300986) (lf 96768164659336) (lf 96768164659336)) (node (lf 936859236700815496) (lf 128657491050554) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 974899) (lf 1130512368188047382) (lf 974899) (lf 974899))) (node (node (lf 1695889) (lf 1053952273296474184) (lf 11409227818) (lf 1695889)) (node (lf 62125695688749) (lf 8855256905078282829868) (lf 62125695688749) (lf 62125695688749)) (node (lf 680005) (lf 131954818023496) (lf 680005) (lf 680005)) (node (lf 17249018081) (lf 1103490771766001706) (lf 17249018081) (lf 17249018081))) (node (node (lf 84023517438318590189256710) (lf 6715389545532692463640) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 135802505322647) (lf 98964502691892) (lf 135802505322647) (lf 135802505322647)) (node (lf 6913040483) (lf 1026943874704900182) (lf 6913040483) (lf 6913040483)) (node (lf 3260711) (lf 1130517868967493702) (lf 3260711) (lf 3260711))) (node (node (lf 1335331) (lf 8634040080386325397528) (lf 1335331) (lf 1335331)) (node (lf 15235375299) (lf 117659958689846) (lf 15235375299) (lf 15235375299)) (node (lf 1630363545429098538) (lf 1130493675550572552) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3375461) (lf 6272586616372495335436) (lf 3375461) (lf 3375461)))) (node (node (node (lf 9739988966106397196292) (lf 1080958477897957420) (lf 765696604954247194) (lf 9739988966106397196292)) (node (lf 1417261) (lf 109961632792648) (lf 1417261) (lf 1417261)) (node (lf 5436465227) (lf 128651317035066) (lf 5436465227) (lf 5436465227)) (node (lf 1859763) (lf 1130514567479771162) (lf 1859763) (lf 1859763))) (node (node (lf 11879456909) (lf 123159664713814) (lf 936845485422542896) (lf 11879456909)) (node (lf 12953460909) (lf 8633941012189639344172) (lf 12953460909) (lf 12953460909)) (node (lf 118211661586583) (lf 1117015866312949832) (lf 118211661586583) (lf 118211661586583)) (node (lf 3350935) (lf 1103490772168654896) (lf 3350935) (lf 3350935))) (node (node (lf 48929945346057) (lf 819738698957897752) (lf 48929945346057) (lf 48929945346057)) (node (lf 12953559197) (lf 117659824472116) (lf 12953559197) (lf 12953559197)) (node (lf 195719848542276) (lf 131956429504624) (lf 195719848542276) (lf 195719848542276)) (node (lf 3391797) (lf 138003608223832) (lf 3391797) (lf 3391797))) (node (node (lf 55528894275619) (lf 1026904286380720152) (lf 55528894275619) (lf 55528894275619)) (node (lf 1630279) (lf 1053962171786805302) (lf 1630279) (lf 1630279)) (node (lf 16175177963) (lf 134699301928968) (lf 16175177963) (lf 16175177963)) (node (lf 3375473) (lf 7453277316283856453644) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1138821) (lf 3416479) (lf 82473304375316) (lf 1138821)) (node (lf 125906229502117) (lf 963869286773473332) (lf 125906229502117) (lf 125906229502117)) (node (lf 7896134315035445444742) (lf 119859652853818) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 132507192090831) (lf 1130525561656688652) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1400971) (lf 100064618856502) (lf 7305793448880598712356) (lf 1400971)) (node (lf 8707709976289488486564) (lf 128657491460202) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8781650092566125297862) (lf 9150548936441364922432) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16577781975) (lf 134701180977188) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013723795) (lf 126458870685798) (lf 122059750096976) (lf 12013723795)) (node (lf 12148170899) (lf 119858311184428) (lf 12148170899) (lf 12148170899)) (node (lf 122610245066955) (lf 15436824678) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211535) (lf 2007128) (lf 3211535) (lf 3211535))) (node (node (lf 119857170497674) (lf 7896071238244798824472) (lf 119857170497674) (lf 119857170497674)) (node (lf 12886466734) (lf 864791188308705334) (lf 12886466734) (lf 12886466734)) (node (lf 15504007367) (lf 1080992568462671978) (lf 15504007367) (lf 15504007367)) (node (lf 3473729) (lf 96766150443016) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1409359877) (lf 1026904284635267083) (lf 114359142055956) (lf 1409359877)) (node (lf 127005875364007) (lf 1035927980323160118) (lf 127005875364007) (lf 127005875364007)) (node (lf 12101460473106039095364) (lf 1835066) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 16175194349) (lf 1130525562193559572) (lf 16175194349) (lf 16175194349))) (node (node (lf 647185) (lf 119859653468224) (lf 855775194571587622) (lf 647185)) (node (lf 11879702699) (lf 7379508371979579588652) (lf 11879702699) (lf 11879702699)) (node (lf 8855446076609906933904) (lf 8634112159970596012096) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 2105581) (lf 1130517866820010022) (lf 2105581) (lf 2105581))) (node (node (lf 702645114753925252) (lf 819740904289386520) (lf 1071964470836396100) (lf 702645114753925252)) (node (lf 9002857884217955877012) (lf 7084369478396991160372) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123710025195727) (lf 128658296356966) (lf 123710025195727) (lf 123710025195727)) (node (lf 3162395) (lf 1103512763341062206) (lf 3162395) (lf 3162395))) (node (node (lf 12953297041) (lf 117657945423896) (lf 12953297041) (lf 12953297041)) (node (lf 5033730115) (lf 1008911881861595190) (lf 5033730115) (lf 5033730115)) (node (lf 1892553) (lf 9150666050922397696102) (lf 1892553) (lf 1892553)) (node (lf 3211601) (lf 7305793433487435923464) (lf 3211601) (lf 3211601)))) (node (node (node (lf 13221666949) (lf 105563585773575) (lf 10067050518) (lf 13221666949)) (node (lf 58827831894059) (lf 963875883843240000) (lf 58827831894059) (lf 58827831894059)) (node (lf 1486246156383641610) (lf 128657893703738) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 2023669) (lf 1103503964563554326) (lf 2023669) (lf 2023669))) (node (node (lf 1695879) (lf 1785995) (lf 882798991359115306) (lf 1695879)) (node (lf 62126769446929) (lf 11543199788) (lf 62126769446929) (lf 62126769446929)) (node (lf 5973254165) (lf 8412679177889687191624) (lf 5973254165) (lf 5973254165)) (node (lf 17248821441) (lf 1130517867088445482) (lf 17248821441) (lf 17248821441))) (node (node (lf 100615582834835) (lf 8412490000317058220056) (lf 100615582834835) (lf 100615582834835)) (node (lf 1107986125593821334) (lf 981890283963154484) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 7181459523) (lf 8486529212276024311894) (lf 7181459523) (lf 7181459523)) (node (lf 3195179) (lf 1130525565549002822) (lf 3195179) (lf 3195179))) (node (node (lf 2886000675) (lf 123159933288472) (lf 2886000675) (lf 2886000675)) (node (lf 55530236715075) (lf 126456051843126) (lf 55530236715075) (lf 55530236715075)) (node (lf 131407546245323) (lf 1103478674856214536) (lf 131407546245323) (lf 131407546245323)) (node (lf 3506533) (lf 693631314334793740) (lf 3506533) (lf 3506533)))) (node (node (node (lf 9740205143287027277830) (lf 12080734260) (lf 7231979445490303877146) (lf 9740205143287027277830)) (node (lf 26941055082509) (lf 15302099044) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302214727) (lf 7896107289032050409536) (lf 5302214727) (lf 5302214727)) (node (lf 2007269) (lf 1130525562596212762) (lf 2007269) (lf 2007269))) (node (node (lf 14026940553) (lf 1053959967663112203) (lf 114361960628286) (lf 14026940553)) (node (lf 132504104607917) (lf 7896107278036934131756) (lf 132504104607917) (lf 132504104607917)) (node (lf 999917328870719638) (lf 8855473093253559795784) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3514795) (lf 1130517867491098672) (lf 3514795) (lf 3514795))) (node (node (lf 1261056275853262856) (lf 8412535036313332006936) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 864795044384964764) (lf 128654940913716) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 195719848296484) (lf 125358956331108) (lf 195719848296484) (lf 195719848296484)) (node (lf 3359031) (lf 1130534363252768862) (lf 3359031) (lf 3359031))) (node (node (lf 10773132750418740527108) (lf 1035911485635477528) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 56630687883331) (lf 1053965470321688630) (lf 56630687883331) (lf 56630687883331)) (node (lf 16175177901) (lf 1130534357481406472) (lf 16175177901) (lf 16175177901)) (node (lf 3482023) (lf 114358605185036) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1204359) (lf 3441023) (lf 6493992585651732906004) (lf 1204359)) (node (lf 56628540137507) (lf 1035926880811532340) (lf 56628540137507) (lf 56628540137507)) (node (lf 8486466157489704943750) (lf 1053947873035026490) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407411994799) (lf 1103472078591655956) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 9887652990688889487364) (lf 117656804573242) (lf 93469628776486) (lf 9887652990688889487364)) (node (lf 8707709976289488437388) (lf 131956428996720) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1513271052884099088) (lf 1080983770222166080) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 2039929) (lf 1103475378334548006) (lf 2039929) (lf 2039929))) (node (node (lf 7748434236364146507923) (lf 15033524350) (lf 130856782774366) (lf 7748434236364146507923)) (node (lf 1482805) (lf 123156846067756) (lf 1482805) (lf 1482805)) (node (lf 1126021967331868874) (lf 1785982) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3326223) (lf 16443621486) (lf 3326223) (lf 3326223))) (node (node (lf 10537312397) (lf 8486367048604578218008) (lf 10537312397) (lf 10537312397)) (node (lf 175926223028272) (lf 119858981716022) (lf 175926223028272) (lf 175926223028272)) (node (lf 15503777959) (lf 136354475262072) (lf 15503777959) (lf 15503777959)) (node (lf 3211591) (lf 104462731952136) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2483134469) (lf 1053925885017407512) (lf 8781505944386189901844) (lf 2483134469)) (node (lf 1368229) (lf 100066028142646) (lf 1368229) (lf 1368229)) (node (lf 110514274869385) (lf 16107044922) (lf 110514274869385) (lf 110514274869385)) (node (lf 132507191877809) (lf 1130494776001740822) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 253959) (lf 13422878792) (lf 882796792335859750) (lf 253959)) (node (lf 11745452199) (lf 810742499382820908) (lf 11745452199) (lf 11745452199)) (node (lf 14698602707) (lf 1080969472141819968) (lf 14698602707) (lf 14698602707)) (node (lf 1941693) (lf 1130525563401519142) (lf 1941693) (lf 1941693))) (node (node (lf 810733705035423876) (lf 963856092365504536) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 34638307581975) (lf 8412535051706494795828) (lf 34638307581975) (lf 34638307581975)) (node (lf 123160269373646) (lf 131957099724906) (lf 123160269373646) (lf 123160269373646)) (node (lf 3293467) (lf 1103496271069052996) (lf 3293467) (lf 3293467))) (node (node (lf 15100747921) (lf 126454038577176) (lf 15100747921) (lf 15100747921)) (node (lf 13356277955) (lf 8855301946572114755638) (lf 13356277955) (lf 13356277955)) (node (lf 2040049) (lf 1117021358905032810) (lf 2040049) (lf 2040049)) (node (lf 3391829) (lf 936823495189987336) (lf 3391829) (lf 3391829)))) (node (node (node (lf 188423) (lf 131951865233419) (lf 8191210135125922136086) (lf 188423)) (node (lf 129204361732267) (lf 1053947876390813760) (lf 129204361732267) (lf 129204361732267)) (node (lf 129207314800843) (lf 1053967664244621370) (lf 129207314800843) (lf 129207314800843)) (node (lf 2056439) (lf 1130494776270176282) (lf 2056439) (lf 2056439))) (node (node (lf 1140957193) (lf 1835147) (lf 108863462883376) (lf 1140957193)) (node (lf 91882494649641645491191824) (lf 1035922479140782124) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 52232775721031) (lf 963880279876485192) (lf 52232775721031) (lf 52232775721031)) (node (lf 3195139) (lf 1103512761998884906) (lf 3195139) (lf 3195139))) (node (node (lf 819738705199775878) (lf 774702707247513624) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 34638576050203) (lf 8633941016587685855284) (lf 34638576050203) (lf 34638576050203)) (node (lf 15369789603) (lf 9150621006130030886998) (lf 15369789603) (lf 15369789603)) (node (lf 3391789) (lf 138002265997386) (lf 3391789) (lf 3391789))) (node (node (lf 12013838499) (lf 1053965468308422680) (lf 12013838499) (lf 12013838499)) (node (lf 125907571876035) (lf 981902378725457974) (lf 125907571876035) (lf 125907571876035)) (node (lf 131407411962059) (lf 1103486371437723656) (lf 131407411962059) (lf 131407411962059)) (node (lf 3424615) (lf 7453232280287582666764) (lf 3424615) (lf 3424615)))) (node (node (node (lf 13490004101) (lf 100064618299446) (lf 93469494558756) (lf 13490004101)) (node (lf 97318390292645) (lf 16644276344) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449731143) (lf 14631305280) (lf 7449731143) (lf 7449731143)) (node (lf 8121147495) (lf 1103475378200330276) (lf 8121147495) (lf 8121147495))) (node (node (lf 1204243) (lf 126458468032614) (lf 114362363281476) (lf 1204243)) (node (lf 16174686353) (lf 900814491930394668) (lf 16174686353) (lf 16174686353)) (node (lf 9076798001593970114710) (lf 1053952272424058952) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3211529) (lf 1130525564072607792) (lf 3211529) (lf 3211529))) (node (node (lf 10268893321) (lf 9150404799263056248856) (lf 10268893321) (lf 10268893321)) (node (lf 35738356211743) (lf 1008923976355463220) (lf 35738356211743) (lf 35738356211743)) (node (lf 15369543845) (lf 1080992568060018794) (lf 15369543845) (lf 15369543845)) (node (lf 3391803) (lf 81372987424776) (lf 3391803) (lf 3391803))) (node (node (lf 11611185315) (lf 1080947481909264408) (lf 11611185315) (lf 11611185315)) (node (lf 98531217821732469624815622) (lf 1026920779055136822) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129856929895) (lf 1130494775330652172) (lf 62129856929895) (lf 62129856929895)) (node (lf 3473779) (lf 7453340366678639755276) (lf 3473779) (lf 3473779)))))))
set_option maxRecDepth 524288 in
private def p39991 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d3436e86e50eca1c64949862f1e9e39c47b5847f0356031a949c6ab1b6231a412a82dca523023c15486ab1d6e397c75f84750c5e06ac6d88c69018e095438e925705b94a3e03080631d6502de15486ad016e4a0e3178d7a816f1ab475b8f4f250a11fc94840b181d6024c210886b1e423b9415486ad016202dc0749283251e113475b8f4f250a4a463a886eb0f4a0ff420083bb09ba3d742468542a51f1ab48b1928980ce3b5c75b8f4f05820e6c06d833b091a08a47ae875107761bac3d283fca50703a4058809305521aac94392892506113476b8eb705824a36112928b839e09b2944c44d1ed54a1e78e80b105524a0c754928583ae0892941c0e9016e02c43a886eb0f4a3c3421083fd08020ed426f8f6908923d0a940c4df1df549fe1dd83fca4fb10cc77d527b81261ab43558466a4f3095463452778b821062939c6ad165d49ae2e48d78a3e300ac1364e9580c21aac11191f3039e3b0c160826c9d0f06ec29f4b2f89e2150a595cef323423bc2436c09523e111562e483bb08a921ae79082c51d0e4894939886d072e0e6c1a682351dca0e7405982af011e01a43568e0904e621ac16c87650ece1b7437087550e162cac8b180fb24aa036c90b81990906026c001803d04b617247194b2b8d621abc32588730c5e08fc9358e9490e71aac5959277165d21b679092731d0e489490282c500d20e5c1cd834d046a3b94704839d0d5a09cc003846d08ea120443580db01f6070c29f8f6a90d71aac439886d0c1221aa93bc6091665001e047827301c2001a93ad1a11ead49ce7439225240a3b1a938c0ff020e4764730526f9cda4684737526d80de00040a642df85be031a935c0e1007e49a604d82d924cf1c2c932c8150ecd498e04c848301b5496e92d80c6a4c3200c396525f8e5a49764018718a4b71c6c92cd18f02993a1e11f8e8685bf1c7416f92578dd61daa92ad2531cee06bc71d5253834e06ac72c5251800a0ff2003c2a90d5a1aac16c91ef0eca001c02f80630dba390472787552342096c927c5c91ca14936046808f1cc1492e07480e51bd9492604980a89d0f0b14049923f00d23c8435986b1052e0e5c1cd839d069a03b406d922d1d0e3b1c7248ee51cce0abc0d3808d08da024c02f91ef01ca480c6ee4e879dca492474351e78126067c8f3524984e23b1a923c8130e51491603780c723d347a437e524389ca0552920c7ed0e7948fe35581e304d910ee21d83e6a47b0cec1ce922aa47713d40b05239854a018406391ef0e320e7437283950e9a0cec1115237a3e60e7419d8394a46b024c053520ba4161d22919c1a7029948c61cb922f858a0d5a916c19b242d48ae16c919b044548a64098748a44f205439c52258d661ac4355922385360a7c04b82c124430774136521f90261e7290ec7392437205438b521985760ea41cb52178d5a064e04a8192a3c319ac32f806700d20d5c8f052158dba1bf40375213821a057a908c72f0fda1d3a907c14d00de4836394920b90261bf2904c8150e45481e40d87faa40b1aac8fbc09723ed480e02380a8a403458c7b651ff8e62075c11191fd8dd61d428fdc81d0fcb205c3f251f98ea2031c375871ca3e31ab48f851f7858209a28fad1631eed02fe06080bf23e7075c11151f1822a065a8f7c2d923db031c8f5c76523d3204c38a51e7809e02928f2c6ad0d5611f423c91e39eb646847b251e181aa0e6a8efc0cd07351fd641086330deb1bd43fa51dd8cfa470436351db8422467a8ecc6ad23af02540cb51d58922150a8a4c67d2291474e248854a8ef70b241cb46f98df21dea8e8d1b32383470440c51cf82b60d5a8e6c67f0d41472e33e86c8a35b46b43be51c9860e471e35291c5864a470e403876f902e1dba8dfc679237d1bce40486f30f2a0e7a3e1c7c323831bec40286a4a37f0c4c19951bd8d2a46ee33a86d10d5146e633e86a4a36f078401851b58df61e428d9c6890d9146c61d083430f221dde40d8776a35f0c14192473582960d0a37bc6f70e6946b640d8804a357206c3e1477190161dc28d4c02b005a15aa8d3c2c104c9469616b83a4a3471b1431884b99032206c3f744af895e033c25c50eb803200b41f25003a00609dc875428583ba0a141325169878e45a28d0c09909160f1c235519f8cf20dac198519d85ba466e3a4919990261d923c3c8130f0d465e1b686c0a32b033c0e3519380d6106434b8416a32301940798181010d463e3f6872ea31b01ac245918b8832165c2ce8672a313034c06b803083c3077c0f0867289ef1a5c27b806b091610628c3c06b0916105a8c2c0f302fe07128c1c49501b54606330866d09f1127e237849ea2ff03cc0bf81c6a2fb05ec8bdc10d026d45e62a29177890e12da8bac6ab18dd45ce1d6917181f20c028b7c49b22db1e7440987b4a2d70af431451698132122c23144fd89fa198c27b51678a921b028afc0990782457a8b2c48500d610ec1df8418a2c71514243853ea2c3019407b8449010d457e2418462a2bb130426186710cb60cc48adc219040e00c28acc36f0d81455e0f18264a2ab1a8c2b89153900e454640b87d0a29f19c4331823506ad453625184ab01b5452e33e85a70bfa452635186c7228f20148a2c81b1031450e340850b0d49354e2818d52a2831a0c352463585a618d289fc30d06f60d8a89ec1e3057e08e289dc2d304f1) (ReplayFast.packedGroup 6 0xd846bf864b0b7e16e42e084991b0235d46718aa701ca132458989031bb9132613885710f9e1f4437d86f10ff61ea432a84c908712a9e0eb923904e245523f5c86d249a02c47908ee5055221ac35686ab1d423984030858f1da2468459687eb1daa3b7423d81ab018e1c5438b87190dba1b8437287650e721d34553822306760e541ce82e124f3180c2ff8d82816f014405240b190da3c8477282a910d61ab435580b123422cb405b82871d423b747308ed5090202443f58061165a3b740d59279018e47bc38c839d0dca0e543a6833b04511fae03380dd01d203940708ed71baa1fac7005279965a3b740d5809100c221b41379279018e037407480e501c23b5c6ea8e012556110c94352798122018438b87190dc21b9439c874d044a2a9e0068188850f1aac04b82c104d20a1c2228903a44a019c0238aa6816f02c4596886d1e423b94154886b016e49e42e4929b1cbe240c75f529b811e01840eb928504b61d2c40a875692073c844358ee5016202dc93c85c908f6094404782a90d661ac435686ab0356240c589829704964a6c06387190dca3aa43a69284a53703946ee5279811e2cb435586ad234221b40338e6f1d6a3d8c0d581d7090248e406e80e901ca03847ae8de91c221fae0bf80470886021a05bc08f165a1aac35691a110da0aa4137827104e602dc316862f05a60b543f58e6f1d6a3d8c0d58061250a12048fc525da4ba1d323f5c6ad0d561724481847b0b921fac04786ad0d564a7c04992790dca1d349428eb71cfa03c42428051088212dc9398c9ca4f3024c35686ab0e32031c0d58e5d1ce235b464e805101e249ce0dd80a48fd7385c74d8f6b01260144054c0f1015102de05b85c90fd5467603092848fd71ab435586130b6635e2309c6ad0d5635fa05bc27304de023c59686ab0d5a468443682a91c2239bc75a8f6300c24a1424081ab0e961d3437086e50e721c643f580c70c2603a412a80b71eb92cb62489272816f1aac35691a110da39bc078848524e63d8c0d581870206479c71940b19e423b9443586b10d5e199c32f85a7016e02c40498b2d04de09c493c919d0c9603c493d929b0b9248ec749529b8d5a1aac6bc52798d5a1aac95482551af148ee02880a8a33b1aac93c8db0965b1ac405b808f10d64a3c32f86670b4e3c8477282a90d5e1ab4596864b254e18bc75b81d7250a1d2c370875724d6096a596c0b7165a02c4047886b251e197c33385a71e423b94154927b233a48ec75a81d7250a1d2c370875704b64a9c356926b8c0235f291dc6ad0d5649aa8cec6b30d62094414b82a90d5a1aac316824b24d63ad46f4928501ca4672596c86b0cbe199c2d3929a90e7026423340b181623b9479086ad165a21cc23a848108fe3d3c8b18f56965b019c35686690cbe037407480e501c2384c6e2916302fe021c00c923a90e7489405b886b0cbe199c2d38ee51e421ac435792b10c9621cc1398e130c5e4a9a439c6ab16522cb43008872a5634a3c43682a90d5a458c94f827316214a7e0478dff1bf6385c94f9284a5371ab458840b790d64a3c7908ee5055202dc1438ea11da2375423f80e525363804949927ea55f1c544098708a5374abc05b886b050e37547688093253610ac2138ed71d9a03c402980a8a55f02dc43582871baa3b44912929b252710b476c42878d56025c1608269050e489205bc0b100ce1aac05b8097058209a4136922500362a9e0759292816f02c4435928f0cbe199c2d3886d1e423b9415486b30d623a8405b80f7250e2a9c12582971d02074411287490dba1d949558e01255b038413b82dca557024c02380a4954f1aac553860115554aa63558c6b0c02319a953c6ad1af54a1e0339287252705fc04352878d664a0e0238049034902de7908ed1016221ac32f86670b4e3b9435886af0c963b5c3178cf708523b62058c86b251e197c33385a71e423b9415486b10d5e1ab421080b1244a481405b8e011d423b44070847f24fe3754226864b250549fe01a925100e6089437e80110dba1e741fe40b790da02c4210886b0cbe199c2d38f211dca1ab435580b7250e4a4c93f92a581324a8e2418466a50f1ab407280e11b8a458c94340b7816e03a40708e1281631084435865f0cce169c4368ee51e4202c494d92a3249602da951d27f24f7120c93d527f85521ab435592a124fe03949358de8a54311ec23f8f4ca4ff4a3c35686ab24fe49ac7a6527fa5424a143a892510dd637a43d2927ea5431ab4355926b1d691bbe3d380c70dde1c7a928c7490ea21b7437586fd0f4a494294dc86b050e024c947865f0cce169c7908ee505523a847688dd508fe039494d80f12542036493d8ed507760ff43ce87a50dba1bac37e875100e6000c11252a190da398492680670736036c19d848704523b7494fc74d03561b9494ec719018d4a6e35886af0c964a52143c0930d560b041348287049d4a563569283a5063b5a944c0c70e2a1c6436e86e50dfa1e84928d25100e502c6049886b0cbe199c2d3886d1e423b9435886af01d602140589293089a192c9449294a533200c3d05297850e09a294ac08513e6170c6db85111e314a26210928f00ce0aa435586690cbe18bc7a78ed708fe0b04944826d09ea00ac0b052938842113405b52918ea21f2c3d240b7811e4a3c32f86670b4e0aa435886af0c9602dc94892850e92)) (q (ReplayFast.packedGroup 6 0x1df296ac86d25a219ac32f86ab06aa4b541778b3125b62b3296ac66b0cbe0d5496886ab25aa2ef465e92db87123c1a96ac66b0cbe0d5496886ab1e0e0df41bd8c08a5a319ac32f86ab22ea2b841778c1f2432399c436835525a14ade95b92d4a5b30e045d352d784760d4a96ac6ab0d5a313a969d1c306454b465d383811e0d4b3e170862d0c414afe3168622a56f09bc335865f257e4814733886d25922a9c1ab8243256e3b0c13a823f1d054afe95f8f06a59b0c1c19152cb9e5611ec79c52c7812a1aac96352c9a5720e6a963c26b00564762962c1cf04d54b0e33e86a2a57f4afc73352c184860d4a95fd2bf07121ab43558d82a57f0de443686ad0cd6197c355835517dd4af62a79154833b0254356819ca57702543568035006e382c717819d821e06740ca52b985920aec00352b7a45a3812553c86d0cd6197c166800705920e6c1ab922d047e2a9a95ac30d07120d928f3c0ed23cd4ace35582c909124ac631d86269033206c40c91ca8e471c8c40a86fea4e339842e48e6e8ed70b3400382c90736481416d82cd000e0b248f0866b0cbe1aac19d8357072e0e743b5924b8926480e2cc862a8ed71eec3b580dd01c203a492180d30912492c9018e12a4871aac943486f8912036a3ddc2a3054a3a823b5d28f10da0b643b488030e9a1dac3dd91f31d511eee9478ea1044607441258e808ed70b643b488030e9a1c04947924d0d561dac11491f3044616146ea8ed10006188c039863b08563b5a3b5c2d90ed61f2c3dd928f0d56397c7598dd310de18b4313846d092a47bc0d58ebe90df490c75b80fb0c76122443780daa48711c416fc42b09410b6e166800705921aac3bd839d07360cec11a834d0c4618ac316863b0926125411f824524960b6c171876910061b8c3968e3d05460b7a71ec05f1dba3b4493881af24850b7e02f82c90d5618ac24a8493091e023c16f9255035e47647ab8df51d363d8c07f81d300720eec00942dba496390415182db1ca6393c3b48e3d1b9210ac031880300721c0403952ab9d5e3d3236ec47d08f21b72953c0eb25554a7e08791d8a50f18ac2d9862685bf1aac311862b0c5a11b416f525981e60712308d25900c21c6c3a780c70c2208aa939c25b018e486c3ab4d8190261d52553caa71b02380291cc6ad0d563b548d08ed0a46f025c16086ab04d209b413781cf2471481e03091f30452163c76851eda4ba47ca788c8030e9939367208e251baa38260b5814c954f09dc1398e809207200c38047a980c22a9a375c5c91d691b9635686ab08f611fc36eceb523423aca309c05f018e497c0aa40a98d5a1b72003c86b1e423b9405486130dca001c75a46dd89ba13942a18ebe800f1aac35691a11d6611fc71f805f0f520aa4335865f06ae0e54058839d01b20b044818ea1000e023c6ff80c724f61c5475b86dd0c5e1d9417046e581523c8477282a910d61ab4355866b0cbe01841ab83950162034406c82c11e224684235802d07660f048ec86e51c9e3934720847f0b1e4a143a886eb0f4a0ff42128e548dcb493435586ad23420e7403082a91d8e3c3473381d708fe163c0d38225000e1d3470486e524f61c6478a80e9018d3c463098f10a38b10b47af519185820e5a757c6ad1d0f1aac43946e183ae018412d87550eae1b7437087650e9648dc16c4dfda3861a8a309c0a91c9221ac05480b10582197c79086ad0d5619a476385c90c26458c78e8f1909f213846a546139e4221ac05480b105823b1c2e48ee50d621abc3258f150c5e184a6c0c2711bf9338e0249190954f00dc03749038d5a069c0d78e5f1d7e3a1c90b4287a38a1a8a058c66b0cbe0d5c1cd40a990d63c8405880a9050e3c342c78ea88b1b3ad42c78f4c815302a42c647eb902a1c2a3e8d1ed05b91ea607480e11d6e49ec6ff458d90d63aa2054c86d016202a43f5924d0d5a1aac2c691a11e211636790858f03ae018477282a91e9a16343d4825b0eaa1d5c36e86e10eca1d2c8f9833b072a0e7416d82d90c5e03847a7927b1c1d1ea679086ad0bfe18243d4927b244a2c5a3d4c6b10d5e1ab43258d848b1b3c842c78ee50d621abc1398e0f24f6192c7a7862f0c26182412a8c708b0f0cec8f943618d5a1aac72f8e6f0b1e468473640a98fd621b492680b11dca21ac79086b10d5e1ab435585c906c2397c2c78e6d0b0e09bc13882731cba37ec028858d0152192c6bf40a9812602a22c6c09304de1aac316862f0c060b4c7388cbd088203c42429273096d161e436858f1cda075c03082a90d56096c3aa87570dba1b843b2874b23e60cec1ca839d05b60b64317860301ca39c45988dcb0882240a1b0cf210fd602c4772886b06f20d84436924d0b92163475f8b2d1d66161c2e486b30d621ab435587a903d609c414b8b128b1b11ec2c286b10d5e1ab435581ab1b06180c6bf864b0b7217046ba8ce30b1a3acc8b283db1d5d163635686ab19c60eec1fa84590f5e1b843e3852c86c33c843f585c910da49340588ee506f216241b0858d04e21ea635686ab1b06180c6bf85bf0b7236046ba857123961bee8a287ce8de33d3c5968f6a8b1b075c03085c905521ab4355825b0eaa1d5c36e86e10eca1d2c8f9833b072a0e7416d86031b05132632a92070f9d0d860588f210b1e16242c687eb0b9211ec436924d1dca1ac435786ad0d5606ac6c18c4f0c06) (q (ReplayFast.packedGroup 6 0xde499b805d0d564c6415b81d1263a09b41118169004200ac19d833f02be396a980c6ab092a4c049d0c2c726194c0624a81a925464e5c980939b165a480c7508ed91c824e7e0b7939d867e483a9cdd3991e9a3b44237936b1e9d4e6623b84711daa4dac7ae5397854e0ac47525301892a06a4046805d0d56031c38c88030f421d3498093971da24a34161931aa72f1ab424a854309ba06a40468b2d24063a847a28e40a4071aac1619202a51b01743558eb31da2025c161928ca6031ab424a854309ba01743558e930776100c1fd8585085a18ac1618ed89d273b549b58e92a5471254944c6ab26013d16083833f0c25385e2c791f89153385c04681a906be22a270bc0df01ce385a454cf77055e3d1435586ad23423d5c23f809911523bfc944939725463daa9cbc6af0d621aac24c862f0c9631c43048c6c91531aac35691a11e8a3ddc7ab847f055e0174063871510261bf438c88030f421d341218f77055e3d5c23f805d0cce197c75f85a703ae163c11588a907fa100419d833f000a137472c807102d205927a2c6ab0d5a46847ab842708563d148af8f6a85030adc140539381321ab43559393270d4dce04c86ad0d56120c07e937308d54e561fd9393876611a29a7c05d1eb64d3c7a45391806a027a9c7c58f25114e3602e91f2a717240c3ac5389891e3aba8cdc2e1233647ca9c2c46f00ba0eec9c2538780ba4e1621583fca70747cc3a4925126ef204c2c2876526ee188a74dc05d0d564b6c1368ebf03ba0ac49ae8e9aa703039406f8e04a6ff1ed424e537d8912490a9b8c6ab012e09b401086b30d621aac04b826904da036c0ee9370a6f70fec038937989ba05a40b053778c5a0b829bad21d01354dce01180daa6e303c414f536f812e1aac161826d005e1ab4247846aa6db16148fc4e9380ba1aac76a8f5d012e4b6c16180e71d254dae24486ab05864ac2749c26d08563ad40ee82b11d264d76063803926b918fe355862726263bc431f8f4ea6d33ddc2728e5a9c2f385c93d8f6a9e73396c79c810706be06329b3ce4b1ca24d969a59352a6231b0c988471f8e3e031a9b1ce5b08f639429b0d361055a0abc79493131e714d8697d8ec91da24c4c9875307a61e4c1a8f1c6ad0d56478a983cec9055e3ce296ad24d0d5a4c1c629818d020e4b52983d30706be390476e86c309ca14ca9afc0c726bb1c5440986fd00e54d6e215816b00e14d660b5814ea6a301749a8535789ca39429aac2db24e239e29a9c5c908b14c3e156930ea6a3031c38a88130dfa01749a7c03b084e01ca9a6c9030f714c4e3559312a6970d7c007818ca51301749445349a3423d8a9a3c4e50c254a869508f5b08ee3d929a2c715018d4d0e98a82a71d9147ae8f580c6a683075c8fc526f8d5a1aac23c847d24dd47ae8f582e0a67f1664778533d8d5a1aac23c847d1e564cee8d08f28a6730bcc1345337a66e0acc15a8eaaa66f3b041588f38a4eb49d47b153358d5a3b24999c6c31af94cc62c79284a65f1724627532d89f2107a8fcd1f904494bfe35592fea6534ca4114532b8b923b22994d19b05c14c9e40b87fd8ffa1952985c6ad26160dec1c08c52976b1ab45da8ca10712305a98ec05d26394c961af838ca647240c3b4532188663cc298fc05d00ed4c7601c806ea637161431553199dc24bdc74e531780ba491298ac2ad05463ba290ac05d24294c4e2d2862aa62317247b1419d806a00dc6ff819d1c451b7635686ab0db94c3e15a8ee0a61b166c315520f80ba49b43e5875104460034001920ea4db0174382873124d9479624091e4a4bb4974114530b8d5a2fcc1be8b9e871f1b0c1c7478b8fda1e2a90ad2150e294c26774833f1c89498615d839aa443498439d521b8026031c90d86de8ebb1f2c3ae4e838d563a0c761809724414c1e9838e78a5ef077497b530786be3b82982c2b71d414c0e3c787a68503024c355828104d14c0615e92ff8c7a189a90ed2af018d061e1af80c7243a061a97ecec306be3ba297dc09725b54be696e83a4a5ef1aac04b827f04d54bce02e80df25e54bd60b58e2ca5e7026c03892f192061c3212cc35f04b14bbe15d8396a5db023c12c4b5f8d56307c9668b5ea5d705c40b78e1aa5d30df41cf52e7856e09b296dc6ab25b54b9640e877f902e1dfa971c7ed0eb54b863c78712851b1d743e58710816f024c077828d016d4b7e90c8e62a5bb20243ca52db83c60afc13652d98f961ba296ace590d86396a8f4c0c723d201c2968c63f0c4d4b2622084b29013202c40452c18e3a031a8dace6910da392a8ccce4922eb21b473347bf902e1efa370c30706490b6e96082db1cce3c1c43686b30d5e45d4370866b0cbe0d528bac66b0cbe0d541ce86ab236a4b648ba46e187621b823aac75523320b6295bd1631ce11b8635586e0a47f08c41a94ee5824a0c92370d1b5183d0b6e95c839725824adc7728e6305b6397c15280610ed64894049800725721aac1ce91e101da0e6c06d833b091e12247378e71012203a437082d91cc21da41368803039e1d3411142db8ed6489404992b9247e0b6a772d2b90cd6197c355809510da4b248ec802b06ae09b416d8ee4a5834adc90c92d10cd6197c96a8e6925b60bbc96091b4a5b74b5473492d10cd6197c3558b3107124b0456651b58d5646d41bd8389197946d63558c0906fa2ef23bec39f236a) (ReplayFast.packedGroup 6 0x3b44a06c2b72811502e02e80c70e2a204c37e8073000647e2a04c6ab012e09a417c80daa5ab03e40e3440b87ee023402e86ad0d56034c06c846d08163cd479481ab2342124c79593371e42031c38a87171026205438487af08a6001496a94079d9250162e48456a5ab1aac14082690f4e382a205c46d07ee023402e86ad0d5606a496a9337018e1c5c38d88150fda1ebc3e493332342500c2058f6ea7fb1b0c7b14f6f8a5e114c7b1440b87ee017496a846d011a06a499b80c728064ccc38d87ed0f924ff4205843508421c64401874d01ae0ecc0088f6f09ba106c2c282249edf06a423685331edd500e38b88150e7206a404693192696500a9fec1a908da3afc760852f8d8614ba205c6ab0d5a468438b88150f5e4ce4a0193fd0d86360c674840b1afa17fc2e08d84a7fb06a423680d901a602349fe54038e2e20543d7846d011a114c8f153fd9d363d8c9a98edc8a671b0c29953398e2a204c37e93c0a667036406986ad0cce197c3558f571eb6169c3618c531b0635f41af85ff1da24ce46c252d5835211b406c80d3011a1aac24784931e9a3acc15880c70e2a1c5c40988150e121ce43d78453000a4d2c707ced1050209a470787a784de027a1fbc08d00ba1ab4333865f0d560fbc238842b0f4e4a2499b85a707ee3cd47558f210356500a1fbc7a725124cdc2158471011a061402e86ad0cd6197c35581a9018e1c5c38c871b102a200c3f687390f421f2420084dd01f20fdc04c846b004600b406d82b725aa0d4c0b343f78e32200c3d08717102a1ebc32f83ef0cce169c238808d07ee4e1c99984530b1937fe75082811bfd4cce7bb84df1ee50fde35683bb07ee3d8c9998f6488030fbc1fd840107660eec9f4858d1ec91e9e215847107de023402e86ad0cce197c35587a71e6a3aac0d593fd1e424cdc2d394038b1e031c6be8d790e2a5006300881326fd4ff606c8471011a1aac2478f2b07764b849fd9384a5c31e7c40a87af08a53aee70582811d911e9e215847107de1264046805d03521e9c99b8497018e1c5438c881310061bf43d08ebb09ba4b849fe816902f601c40028037270e38e42c78e22a7fb035c06986ad0d5605849cac02d08d14b8604681a900ba031c38d87ed0f921c5c40a873901b2034c0c286ab25aa4da474d826d09ca073c70b8e3e9d771c6440187a101a610ac238805d0d5a1aac9ca47a7835211c4046805d0f4e4ff406382b11d7e3a4e26f8eba8f4f123c0d480d901a610ac238808d00ba1aac9ff80c7055a0ac47498ea107760a0413483fb1bfe09bc3d392e127214ffe02e87170e32205440187390f424fe41fd53fd891e036423886ab0e2e1c6440a88030e721e849fc938727f7161431e8622a7f306a4046800f077606341af8e92a7ef1ab48b14f319e522cb47258f31020e069c0b7933f818e497c0a7532980ba1aac16483970736189c315839d067618b42c28599267e4ca475953f38d5a4fca233c4671e554fd635582a10c4e18ec75b82a51ded4efe06387150e32204c40186fd0f424efc1fd53f3a2c63cb29f6c42b08e201749f682a105920b0c7648eab03ae4fc41fd83b307764fa479553f18d561e743d288130f961ed43a884a1044a18b42c28620a7df0d341cd53ed88e21aac313862b0c5a45b62c2916ca7d71ab48b192191e594f9623f83ef0d5a150c26e805d27ca0ecc1dd93e90b1a471420053e98d5a1aac9f3c09908d547868f080daa7cb11fc356854309ba01741fd8403085a163c75d516d880245b425053e38e32200c3d0871510261ed421593850b1e3a949f0c62f09414f7e9548c68a7574f74046805d27563bcc31787d0a7bb0aa41598ea4a52b3b0c750858f25294f6e61e8c430c1230ea9ecc035013a1c2c40a87b727714f5e19f85c9174d4f5624384911e9d4f4e35691631ded4f4635691631c27384c1408ed6a79f3b841408e18a7431aac23a93a123c53d0e21684271e854f36218849aa6270b1c98953cb8d564e829e2c6ad2786150c26e805d278a041c0a7816f1ee54f263788e52a78f01749b653c59eb62cb472d4f45835202347a253c3892212547ad53c180ba4efe0028072a68316349a053bd80ba1ab435593bb0a8613741fd8403085a16143158f72a777121c24a8f6ca77310ac24d53b781324eca9dac0990d5a1aac9d9c48d08cd4a4e97d83bb2526121c1218ed71d8618bc16f529380ba1ab42a184dd25260fea9d8c05d0d5a3acc59684911c7e150c08384dd029e05bc75d53ad80ba4c2477d8e4502de054a747c0970e32200c3a6871510261d9437e82b500ba1aac77893ad04de09ac01581cf03ba088c747833b067e4c74727816902bd4eb615a86ad05ba18bc8b18f4ea757023402e80c70e32200c3d086ad07764eac9d780d90a8613749d683faa75f025c38a88130dfa0174355826d03ba39f401c8073275b10b475d53ab8776025c02e80c70e32200c3d086ad0d56163c20184dd0a86036413681cf23f14ea624893a781f2036a70bc05d1c2d4e8e15a808d03520174063871910061e843568ed51d424e9c7688b2d09224e8c72053a780ba1ab41dd858f08064e1426e8ed7274b121c2a153a38a86041c19f84dd0c253a761dd8e9d252f10b47b94e9d812e017435686ab07f601cc26e80350072150c70c8e9d01b24a5a98cc71910061d3438a88130dfa3b8404b92db1d82)))) (q (q (ReplayFast.packedGroup 6 0x3d8a995c71910061e8438b88150f5e1ce41fb92fb011a017435688a90a86137475783fb26964a4a454c08d1eee3b7445484551ec53d167a283f7057201a435680f911ae036a7a2d2191e893c362498f0ca6330fec00783bb02aa3942970c6ad18953d169708f45035249742488f289e8b4b841fb92fb1e8a4c1c046805d0d5a1aac0638717102a1ebc98c8ec91e523c848d094051e554c661fb92fb1e8a4c1c046805d018e1c6c3f687c925c21ab435594030a5e4c641af8c4f18a617243048c4d0b3e3d5c2468f4ca6333b742488ed0a5c34b840d48f06a5c30fdc97d8f45260e023402e80c725c21c5c40a87af26323cd42468f2b0776114a98cc3f725f63d14983808d00ba031c38b88150e721c5440986fd25c210ac982835f262306340008072a60b4bec76e848d25271c6440187a10e2a204c3da92fb26324a4c76a52e19e8a3c1c046805d018e12641f78529092e034c35686ab25a20d7c62993510d863d241e08468a5a31c6c3f687c90a5e4c627a2c3f725f6023402e8495092649747a28f291da24a5e1af82ad2517031c38b88150e72062a92ec1a903563cd27a2c08d00ba3d14063925d055a3c1a92ec3f71ea74bec7634f458856123c1fb82b90d563cc638a8901102616143da8c9b8c4618b425049018e32200c3d08717102a1ce49c2938727f23caa1fbd21907ed102e92e80c688030aac8f943f78d5a1aac1fb84011e5a03f4205846d0dca4b2c480933a88170fdc200840b17df4fcc79a440b87ee100479680fd011a017435686ab0356102c37293371e42031c38b88150f5e2404794806b23423cac58880db056e501a588c6ad0d56025c995890692033c8475586ad0cce197c35583ef0b1e169c47f89011af231346be80db0c020adc6bd8ec905d2095458846e58d560af4968440b87ee10047968eab0d5a199c32f86ab090a122479485a71e42163c6bc8d7d0c02191c6bd440187ee1ab4335865f0d561004236840b25121e9c8d08b2d06b64d8c64d86e5067e2fcc3078bee99371ab490047a78d5a11b435588732541102e23686ad0d56102c8f28f7708fe11ec9a4940e881711b4944440183520fdc046805d08161e9c9449337018e1c6440187a10e5a10049f293b108160fdc3d381a9011a01749449337018e1c6440187a10e5a10049f286ad0a8613742948f4522c64f22200c6ad0a86137402e93c5252e10023d3c6ad0cce197c35580d301b2121c2488495091a4eec9ea8eb71eba169c2c78d79189a35f42e4837d0c024e8c64d8d7b05ee09a2205c3f70d5a102c94487a71d7e3adc76086c301fa314c485890d01b60d7c98247a78352023402e83f708164a2499b80c70e361fb43e486ad0d561e9c1f791a11e623d4c1af8c4f2622314a7a9c06b1ea63da67b58edd01fa3dba7a9c1a90a5d3cc60d4808d00ba031c38b88150f5e1ce498c91e31d274d2c22947a78d5a199c32f86ab0b4e503c3d3858f11fe35e46268d7d06be1b0c3008edd281a35ea3d3c717102a1ce40d4808d1e61102e0d483f7011a017435686ab01a603642059337018e1c5440987091d264ccc2428f6b1eda1b0c629835f1dae384c13480350f4d3a4e0d4808d00ba031c38d87ed0f92199c32f83ef0b4e3d4c75f8ec10a673a4c2994f538352023402e80c70e32200c3a680d901a61ab43558f530b1e31346be835f07121b0c76e928b04553d4e0d4808d00ba031c38b88150e723cc6a099318881703640d483f7011a0174247848909263d7475b8f4f07760ac4063871910061e8420583fd085a3da2205c6ab27f50fde7a9840b1d560fdc046805d0d5a4b842a1928909ba4cdc7908f310d5a199c32f86ab07de10ac707858f0b4e1e746be94011af14b860468491092a12347948f211e56163c1dd92e127094db63cf9367902a1eba205c40b1ea711b4238847508de4a248f1440b83520fdc046805d0d5a1aac205854309ba4a2499b80c70e2e1c6440a88030e721ebc3d0872d1c1e3d4c9e293b100d646845968f4526ce4e8c07c8f6f812e0adc06d4f538d5a150c26e9289011a06a402e80c70e32200c3d08e0f0e2a204c3da8f53086a126a707c05d08561002205c1a907ee023402e8491092a4cdc063871510261ed420593b91d65102e04681a900ba031c38b88150f5e1c544098709091a124406c80d30d56102c21593c31e9a115c22985c9000a383a205c08d035201740638717102a1ebc38a88130dfa197c24a86670922169c24680d708163d349e08452881702340d4805d018e1c6440187a10e2e205439c871510261bf4356840b06be063462680ff001e0004083858f07f601c49bc8e5a881702340d4805d018e4e3c98c43f7811a017435686ab07ee102c99c8f6f1e6a3aac79481ab00d646847959289266e031c38a87171026205437e87af08a60ecc00893c108424db299cc6ad0d5611cc23792749edf102c1fb86ad25124cdca07806b1ede3afc76086c318a624341af8ea1056e4e9a7b7c6ab0d5a468404681a900ba031c38b88150f5e4ce421a94111ede0d7c62993fd1ee55046210806b011a06a402e83b300224db69b68418a6731c5c40a87390352023499c941128270d7c0c553fda6a64ff2a08c6ab0d5a46847b7c71b0fda1f2438b88150f5e06a40468f6f2631503e35686670cbe1aac7ab8f5b0b4e1b0c6be8c531b06242c2ff835f1b0a) (q (ReplayFast.packedGroup 6 0x126435786b10c9618fc2158e8306be1cca741d3e11dc101de24c83f70d5e1ac42d7864b04ae0fbc046805d0cce197c99b85a700ee031c0d48f211c7a3ba203bc3ef0cbe199c2d3933709321abc358864b08561ab438a87191026200c37e87a10e9a383c26e854319ce38f49b4806700ed38f63178e9c80ef137402e8ec126d201cc03b800302d2088c19d816499cf0fbc32f86670b4e1ab47748ea51e063bfc380c6c30b1e35f22d7c25708561ab435585fd0e020de416486270c5616c42d78ce92292339a380c25727961ab438081a924ba150c26e93ec8e03095c21583f7011a01743558701262a031c38a87170e32204c40a88030dfa1ce43d0874d0e660d7c755940b23e601cc03b8585067600140b4862b07f6035426e814b02ca392a480c08d00ba0fdc98a80c70e32200c3d08717102a1ce438a88130dfa094435692fd1146063407f800f0002041c1fd807126f23912380c3f70e0224049cb82a51d55240638082570856023402e86ab018e30a49b782c326362402614c08d00ba031c38c88030e9a1c5c40a87390e2a204c3b286fd0d563a84764940b00e6161400080030c420634111862d06f60b82380c3f71dd23b0c9b782c31db1095e24c83f70d5a1abc35886ab0e024bec12b886b0c9618fc61481a924ba3c84764848d0c5e352e79585c91afd30a61fb870125f6095c43584990d5e1ac4325863f260e10ac046805d018e1c5440987b527c23c82399c08d00ba4c4231fc6ad0d564bf47818c4f18a6180462842578e02036424a825724ba4fbc9294257891e125438092fb01b210ac1f783f700ba1ab432f86ab0cd218fc1cd833b069a13fc3998c290546326c6a58257188930a6215808d00ba031c38c88030f421cb498c8f1d18524d5a64dceff09ca3912399c3ef1dba3b5472083bb1c7a1394399930307f518fe24780d908560fdc046805d0d563cc424784950e024bec21583f7011a01747648edd0c7e3b0a380c42b07de12641fb86670cbe1abc35887010c96169c7418c9b03523c8474e862f1d2a3ba274ec6ad0d5636146bf86091af53a5602e8ea51d2a163c9284c9b87ee1c0400383f70e023a0c64d808d00ba031c1f7865f0cce169c24c86af0d62192c2158f451d3a3afc7558ec1091a0d7c9f1858d27bd3d161fb8e831d3a3aac9958ec09d3b0234a05858f1e413a6e774932b1e053a0e9ee8f2099370fdc35580d901a612643808c9b04d209b4137802f07de023402e80c70e2a1c6440988030dfa1e84741849727563a747b24e838d5a1aac2344c9b87de197c33385a70d5e1ac432592951dc11c0606c842b07ee017435584950e0203040d5925d1d7e3bfc1cb839b073a0cec58893831db92c4606c80d30d5609b413481cf04de48aa380c49501b20fdc046805d16220e6c19d87011d7e3bfc15280c723da3a6a380c3f70e02094464d87bb1cfb0aac7524c9b8e020364588839b0676123c046805d018e1c64401874d18524e3475a4c29811a1e7602e80c70e32200c3d0871510261ed421586ab270a161464d470181b22c441cb839d091e034c21583f7011a01743558c2904da09a40ee826f1d363a0c1528eb51cfa00e403986fd0e02204c401879d0ed24e141718585257d3a0e06c83f700ba3bcc74183bb007201cc37e88130f3a4a041fd4e9b8d560364069842b072e0e74614826904de0174063871910061d348f78e9581b20e6c19d80d31d2a3a92614c05d0d563b0c75082a5018e502c9bb87149623125406c80d30856023435686ab16223afc79a82b11d36502c76e858506be188c2e08c289623123c06c80d308560fdc046805d0d563d14588826d03ba3b647558ee91d120a949ae4ed988560fdc046805d0d564e5c76c4f45891e036421583f7011a01743558f31a62a3b6679880c69623123c1fb808d00ba3b0c764863f854e031c9ff84df1db10fde35686ab059a0fdc03482b9162211b47a292ab0c7e3c8423d929301fa036c486860f120d4aae7a2846d05720fbc23b929326e61b9495052939d5e3d727a2c46d08e211d423791e326264aaa588cf45162206a490c93eb24b92c4690c92931e8a0fdc15c92fb00d20b34046805d277218fc9b080c70e32200c3968b1126964c149de4b119e5a3c8407e93731622036a982c6ad26094ef63568ee11d923b5c36180fd121a036a9dcd3d5252e4b4497f938f26564cea9c7cf2d090a3ca2995c6ad06be1b0c62952ffa52e3db42428f5aa5a33b5c2428ed0a52f12242498f4ea52748647a283f705724bec046805d252e4bfc98380c70e2e1c6440a88030f5e1e849c792d1265622a47579293238a0eec22a93bca5a3023402e83f725f60ae47a2929725fe4c1c06380690d5a4b44982c35f18a6229436180db01fa3db294bcf4507ee4bec046805d252e4d8c98380c7260a3cb42438f34a60b1c5c40a87af1e8a4d8c1fb92fb011a4c144548487091a4eec22a8f5ca6c712542448f6aa52f3d141fb82b925f6023402e9297260e031c38b88150f5e4d8c9c7cec91e5a3c849b984551e554d8e046805d018e1c5c40a873928264b4294bc08d09123cb494b8ed6a5170d7c945535189f6150a588cb111e554d2e15c92fb00d21ab4355933b0a864f14757934906be313c45285c927523d329a4c4dd00ba3b442788e411db2041c0b7814ea6771ab43558f571dba3ddc8d0835f265e) (ReplayFast.packedGroup 6 0x1f44170826f261609ac19d81cf0445095e32f866707de169c35686ab1852163c12b8e9c98530fdc03b8b2b07de023402e80c70e2a204c37e934f182f111c2594b2f87de1ab477092070b1e31341c48d7c91530fdc03b863f1656197c33383ef0b4e1eec046805d266e031c38b88150f5e042c35580d301b2121c45485af84da16bc13448a99dc222a42c793349657197c33383ef0b4e1ab435786b10d563adc3258f6d0b1e095c6bd490980ba031c38c88030e9a1c5440987650d5647cc9e38381259d18fe03b863f0f7706a49f9925c8c7f18fc3dd83f7262a023402e80c70e2e205439c890928263aaa484c71910061d34244805d0d564a142c289018c7618823ddc3f700ee1acc356866b0cbe1abc796835f06a60ec49858c168c7f042c03b83f70d5618fc244936b27ea3b240d48c29084218ec31380cd096518fe08580770d563adc76b8f2d0562025c161826d04d206a42d7c1cf04de39f2085c3f70216001c085807707ee4acc77b410b80ee0fdc77b808d00ba3ba40d485af1e060ad406387170e321c6c40a88030fda1ce43d7872d0f92042c77881090c7e4bec9b28ec28c7f12147748f0303523a943dd852f1dfd042e1fb8ee90352023402e85af1e060ad4063871910061e8403b863f25f6042a31fcf031dee339c24393e48b5f0fdc03b8ef70d5612242d782c7256116be03b83f71dee122477481a9011a01749cb80c70e2e205439c85af1de2480c97e818a8b5f0fdc77481a900ee3bdc9b5810b9d8624042168efa80ef0fdc356866b0cbe1aac03b846d018a11c423a846f2672478c9d093290b5e46845968f2b1d6a042c98045af88e211bc99c93b51e99042e1ad8e5106be0cfc5cf41098d5a1aac595407787ee0424003849907ee1abc35881090c9601dc046805d0d5a16bc597810b25f64c1c6a581a9018e1c64401872d0c7e18bc3998c5126760d7c9a485428c7f042408592fb260e023402e807709320fdc35786b10c9616bc6a581a9018e1c5c40a87af0e722422085cb2f0b5e12641fb86af0d62042432580770d5a18fc71e81a9034e042c92e4e3d82124cdc2d7849907ee1abc358864b00ee023402e86ab1d123c847558d4b0c5e38f404b85850fa247e413792c49d13042499b808d00ba031c38a88130eca16bc24c83f70d5e1ac432586ad1d1218bc6c28c511d270df41704e8982124cdc046805d018e1c5440986fd1d0601cc21a8f729d07023402e80c70e2e205439c800103112cbe2d7849907ee1abc35881090c9601dc59792fb260e352c0d48e829a971ab43558f211e523b2431791a11a953a0e046805d018e1c6c3f687c90e2e20543d7873925f612641fb86af0d62042432580771d06124499d852f12113a0e3568f5b1da218bc1af8c50965f16bc24c83f70d5e1ac4084864b00ee18fc248925d0d561ab403b810909320fdc35786b10c9616bc31f91a1266e0364069808d00ba2cbc7908f2b0c5e35fc3e885c904de09a47644b2f80ee042424c83f70d5e1ac4325863f0922036406986ab165e09b413481cf04de39f476087331d7d39f6046805d018e1c64401874d23de088c19d930a965f023402e80c70e2e20543d7873909320fdc35786b10212192c03b933b0e6624268f18e931dc11cce356862f0d86361231fc6670cbe3d6c2d38e3c8b5f12641fb86af0d6204243258077011a01747748ef11e0618fc0d482b5012e4b6c0638ea50e32200c39685af0f761ccc77f47bb8d5a150c27884dd27591cce0d4808d00ba0ad42e5c0c70e361fb43e4852e8b5f0fdc04b92db1d4a0ad40d4808d00ba1ab435580d9092209b477f81cf0d8647e46c185ff1b09042603b81090b5e3c349e545af87ee119c2d793290f760a949018eb28b5f0b241cd833b011a017424a84931d663d5c15281ab246e031c8f68ed088cf3bc4249920326264ca473e8ec2821301dc1fb808d00ba119c08492fb27964d0c24a848f092649747a68f291da2031c38b88150e721ebc749410980ee119c35685af021206a40d3925d1e52042e5978e4a821301dc23385af011a017435581091e523aac90182a51d92075c9e3862b0c420344066862d0fa209bc13982711c1648ec744410980ee119c2fe808d00ba1ab435582a7018e1c5c40a87390b960d7c6278c53031a003408581090e6631342a986850ffb164499387dc8e6716649e38eb28b97023402e807708ce0a9c063871910061d342d785cb1da230a40358599084210c420c83bf1d99172e35582c3240618ac2c2928c8b5f023402e86ab01a6036424a849324ba3acc79482b1018e1c5438c881310061d943a685af0b0a188c31687d105c209bc9858269067647cc76845af9d660174942928c88cf17f41fb808d00ba1ab43558ee91de206a48d0849324063bcc9898ec325fa3a949cb81d7189e314c9e380c70b96313438b8685102a164439c87dd031a205c08581090ff901de24c83f70d5a199c32f86af0d621aac1f785af0c9601dc4358f210b4e38f474e8ea50b1e095e9358d7880ef12641fb86af0d6216bc325825708560174356807725f618fc233925d1e42150c3178e3d09ba45b2233c5af00ee4bec98383f709321abc358864b0c7e095c046805d0d5a1aac0638717102a1ebc3998f211d9218bc22a890908cd1cce2d7807725f64c1c046805d018e1c5c40a87390e2a204c3da86fd07ee))) (q (ReplayFast.packedGroup 6 0x1ab43558e6d0c1e3b4231ac0770d5a1aac7378ed50c1f47c40cb43f7835a06c472c886d1ced0e8e048879c8317031c2c287150c46204c316937e816b017404886ef270901de03b80dd01ca039c05a818b27023bdc049800704af0b2424491e08317486405ac07701ce039405a825703164f4c74d8efe8317090c12b807701ca037c07380b50316037435686ab07ee382c790809324f63cac2e489050b5e121406d82e505da0bac5898d7f193a0e8c3cc879b0ff218d22d7ceab1e421ab4333865f0d56169c794858f1af10fde03b80dd0d5a095c1af88a51146039c05a80e501be062c1fb80db0cd6197c2d743f78d5a314c3558c4f0cce197c24285a7189a1824790425780ee039406f80e7016a062c356825727024f4c7748f031d86024c77f92db0d86339c77883f722ca3bb4220927d19d10fde03b80e504ae02d407393d301be062c9c080931d864b6c6738ef1090a037422085b30965095e03b80df1d76090c03b80df1bfe039c9e880b5279e0374356866b0cbe095c1fb940f00d63da4361890d01b616be17583530e710fde35686670cbe0fbc2c785a711fe35f43618f6884af01dc07280df01ce02d40c586ad0cce197c35584850b4e4ccc2c78d791afa18043238e9c83171ab43558ef71e5a3db4709835f2656313c7b585c91eba123494940b580ee039435986af07ee12243728ee911520fdc24486e500ee039c07282571dd20d7c35680dd2702024c45180db058e3a9405980b503150fde03b810b81ce3c5203bc3f700ee042c003452f80ba466a085c10b00ee1aac23682c9250d01de08586ad0d5614bc03b91e50b5e1bc41af8c4f18a6183c8fa46f1821601dc35686ab259646843d340778de201dc163937c80ef042c03b87af267a2fba3d7c6f10d5a458c3dd852f02160fdc35986af0f5e22a61d887388f5f0d7c3d78ebe8f7714bc1af86ad0216312c36e87af0e7206ec52447af818603140c5c08d00ba0cec8f987510f961cfc0c546f18a5e042c23680770d5a19ac32f86ab1e5a4f2c1af8eb70f5e3d3c8d08f5d08f24f24378833f06b62e7a3d7c10b00ee11dc23e8f5d276a3daa39cd30b176914be08586ad0a5e47942d7863f08fe11ec8b1871d8d5a1aac93a463f8d5a47d22d7c10b00ee1ab43558f6d08f61e9c8d08f5c8a5f042c2978ec90b5e48e4228847926023b722d7c47d27324ed476e452f88da4dbc901939a84af3bdc76182c326e1042e1fb82570216001a22ac05d1621042e12b810b00ee1aac164839b08aa0a8c29785af091218ac11a86ab04ae0b2403b839b02161154151852f0b5e1224313862d072e0e74046805d27ee3afc0d591ea8b5f0cec0468eb7069a4f2c729929726c6041c0d393468a5f042c22a82a304ae0b241cd833b072e0e7403b808d00ba1aac8f987510e921f2c409871d0eca031c17081ab0c5a4d8c313445584ae0b24085807725660e6c19d8397073a01743558ed7012e4b6c902826d1d6e09bc0e782a52455095e085807707ee023402e86ad0d561eec12b92fb2686031c38b88150e721ebc29785af08aa18fc7908f2923423cac9a9800f031118fe3dd863e88ab16bc29780770f76023402e810b07ee095c97d9343018e1c5c40a87af0d5a1aac4548f2d1e4211549528f2a915316bc03b87bb011a017408583f704ae4bec9a1928a8b5f3d4c12b452f80ee1eec046805d02160fdc12b92fb2686031c38b88150e721aac16385af0c7e14bc796463f811a504a2d7c2c725f61aac76b852f89124c3212bc0770f76042c046805d0d5a1aac31f9337018e1c5438b87191026205440186fd0eca1ce43d7874d04ae14bc2d78f2d1e523aac79091a11e564a149a98585076e459479245af80ee09449dc93370d5a1aac1af8c4f1d5e16bc375c6eb1d8116be03b87bb011a0d7c0c6800101fe1ab44518c5300ba47cc942806f067635ec0b4815f1e7114be12b80770f76023402e863f266e031c38a88130dfa042c1fb852f1e5a3ca49c78eab1d924dc406685af22ca3c9401d932100e516be04b86ab0b0a47e422081cf04d609bc3e8862d096514be12b80770f76023402e863f266e031c38d87ed0f921c64401872d0b5e3b049d8852f1d7d16be12b80770f76023402e863f266e031c38a88130eca042c1fb86ad0d562cac59780970b5e22a406a80d90b0a30a46a58d7b1b0617fc6c287d10b8209bc20c802f04d535ee35686ab0c12180c7498c4e9a971c6c3f687c91d1e14bc7ab4c29811a0174063871510261bf47ad8e8322ca01cc7a484331ee52cbe12b863f00ee0fdc35682cb1dc248e476893b908a201ac9d1933b0d86243407d80da96571ab435786b10d563b5c3258f6d1152161493c8e9c9153025c063871510261d94355840b23f20cec0e7930b04d609bc16c45af812e042c35585ae84af01dc3dd808d00ba18fc99b80c70e32200c3a68717102a1ce412b88a906be3aac9988f20915302340c542578cbe18fc33383ef0b4e4cdc03b87bb0216023402e86ad0d56095c7558ec91e42025c2c78d7923f235f40e786010a6709ac13787d084af01dc31f87bb011a017499b80c70e361fb43e4871910061e8412b8ec11d4222a49f285331d7d22a606c93ae84af0fdc03b863f1656197c33383ef0b4e1eec046805d266e031c38c88030e9a1c54409876502161aac4548b2f012e4dc406682570c5a) (q (ReplayFast.packedGroup 6 0x1fb43a7822b09ae161479e843d083130a64368ed51c8206b4589471d80ba396c7708ec1035a0cfc8ff8c2885d30adc3568095032e043c07f886d00ee0b6c02e83f712522c4c91c871d1d6a394471981d70d860cfc0b58bad029a09543978ad10fda0ba43a78c0d0bfe08aa589c6ad012a065c08780ff10da01dc16d805d012211ec2e48ea11c4a39040b5833f029a1cbc3f6871b018e037c9168e00925301dc1fb86ad012a065c08780ff10da01747708f771852023c8f2872f0fda1c6c6a580c6924f01dc3558e6d0b9601ac04b82b704d20bc406d47f987164cdc04f807700ba1ab435587f90a8613744938451013211ac017802d0766476473c8e5f06c211fc20187a50f961d44973807700ba4a147304927813e1ab43fc854309ba0fbc1c593370cbe19a4493886d09f5249e1f792a100ee017473c8e5f1cde172c2c783bb25ee100c72e87a503a21f2c3a882248ff3197c1c5866707de169c99b809f00ee017435686ab07ee1fe4228809908d600b41d983c123b239ac73c8e7706c2109c23f86c307fa24a43d088030e32031c06f810b24f637ea3fcc65f0716199c1f785a7266e027c03b82db0cd619a49508b13124e21b4451835b09fe0adc377808f1af617242c68f631ca21b0c3fc4d7b8d5a02540cb80ff10da01dc1fb8e5b26d23b0419f86131a97037c59549278cbe199c1f785a700ee39c473c8e5f1cee172c07e86c30b1e025c15b892701b52c4e1c583ef254201dc1fb9337013e0b6c02e86ad0cd6197c0738d4b012a21b40cb88a306b603fc08782b70dde2c4c04780c70e32200c3d0872d1c1e30a4272924e9a97039c1f792a100ee39e472f8e6f0b1e02d2451c6ad1145172e03b9354813f090c03b809f19ce0fdc06c80d307160b6c35686ab266e172c97f8d4b10da065c01580ff021e09b496885c91af646849b98f4e9af7313408584851e99352e73884851cd9339e06c80d300ee0b6c35686ab090e4eec2468e711eba065c2e4802b04da3b5a2e5c65f0716199c1f785a7013e036403b86690b964dcc7b68e711d6e3dac2c7886d0d86394c27f87f989ca35822e5c07707ee0e2c99b80d901a60b6c356866b0cbe1aac2e5886d032e0d6c01580ff021e09b462680df0dde2cac2e4922d1c211bbe32f866707de169c76e88a50ff1172e23680d901a601dc16d86ab1cf2397c737927101220a041368dfb039e037c70b409f848601dc2e586ef07ee0e2c99b809e8ddf036406b80d300ee0b6c9e193a9091a1bbc2e48f4c813f039c23680d901a6017435686ab013e21b40cb802b01fe043c1368c4d08a2468491c8eb31c9e38c4047833f02d6496a626c46d00ee0b6c02e8b2f011e031c38c88030e5a30a42e48eb51ca22ed47194c2980ba396c71c8bb51d812cbe23680d901a6017403686351d423904048833f018e497c726409f81ce11b406c80d300ee0b6c02e86ad0d5639b473c91a124e239bc97b828104d2024472e8dfb04de031c01c92af013d172e1c585cb0486184606c86ab01a61ab40cb802b04da043c07f886d00ee0b6c335865f06b62cbc246861117df06b472d8e510dd717247204611a61e039c236807705b6017430888a5011e031c38c88030e5a1bac02e858f1cb638e45dac33f1c1118461f7865f0cce169c073846d01b2034c02e80b51eca3ad431a8e511c66075c0478610965f0fbc35580d30d5a065c016849908d2125a595d22d1c312c4e03b83f707de197c33385a7261e01747bb8edd1d7e396471b808f0b1e075c308c33f02d6184460148a59dc2163c75047f99dc23a8472086c3067e300a2e5c0e708da01dc16d805d1cf20ad43fc92fb249a49c424683f70b9639da3fcc0771cf20ad421580e708da0b6c72f858f0ff249c424687a68ff301dc02e828124fe37ea3d3c0771cf2397c2c783ef0cbe199c2d382b501ce1264236805d07ee125c73b86c31252031c38c88030f424e4a1c5c0770d5a0af4372810b071639a47968095032e007c9d38077236a39a43568095032e043c717816b25760174236848f092a124c7958f351e520eec3d3438b87164a223d7c6ad11ad0e2e372810b00ee1ab432f866901a611b4247849509260fdc3fc87af1ce24d8c7ae886d032e024472984ff01fe13946a68c45071622923fcc077092a0fdc249846d01a61b9408582bd00ba1bbc04782ad018e1c5440986fd0ff11ebe03b849507ee124c247846d01a61b9408582bd0d5a197c33487af0c6a39bc7b1808f055a21b40cb8e5109fe03fc2728d4d188a22961c486128f5f1ebc97d8077092a0fdc23680d701a61b9408582bd00ba1ab4452886d032e00ac07f810f11fe16149c280b50f460ab43f68edd1c8238943978b1189ca4d6247fc66b0cbe0d5411c48a58f5e4bec03b849507ee11b4372810b057a398415683a28f5f01dc24a83f7091e11b406986e502160af435688a51d6a18d47378f630562023c3d748a580ee12541fb846d01a60af435686ab11fe065c015826d114a0ab4482c2b11d412296372810b057a1aac45248ff80ee12541fb846d0dca042c15e86ab1cbe0ac4452d3fb0169228e04a8197003e4e9a3fcc07700ba1ab4736886d032e393c0878e310f7700dc0b5806e8f5f21b40cb8e5101fe0cfc9a347a788561394038879d87f61bc690f86fc8dcb1224372460f80ee1ab43558e691d92025430746ef80ee) (ReplayFast.packedGroup 6 0x27c03b86ad0d5e1ac499b818b012a21b490b8197021e0ba40d683f71c8a396c72784910a7e458c0da864b1ca6395431792eb13850ba604f80b501524cdc0c586ad012a065c08782af10da1ed405a9337013e02a40c5886d0cd6197c1ad82e9071611e423d846f0c7e3db21c5d2c701221ab404a8197021e03fc157886d00ba031c38c88030e5a0e2c048805d04de4c2c8f7438b80ba39147148bb51d490ba63568095032e043c07f886d16261c720c5c0771cf2172c7318e6f1cda397c048847b031606b41fb8b2d1c75062e072809700ee0b6c02e86ab018e1c5438c871b1026200c3f686fd0e9a1f240c58e3b067e102c11185ff039e14ca0c5c0e500ee2cb473b86c30316043470e87a902e239ca0c5c06b012e01dc02e818b263a01bc72e80330076077401883bf1cd5062e03b8b2d1cee01ac0b4816109ba14c2054c0b5013e01dc16d80a925f6172c43682af17de172c3568095032e043c436930f07de4a8402e818b05d23b547288e33011e00dc0b580c70e2a204c37e91c500e10ba6356886d07de197c3349351261e017404880c70e2a204c37e807705b621b43568095032e043c2438ce707164f642e48b2a8317172c3568095032e043c07f886d07de4a8403b82db00ba062c04880c70e32200c396819d05d217249b493591c710ba602e8e2516223b720cec6eb1cb5062e02e8ed51ca238cc7b1808f02d6139499f40a987de02d403b810b10da02a41fb82df0c22339a054c09f016a4cdc08586ad012a065c08780ff0056197c43682af07de19a40ce9351016a4cdc04f810b012a21b415786ad032e00ac07f810f033a0fbc950805d0dba031c38c88030e5a02a405a809f266e042c43686dd0d5a02540cb80ff0cd6197c1ad82af07de4a840c582e9258e09bc30946dd8cd2197c1f784ff0cce169c0488f651ca23d8c2c684e511e9184e1f7865f0cce169c02e8d7b23de1f442c792a906f6102a174cef32612391464d80910c25062e085809510da0abc3568197005603fc087819d07de4a8402e818b0dde24a40479340833b1aac06c826d1899042e03b8e66816b02d49e5810b016a027c03b86ad0ff202544368197055e043c47f82c3033a02e40d681b107ee391470d8e41006e48b48b18e551bf24f249758273086a4bca0cec09f016a042c3fc809510da0abc3568197021e23fc16180ff272e01740ce854309ba1b747508e3f1c463ad4047816b029e1ca439788130fda1bf438d82e9018d1b7605a86ad013e042c3fc809510da0abc0cb801f021e00b49cb86ab0dba188493b860e8dbb02d4356819d0a86137404f810b0ff2025443682af032e043c47f82c301fe4e5c02e858511464a1404781d70ea24f1c3e587050e620ba4728833f02a90ba6356846f22c60ba20cec09f016a042c3fc809510da0abc3568197021e23fc161939700ba1c5c750819d1c7e388c75f808f02d61b749224717813e02d408587f9012a21b415786ad032e007c08788ff058600b49cb88a30c1e249c4848716924f197c334932c9213075c047805d0b0a4f1c94284790ea2396471b87cb067e05ac93648ffa72e1aac31585991d660b7c307ce4f0c1e38c2451ce250c1e39023fcd39700ee1ab47318e6f1cda397c07287f90a8613c471d8e73035a4e7a3fcc0771cda480c73081d705b6024473180e500ba1ab435583f71cee49bc9e389090c4218b43e8825518a5042e05a93cb016a0fbc085886d05be027c15786ad012a065c087939724860b0c0c587b59d6a1c5e7288e330c1f0cfc0b5920e85bf01dc356865f0cd24d441fb42afa45a4e020c5c3bb08ee02449cb86ad012a065c08780ff10da017406387150e2e1c64409881510061bf436f872d0e9a062c15780a99c7e388c0549358855f1ab404a8197021e03fc436805d03ae004c01b8e1b067e47ca0c5c6ad012a065c087886d1c4a39041578ea0821702d403b8e6f27960eec23b809f00ee398c15380e51cbe490c1618e6103ae042c73986ad0a86137403b805d085a0fec9f892b6821701dc72f9243058639840eb847701220a9c072805d0d560fdc06391f90e2a161440986210f6a18b431d82df1ce102d604f807700ba1ab435580d301b211b424484950926042c1fb80b510da065c015810f04da0e8c0c58f4d1c9e38c4048803702d649120c5c09f01b2034c35680b5032e00ac43680d70316166c47f43a3a62a4d0c761438b821601747128e411dae00dc9ad418b81b21aac06986ad013e02d40cb802b04da043c07f886d00ee12541fb8489021611b402e9397165e023c063871510261bf4174818b1d6a39441578e3285d3042c75b8e531c6a0abe0b587a8831711b404f939700ee12541fb8489021603641d140b580ee12541fb84890216124c23680d900ba1aac7318e6f1ce239b41538091016a10ac0c5409f80ee0b6c02e86ad0d560e2c04f8e69236a3c8404a8197257600b40878e2f02d60ba404782af0b923cac8d0846b1e5211b4241848d02163cb479a842b035e47a2174c09f0c1e0adc764409f87161ab4355809f05d24bec15c88a310e6172a174c09f00ee1ab435587f905d202648d0846b1cda00b40cb42e98ff20e2c99b809f00ee0b6c02e86ad0cd6197c493809510da065c451835b003e00b407f810f056e0ba42a184dd0e3a30a42e48eb51e9a394471981d7067e05ac7af81510e5e))))) (q (q (q (ReplayFast.packedGroup 6 0x1dc05a80bf26aa065c129809f0cd6197c1ad80a90d5a1aac1af819d1d6a39447b2806103ae041c19f8bad174e1b0c3048f63045612442a1875109ba1f2c3988154833b0d7c335865f06b61ab43558257189e06742e4833f1d81095e1af86ad173d094e03b809f0cbe02fc33385a7032e4d5433580b506b60d7c1298eb51ca23d942c6833f1749094e0cb80bf26aa19ac32f80b506b60d7c12680770d56374c6e493d71bed065e05f93550cd6197c05a835b015201dc3568dd51d923a847208ee100c2041c19f819704a612442a184dd02aa1cbc3f6874f048e3a040e8822284a71ab476e86c317e5065e35686670cbe3b442d388a517d902fe335865f016a0d6c03b82bd032e39a46e5806501ea02fc24987af01b502fe72f8e3b067e1ab432f8669254639b427f80bf1ced065e15e80b50d56065c925866b0cbe0d6c78386690cbe4a8c27f835f0d5a1ce45cf8c4525c207044c4814b1c91065e15e866b0cbe0d6c03b86ad1baa3b247508e4100ca03d419f81970926223c06d41979c821ab432f866925463b4427f8edd017f13945ef40b59d8e02d405f9354831700b41f5410b85d6036a084c2ed01b502fe12680770d5a1aac6f08de91bee0d7c99740b5a51201dc32f8669092a124c05a80bf1b9502d624984951d8e197c33480b5017f13d40bf80670cd6197c1a98164816b125437280770d5a1abc6f0835f0a96312a054c0a9055a0aac75540a9920a3b2204fc24d1bc101de04f9219015201dc084809e8153027c03b92fb01520d84916922505b601dc04f836110d602a404a82c500d2485c1cb839b036e036c24a834d016a39140d78efe8153027c03b82c507360d3497d80b524aa062c2e54077813e1ab435580bf013201dc4368197005a11ac06c80b080ef02fc04c80a9016a02cc060809f00ee1ab43558e5f1cc6042c73082c1072e0e6c136839d067600bc22a846a821702a403b8e631cbe02fc04f8007016a02cc060809f0d560b2424783970736189c1ce833b0c5a14ba05fc0bf0152027c16f800681871fb439340bf815202d405980c1013e01dc02e86ab1cbe398c05f8097240a0b04136826f072e0e6c0e7923c817f01dc73780b50166030404f86ab0b963984164839707360e7419d852f017e18b43a886270c461f2c24484930b0a1e9473893851cd902d604f80c3016a0d84084d38910d502d606180990d5a1aac05a8197005a11ac06c8108816b030c054809f00ee397c73182a5016a001a061c09f01860ba490c82ae8187027c06182c507360d341cb92fb02160e2c04a9217253e0d84435922d036e489412b83a304a60b6e553876a84a702ec04f807705b638a47618e0508ce3bdc01b816b04a610ac97943a39c8a0a8c720438b813e01dc73082a325bd042e04f80c3058a0e5c034805d0d5a042c04a9217032e4a7c07f81b701b611b41c580c7011e024431a438b813e0b141cd833b00ba1c64401872d07164bd40a6438b80ee46621b0d219013d030e04f866b0cbe030c174886d055e0d5c93042e981ca027c03b92de8187027c06182a1021621b405842df813e21b416480b08187027c06192b9021321b4058809e818702a403b8e631cde397c061847908de39dc9fb8e70818701dc7378091013e017406392370e32172c730880305921d342c3839a8153027c03b866b0cbe0aec1cd917506ad027e03b86ad0d5602a47348095032e00b404f84691e55027e03b80a9236a39a43568095032e043c717816b013e0abc95d82db0122030c75592fb1d920e8c2e48f2102124c5c0d78f35031712549e5410988da11dc9898f288187024403b80a9236a39a43568095032e043c717816b013e0abc95d87a90dfe2054385922d013a382a054c09f00ee1ab435580a90132030c03492fb07464e2408493b307ed042635586ad2342026403b810905be39b2084c6ab0d5a02640c5810905bf4e540cb410980ee01743568e631c76493473c80e508fe031c38c88030f4204249f483b3078239ac21383fb09ba13942a18e76831701dc02e886d1cc6493473c80e508fe031c38a87191026200c37e87a102124fa401683b3078239ac01d842726f5042603b8e791cc61abc3588483091a39c432587331ced030e35586ad0152468403b805d021202cc06183f7091a150c9f482df09ba0ecc1e0886d1cd639b47a1803b0f3a01ca084c09f272e1aac35680a9234202642288077031604247368eb301ca21b40cb810f0c1d062e04f80a9272e02d435586ad23420264335865f0cd2062c436819706b600b42358611090612347298eb71eda3dac27f833f0d8613945f4418ba72e02d4228807700ba39e47318e5f06c211fc072818b27d20f047358427281649440048224831701dc241848d0f4e39c205ac6ab0d5a468403b805d091e4dbc9f4802d078247647358e631cda397c9268e610076109c07280730dfa204c38a8749018e4a142388585120239c2054c07705b602d40c592fb0b9621b45f780b503164bec2e586ad012a065c087809f055e21b498780a900ba0ba47288e331daa00dc0b5808f242a031c23693a123ca3d748b18f6285d302d40c592fb0b961ab404a8197021e027c157886d261e017404882e9018e11e423d846f24023dda174c07705b64bec0ce805d0e2a204c37e82e90b921eec71242e98e2a204c37e805d0f7638e20c5c0a9016a) (ReplayFast.packedGroup 6 0xcc2374c72f0dd1375619f8101080248440a642ed85da43d26e9c3c507c90ebe1d783ad0d81373e18983309b97124420f4dc9887a10626e2c545039936163dd80709b07040c0c44d7b80ce036a6a5c6490c861b02673c0df006a01ba64dc5450395314e1af81a903191d160e9825b0e8a07ea626c137027e04441984c458c52189c614c5610bd52fbe1da83fa97db185c06d471d8dea1c725efc3c507d12ed624a88fe965f0b248c14b2d8ab617aa595c09b024e1c943864b138bde17aa480c901024d2c461838362900712f44014aa7890a105a4e1c14f231e1b9a4c4c4850961191632286410d8124a62928542924f095c0c44293819a0e5a148c29305221b02484c3bf07c9241601783e69203491c39048ff859218a247ac12d040200c2454c5eb0ab615a410d48a581ca228e139878c90db13bc3d441e183c2086a435c0732416100240dc90300e5205e2498815877e10623e5c0e5086a1f2a409c1a71017041c0c448038dda1db2400c02b02c11ffe06c83928ff717cc14b4299821a057a14ac2990d7e0a523fcc3bf087a0fa23fbc1a301491fb607692488fd300ac08b833304351f8e1df83e88fc303c425947df8be60a6a308c08f04e2074c30847db81f6071a3eac47d09be0fea3e9d38b00e51f463aa83a0878b0f141e186728f9b06ac3b147cb8c5e11d424e47458e8a1d623e4c2a50f5b038401f82770f591f1607d84b08f830d640b047bd80aa04ea3ddc6ff0fd602723dac0e1054a00fc0e8827704461d2c3f5809a814f013c05343598d360d4a1a8c3510cca0d623d9c2290f5f4a441fe4611854618423d6c08b24d11eae03091f88817018420547a980d6462a3d3c049027514be152852e8f43018c92844f789ee13e23cec3c72319096604782588f37039c9e6479981164bca115c06b04551e3e23893868f1b022c9c8478985564a6a039c05d00e501be02e806e80eb017403a407180ba01c2111c0610445096e047825a831302340c4418d811a06321ffc06307fd0ff603183fc8137022c04d43fb80c60fea201c0630805089e030822684530184114415580be05520a7c05f029d054602f815082a7017c0a9414d80be0532229c09108a5115e0488456813b022c04e425d811e097222cc09108b11e1640587de8ef3202c3bc477590161f4a3afc8170ebd1b8e40186e28e8b200c3a2472590061c923b1c81326891b6e40986da8eaf204c3d647558f361e623a8c79b0f091d363cd87748e931f343e047478fee1fa23a1c7f70fc11cf63fb87aa8e731fdc3ea46ed90361bb239bc81b0fc51cce40d87da8e631e3c3de472f8f961d1a396c7ed0f911ca63f687c48dbf205436f4727902a1d0a32ac8010ca91c763ff86548ddb1fec32a40138dda004a374c6e900251b9e37380128dc71b8c00946df8dbe004a36dc6db0025100603084008e37041c02f92328e33025c8d34285812e0a1238bc0fb22f1118e04c8462815b024c05643358cf20cd219bc679066d119604c846488d3026423445e78d56179a11cc069047109b604b826c84cb025c1324267812e099a134c09704d11c5604b915684d7025c13545218d5a14822f5c6ab0bd5148e35685228a4b1ab4292451f8d5a147a20cc06b0831057e033815e82cb019c0b2416780ce059a043c065010d029604980a48157024c055416380ce058a0b0c06702c1160e33b85828bd31aac2f445ed8d5617b22f2c6ab0bc90cce33c8332867319e419c43318cf20cc2354c6750d51064604a8190832b02540ca45278d5a149a20dc06b08351076035841c882f01ac20b42db88a20b6a385c3c7230d1c06034913c80ef01dc6f846ef80ee37a2375c0771bcd1b9603b8dd88dbb01dc6ea463f80ee371231ac0771bc1029e0cf80a68c270b2443746118eaa096a307c06702f6484a2e5c567006116be3fb87628b1b013c91a458786da0a5a299c06702fe057a298d2650ead11ae02380eb2469029e04980ed014d119e2bf83e6883f01ac20f44558a7e150425f852487ef4b8c39e43a381f612ca1c5c7cb0f190d86158806103524c948f9874d10061e22176d0ab067e414a174c1ad241d0b7e3c787b285b74864010425790261cda010cf07004219ac32f886d06aa1abc12b86b311510abe04580e104ee00fc04d428180264b643a84257849a0892010c021048a0892129c02f07d5089603b8ddc823f055c08f4197881a13ea063c04d22c100860108f06817f018411240a98d0a468a010c021015102d638d80c681531acc335865f0d5e0d4c454409f808e03ac92440219cce01dc04f808d017e02a43558097056e09b4010826904de0a0497b81a9032e08ac1268077016a37a2115c0fd090a036a05ac0771bee11ec6e980610169065e05486ab012e0adc136802125ee0a04134826f017e02340d4824d25424a3c05a819701fa067624380da832f197c33385a700ee1ab46e98df71bce1c046fa40bf8152067424984950d56025c15b826d0d5a197c33481971e6a3ca405f8e4b09fe1394681419d8d56025c15b826d0042502431341978d5602a404b82b704da4a8c05f865f0cd60d6c3568c351a3e0e245e840bf80560084335865f0cd20d4c27a8166816b01dc6e98ded1b9e3714158803f01c64dd2054c0a9016a4d540d481a724ba3cac7648f211c962cb42e485ae816b02d473492a307ed02d6951925c8153)) (q (ReplayFast.packedGroup 6 0x44d487a9136a4df1dbc193526da3da1a9a935c67d0d8949a601180150bea0f9a932c37d239549861dd8452a4bf1dbc191525d8a9e15ba829d0530d4d494e9298fa29c2f00440018e16a4ab10c40b5904ea4a710ac21890fca4a31bf490f83fa9c37386c04e524f8bf21b02926c7d91d813f0603580651f82163c7de51a3a6460b72462c065249a3ea492688c4a0b3180c8d148c580ce01ac27e911b2216416421684e30b862312926c0d700d6019c2a0853f0d2612fc27d524b839a0dbc0e35245819607340e3836f01ae191425b5243873e48f63aa8822a4771dbc19247238e4601ba91cc5f9042e3a0e7418330a46f01a4033831306ad43d606b80cb21e91e863d080bea4670ed421283faa457074490bc2b3017d48561fe80c5017d206e24d881b0f71484e02380eb010d48368c48418a417124c20c473f8ac217b228cc2c527dd0a361e0846284b30aa4070929c801b14648eb400186be09cc12c818d0002003414642598e7e49043ae870f04b2000c04d428d85460a320aac1a7020e0552903c4c124070f3c339520182f605828ffce450d4d47e62a58f31229947d624785df079e11928f9ca1d024a250a8f8c06702c2009406d51ed900e45442b751eb8aa2154c69651e98d3619ca8cbc6d7232d47961ed91e38aa215ba8f0c69b09f1474625f851f1d4213fa8e3c64f0d45471634d84f4a36b180474ec5511d3a17328d8c5ff0aa617328d3c3df07c200c28cdc0850305062e00c818aa3330e041d0518d80a602b2614c099012e30a28c5c3b1230f0b343195183a13e42ac2e490b28eeb1dd43f94e898aa215c43ecce890fb145e604980970bf2085c14e51758126025c177916d84120a528b2c20906714586304905aa2af1aa406980d10132025c330869120c144f604c80950a4543d631d84b6a193198c35448df91be216a850d1450d8d237e0dd88dea10b17d4360507983e64b32830c5eb0bda17bc314505f8bfa1b1a829c8070ede1b82824c511024a471a823c7390ee50a6e1b68093012e0bdc14d4ff5812602540d241978d2e065a734c3892291212e403876f25992096412812510951cd6347873490bb0dc442e429b8bee0a6a45ec7470f0522e62a8857090bb082414e4855804a059c448885510b922de34188b68df31be41a148b786861a9437cc6f9102122a633c8e68912b075c36d489181320254447c4bf0a49215642a802502be059c0a088950366026444788a7117237e445b488f813222446fc888e914f1a0c186837b23612256012885502ce034445386bf0d720dd41b78373072602640498017012e3fc444a88bd10e20dec8648ff504aa09d449588a92109229e04980950c1e069242ac02502be21540da88a69fe31a4c3544fc98d2646ea0a6d20d029907960f281e70ce53dde04782a3258137261df8dc89ee7024423c87629edb0ac40d8929c9ed707440fb4f6982620ce27b2c6850d8d3d8e880843122293d7e81b843120613d76249841c9eb7191c24284b284ff0adc13f8f5783ba09927a9c04b010d206640c88049e9f15dc7a6d1530d453d2620380309e63019c7984f458aa215d27a1ce390b9d3cf631986f510193ce672291409e6b118c2f64f3180d613f2796c03501390a36139828c9e570aa48504f29886a10c48304f258b1e3f22146c09b051a4bb278ec5a504713c360d381070319115e23d85c901c60274384875708ad3c0e04b82c101b53bfe072806e9df70aec1cc4ef78dbe1bfa779c5630d3219ca778c0cf019a189a298c2a305b214c49764eed8546074c138825a9dd3499c16e4ee18c5e0b8276ec11502cd3b66248841c9d43122c7504ed786260dcc1994ed585820e4a768c6950d513b3614780ef24911e563b887949d93095430090d49d8f0e248e84ec3892a45aa760c54f0ae13afe2c98ebb8e661f3a38ec71d0c653ade09783329d6b08241984eb38da21b02757c4bf0a4104fe0878190827304fc00c81389d5718043634ea58bde1b02750c3c708313a762b78e9b8eea1f9a74ac6cd0d810fb6329857487c70f8c00e83ec9d27014c747c3c107c93a263a683229d0719bc2c1436786fa0d9a740c217066d39f634d83549cef0dac10883389ce71b5c2a54e718da61b02735c30507020d0a734c36b0d81399e18983349cc70dac1994e5d8a52472a3c0c7810ee21b8272dc69b02b60d5272cc5290a4139562ad85e49ca71a6c0ad84f89ca3201c3524e4f8daa1b02726c55f0aba00c22e8c091011e1742725c6811c931a94722d2dd074139060dc80da84f70b4c13d4e3f860e0da271ec1dd04cd38ee048808f1c6538e640487e69c6f0bbc1d84e3590121a92719c5510ba538c6160839a9c5f01843d2929923fa4a7400480be9c53024c07680da9c4b03c4711c0532469387671181a71c39388e7119047035e41e2711c1ad035206c48244c9b81f6326a70ec1ab0352417a70dc7eb0f3d386607380df01ca3fc270bc3fd1c271bc4039419d81f60672707c5610bc937c60708df09c1740442c790049c1314ec702c4bf0a3d37fe08a81908237046c0c84dfb835a0cfc0a64df9897e14d428f4df7821e37d60cc81909be3010404d4b2d8be22cb26f6c053249137a61d481cc8b9700e403945a38ad2172a2d0c02d0222044c20f85a10b4619ca6f3c2bb060137861e583c90ce5061e04782ad030d377609b8dd986e6) (q (ReplayFast.packedGroup 6 0x4ca61798296a64b0b3414b53218906152a98dc0f124694c663408c98a62f0f3c2b553158906123c325531389061192988c3c709161192987d12f2256108c892530d8c123d92985c7d110452a162818a84a5a70c1496953098592192a983c6910b4d4c163708325060a2e8a980c6970b4d33ee1b68cfaa4df49bc3524e358cfa38d297fc36d1d354bf61bd8f3891a7068446952fb87023ce297cc02b005a09b406c93e6a5ef00b400e813aa5eb19d436786c0a5e7130401852eba5f21a92973c68907021b1a971c6d70a96126431850d18aa619fc86852e186fa4b0c8d68b10a5bf1d243eb52db8dc2470c96152878cfe4a1c8d852d9a58e4aa6954881e99db143467652d18cda198427a52cf8c064772965c48f0c4d4a2e177928aa58f1a1430186c4a58b1a4c27a52bf9ebe3dfa67bc6010c1233da6c8c6010c1236424a6c125129949be9378806a577130c33945d38aa2174c8f252b78c124772959cf631f4d3a5633a8e949d670bd414f4e9b8cea3aca2e9ce9b0ba5206640c86a4a5630fd42c84cfb85de0a7a275c4eb19f54abe30091dca4f749ec8a052ab8e8e208436352a990124b0a951c6031ec94a8617b9276a53f38e48e64f4f87b63d3a94dc67d22a94a2e106829ea4eb078c15f826ca3670e2495a92e50d8d2e365c6860917293db616186269037039c40d4001854e0002763c6891d8d23d610788f4830f06a40c347e9821a1fa248bc685122d096604582589dc303a47704f6b80c23db26eac1ad1ba9168624985a08a5f039429744e98d0213a2075c09301d537a607c8de89eb700e47b54f1d81fa3d6a75bc2bb274d1e6601a87989cf311bc93a4e6f86e63ada736c2c71e3939861c091b29cbf037c3c640d7811a1aac35680911cde4684736808f1cc24bec72f936f1cf2199c32f928a81631aac06a806700461ab406b93e700d202c40104e558be23952142c2c1050945e61b89178a52f1b3c7f85295825e3b5a38ac2bf0e294a4e028821aa52316cc2e084188f43163c3d04e3f811a023c71f528f892a4a3616180daa517163c2d388e2a51307cc13e47f781da1fda943ce390d494846338835687ff0ed41ff4e17891e0b0c2f186248f43385c3d051d580aa04f2274c503097a13a2343c68b0d021a1c6dc4cf589d633e42ff8cfe89d7180c3008cf4823b13ac8ea400d823a0032075c06501d62cba0a9d21102a54a160e882b104454a06024810d02fa04da93ec56500611d7633e875ca4ef1b543255275876e114a934c5992415491607b844d010d48e608e851d23ad485e246851b0a7d483e1b892389f530dd43698fa89dff00dc77f4623803a481c189813a8c43188406c86229d7f153c76086031d7d07f60e8822303fa1c9c3a551ed885e038c238850522de48ca8e0c04d0896021a88fc1c7232e0712889c67f0a9e47b435150d1a4ea1a8a7dec58f242d1d768e086c48ddf1d2c11146eba5da1d747bb41a180ca1bac0d092770dde3e9a375d2770dd53ede88f91130b924342462c1af09ca053a375c1a1084e10b488041a19f6e0684033806b20a205ac78580650dd6048421088c52212060c92285451e623ef4885517385a60e92899c3db0a0244ca89bc1a30d811f0e34087c309cd3ef627088329f6f01ac03281a11f6e3ef21adc69b06b53ede2108023002a01ac03284d71f6d43d640686a6a1bf07441114d4b84aa44fa48bc6030b2123ce30183811ec923be3778fa3086643f2377c42d084a3e82233c42722010b6e34086a4834344dc16d86ef0a523cc421080d7019601ac03381a1096e43d4233842d20a2138447744678a523cc4035806900ce442482b90af223a13942c785b311e5068616d806b0342108403480650046005448b9109084e4404233824e922f01ac37785291e6203540348067085a437c82890a901ca06bc0b784e1054a483c9ce8833067643cc0e0839285b71bbc2948f310842035c065806b00ca3e8c7d384df084a3e84259806900ca3e240358fa30046005431d83e71f5616a448b41a180ca06847bf81a105b610b481c42db80d640ca0d0c2db034244da48bc58f11e5068606a801f002a191c0d0917306e204f216dc2db0842035c065806b00ca44dc48b8fa31f4e376c2128d4b1f4249a425b4917a26e0b6c21080d7019601ac32384b7122e4424785843324d243f248bd1370842109c2168917220249a69349166a26f01ac89b88c5918a10b493cc42b2229231693f91088ddf1bbc93c842d0856445446286ef24f210b42a2911aa08f07cc19390470aed245e48b8f40a4f31bbc035927924fa49fe21a9106a4fb01ac884519d85564672934c0d7019649a42595279918a1514035910a8ddf1bbc89b513990324b0a89bc06b00ca3e8c7d384291f491bbe46285450ddd3ede1f28fb69f831c9c3b34fa98bee1b0248ecdfd235d245e01180150cee0fa2377c0651f510b6e06b806500464fa416d86ee9223190425948c5a272231448e842101ae032c03480650a1a44dc7c892771f76108c1ed8fbf122212dc87a85a91f82245a89bc8c5123a143489c8421004600541f284270856108406b80cb00d244d485f913724f212da89cc8c5123a108406b80cb00d6019493b850d1f7a44cc21883db227224442dc84b6a4f7201c3b791aea4f3163c2d98916a4ef1084011801507c949d63768804a4e319b433084faa26f) (ReplayFast.packedGroup 6 0xd52a41c22f03d125be1be896ea9031a6c0ad84faa8ff382406d54138a3e344a30dc6150c3609b29dec0cd0399456e02b813a99832244a26803098e731cc660487390e60082094c69b2779047e094811e8d0f1a1ca0942198432456aa3ec3131de551e630c946f0c951b96281850d18ed1b7629a8eae8c7f1b9436e863ea897512c010546984e20e7a95dc2711621440e34b92baa18f0a4c0e65083a19e438c1398ff8a10343c488186c322093fce04c94689fd31ab4a3c4fdb9fb6431c7f9827521053f6e7ed827104ee3fa27edcfdb04e64202a3dc38106fa2b02a3cd43123d151de447852328eb121c2a05473825e0732a0ac18f282951c615b8268a3d312fc8f4546f856e0af42f3476b856e099236ed2050ed609cc36e546d83ba09aaa35c11502bd51a61e08030a8cf11a42ae83c10b05519606c8264a8c704040a7546185ee0a7aa2fc2c104d94fa69f48020a8bb0f34231545b82c20d5aa07c55b281d456e1b9915aa7234e4429254599d424e8c27a545789221062735c6891cd531ce639837b181d51561be83a0a8a70c4c8f4545188c239523e0c7c106a1513e87c911b0d864472a26c4c7031e51349d18524a89b147c2908465031e4622a25d31510e51be633e86f92371456e8ad943328952f0634c94310ce52eae5d58bc0a89704b4199544986fa2e62a23c37b18dd511601b8070a8870efca195441984a095465e543f86ae50f608c8672a877438c8478271219d50e634d92baa86f17ac30c8264a86b04b40185433862a0c5c0185431863250c2a0bc06901aa505aa07d40f0bcd50c618d80309847121c2584bc198460e245e0540da3220d4a4d2d40d134950be34d84c3063619caa12d4251b3d50b60ad8350a85704bc19c5429a38a1a6ca13c67106a52e761be8381173932a6654850d18f150962868cf0a8470df41b1499186f626425d5c38106fa2eaaa10c6952839507e08881130ce5507618d8352a837212c961540f8ab617cc2f5848f06ea083414b863d281d50661be92a2a82f019c1cb8350a82b131c29054138cfe3582a08c37d2291503e1ba82970b5a45aaa05d40b0a1e14044ea540d8a0614444cb540b99be14144da4023802a008c032806b07d6113a9fdc5030a22273a6b3d3fb0a1e141466e4c9793fa14146b349a5992e14144d254058cfa5012a04c601280f0e048a4540589a63d32a01c50d0a22254a4d7c50d0a2226ba958c02525615006281851112a94ffe286850315ed3366286850319b14ff69fe89cf0a0226ba9fec50f0a0a33629fdc9b30a02274a586cb0d0a0a25729fcc15f09f54fde33e86811ad14fd633e868318194fce0788deca7e317ec97a53ef8d9e3b429f6c301049d42460668398a11708bc1ab507fa0fe42442e4908aa7d70efc20d53e78aa217329f2d38d0d414f8e0a59056a7bf4f2c19853dd87020e7a9ecc4c1240e0f429ebc6011e7a46e2958c01702763fd284cc5ff2561400e8019098a7ab08fc1ab53d385a6490a9e8c3db19a146869db91a08fb31f642b853cf8d2e19cc93ec56324f94d869b08030903319f440c50f5a1ea15c29e6c2a701d247ba9a0c6d5268138d671a881ea79708041078030a79310542d351cf8d36473a9e3c4c11de54eb63ab8708a1eb1ce487a46eb85461baa728c6831ca14286350915311712726288850313911fbe85087ee8e5b02d4396852c9b2336449d68d9c9dcb0c1477253c383e64f0a8fdc6fb11711b2e9e291fb0d954aae95593c58aa2173a3cac79506494f0e182924ca773378420f4cd58bf61b024d6d3b919aa14144d653c1819e15023cbc6f50f2d4ef62608672a77718049b953b98a02143c4e453b58fda014c0d253b38c024b9a9d8c2d30c654ebe39987eea75b17fc6ca53ab824a26ea9d4c60125534aa493553a3891a11929bac60126e94e8640687430b254e7e2fe852924d54e7609289b28fdb1fb40d2435b82b60d6a9cdc6010c614e6600d802f07c94e569ca89e2a72f143428889ac9e873d0c35153958a1e33ba9c9c3050d060d029c8c48d0a814e3e9c785030a1a3352174d057215e3e9c871903921f20ac419f816b01ca0ba29c7ccef0a0235529c6c67d0d0619fc601538b82c20d429c4c55f0406160a9bcc48d26f14e1e2a985ff0b9d4e0e06481cca7034e04285851319a94e064d6850713914dfe3418681176546868d084fea6fb069407681cca6f70b4c1cf5379878211929bbc60124d5416633e9058a66f1a6499b5243a4861b1a9bac2d326e73cf496153718c0618c29b7c493082d4dae1fa8916a6cb07cc33e9364a6d30f042345365a5864d8e8aa88070ca6497a3ecc64f0fb113fe0af84fea6c31a642b28672a6bb013c07780a4a6b715c49acd1530d414d5e02b83e6a6ab154c9a452a18bee4a82379c6f30d454d4e2fe82cd0c953d367a691e2a53f4a7c9965351a64221ca937c12524dd4d3e30486850d89394618293271ca14d261fa850726921a929a5c73310094d2640687430b214d1e2a7867f22a94d16182868d0dd94d0e2a9860925614d0617e83b0a67f1a641ab533d897e471299dc12512754b4e0f99277a5a6450217fc2fd24ed042617f8108a6731a5c20684f4a66f08d41a953358cfe1a8a999c551253502b602880aca66307cc997c3050645480e1e692029a9f140c6a7532d8aa618242e6488583422212995c0512469)))) (q (q (ReplayFast.packedGroup 6 0x1e22910c561274505560aa92211e1944d621e92689f774e5c7dd842b22694e5e21184271f7d4e569cb9394ab3b0cc48df959b80aa04daaccc5f705e655e2a8cd51918d60dec601559797fe32d41bd8c64a8f751ec5dc8389183551ee1c0837d17452e96a8c838106fa2e92639cae515862b4c1c48af295cb51ec568837b15c926464b78991134d25be4b7898097572eac6394bb7a2822ffa5d0cba1176e30661c48c18ab2b50c473e493392660494501558b811e562aa76c04f02791edea7685c90f6e4d9c22c554980ae04f2250c0e7086a12849a68070943f014caa4400f801e0fea4a2c945024a287a4b7c96f12e125364a68a24ab2715849834ba186fa0e045d0453f8a7e523406d544981ee528a64cc381289131266248be906f6326245fc1a1117d56460978ff49627026404b8b12a35b45048d6913e90bb024c04b885ca51717e4945558f81d214c28ccd1991cc11f7e04980970fbd523635680d32919563604980970d6e1ae414e558b855a496a80fc27504e6407a39fc099012e1cfaac4cc450bd11e561838794ab0f1b54454506181a6034404c809720c138de1b68e36ab0b0824a154e958bee3a52ac1c1910a4956069ac91e2aaff025c04c8b2caafb0a74abdc0ef246955e61b88209052d55de33b86590cae19d42e295758486169aa9fc48f11fd2e4e33a86792a7e2e4aab9c0f31ea555c6760859303d60874127556f846a1712ab6c5a70b89497e247851e87db45441f6925e9deb039c0728ef4aad74c8c1704151820205420ecc1d103b20c8a6fec6831bfa4cbaab4c6530645559e03a86f18de23612ab2c0f12ac7120c25955618372557a264c4c90add557e35a954501b53cfe21984351e7d55760e880bf854a02faaadc42d07c63ceaaacc3e31e11555e238916f1b09386e0718e1b1b09555611c824eaaa706b4a3154a781ce529a91fc6570cba48faaa8c2c5072d553e33b83e2aa9b1a0c722554b8efe4ad2aa4c6770fc5551e1f18de2aa8b14e48fc55438a222772511c12514452e0628889e093a72e0409289d2aa8314444e5553f824a27f25c7c9f5024a2e3aa9ec30704aa0da28fdd1fb1d5554ee2f985610bcd3d0e2a985ff1e8554e61bd913f073e4c961289324aa6f0b34a565535a83e00c2a99c13f0a4954c60f987d8920b006c482531d81ca4c72a97c0f3038d50e6a1c8030a9331254a4c552d8cee44dc2fc8decaa5700d49af552981ca0a8c0e9803904e20b647e081f6aa4f1ab43605525a3ca14349ac552387120c341b155218c02173aa88c4952a21547e07380730e0e1cc49f0c47527c1547608781130a41546e30a8e0ea937025c161949a94031bec5004d5f9abe14144fa54278cc6509aa8cccb9183a0e245dd47a188fe1e82a8bc0df00e55456161826ca47b121420e477da27e0dec3be5199a47a4662a89c0fb0a951ebe23f83b5084a1eba43dc92310e207cc43d55118592189aa87c107029d54360f28264aa171234146550984e60a8c16c550783ca1c62a82d32305b1540e1dd847707f9540601a8070a9ff04640b354fd88a2147aa7dc01929f50d9618683649f9f023c0468fce8a63074c1388530a9f700b41f3431d805e00b418e83c4a3df023c151827123dd53e615182e0a9ef42a419f90f2a9eb0dd42f992f4a9e7170c90954f1822a05823d5c0f30399004624583c7083d002e00580110f55531e2f894c6868b017c0308344a7cf18c473c93e6a9df484c12745878bee161a9b1c10d02c548ee092923aa64314dc990851e8fb34d8c32687d8a6c74d8c35151a381ca468c03954ed88de1272a75c059043553a6a19803102560ccaa73c67f0c121b129d1c66d0a4214941e793a2a9cb1234231547d8ce2199427c4b0da8022c323e3c67928f914b62968189244e1f1aa71c6031cd1462e3018ec10df645441bc87f123151dd631887750add538662a838917e9537e8a49373250b0de494253cd88e606c49e654dd86f208741a954db8e862082a6cc36b1b9d535e1b594d58422373aa69c4610a3d1bee95186fb1d8152b62a887390e8e52b42b854d180b23fcaa67c19d090a13d29f0c0e927c14d7e02e935ea46711f491954cd88e2138c91954cb812e0afc06d4d8588ee0eec1fd4269886636120f3c26904ca079c2f254c987560e9c3604f6d8bc63db2a63c55b0bcd5316857833f21f1530e0728072a98309bc04d54bf9cc252f691e945490ff0df443f48b38442164a446c8b307022232a5dc69b11f552e61838364a96f163c3ae54b5830a4ad2a59c3070dd952c67609153239952be186837b068152b69e281eb04a20a5aa55d235053d4a1616683b0850307441409284a5170db49454ebf8d0a3afa770c2a91dc150ae1b9942a9e3b110478e5201821a4802a54c6cf0d51496e02f925a8f5f163c3d78fbca94f10c401d807085eb50cc73742e785ea0b9c06d54a580ae43ac09b54a38092021a75ac3711d6952861b886c0a93f015c1f2549d862e0ccaa4dc0fb10dd391672286a2a9330af49d347958f2a5152a4bd0391f4e05ac82b4eb3853e0a74173826c8143028475954958bce1c542d347c9a1c6423c7fc87c9215d490e1be9242a927025404c8524a923057427d945709f1523e2729108a87350c4a1c548d812a026422a913ca917055c1ab548982b6394c3388e7c80030384000548786fa2d1aa42c66f0cc2) (q (ReplayFast.packedGroup 6 0x4b94a5c564586ea37fcb21c4bf09f15906a5a837514fd58fe8c88294ac7b0dec1b24a3f86fa0dec51f54b586ea52d4349879d897e1b7429a879ca96b0dd453a4e6ba28a3d9227bc4bf09ed3986344838910321a9429488071d5e1dfca5a44f789ee147a3cecdff09f11db61c08689097e1af435986b90d7e1db43b791450eee1e4c73086c71cd60e7c29485fd02820b3428f864b28fa13f4220879cac77464493a8350ac73090c93a8294855b0ac4156909eac6f0b94178853e89ef12fc7578dff09ed57d63808239058e531aaf4c37d1031565e0c886dca8f751ecacb55e79bee1b72a5cc37d297156f6332865d0cd619c40f24be98d0619f45f4461381f6184a1c7c1b1071d56ce15895b2982f120c60b550981c25422a26c02b289902861b780a0800306a4000526188ee4982ad4c6592bcd05263688148a6c31aac9b0522588e256a2312c34d2be916962d286248c7f489431f54f58d5653d2a80c0df2a01161e17b8586aa2f00d4a8b551b82fe1eaa7b6c48f1ed948ce26f9232a99701a4a6546878d3e1a1a946c5f72519543e0cc95e8a8f317bca8d4fcf81163f3a311c69b0c4550fe18d943e9d670db475954378bde50da9a4c6812691513600c944c8fd300643f454538cf2514a8f4c6ad23d151862f794788d0f19f4343528d86da51826b3d61d1acd494e2f285eb09264a32711c0ed1c4546de02a91b6a4570ae49d3478f834e543a002c78f000a3fe23c7c1d11f7a48a437e803f2b763e9c3a5824d21c500160e88fbd1e221da415981eb043a0014871824f01d218bcade809e8ea7014c1e083e6800b163c91592290dfa1d4c00295bb24a51d4e2c7922b0ea64c0c3c79253849a3e9a1c7c2b5071d484616185e31c793ba60708ee901351ece15987b29f77198c9084fb9a4a63eec2168429084a3ee2929d253220d579e330866f0cce579a21dc3bf087558d61bd873482e7052c0b950858cee4212b19c3751d2958c62fe92a88e6b0c3439a562fa7de059a79ecf3d0d4558b63019148a43708d41a841498d221aa20a2c149028a486a927c677249d58ae28593e2aba3061436e4dc1a95e1e2489f4dbf86da1b54ae847f585a6180c3fa92c69b7707cc9264db79b7e36dc3048dba9b7f18043018db29b7336e46e085ff1b7d1d2e3a587eb055d1ece23f858f0f6558a6a748131237d589ea3f845f01b515962b0856504d9589628889d4ac47153c96394db122d58862f585e52c3f0b0c31448a98dae22a23f7c7ef0c611dd63018774ac3b14342888503135549ce0479272ac3713ec08693f8ac33180c95194db0b252b9e8de8ae6ac2f0e5487c5615849e584e1628238ac231b441b5960f8662583633286a8ac17180c9b955b18be256c2486c379121958261869326aae3153c40e881f22a21e14ab8556983e645443b795690ae1417e2a6864d20be179ab03d1b923c320443aa94549097212c8dc46558a9e1a2c32a4f49a3c247140ae8f48a88701aca21560580ae4bdc1f456039bc2105ab00c01b005604daaffc0cd038957f6099812d24f957ee07680aaabf318049e255f7a2d2118c22755f5858a0e4aaf9c37b071231ea231c48308c526262208988abe3109caf8445388f2114a928d5bb08e24942af8ce131b0957be11791ceabdb09549c352f382264bca45ec231072250b21b1c5cf117a0d8a9b0c5f325fd1f1e18987c726c157ae09f888ea637013c98d55e9821e0652af3cde1083557963698becabc72e745d950dd8bd6123c1464f979f2e438421890dc9d4b0decaa64bed8d563a9230cc61917d957761b58338a4db036479a4d7386d6536402a91be9a9b0c4c098833493b30c4c72d490d84a20d8a485c6810cfe1a0c33e867b121635cc6a68bf31afa243493689d902b608d48a78e5309f6473c1a88539082650c403d95e11d6e093a936c5110cfa19fc6be85b70cfa57746bb864d19d20f6c93641738d4e05cc37b880eabc301540258182abbf0c4c8e755dd8cfa19fc2d68d7ca6f70dc41048dcea5af0dac18994d925ae0ec23cbc2d326f61e5c31955db824a2882aecc12514313e062888f80abaf026424680daa92f1adc35f83b09f0314146aa416ba0aa40dc0b58fa4939327244f14f7fa92e3dfc80b81711f013dfe0b7816d1efd57568ca8540aba7198c3388354aba30bdc1d847758a9e1dd2740c371062e04b474054a18cf25282ae7c5ff0c614ae695c8396ab9b17e42c143f78bfa531a12dd523256a096c1fb81888df30e24186814b0a161be272cd2b50712061472c8818aa770954a9151878be654ec14b85fd230d572e2a88e50a2870c1491d880722855726337866106a5571e23981b10ec5393e16480da93230dbc727496f92de26441c0838913050a06080833f050157161b591beab87014c7f955c18c4218a424785eaab7f110475055bd84de0b72acfc2a32b3d56ee21595a0ab73074401c95a103f61cbc38255b780d6036c0148418ab6b05a40af55b18ab6160a89ac3bf226921be07e886e9c5f123428d846288070b0cad8400b9c5e002c20155b3867e088aad8c5e304d956be237849a90df0af443755ad803a021aad5c731093556a62118bee83cb0794136441f8926107aad3c46f076e1162312c2c709261892a1ec117287924a62f18928ab4b18bc16e55a3809a0f92ad0c0e700e518ae2f1862aab3f09c416e539784e2) (ReplayFast.packedGroup 6 0x96687b81a91b05030e05b836b032601440af81690186018442b8851109a42b41bd862521ed030e05b836b06e240dc02881931bfe41cc081831f01860cd43918ff7007a14cc09389010e421c9412b81670652438413990cd03ba3d5c38c82c321ee44640d48259090211fc88b84f1220d0ca613f8894818702dc1b58371206e01440c98dff20e6040c18f8329062a423402181270e42030c12b87030fee3fdc9538fa5263a43843b58895a19a314c67747f7a06e0c7c02881931bfe41cc081908d0086049c392870d016e0dc42998895120102de81b8051032637fc8398067063e46fc19c833310aa0c5c3fb90e1016e09fc11d8ff7219a42b401e81d700c2281c1d993ca940f040c04686e7018656d4093453381be14cc7d247f7867208243fb490182062caa3fbd1bf06660c5c0c987f721ee057c0b486650ce20ce481b80511bfe41cc081831f1e263c5439195071fee433401e80e104e62caa3fbc333062e0ce48df903700a2064c6ff907302060c7c0d491650e463fdc01e815f02d2049c49387208327064c3fb833904121c8a3fbc193206e0dc43fb805321fe135c88a419380a23fdc0c9908d06720cd4733837106d60c5448090e10ed6433413a8a05140e28241bd8cef9df643da480d0371fee01440c983350cca19c419c836b06e2415418f8db71b0d064e104903720aa064c870827f0476433485689012432375487b4901848e05aa0c9d0371fee00f4045905500a20c7c16680e119de077438a8f570e320b0c85680cd054243dc88c81ad067e064c839890102d236dc0e3836b0dae0ec2480c10112021c6a0c9d03720aa0404028811b03260ccc1b58db724b611ec2408dfa99df3fdc18f8cef219937ee88b851b221d36de0b4925902d533be13980e1206e00f482a810101361c343928db9024d22568468335055e09d418a90e10ed64332391c0ad00a30dcc19c820900a2027c6db405186e60ccc18b8339206e0c7c7d2805d006e014482a816b0202049c39080c30e0601bc03a8eff015e037c0d090e11fee09fc11d8093219a42b444a93ca80a340dc1b98333062e0ce40ef8ed700ce2154028946b1dba066c0b484dd1fee445467795010dfa487c26b90ff29a20164a218dfb221d01461b98333062e3b5cada8ed710aa019c81b90730206023401b805d06e60ccc18b833903be0c7c09387210e46037c0728ff721c2014411d827f006242b4866889587662252391d037063e00dc83981030e46049a677c43319de016487f4dfb9b0a441a6dbc37306660c5c19c8ed7063e36dc81b8ff70cca19c412390e11b0e36e60b691149b6f14cc82a4d878202038401e8f131e2a049c3908725248e1c3404d8273219a1c54a8390ad1bf643da677c42d0866441ca2190fe973f4e046774005a23a423c88a9109000a42ba5c2cdb71b712a76047808b1fc9292e930936d1b0928ce98592a2943707ac966493584c215a4a414869ac06169a3b6c2af24ce4ab211bcc991861011e023876d06ea2a4a023c23709aa28cc5cf92970eda0dc40238b850f2a361a023c04714663a945cf4047808e1db41ba8a308f230e5c15d9308808f1ae47f88b9f14661db41ba8047143614a4a2a8791228a499454c435b86fa01f61d092dd2585011e1b6893506b6292c090837502b61a6c35f81bf030621a454e86710cde51f427d853901b6011c1e392532c7611ac03e4a4b86ea1db454d8b9f1466286c35c8ff10a521db41b8837d0f2a0e843c8914523962e1250dc93502b60db4a3e8a9c926b1db468f837106ea28cc5cf8e61126a252c50d8529149524d65cf8a3306e20dd43b682371cc21e545c285111269398635c8ff09cb700b400e813c953f1a6c54f4ca1802a007c0328e60953b396caa891ce9483515c9384a238c3e383a11bc36d1446290411b835b82b61a6c034806b01aa13ec1cb867106b508de51186b9153a152c29c81bf14820db4650815b0d36060c9158237153f13ecae982c51f7508de068815b06ea0db435f8047003a0f1c1e592532c7648d403ec2e504960a52023c15b06da2a7caf0807d008e515c11b8351243258fa915c397048a50b254fc0d128622a7a650c36d282e0dd41b88ca124320e5c8c882c5239e0c6ca7691d5052932860ad837506e21af43599485285a50bca65813d29da475400b922b05292e7e3b683751491290654e876d06ea0db494b8a4094a701642bf87f894831ae42a58529194229045cf919914a53286650922f06f63ce4a5f8d86a45f32845f995e9147932865148ca11d8e298a54ec76d06ea064c54e90749cc304f40c14a9d94460db454e8e6102b60e52730d05709ba05a43c7872b244e204a23cc08d08f21cb254ed0f9144615143b6837506da522451f8a4894cb07fc1058030947f28fc54e8a64954343acaa44a9f8d3648bcaca4a9d871228a2511c76d06ea0dc45118a1894b7544c0e24a3386ea0db43b68a5894471db41ba836d06e22a6c4a08a4914b257643ca4a1b86ea1af435986b90d7e544c88f494b9446252a3b6c6b90eda0dd436e8dff0a6a37e425f84f90a9613f434b95be8edb0dc45b88c3714361a6c1b694b506ea1a5c6958aa114b62a7451994e31cc22a7c3b684d50dc1286e695964114360db46404a1b897e286c2908529186e292ea5e926494370614b2285292c8234ac1b6837506e2286c5258a5b24ca))) (q (ReplayFast.packedGroup 6 0x22325e6c6a325861a0c5e6527185a64f72933c3e307a1326630e861f01b508de11b8baf046e57cc6084237846e0dec64c8bcc918f231c707526391d20a5292dc54d1b6d4966172925385e2036a91bc0cf038948be2d185eca457475c0d251d182ce060a8dbd4f126f93cf61698f3c90d319b43388868a34f580419b410b85f6042a077c0ef015522560f58ec0802b005444a4669802a19a26dbc0151b6d361e00a8d869bab00546ea5199802a46da532c01514c9460600a9636a2cb0054929515d802a589a309c0150c25453600a9628821300540845147802a575a89fc01525e5445e00a927ca13300549e75073802a57f27a4c0151e911f1e00a87c68c33005430c4ff3802a498a7f4c0152b853f9e00a94d090df00544374e4f802a393a7f2c0152abd2f0600a8bc09c9b0054726453f802a14fa7e2c0152ac1042e00a810a9edf0054a4d42e7802a0b9a17ac01505e93cc600a94ce9e4b0054a744f03802a5262660c01519813bde00a947e9d6f00547f94e4b802a3fa210cc0150431392600a94329c830054a184e29802a4f2a679c015234d328600a8f6e965f00549d348fb802a3c0a47ac0151d6d23a600a8e2891b70054720419d802a0672469c01511e9234600a8b2e919b00548ae40db802a036a465c015229900c600a80308fbb1f943ee48c78e16169a45fc1eb117122c612a8362915b133cb0448a78ac2525244fc2510bcd225e1838f4d09b20a1a446c6f52a6e18ca444c54f099121fe3f893b090f34f446794865802a361ca69803090c3073c77b45a3802a168a427c01527bd211e00a82012796159c6db43f784a20fda422c5f30d8120ee00a8133286920c608681608a1750f40b04173884e42f2033c553213101967928fc48047142c0b940158046019c03288db038200547bf8830803f085c14f40158046007c00a81bb038204da419c1252391051e0a381b1116d20a62f985e687f717fc9d842e988e20fea16dc2d100f9068629a91d081ab19dc2fc916681630deca34913e80fb19fc2ff8f3c80d70dd42fc92f480d302cc038402380460684058806910f221147f2812f10c101a6011883111b622c403480671fca20ec09782db00d6140c06a9057215e0cfc427406b9fca20ec097806700d601f417484fd10510ba617488b09053223447d42e98a5221948cc887e80fb22c403e954d112d0b6e03388db107622c40348351246e0de406a807d297503562818e4a8163008c0d088b10162048403480671fca211406a88331e6214a4423913906f20e041a8882881ab1a0428182db10221d54034806700ca4bac1d082cd06f20ba2058c31f0046007c00a80b101aa236c41d88330276140c81c483b80ce232a06ac1a100460c7c03380d481630684011831f00ce02c406ac845118e3282058cf310a5201ac0339271063e236c465806b00d2007c00a813b108e40cc8138fe71076163c9544023804602c2065d4c520ad02c60b4806700ca007c00a813b1efd008e0d088e90046222419d88b101aa0e64453814b11f6227c28896068047032c0b481c5039a0dcc33c88bf016201ac0328f311b8a151c22786c10af6008a444c8b100d2019c4448351246e0de433d85111c91229e03388a7209a0e0445648cb836a3282463c1b511b5221627190ae8343505c2df85bb110a170c458806511a61a240d088d1118e233497388210dea18cc16685b52ae2232a466c06b00d217f430186011196564c46648d38b86234a442c5c311093aee2a783f50ade3aec48b505da9ee417280fc5f729413fb62a793a09fcf01ac034963126013f96032806703053f5611f956c9f7717942f582c32a1905e697580e502f11cb60d8872c9f0300b400f8ed711ea373a7a1cd8904aa315278ac6b50a953bee77d8ff701d23fb277dc0e101c64382752cced1b35242621f804d1211398604580911fa9145e28b848d28b9314e0808c528cd31a6c27d92710cd219c46ea4e398c0235225f4c68117d137ee047808b01223f9a6eac129287127267c089c89b6f1ab43398d87898e13140184d83a23a18bc871490181c200f44804cef8c0244c2629c1ad2b152f9e07c83a90601288e2ad8a232c412cae35188070fca3cf413885ce948319fc2ff9335147e4d1c79e880d0a621bd40748630947f19fc7a14a098e02179a503c37122c9228e6c88d9682a706b419f81532b65225604b928e8f9b02343e6485789c21e3a426cccb07b634b23fbd141228e4b9a392d1cd1c724e1a391ca4123011c862868af88e1f019402495348bb701341f543298ace11842f64285810a1712028c45f00a10966aed8948832719b42ed8524831b06344bf850312e90636282851117cd030e2638136816f407c7e140518a6e148a000d037063e01440c98dff20e6040c05b837106d6030c19d8e670e463fdc01e8001024e1c8412b922904b20a14312818d219900060b48dff20e64614aff81c51f4a3d5c06e80f9219a438400088a321ee1c343128f11031b100485640c3816e0dac1b88051032637fc839831f206e030c0158117066a1c8c7fb832902d20634aff8392831b37fc839803d020643dc0c692410e1e1c94866800121c2091c7d280df01391c960b48533abfe3d5a0c6cdff20e643dc0d48a3f03190ca601e8103024e1c8412b853306524382299c103007a049c390825701c2240413990cd0e32) (q (ReplayFast.packedGroup 6 0x2feca1581eb1e9d14c68dc88070fca19f4957860127ae51ec63993c505aa428416982550a6110de8dc88070cfa1b9c9208f4f03d6313ca1586dd030a29321b4c1c129362cc45668c0886cb2e1c34b85b70d3e26a4286843706d60da48dc81bb100e45443f283651472281451a92d311710d968dc88070efe06ec36b839d15462d9c5278365152d2a8ea6f860115450da61b48c0917fe2b365d68ad104aa2fcc14385d286d31a0c350880722a21dfc1b491e503762aba1b4cb2718ca36ac12a830d1aee57441b444379946243c8dc8807102245443aa8437174647943fbcba7177a2b3221bc90f237220443aa880d0e7a201c3bf86e724820f6c62786dd2ada06141f792b5086e1fdc60f4c4f993a4bf462746e7a37220148a2867d28f61b9c9579490921f526c5988c0913020f6c4874b318d061a84403881124821d54598839f1979328e353880722a2328c36e81851ada293451c91e5146929363bf92b5149a293c920d15123c935b68a8949b23ca2aba651c6a7100e1dfc5188a4919464bf4a5c8b671939328e341949b2a4a2aba5c3c679170e29d41b98e6f0cd606cc34f9240970f1a5c53a8b8711be2ff6a69802f082653425c3ca7506e616dc34f9395135219e436c8bfd170d2fae107805706712e1e5c38beb0d061a844039151194647946b64ca3994646b462a52718826533a920c6d919a92ef65de8f4385a64ba21cfc2d3073e4f74a234c4b86fa4aba5fec6ad19a92e1e5878d6d04aa312a5b3c6830d42203437a88070fca42842a892af0c024f5ca90838916cd1fde9ee862f0fed297e30093b094af297cac0850314ad244e35188110eaa3d3452f891325fa293a489d36d24e25002487d1e30e72203428886a6909f28b453d8a5528122a02373d47b25d51a96724884e8ab32ff45c4455793d226749d989ee82471a0c5c3890f1226362493b927b0d4a010c2688123100e39443bf85590aae1b9c36d92410e8207ec62a8f432a7a2c440d48188a9a3533c8cf8e63041e5342adacc831a6a565630087f6840f081c8d34b9196ee2d749d98b90ab2741244df4f2589b612f4684484f9e4a00ac427558b9b4e368c6d695718c121fdaab6c53509fd55860c786dc971b2e345bb555f89b612f46864a6194762ab45088a611a962942aa8c20f0262577299cc503150d450e25f853526712746281851113a12ff65fe89eb228635625bfc50316fd55062818d58aa6f1a043418be4aa6b18046d25519860a2ea2a86d04d02de3e7aa7ec2a5234552ae00d81ff295553de09c91f320712e965d29518a97f19fca5f54ed8a2227da62dcd4b18b5526ea4d8bfe93b714444ed4eaf897e3abc28f8dff262213f209fc11b027e0cca4c8c5f50cee2642a74cbdd191a0dec6215441a8822bcaa69d4cb041e0804a6244ff897e505427f54d1a27e586aa67c671062e4fe2a65c3731bb20ce40998e48a98b0dcc41d8e490665469e18a91a691630c3445854bf8d021a0c5f14c61960e3214a4c8c3a95772ddc55d8b6129322d32591cda717fa2c8c6309499196152ee108942aa9732bac657953b18351b1e33e86c6a96b0e047554ca79b2e329c5fc8b1b29323162526ca5d25fa2932a57c3e32201526e65a8dab164e3194a4cc2552359525659f8977260b049498250498d060c148244ba39772581c5d15491a5fa317aa45c375249d52260ab92f3047a060aa41d41f026d34be2618d2ea8ff1b5c8ac54699bf24c44984533d83764cf2a2ec213040600c2a21c52929f950f61c88350a873044c8ad401f8bf2007aa1ac0cd01b212d2a19c3731ce150c625684a71af550be41d8ed6a82f19dc355855b285d4aee2818d049a5f1a6ca4841cb830602040e54b058a422a4a425d1b910221d54403877f06fa212c95d92e88b9f34b45828d2f0c12154c2e7825518714f7e2819540a7a3144428189cca5bf4b7c2ba53cf80ae0faa9e5d20106a1079e0f385e8a74f4e841ab4565858215929d0c31302c204341994cd78a06335a9c9c4a701b5258e288850d12c54df62868cc492cf140c2888966a6db140cb12533d827240e2998c1c301b54ca60df8e4ea61314d499e47c78d3208d497986791a9a1f1a979c31b29154bae6578eab19694b9618995c51d8e04341ab528fa87e516a6a6c20f1a993b1e71494d899d7130484c4c799b0644525b3d58f0c612be616693dc9353050c66848b786d64d02296c5352c85050e5338143198d0d9625f8e58850f11446fc41438376050a0a3c4610bc9050e5e28237072a0a1c6698c27028633ac63c9607272a0d945b381470ede1dfc99892cd2a462be40f582510bee0dd49944365ac0e04bc9474147900e2f320a1cc27046e2f14669830d036a26a44c985110df2450476391dd116e051c403848102861dfc29683649353581c28889a89067144441952d3a7ae09c4afc527d85de53bc67d4287850e33423c4c25120bd0a1e613927d19922f146628cd3061a1e2433e84d5050e2d923c4c3890cfa46e440c8807100a14a43bf8777256a548c0c28521097658242a7855116ca4b4c3c49392a4fb334493e8a66a51f1354817527da4fa4a3c96ec1bb03664e52947d27d046e0e5428883e3135204bc26a84d3207949f693e81bb198d49f66138237199e334c8dc92af259e201c40288110efe1ddc3aa867d18ea2f14a9193dd295e0b4c3c4488d8c02) (ReplayFast.packedGroup 6 0x3a416c8fc103f12fc652585908c17154c4d1899d097a182a5f3c1652c552ef633c94328c17582452043f98aa6182c1fc85909167154c30688b2974f2e1c5e44ba38d42203437a93b10c02300a5c4c9e71aae58d462e4a37852e0a7c38094ee93e3356c4f8963518cd28be51d8a2f00ce28da5c3c553147e17fc03e82510b260b3414a821d29dd2a5e06c8a9684d3037c13441438d3e050a5b3c3731f012cc615d8be696471b4471b4b1b81f6371258ac02d28992b6e0468e60828b017c0a24acd80c64efa557c1dd0e312ab686e85e68503018414047b788de1eda311c02d0c452a8e189959c925312544944a9781a63cc2134c04104d12986215925094af00ecaf84a51a7a2357a526c0ed2a5927a690295068f430acc3d047218be6503a345c7211639019e345806684330864a654559866e1a7c2d985ad135229344f48a512b6a1562528c6832a4927a618286a7100e294491d89e894a30f8c527c3db220129363418b772a4a284251ccfa91572352c5a445578aae27aa233c4671f4d28465c58b3f171256545ad49f996f22d4c59d959516f9277e02b8c4c939f4d8c0b183171cc5251e10489471899272e288850d132523262818511130d223611982e5049d0cde2d98337111a561446489bd838229d2464c33726f62234ac287c6911b0cdc9bd85ad0d3e16dc4d4888d0412281c177894722ea16dc1b885ad07c623246264947809e0124b1c824e92270a7c14e88cf85ca09b2446c88d066e3ad49bd86650ce216cc3e386e724e2534a464ceb50cde19c450385b70412534c09988cf1191223634f85b71ace0cdc2d683e31d6a19bc3388a070b664dec4d482090f8e1b9ca698133119e2324172824d111a3c7495948cf8b6e16ccb1c859f048a0f44ab28fb891933ad4104824f2426021c8b680cd2b7922fe6fc93112ad9223633786650ce20f4496585a6909f0f149e7483fa586223440643378b5a0cda3e3c84f14f91b9ea4988d6866f16cc19b436597aa341c0a589bc866f1b9c1b29295066e29f2373c3650dce070419b8d268dcf0d9419b86e72a6e1f1c41f86a1100e1dfc0da8a60907f5504a9b850309a63d346b147c79aa6329a373c3370d3e1f1c9fa85b7135214343738b230d421b74a928807030a30146de954b18d91f1e653869f0b6e3a921b2c3370f8e1a64189823506ae0d941b594d927421fa4ace81bb123622fa1b2c7c706261a6411a835306ae0de419b867925720d940b0928f021a153473381eb13a24fdc9ad91ff19610d962db83648f8f0cdc9fa88c913a21a84403877f119e20fc3e348cfa7ea274459188cf177e2ea4b038c0c919f1a844028777119e243c63692fd1975243e3508805120e0c3497d8c20920f15447a684cf0dd9233e4ff8cbf1ad258d463848c9866e233c464483f837620fa467c8df0d2e2ff453e48c9866e4fd435188070efe1a5c34f88c914c2233c59186e7097e55b420689a92a4a30146de8e5918d9233e28884d313f23d344f548c9a7ea1a8c403877f0f8d20fe5288aad14762844a9d8ab28f8f2c6c6cb8bf91b3a54ec62c46e79afe327c5f88c5129322c5219bc5b7066e1a64189823506a60de43739295239e1f1c41f8a81255e29ea41fc69f03824e3a3e3c3130d3208d41a983570f8e399c977817d049d1f1e34c823506260d4c3e387f781a20e5a3e3c3130d3208d41a992b925e635343e38e29222e0f243bd85a68df314342818cde8dcf0cdc1898699046a0d4c1ab83790b6e19e437387f706d653646b993a10fd220fc8ee92af0bfa1be44838d73046a1a6497291170826169a41fd4d903d60c4c34c823506a60d5c1b593a10cfa0de445f88c90a2620fc8fd8838917f53641008d732b8a44fc45f48c9919e47ec46448bf9ae60c4c34c823506a64b9488b8413238a544498047f78dce0c4c34c823506a60d5c1bc867925720d9428594f102c219b42a6810d1cce58740f591b9255e2064403852922a214842b88d7486cb0c4c34c823506a64ae49778293072e0d9406883688dcf0c4c34c823506ae19e4373836b29b235cc9d087e91a3e1be63568891097e4262373c3130d3208d41a9835725720de433c92ef05260e5c068836503d60da4285854d2c3a43d48ff8cb486d30c4c34c823506ae19e40ae93c71c510d9673394a3049d0cde2db869f13520d9419b83690a63070421bc1b314e90da61b48be90a1a14c45268be90dce0f6c7a781eb2856293c97e8a5686d32fa41b4850d0d42201c8a881c11b1a29d46cc839f917e50aa1b4cbe90a1a526c598952518110cde1b285b706d21a7c4d489cb086e0cdc1b586d70376277c51c8a8b128e1be4527433797d2272c35088110eaa14c43fb89cb0a622fa435088110eaa201c3df877f22a21b9c1ed8f4f0ade07ac627865109b604844878373066e19c472c839e921f2fa448944379396243c0dd8aaf086e273a4efd2af250a4f5a1cfcc1f073e2b824e7c1bb1549272e283851313aa261c4ba89551396273c186838904aa18042a8836286d30d942db869f13524e045f486a1100e454454b8369073a277c5fb91e517e9277e5518d5118ae1be44ef4aa396ce53849574a9797d21a8440391511b1a47946cc443797d21a84920880686d32fa435088110eaa14c45fb8ca525fa0e7c56d43658b6e1a7c4d48b8706ca070428683690cfa10dc2988a4d9472)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf56341890f18e107e656f81f915c50cf68a088070d0656040bc8551157656542679609169d07c612a872483b707b434181db066e07c435088070efe0cf41b24387964255c45934365a97232d20edc6830d42201c3b781f103b64bec113cb8b1dca27ba0f8c6830d42201c8a891e50b82050a0f6c227066e07c40f6833d9a6a55c4696422783e2004c02382272b6a34c2113c5b30046087e0f58dfd16e507c60f6801303e20cdc0bc86832b024284a92855122822034023826f09ba087c17985f70b8252b466986091099087e10f8d3d2b2a34e210fd141101a1bd43a186832ae2351c0fcc0450bfe28fcae7859103a61ba491241f182f21a0ca928b650b8227e20bcd141100a1a0c0bc41ed82ea07b419b8cad0d061a844029145196a1824a3d8f6483db1a0c35088070ede076e4ce8ee516b505d60ba833700261a0c26e81db2a4a31d20edc4210b82154434186a1101a1d0c6448c850bfe2fc494340238b82008a0bcc305120d05d63418b53132a04948e48c12828b1994a6784071c91048e4ab8d4b1315008e17985f7146d004e011801317b1008e0098d0b0026008c19b8123190e2704a5f86a1100a46ac3bb814b2c6a13a42de8c2f07ea27c2091c0131a16004c4e0801300460cdca5f86a1024620143bb96351879048e40394bf196e324c657854f097a582460f402380262f6400986a7100e2ddc3b78ee51381004e0fc8123028a0cdc0ed80130b72008a009c1db028a0cdca5f86a1101a1d0c40387e50246004c2fc85b902f207b45f2817517c507b65eb85532692019c3048c0c82f32f1c5e4817580fa4e1c16682512af10516091801303f21a9c40686f5043e16b42dc94bf044e05d419e8179168225f40a2926e82f31a9c406874300ce2e8c5654145897a1a9c40786f7100a46ac4068743100e1efc5a0897d1126300456781250aa60fe49a483f503da07c40bc84db0c1a13a41ea8144867b2f1c56283fb1791089e2d694bf0b7215b4353880d0e8608342fc822717ca2e1c5f142278d4e20343a194bf067a423c1378227146e0dd45174227849a090c7d390af007207440fd87412452089c86f85530c1a4d2219ecba7178d0c860a191e52929087e09186a7100e4544009814323ca0e1c5f041db8d4e201c8a880130246050c8f28bd48247004c0fc9141101a1bd40918321066e076c10f833d0eb2343219ed141100a46ac406874318c212f4341833c843f450440686f5043e333c1fd8cca843f2bec4a98af7043e2bf20edc32103b60cdc09180130d06450440387bf101a1d0c1b882110672483c09083d32abe2e1c792432183b616b40919141100e1dbc4fc830b860a46bcac984d121a1076e0ed81238b72048c19b9141100a46ac34180130286549469683651a0e0fd4274412383f2004c2dc868306163c5c78c9141100e1dfc3b783e30246440426c91af14710c2e09c94f72072549416dd33b1425048e3418cc72a4a048a0edc69f002615642e2417597ca2f8c1fd8ac8804752fc350880d0dea2f6c56383fb17ad004e00985c103f20cdc01184210b7a52fc350880d0dea1d0c403831f061612f44458bdb23d62f545eb82db147e573c993958107b20f741fc81db103613644b988110eaa203c37b91a5028a05d2185d4bf0d42203437a8743100e1cbc5f0401380462f3c01189730b7a17040fc8023084216dc25e86810d4e203c37b880d0dea1d0c40387e517aa42842a895811c760f641ee932716762f6c4438bd70642075418583f92b9e05e4ad58012870f12f434086a7100e2f542a8932716760c1c5cd4023804626dc0fc8023070e0cdc2e084210b7a1cd23accd0907f62c0239ac31f2282203437a8743100e1a0c683872f8fca42842a8958107ba343468483fb147e17fc8d881d30b223614374c1f70e5e1e921c3c0232282201c3b78ee516dd008e0fc8387066e008c2e084bd0b7a26fc18f9141100e1a0c2a990d12c120c44187898b2282203437a88070fca1a0c85095811c760f641ee8595131e0fec4a8459584de07dc41786e8804717041c384210b7a07e48a088050eee0cdc2ca8023171116560fc8337043e562c011c6832b0213640114387897a16542db85bd070e25a4ae589e6870f154c1c3460b93e625ac18290d08b2b17040fc85b72282201c3b78ee508422de410f8b74870f39444b2421f8296450440287772c6a203c37b880d0dea1d0c341855311660fec51f85ff2b9e164c10f92ed0eb2008c0bb8903006e56820fcd37f0d42201c8a8838703f22ebc8f28bb90b5a2ebc5d9937f0d4220343a18bbb00ce16e45df41f9a6fe1a84403838722a207e42d681430b2a2f9c8f28c8e8b2b47944ce41f9a6fe1a844038387101a1bd43a191510b2a31dc64891e5191e265c18f82110b7232540fc908e8b2b4dfc3508387100a46ac40687430c16267c4c984bd067b154c86883f50b2a0cf4274460ba6fe1a8440283872356052c25e84e9190a4dfc35088070aa60fd4b048c10870f2ec42db842126fe1a8440686f50e86201c3f285c1070e324464a85530bfe46c403e95cf0b2211bc6c280e922dd0e1e2e0937f0b7a321435088070aa6182c6448387097a582460d43878d4220343a185530bfe164c03086f52b9e01f40748a3f07f220143bb90a1148247bc1c38734932f265c8248b5483f3154c4598a3f0bfe01f4ae781d31656) (ReplayFast.packedGroup 6 0x5e60f6817900260be40da81f085f31a0c6a7855122aa07aca158a7483e3140c53841ed83e205e417c833703d907c61ee81f0844f0dcc53a41f194ea089c0f88178844f05e417c8013044e29d4091c12307a9089e53a80132b0a05e60bc82270f8d13a6223854a82f30f740bc8b7109d216b469144cb8b5a349c69184cb264a1c92274c6830d46201c3b791af100a154c2689344899b039c03844cb9a4601f469342278b7205e60098179044e28540da8b7e844f089c6a781b526710fe62868cd682f30fe450a817914ed0fe61ec83dd836a004a1eccd2102f22dc21eacc5529322c621cfc0c901a20c020c2c3710bee281c10482f31d6a04c414f818524690be652a8013036a32020f8d4bb0025048e34186a1100e45441cf40138026048c0f8851112f507c609181f1134227ec0fcc3812a99048e09181f112e5048e0f881f90d06004c17c86a3100e20143bf914502460f546a5898487ab500c4af92e70c1216ac4ac4123802607e40f882f90d061a8c403877f22a2134c8f1812286cb0b4c4e843118a1a26c20fcc1f103f224f2187c503127d089e34186a3100e1dbc11391ae83f31a0c00982f90d4620148a281f103f216e42de850d136252d44da41f9802607e4286814283f307c434186a3100a451400981f90b82155c34186a3100e1f9418f85511c763d348aa804507b2132c9938311061e165217cc1f1132907e6341801303f21a8c402914503e20be44b1896d07024b9c755860912d616c44b442f980261a0c35188070ede0a1e26a91ae844f135c7a641f9802607c44b089831396266c4d3839512de4b6c73494051e0a3c1c2668601133a3ea42d5860a83e3144400941db88264fe20c2c5f7019a0be4ade829682eb16b410685f90b7a28da009c17517b205d4516817503b60cdc009818527ca201c40688050fca1bd48a281f103f20fe411395ed05a60d92113cad118e64aba0fcc1f9175107c65618bbf177607c45cb41858026076c19b8175030907e66008c0d06fa4c320c2c26f27ca203437a8805228a06145ed8b9b17ae50645ee41859102220c5df81851785004e2dc81750026076c0fc8227066e0a1c3f38809239a2f5a143cac717aa2e6c5e88255050e38ca113c6d30cf23ea417985f70d5a0e54a2541db82ea076c11383d507ba2d0c5a08c4b16690f76353880d0dea0f741fc8387129e212c4c043f99582297c5d643dd92fa0e1c5d443d5966e25c40929053172d0e1e0929052864345cc57242278b7205d4353880722a217043b7832083b705d400980470d4e20343a181db044e08342fc85ad0b7a28dc1668bdb271a2e1c1b2d3d71805089e009817503b61a9c403876f292a1a9c403915117b6089c8f28142844f2f7430085b7067907e60ba8bd283b71a9c4039151008e16e40fc81eb11722f520c2c60127ae4abc9bb93cd0c6105d60c2817514f506160c2833703b605d411386830d4220148a28d3f1a6e23cc6a141858d0605d435088070ede076c5bb91af044e004c40291450efe4eac68c86dd117e061434b963d18de31b44798c6686170ed453042278b72004c0ba86830d42201c3bf822706160cdc1b283d5070e317cb1e81850dba35d21c3c337070d0f566c483878d061a844088755100e1dfc8a88b091a6e30f40588ec086cb0c2c19b8175196e16e434186a1100e4544657854f24ba22b460f430b844e1a0c0ba86a110221d54403877f0ede2ddc182832306160d940588ee513190d96772895a86172ddc77289a0844f076c00980470bee1a0c0ba86a110221d54403877f044e0824a9c8c3c844f004c023868302ea1a84403876f16ee4cbc0f581f98b66008a0edcc8702eb05d419b81f903b607b653c95711501076e0fc8a5482eb07e40ba81ed044e076c2d686830d4220148a2880d0dea201c3b7830b2b2a2aac1b283fb1405089e0fc8175002608342d6804700461f1a0fcc1750d06004c0ed86a1100e20343bf87e50dea07e41138337070e0f54aca83dd07f237e436e8451030a46c4b1e8c6a87f32c5c1fd8d7c87bb316c58f43d582ea076c0fc8227066e0e1c1ea957125fa31a21eacc7129322cca1c3c21106e61a0c35088110eaa201c3bf85f92a720e1caca8c42870f4bec638422783f2076c0ba82270b5a1a0c3508805228a203437a88070ede0c2caca836517220fec55f4365860a46bc77284d121a227da185c365235e3b94268860a844f07e434181db0d4220148a2880d0e86201c3b78175041a16b42de830b0d06089c1b2cb8d25ce2e52113cb87172107e634181db0d42201c3bf8175002613740f6833703f2089c1b2880d0dea1d0c40387e50d06154c2ff92870e4a22ccae785910b2618cc2e8944101d211bc03194b70e5a4aba113caf1197e54ec61041f98bf2217410883731d06086419883bf0cca533a0f6c1db02ea004c0f685ad0d061a8440387e50ede089c6fc845103f246c41b2ccb9174a4aba19ec621223907b634186a1100e1dbc0f6422796ae3b944cc41ed83da2d620fcc9a316c220cc61041ed9dca266a0edc5b902eb07b40ed868302ea1a84403877f03f2089c19b83872b16352caca8c64844f1a0c35088070ede28441138ee52b2a27aa0fcc6830d42201c3bf836482eb07b40ed8683002613742a88175228205e48509581100e20343a186f5067a0cdc267960903f20f54aca83fb18d5)) (q (ReplayFast.packedGroup 6 0x13ae39a84ea84674e04397414984660dac47783390cf2467c337804902921aac33289bd290523be125823290671c6472785ec846705241b5867912a220cc4de814906d608cc47794d9234e17444aa95b10b8923be10883e311de299a4add0af02de412a477c149106608cc104895b11de3ee24adc70b1eba56a42f285ed155e525a477c233247a165647784c8846720cc4de81490d560dac2b0859512b6467c19c824f0cca31342cf82330b36013c4b088a712c70e6ca4b49618be633ea4adc9bd0b6a05242b086ab0b2a16b41f189a912b60824100814910663ee438585610b32383c2f68719292d256e4de81490ac21aac2ca85ad0b6a359c25781c307c612cc24284c9135120ce4de814906d60bf4177824929b2469c2e8919f067256c4332866f0ed6313400e895b106658442e2483391be16d44d48fb9048620ca4adc70b26de17b24acc3e32565255e6698ccf1996462c66449558da216d43df4953ab623adc59649518daa2fb24a7c4b309123fcc069922e92933d742f649479c324c7a49dc93b1f1e10cc85e493b886a10bc7c54939a18642fc21190c4926f442493c8fa6921f42a421590ac921757042f346378bce17a404c85a282930dac31b81491163338c19c414986d622c431b91a729b2052436a82fd0b661efa441c05729051f6e7c3909d0856426a31bc8b12ae622c40a482090b7e359c03b890b0daa0dac33c8883076219042dc85b3041e08fc09f87db0c6e57ec4878f7f0e59243e1f183791ace04dc012802d0226106c7dc89a90722243c0e18e7301b614a429b8ce910323342487d1950a82148467047db829222c46b380772b0d190632091670fb5242e17e814891630dac458824b03020ce2458c1490daa0dac17e85b31162536445fd19f062a1efa458c1c114da0524aa881bd0412029411f85bf03824e3c2d985b905fa05a4458872d1eba0f8c7dc472d85fa18b41ce872c915b22b47c848b182d20e74316863b0e5922b685f84312189224e9c792b280df0394170932300dd0ac615582b3056243523eeccd91aca140467e417382e61f720a4c14914f5007e2fc801e82930dac33c89bd0292092c8cf83390cd6199433780492905221e016801d026d081e62683388293052434f89bd1ace0dac4438207066e084473b94d723b6237c626867100ae3a0c35b87bf05d60bec53a80db26424f941ecc80d0e860f62445c0cd038d221e34f83370b89220e1b589cf11030c4c374484d8d320d4a419c86f154e169a417c36b06261a649d3401f867204c433c801f052e48d406681e48fdf16746f091892c0516561b586790b291f763ee8f8e8fcf0b241cd47dd9f16108c7c6417382e610c421590ba82e705cc86047c7806e00d47e1473599ea1cd23dfd615076116ae2d5836b0cf2029409b8c4d062e044c8d482490ce61d6631f83b08e6718043f7472f93c614246aa4691a232443c2e490cc8d1f1a3c7d284291f451a3e216927e817f07443a580be88cf12bc7dc430d8cde0f420a4c36b0292119c36b830d1ace3b44b0889cf0d521994348940b0666188402a8137005a106c125868f19ee416c8868fab09c605bc4d5468f87aa1cbc7d543d58c0218242808d5c861b0f541868cd08c1b26cc66e89cf27c62f2a186c3d5061a0cf22cad5c515461a64a0f430d86d616b418683130d3208d49d3430d939e415c1868a3d02962a3a264c60d22010f562da83d50eb216544e7862119ea416c49d8a2b029629a21eac3d50eb10c3649f8937097a1a3c186894287ab16d42dd8595139e16ac1ea84c90f7e2a1a264c5bb27c6132451a43d587aa275439989750712261a1eac4bd07aa1324347830c8f7f47943e787371512283caf68a468e6727344aa8975130e154c2ff88b0899347943e78733145d0f561ea895713ce1efc4c5430d8aa20f6c264830d12711efe3ee95ec8eb32a342ca89cf129228ec0a585b5156618848b08aa888cf1d6453f89ad06d61b44354960f0cca1a44199862108ce33d488e4759956226b41b586d10d52583c332869106661884233911d0e6b33dc6804149838229fc1b591bb0292199431083330302364488e8fab14da1cbe219842d220a4fac886472da23a3e9c87190af1ff20acc072956b19cd1c9606c839a896b03ec25a46e986620ccc02a917a8987103434b94cf09f60cc419984c32b350cf65c2833c8c1b3e9c21391088c170f6c25e84c88ba3277c19c45ab86d60bbc4a38a0689d713ac67f446780aa04dc016841b221216ec12583e908cd16561b594d92b8a0c4c34a8aa3021a4f522c8c50d0a06339466d85598d36056c29645578a0614349be94691985132e356924e87bb4d2c35143d992160f64681406780ce34121eccd1f198a4d0c68b43d593d6019c4f342f99de6445c5e0429d8cfe19f46ca41eda65a510c9a740478d024d52009c013008e07b40da8a2c850f07ac3ec41ed808e2f4a0bcc3892545011e0bc804714f505e600981b5008e3492091c09701260a72023c04702f2004c0da8a730a6a3aba023c0470d06320435188070efe2c0c6a58c36808f29d40099585008e1a0c35188070ede0a1c5b8404794ea011c640801303da52ec09141ed99020f642dc8d272b2a34aa023ca75002656145b88179008e0f642dc8dfd03d617e42654179802607b40da81790b721f1a0f8ca6b0a0e2a0a0f6d2bb03d9) (q (ReplayFast.packedGroup 6 0xa5c09980d90332067c0a289c90a823f6c2908b0e896f4f9440388050fca45146958d2503da348a258c00111be0bac17d8a75299612c420280da8963000453a919f08aa53641b5833911be0c5c18a94cb0266170c4e482eb05de16dc11c82fb0cde19c425b862109620f44223800489630f0425844b784ca19bc33884b11d6e17b47619412896319bc338844f1fe60f4222ad4d906d6000419c919f11be29d409981448563116c2344217a71a1a8a019c145000300cc000836b038607040edcf53010e012419c4149852a0a7c2f981e4806729d40d9800106d615f2000c001037600cc00095c529b2052412486af06d6067c3ac414983b616e400080332b8a076c09681490d360c4c6b9867917be085c01380290192034c2d9920d09623ee44614217800200cc18981490d3619e4ae294d30982481c0cc85251a25076e019937b0066535c0198149062635cca6c867903b61a6c5ef80c901a612dc0148cc71f721a6c11f886d06ad076e0198d730626052434d80010cf2571409694d30252159c1cd86d10e5e4b5a019c00103760004019866b06d60ccc19886af033e09243ac4033800205241b580330562076c10b8e81241e45e4466942b1bb2532c1df866527f10ac636a901e83b7237c01980012b0a076c0194219a996081410a94c483b700040a4836b29a6082475a82ef005e00b42608665056100ce46f800100660864017836b029223340d9896d03b6172410891db1cee093c332947d299e0664afa8491262211522e4c149000200cc46f836b036625b40db82eb23b6036c332947d0922533a0edc02d0d2e076a019c0330b7e00cc4d4836b000206cc33c93950c8a2562019c00106d600cc1998133025a0cc446f81490cf20e6c3498e9b11a6130433985670bf50e6e33c85c519d6534a019c00103660c5c332867111be00040a494d31f9200ca158c955049e4fe42cf85c483fb3bdc689403391264fe2000c36b000219ac198820906d629d436b80010cd60ccc8f3875900020dac33582490661000600081490d360c4c53a803306ae0dac0e08235154601be0168d2e80670dac0e0888080030dac53a85c9038225b401988df0cf2052415882110402083c0008333227e07f4320836b14ea1b5c0a483b1252e0e6c39289a90592192c2f7806f1b921a3a037ca7503821b5c0e181370b5600b48c98fb88003052453a85c90562083c104821106d61b5c0e1867900664cac0e0896d11be0ec43169297073a19c4332832d1c9220bc27d89e9073626a41df82c90c823dfc037872d0c1a000432f45c985fa00ce0198a7502920dac46f81c112da172419986710cca0c5c27d8149252e08447148893882617122e4ca750b92237c019805506d607044b68149252e0844100913f0b8a07f634b81fc8b930924019ca7502920ac417780328563237c8cf86650ce20dac19c86d7117e183c0fec89309f500ce1d482eb06d60ce49ae919f062a1dac53a81c311be0c5c33786650ce2052494b84dd063e183c6fb84fb01b610541158ea1081e482ca2b8239241a17b470e80330b8a15b453d8fb723061a4483f8061141a07f47f190690562432c071847883fb0aac0fe82ed04ea17247fd48738d5a1aac43948938cf225ec02a832d0402165c449497b8b3e093a45fc36b117d25d682a90f7067e42b249dc60f09f522b644582388f8f1a5c88b85a680df24ec45640018f8e00047cb8f5f054a49540374973aa2e1c1492b82e12a123caa4b6c60f293a057a49bc937202511a68d0802d08d125ae89784312249197e32f842f1f263e641398f7892af255c4b58427086244a24abd1231f5a10ac89048b18d561584449d10319d600c2419cea124163952146c28d2c41197e7cd8f7b04e63e52306d4030a1e25722bed57311610526306857d02920dac19c81b32ae51836671857d86d6183436896110d52197c419857d1d3520ce30686d12c2225cc2da836b029206ec0d989ad03d60f8c25792b312ad1efe8328f291f0918360a481b3037618341f1857b0afe16b44dd860d06d62fac0a483e5077e06cca6c90eb02c60ce49cc81bb12e612bc1198077073a19e418f80a7075e4a2c12782390e020a847ed87bf19a22bdcb158ac48f7f1f6c41987bf0f5a24dc7be48339f3a43bc21590ec8f7f3efca9490d88c1b18341b594d50c1a052446f82190aba1efc35b82110b051efe3068149241e237c10c801d005e20cc0dd938f0ada0dac44982110b5a56c474187bf04d63b341218fa7222a423c8678ff9215e09d4adc4893829220cc0dd8892906705240dd8973095d18360a481b312e6183441985c50e6a1b5c44989a890671b5c257460d829206ec4b984af06d619e40a481b31ace01dc36085c50e6a237ca69896d049208241d885fb036e20cc7dc81430c1920ce2b1802f0e161044419496d92e617140a488df29a6158c01789a91f721c2c2cc859f049e0bbc3b5896c92e716e41f189730e160dac0a481b3037626b403b86790c8a16cc959841b1db20f2428f8cc492e70dac0a481b3037626b403b86790c8a05240dd89719f72331a4b6c5ed0bf525ae7d784231f61258e7ab89630bd525a62cd824e926f10d421590068d1f1a3c49b49498e162522487c70b1eba3952477c45b01b50f661ec86a0916f243c7c4482f916e08042d996128e6b08d4417472f8bf65322119c233173d) (ReplayFast.packedGroup 6 0x26062f9866f0cca260470783c72ae926061788c9892fb55f414b496b807201d437f872703ee3d6c0e990b90e02435209fd621092a04fc29344c392d616fc4b58a75006619e42618a7e89ef14d427b496b840e00cc4b1867912d616ec1088339066204ac338866b0cca19bc18a8247111d25ae53a803312d625e653e8a5512362a045168a790c061154a0381eb119a29fa4b5c0330b6a29fc52a891b2a9a28b24b1c20f1ed1252601680290ba31184206cd872b05102689283d587b634ca123d5b10be23adc7dd4207927a0f542e182470412081c03f8033072a10245d5896d12b110261ea8a750b86091c10485d1140e081c03f88871d6a17040198395002617cc204936312362562204c66f0cca533c20684092c421e74afb44c3abca004a123c033111e29d412386792bc9091e01983d512920844123896f03d616dc22a436593fa27d450089ec848f252401983950986246c10887e9006625641238a7f21f2436c586836513491fa63f48162910726940c6838126d9130e4a48211041e07ac01983d51106130c4aa845491a718844694959aa1a43e24aad47b17564d1c5d2494980660f548d3820700fe247eaff9171049e16dc11c49118c822a4a45fd2bd13b5220e37488550fd205140b143d587aa076c03c824b040d22063f4815e8b3b25f44bc89770df626021eac3d5006603240e243d580660e5453a83d51d6a082450386710cca0c5c466888712da246c87c8d6728fa4fe42489457111a494c4bd43d594ea0f541998665295200cc1ea83330cca0e5453a896d1efe25bc2ce8d6721f1165e4d483951f72171420981631ace3dfc44043d580660e5444383d50b76084419885d10b7219c433285ad2b620a6444180130c42586c5d58b851ace44c21eac8872c0200cc1ca8a7526ae165c94b86cf0b6a16fc46686a9083638a433088bf246e57fc64d82650c52547479a89112c2e502c9fe8a6b07aa449c2198fb4922325bc11b850f099122fe443841b26ae21ce7dc8a668b2f00cc443839514ea19e42cb92370a9203ec9f489110d81167629689b88b2f00cc4d488871f7248dc9488033246e0e5443995ff0cf217148b885970b3a22fc107948292372954a748381145924662a783db0add2456310801311df2eac469cb8521f52336367960e918744bc7d9842b225522fe4d4824f0b8a167c7dc48a989660364132894e910325bc44048938cca49c2447c01314fd220e20d945728f922064b58fb281eb19e40ed921301ea03340a4486dac360f1c20784132c4120be349961a8fdb08dc87c47358832482c75080d903cd197e2f794370bc918fe7d98427225516ae180955486d71074a328948806700cc0e0836a886f180c6c7436b886e00ca054c265121500ce00085c106d600cc33c80a91cee281c199866b0b561b5c66a45ab81520dac0198339041e0ccc0dd88df1c920c5c3388a7307571184ac140a9806606ec1b583ab1546009400080330dae02a419686e90b560e4446581c301b608440c591d3115916ae1d8823b06a10eae01981bb075512de0f58454875702a412580a9041e00cc09b8113021e0dac10486d723ce0cb410881c3000219e41d583b10c7e16dc2e18a730dba1a7445485ab032619ca22aca7714fa29e437d8a8087570924054c0330dae000433c919f0cd6199433781bb290601fc054836b1b9e00042db88be8153000433c919f0cde00cc46f86650cd606eca41807f003a220c17580a905d6237c36b88cb089e16dc6e5854a8153467c332867106d6373c0e180012c36102406d40338002170400080a90b861154ae28033139e0eac1bc85b71392092c7bf882e875702a4ae28033139e00041b583330b860c5c22a820911be083c7248201075616dc1249497036e12dc13586210cbe08fc165465f939208e40658bd2896f197c230924924550eae054803306d60ccc18b867103225754582403386d602a419984552b8a237c10780328653475c3f640a98002170422a84b714ea04b4054873507560ca422a8211041212dc39a85fb110219e4a644329841e223c10482010e32083c8308ec71a260ca45da8864875708fc9e540a980021154100820f096e21b42db83790d36170c108832d0cf2220444983ab0cda15ac0148407078a3d2429488ad0932230c4668d9b1b26367c5c280a8919b2e04aa190591a55230e69488191a5522b6125844e8757115443684b70002080410785b711020cb410881eb0755224e22a886d0002080410784b714ea04b42db8881065a19e44478759a0c237521d5c36b0cf237541d58758911f168ca468d1291031aac3108249000d21b625b869b08aa0cb411f83529077159c31b91890c5120be4f189e113ca4b3c4ee47599232247c48a918b12351cbe28889e4896f12dc22a88df0402083c6898d871bee1902387c5670bd9197e2b3870e896f000425b85c31a5112de53a8d1308aa083c46f8201227e20ec32f821103d6183425b84611bee223a396c5ff2a691c3e2f285eb0586258a32fc5b7000119069c885208c1b276c9a395428b93117c70444b191de3bda22ac0010b8200048cf86650b8611544e488df0cf20dac19c866b0cde0c54258870f00fe020c33885b7048a49148e0844507a2344c2308621000912c600085c10002467c2e194d911be0c54338836b067212c412785b72c261c044568239292e)))) (q (q (ReplayFast.packedGroup 6 0x170c17a801317562e14893913109ae2724097903e8483007c001803f030a0f340198411056216ec1e483ef048234ac6938d231a4a154c48b94db25450906a3d8237174a24643e791450e6e09046954411879600bc72a85e50b8a1adc2f98ff106d50f361e58033082610442da877d05eb00740168029005e179438785f304ca0334924883b0a822192120cd2503da344a07ac20712de141417a403f806600fc0098003072a03d42e185b711dd03d601f8003003e090415885bb07c6007c25780f505e63764186c24b12e10bce338830c856300cc0098395175617145c294bb272a44c2120c5b50ac616b430a40f58482170c2578003048216d400f83c1079a00fc019839505e63ad41048a072b0a19ac33280f5056226b47dc823709d644c2158c3cd08d20ac427f9181049e067cb1c42f3895e090400f83c1079a00fc0178033072a09ac2338cc712ae092ca1582f288cf007c0198c73046e3ee4126824b013e1fb47ed42418f8a00fe00e802d005200bc001801f0066159c12085e50e1e1adc2f98265019a0364924883b10ca15047f880030ace09042f285f30e1e1c54017876b003e395413280cd003a49244178033005a20ec26283d10052036443285410f8e0f4c225824f03d600fc6958d271a46180c233483ba8e648aa417c5c50c2b0f8c30a47ed867250ac41789ac8d4b31fc61a837d1a3d185625785ad135218542d382451f71185633286151bb1000e00f803300061a4ea6995912705000e00f8003030a00bc1e586930d4a16fc3e2c0330ef91a96a3c865f00470824ac280228d27000c00f86930d4a16d431046a58b860f2c0c284930b6a588420e86b71fe11a4e00f80030792061401986a50026188420986931ae11a9600183bf0d4a1e5e10895b08d4b000c0178e6d07920f2c00e802d00660e5400f81850042124c33c85990b8a17548b59621080e11142f9869d0d26093c9248de1065a48aa0c2c099078e534a001c0030b7e0612349c51f0bc312542a042f5a8f62e9410384bd0a9e4b7c26d4185800616ec0c2801f0bc2258c737812f0ce219bc2e183e307a23fd417a45e18006170c2f0461bac42036405445e1800616ec1f180030b6a17540ed84af12e1175606680cf0c51130e31085a30bc21754068883a843319c43378218800706140198395003e000c73794bb2b0a50ac33783150986197c0098bab0b820f8c34989a88987007c00181850985185625783e3119d130ea5d8e6f0ce25614019866f285607ac09785fd0496060c42a94d307a20f4c1f185b7007e119e2338d271a461bec69044679b3a32ac3cb8b1e807f2eac5d0803e84330f4483094d28007000c75a8209062a0864acc861b004508660018eb50cde1994338820900660e540c28021003e119c07a844b049a16dc1e886210fbe0862233c0330db20e5401084670c2a1b64a4583e288cf483c261846680071a9400147a58ace197a352c5c10b720f8c35289a880f30af41804003830a007c03c85b70c42000c03f844b04960cc4338866f062a0f4483094c4800701e42de80330b6e10840c284c307a6062c5f583eb0786111c1d987c503d6092411f800313924fe433d8d29117e550a001c1eb072a1fb4895912d225e3ecc87390b7054a000c26e8165019625642ce40039b0a29843d2800323fa220406582228fdb51ec5d5857722a64f923e2c033072a0cc41818665299e272487c947b1756081c5d28be9097a2222261c44f09121fb203cc033003e0e540c280210cf24e5425784c30e82092c0ed83390662032403c8ef1025a19c4332866f062a534c12392668e8300cc1ca86791f72230c1f190eb17d615e41f2939907862eac1088013066219941234185803e0264a69802d003a0614ac2812f0e8216fc2da862108c20ca23a0c01f030a50aca5d809929a60f0424788cf0f8a17043f646938c76092c4ab446788ce26a230ad4a10be616dc3104185803e0264a6983c1091e47d401986790e8237641088693030a18542df85b5277a18a230ac69d119e1df430a85b7095d21761c08c18840f081c62441858cf247d400f809929a61d04019818510b9233e45689a9111b092c7dc485d84821df60098d288d2700740178099240636dc7434185879a0f040c286930d561ab423447418efa1d023f6d4350b6e18a23bec01f0132534c2db85c1048218823a0c01f0132534c33294cf078200cc4d684c30d4b0bcc31d84ae89870e543f642f38afa3ee2120c4611a25081eaf18389173a30520fbca79268e29fa0c2c69327b104fe23083d0807f36548898d8c803f081c4b1803309863ad41048a070ce219bc01f85b90b5a17e48bc920f12fa1a941e08251003e588409f80cf0b1a0a7c1668a55145a1df4524401f92c608242fc897d1d6a0c54332866b0ce2233c00f413f827e395201fc4c3041200fc4668a74807f130c75a83150412081c01f82f3030a17dcacc829f04be16cc2359554807f29d401989790b6e130c1038033072a0f8c4d4891b10ba004c1ea85c51d6a0c54332866b0ce2281c104896302d219e418f858503ee00fc84941f783ee260c0a441f78302223201fc26f05ca55ec1368ffd21a600fc0e981f70e821c9c91486ff233a339c85a82411f5921760198207098608245038eb512c617cc42e86a50b8a17cc4d4891b07c60e544c0829f130711ac98d897b12ad) (q (ReplayFast.packedGroup 6 0xfc0178569003e57dcb104333ac02247a179c5b700450b1e00183710d7e00cc179403f807e0b1a180c569007d0bd6a3783008047000c011837314cd0bce19a866f062a0b1e054946f058d076e19982f50c7d008e019800300460bcc1b9891b042212da011c02303b6078e2dd83e283b7008c00186b903c6338c019800306e60dc417980230b76086494b891b072a1ae40ed923d1bee326c35486630a420ccc1ed8a94866744847d6842d22490b1e1638a09049d01e62ef8365058d008e1798033072a0ccc48a800306e21acc35f867907c6156c03c83350ce2199418a8317004501e61f182f300060dc4019836b1caa2cb42ea80790e2a338c127436b80ae3a3a1b2cf6d2b8208b40f443338066000c1b9888f05e61e5c2e2433194b228c48d68a4885eb10cc2128fae85e700cc00183730b5a246c1ca83e321e20dcc2da85ad05db26a41ed8a768563150c2a5424184820e241c08c1284832e6c1be8bb0844f318c12a8b248433089c001420988a23a720f1d60d0669076e4ab841d08360364067802f0b5503d698780f5224610a489040f5884a10bc894403f8b46130c04b8636804716b4ad895f5048e02a4026946f049d007e06c80cf12160c040f1824e8007008c2e08003003e19e401195e5007e08440da81db006616fc1ca8013175603d20edc0030046076c25486d30a9614d494b80330cf2579417941db8066000c94b803f042226a433c80232bca004c5d5839507c606161ea90f0807f007c0018023006619e4af28013072a0cc433586d3210a16fc5d5803f036a170407ac3e31352359c204403f803e000c01183310cca16fc01986792bca004c33882411a39008e019803f002603d42e18bab072a008c46940f58006007c0da8003030a16ec01f80f5140e0ccc33593f081eb000c0c292970b7600fc01983950046007c090857d03b63ad46ec81eb01ea18d49f841db80060614367960c830b008c01f81458c4200cc009839511dd00fe001801f007e1b3c0a2915729a505160198395003e0514001803f0b86376410886ab25ea4a5c01182011d6a159c1b585670b860f8c3678249047e061486483d0830b00a422e85d70bba0b2c46d40f5a8f608dc1ed80f4807f007c0a28333025a37641088e6f0066008c0c2816303b6534c830866d292600fa0edc12d1cde058c34e8dd9042200cc10786790052211c01fc6a503d60e54125823f12b20d940ed803e830b00cc00f8145066604b46ec820f042208040f58e6f072a008c0c294d32312215444890610cda198449d84190d4a082422289588413210c424883d0df620e20c2c033003e0514199812d1bb2083c1008e6f000600a40c282090842101c3528219115a0f0400f8003028a37647378333025a086426e821103d600cc1ca80230492092c11f815f033e06644ac859d05da41c482e8d850f464c0c8c787070f1e251c7c1421992da151427e4209803e05146ec820f066604b401486ab04220e6a0c2c53510c90516001801f036a051400f80230cde4184a69801d062a0bd41048211030a118415885c304310ac601182f5062e084419681eb028a058c019839512aa40bc1e682b106ca05b482643cd80460cb410881eb049608fc7bf80cb0b3908661b583e304310bd600188cd05e90ce612f88da83b7076c15842f580460ce400f866f20c2534c33882f5065311840cc8524858f175416342f5804605140198d1d0d4a0bd4158ca5113a24db430182b085eb2f4479c8c7e807f0e5401f42c780f216ac163824e828b007c011866f20c2534c00e86650ce2000c120818528560ce400f80030ce2199494b80230cde4184a69801d028a17142f8886c830b0cb410483170651008e00f818500463ad46ec85ad1cde1fa401983950b6a16dc125823f1ace032c1e682f500250f361ca8bab12b225fa17ac01f0006061473780231d6a37642d6824b0b6a0ccc2db8d67037219e4107812d040201dc3f789a911521d02179c0131a390ac68a4936c83b7220c5d541858046007c00185ad0b6a16dc4d481b5030a534c00b80c901a6076c20b83e909663ee20c2c01d0b6e16d42d68317062a19bc3328033072a008c00f8163056206141df859f0b32359c06582f5118e1c3c17985f31eae0cb412580cd1152165a17ac39500262eac6038c0b19de303a179c3150cde1994463870f0be609943b580cd03b625ea158c5b50b5a16dc33786650562169c12289a907c63ee4179848307450ac62da80230b6e359c18b816300660e542cd80cb0562004c7788bab12fe076c4ac42b18b3616dc2da85ad004600cc158846107c60bca158c31702c60e546b3803f81962f42011c01f007e0ccc0968dd9041e08042d68eb50d2e000c94b80330b6e092c15880970052032406880d307d20bd42cc873f0026008a17ad2971352092c49d866d1faa189c4a78fb885630e5433c88b10736004c5d586348483524c6fc853529a60f1c27a403f8006007c0da803f0066000c94b801f1126534c39f801311d900fe001801f0b3206d418b86710d2e4fe2001c01f0066000c3494023812e0e544958871115624c44968bab1d91000e00f803f004600cc00182410b7e1df2120c01d005a00bc2f787a50c6e118412040238b66008a120c265019a492441d412f9146364421b8d98807f007c01f83bf079606140018033072a0f341208407080a) (ReplayFast.packedGroup 6 0x72e0c9828528da080400183150d0e1ab494a8d4d0c4207b418986791b0e072c71485fb150a560c7f393112406116c2ab88ad047a12ac11f8249065e036c8cd834f059508f6a9385491159072e0f59295006604ac0ab919b0306072c1fc8cd90df208f41a8837923f61642142c0030326353494a80330d3e07b41898e6702560a141e987f7292605ecae94285845e0a14a3892ef2b9207a21e9cd872b06114453b8a8114f629f426991b4866b0c4c09594890669064e35581ed00060c4c0198679032609d421b8201041e1d642b3845d07a61174209843688bb10dc1078003006607b40c982750d36117476b812d07a1117633c8033000607b40c9827506261aac21b8201041e1d642b3866d03d6183429a84f729263d2221bc0330006064c1898dcf1bb21ae421b8a9314b614a452c8a0d14fa2a6c22ac7f514f110de0018e670626376401981ed032609d4af38a7484eb1a7c9b688c9134a2c344e88a512832180c13a4413806610260f58410832710240f5819300064a5401984119492296454d837d08a910260c980031a9a4a5434f80331cce373c09586bf06021044054822f08122a4a208c23128de0a16142824e8327000c6a684110402104c197812b086e025404b809901a2034c8308193188a18da21bcd4d252a25248a644138402353494a91bf0d7e104c1809061075708046c383ab1c51104e0ab94890306198411e80a906a20b2416085e68823000c01992951a9a0c4c34f86791cce373c09586bf0602418420386632b061184018822f03d2098c53a84098b8a02140df93ec880f36dc117940d03d10f4e46b94d2879b0d5c190d281049d07b6001831300660c8494a83731bb207b434c8235267e0cdc1a993a10d561fdc1b443719d82345a0f6c00306260c846ec81eb06e200cc00183211dae0c4c6ec820102660f341e981ed237247346d241ed900e203440287e50dea451420381ed1962306c5758cad2bda32ba0f6c1ed1b4231746258da283db10244908da71b0e07b2204d4190c064ec456e44079b4a36b46328b272bda36aa202c5cf1a690f4e1908003062637641008ed7026604b494a803307a2198ca4988650a5234d471a8d351872499464143d1862600cc33c88470fee22440b08354879b00cc0f583d1079a1a848508807102245443aa8ec11b6a36c46338b291e8632da1e8c20103d63b5c099812d062619e41e8867b0d0e224442343d19dae04cc0968313006619e43508807100a45448d585710aee3b042a6865107a641848f4942f10ca361c230852907a20fbc2738d6118fa57a4623439b87360f3632690f487371a84850880722a23b046bc43719a2e52c468a432b8d42201c8a890a10ae23b04492925a8643000c18980330cf20cac1908699046a0cdc1a986ab0ac21fdc947812905260e5c8c891e9193249b21b5c54f0b250d9624a9620866719fc85043318c064ec2195c003062600cc33c83210d3208d44268337239e1aac2b086730fee0a4c1cb8c9901b216dc434432180661a9c18bc805228a2a0452a8a7d14f25064522431580662764aef8231072d0bce336949285db0c841d042c7ab1e18ca13ac4b92761086610c8a8084a7452411cca790c0629f210cd38d0d4620148a28a7914fa29544798a2c830b560c539414593a2325a093cea1102e179207ac0d9047101e671c8d40807f0e046d7401f926e3df2001c01f0b82007c2dc800306e600cc00f85bf123626a41ca83e3024e0f8c10c824d049601e403d800306e20dcc953801f0b7e00fc019891b135205a41ca86bf063e04c407a863b19c60cd43378315062e179c58985e5006209442308191028a26a41ea850d030903d61ca80f4843300cc0018373003e16fc447800306e600cc1ca8371003e16fc48d86bf135200fc1f1813103b5061619883d4828b3ff484990e520ee40f413b890082633a8439a802f0f4901e600f85c100f2007c2dc83e280f3007c2e0801f0b7216fc03c41278026061203cc033000600fc1b989a900f20e5417690f080f351ec1ed8ba5175625bca3d925d271a144c9ac403f8b66007a011c04d010d007e0198003072a0dcc18f8023084201e40b4808505e6170c01f81831bfe007c0098621170a2eac7da903f20f600dc08180750dfe4824093401f8006008c01f82f30b7a007c1b886bf043204c201fc003004601e40a281bf0b86021417980330b7a05a400f8421072a0dc41b986bf063e0cbc02b812b014a00fc0098621170a2eac7da9095200225ac13a827721aa51c487441458006008c03c808505e600cc00f837106e61afc2e1888f04a60cbc100820f028a060c6ff815902322442129c03300060dcc1b882f3004601e404285c30b7a223c00f86bf0262015c095803f84a600fa03cc02300660e542e182f3122a0bcc0018023003e0dc435f85bd00f20866100820f031605167f383010c3501e601185bd05e6000c1b9801f00f204c600f802308960b1a03cc057110e0faa00fc0230b860bcc0a2803300060dcc01185bd05e6007c0f5891b08a9007e179802300060dcc019801f00f20b1a00fc0330046000c1b9801f00f3021404181c4803f000c19582f30432008c35f837106e61acc019867906ca1a74199812b026200fc0138569003e58849dc8079089e179c13188ca86cb000c179821900460dc41b986bf0066579c199812b0262))) (q (ReplayFast.packedGroup 6 0xe5c6ff83548257030c10880031cce535435983131bb219e409b812b0b7a015c6e993990cc63adc0c24137818608440018e67062604da0c5c0c300060844733879700ae16f41898dd9031604ac9cc81e912a5062e18982111cce1e5c09bc5bd1bb2529208ec0392b750426319827715ad030e08e85b30cf2000c1898109018607ac100820f026e062c94a81cb03b608f20e5c1cb2a86276c6898ec123d233043e78d2b1a4a0f2c96891450a52539a0e5c69b0396076c1cd8d1483b747a498b8df88397344c6908d2b0cfa0caa0c5c0030212030c0f5811d0b8229d42ab8a7b14ee0ccc53c4137818607ac0848003023a1a7c0198137252a062c36981cb1ace12a434f89a5161a294446493fb26da4f7c2a5837d0c12095429486ca83971a1c35088070fca1014350880722a242847608d3683171a1c34f89c91a42428469241378d0e042406181eb0d3e04dc0e58d6714f6428453b413780660424061946d041e0804001811d0cf2170411f8249049629d436981db0d5a04dc19786450a963b641f180c3111a299a09bca7503b61b4c1f183130cf246fc35f813701324c5c98893151b6e060c19081bf069e0b2c6bd4137826e198cac18157030504de189835325e61fdc20640c38006373c35986b91cce0c4c6ec8109023a1a7c01986790b82030c34d8193045e08c409b818b110e15aca2981f1272a296c1cb84ed1cf907c65248a5915360df454d8a7b256e345a0c5c033072e276209bd1e9262e57aa061c11d0b820f8c08480031cce0c4c6ec869f14ea076c0c588871ace106c533813708a254cc33180c30326005c02482311f7212b49c941db83e21a1c1ec8a7a8317000c1898dd9023a17040c5850d14cd062e0018e67025635341898dd9021200cc33c813708a2560c331866d10b6101a09bca7b14f24a7c540410980060424158818b026d072e2e0811c8317083c10086ab062600cc33c869b0eb20d5c1a9856702ba1fdc714413783b61a7c08e800302120ac4100820f03160bcc2e08d670bde04c419781eb0d5600cc33c81371ce204b40f685a31c5204fc68941378bde0c4c09b86e9039600941a8835705261c64330865f0bce117c72742f3823a042415881db03d617bc001869f1dae17040988d670396047417982011dae1704107818b04960c8434f811d04023b5c2e08d67041e17bc0198d870a66179c76b83130cc257241ab83791bfe148429488191501076e001831503b504fe6c3813e83b7000c94a8109041e080408e85ef03b6062c2e0813104960c8631d88728317062c1f58fe70f490ac611f810883b7000c084820f023a17bc11f81db0c6e179c33092f283b704740018109041e17041f185ef026208fc94a80330402025c7ab871901b20d4412581570756150c15886e50df22924535837d03b50ac6a278a8083972a048dc880722a20dc454a41098006072c34d81091b9e1ae41898dd91cce04740199601110e07a40c982b1064218ec30b88870bde1e4473e92810b824a4444393cf04c50c862f785e908c60cd20c9c3131bb2064a158c231072e39f46ff86dd14e9098e7dc8a6a839704240018dcf06263764733811d0bde00ccb00888703d24f3c131801900920c8411882b10c76179c1cb81ca864317bca2d824f0cc218f42f342b18bde0cd420f85c110e5098e0018e6706263764084960103d2221c6e7811d0bde00cc09b82630562118c31d85e88563043435c85ef05621ae42f78321066b1ae4121864a84c7000c73383131bb2042409b810d2c0207a408e85ef0066098c31d85e70cc248c4a4242638006373c73383131bb2042409b810d0d7204742f7803304c60ac63c8835084c7000c73383131bb2042409b951d0a520434b0081e9023a17bc34f803304620e5ca4285e70bfa17046b382628213000c733812b021235343558313006619e44ec95df0fee08bc2d18dd4821319e4019811d00060c4c7338dd91b9e353409581090d7217bc158802f0ad20cd4231863b0bc90cd62f783350bca0c8619086170a850cd6a728320856319e4019811d00060c4c7338dd91b9e353409586b90bde07a431b810905610c862a58a748563185c31d82b114e9098e3ae8a8083d31c5438c876b06420d42084c2f30b46101c331953308c2117c018822f03d2098c1cb83512502042412742f385e62c4a0a3c637012e168c0a3803083db1fdc83081cb82c2521208ec1ed00060c4c0198679023a1a6411a933f066e0d4c35585610ce6072c94784ef0b4e187c1cb41cb80660cdc35582350d3219e42b0943f06260d4c34f9295239e1fdc0c98e290b6e37849c785a70c3a4ca20c9c31306a600cc73392ef07990476001803303da072c13a8193062604746ec81eb06690f4e37d94dd1d7d0cd63069469047b34549a38d16823b064c019800303da072c13a811d03d61834a348410823b00cc00181ed039609d434d8193062619e47338dcf2c02221c35c86b30ad619cc8f48a9314b613b408e8a9f072e39f20e5c0031a9a064c3108313006619e40e5869b13b2577c0ad83350fee0a4c6f3822f0cd200c40038de0839700cc001929503961024019800303264a540e58a93047a373a142c5030a1a336a11ec6b914fa08f424c854b0a522a0452c8455141908f63438a811492296453d837d0e65072e001929500660a140e5802501321fdcac1823f284d) (q (ReplayFast.packedGroup 6 0x203437a8a5514fa2a0411c93b1141903be2de805a80cf4fac9b4849680b7016c34f92dd14ea008402d81370aad016e02d85b9026e019c16681bb1a4e34949eb8d2a80b716b403382ef14ea019c07c83a90dae000c010818d137a04e4077867705d60684126824300ee016ca1395c902ba29cc99091f082bb1a6c0ae867311ae39046bd840f0a7247120d0c24306a1063653a8067075a19dc2bd832880cf16b409b81a106de019c2fc8297053e06cc9099275049d019e0c681370b7207f4353880d0e86349c6928cc700ce348a0fec1370b7206340fe949706f2349c69292af1a5507f60c68021026e06840d9869b000619dc15885830cda199c2ae945929920dbcae492b1036e08c40fe42b1831a00840d081b3000619dc875915b0af20dbc9da81b723ae47048f4824f069651f4118853b0a7d09ae149824e834329d40c6c1bb026e000c0c685f50bf2070409c949723ee57ec31082b082bb1a6cacb815d034106365398021031a19dc09b85830cde198433393a31bfe53241aa418d837609ac2fc818c84d716e409b918d00062a849cc862104d60704158cfdb1266410c11c8a80852705fc1a8422da21244547d3842b19c104de0108137045a344cabf95b10b7a43ac9cc85f10b5a16e42ad829312c2028c749814706ca2192149c5f10b5a16e42ad81cb052508b609b8a748433144428189b6826f17c4355867728fe56c409b82ef031b0db4711829e826f17c4355867728fe156cad8957f004216e42de85ad2732072c16581e88043008409b8bd282eb094451f413784320cd40108bd300422f442f886ab043219dca3f855b2b6255fc010869f06660dd4390825f0b7a16b409381b502ea0bc48ae818d056102c69cc93888043008468985bd0162086409b8b1500260dd4265958d05ce57342fc93991d663fa40518d870336149209bc2f90162008409b869f04320dd42dc86d9099504de34f8219016256c4abf86ab0bf2000c33b80a10b7a25842d6939921d60c72058c2f90006008405882190b5a004c35689910d061a8c403876f16e24cbc6938d251a4601f41888a3e816300842dc822d026e1a0c35188070ede4cbc05888110eaa0bb464040b1987e1a0c35188110eaa201c3bf80b085f30084689422d8b7216b411682938be216b42de855b2b6243ac9cc80a901b20bac186402184320cd4341833704321aac35188110eaa17e433b8375232e00842de81b502ea272c57c8184826f1a0c3518805228a201c3bf80030b5a04dc17c832f16f904de5ca832f1699008633b83370bf204dc149801328ce465c01087e7000f0bbc0034293826e0cdc2fc8677043216e435595b10ab651fca4583950b7a16b41468127019e15240da91c1052504de19b82190b720dd42fc8677026e004c1ca84cb0b5a08b42a381b5282a057c065431d81461a7418e8030866f086419983358376004a199c5b90be256c42ad85bd0b5a08b4875939901520364a37830d94460c3475b40b1865e32fc0588b32865f39a41fb952285f32d3c5a588f316890b9e2fc855f1c9a028c75940a181420dd42e4915d05ce097c14b421994ea0be410c832b8bf219dc1b68329826e29ca17cc5b905f10c86026844907c90be653a8a7d05f208645408a7b0c024b0c954880d0a521bd4971431580062852188c271160508b62f8855b0e0257d4116890a85f308642d685bd0b7217c4ad8855b2afe4e64afa82f9059702a416582eb061b013412742f98b7217c42ad85bd2b624e642d681e885e7122424a8e72859743ac9cc85d107c90ac61ca90f9221208de103823707ea2e92149d0f922123e9c88a842b046d08662d685b9043108f60e8874b1f79089e9d88b02841f098439042018b3245a472a41f18d8206d436c41db83b62c2a0f6c5110621076e6468d3d07f6350a0c9cc1315ae4f6c9d8418b8da6549a0c2c50d0a2226d209bc6d72a4d04ce016802b0cbe179c231946104c904b61308aac825707c488040c38ac2231a019c4bd1505000e0018313025608d4061869706a600cc3fb812b062600cc34b823506a64ae41b48192818704ac2da812b006619e400183130d3208d41a992b9018604b46a692f303261fdc1008d8705f104b606180330256000c34c8313046a0d4c99f92b90cf24a3ca7892208187000c06192950309030e09580030d320c4c11a80c328b600945b38a98825704ac1b980330cf2000c18994d5252a3b5c6e78133025a080409b85bf041e4a5c7f885c307c61abc9c184af1baa534c1e5830c826f07b400180c3026e34a4a348d1c826f19e406181ed00064dec189812b06e6535494a8ed70242373c0f5820128da04dc2e089c51a1e141419e4137826e34740ed8d28826f0f8c0f88d6721ae062c09b87d70e92136c25e8d0e8423032404341ed82560dcc01986790d5607b41088003062a0c4c76b8dcf026604b410087592706168a108c1ed02560dcc061929700060c5476b8dcf0d3604cc09683d11a3907b60958373018600cc0018313252a3b5c6e78133025a08040f694d3041e34746c38328841f1a5411f945a8257000c09593ef14e907c61ea887883d302a406c828c839708bc11880a88317089c6d4413f827e00c20c2c0c3153104de2ba8f450a9e36ca095ca7f0187030c9bd80028187030c10880030316535435f812b0b0619841898dd90066064c1188a732746) (ReplayFast.packedGroup 6 0x17c4a3f4355839650f40544337a73202a219ac6031b550cce83982051b6d04ce1b783b1036e0e440f340b78126005c04b8027012a21ec438821b203a406405b835f0752408a098c5b30b8217bc09882fd03761b5c0e1861903ce192c118854506a2509cae494291bfe05842908132865f4e745b541e78bde036c30c931503cd0bb618c82ec85f7158417d810b065332649e4431da8424e2a18bc1bb14fd0c463368671251d0c36a0e938a85f3159c39142f585ea0f6c66342f5895e15b41f18003198e0be44468fb9013e09346958d271a462c0c17a8775200610a484b42f98e16106c76c83c928250bd65b881f316050bb60ff893485cf0c4c6ee8e6685970c64af742b18cfa4c6214ec94d04b21bec4a2426184c208e214dc6ab10890a0611a8699243650740b0427587a6348a129c02b063208bca2d42278006089a11cd41501dd0426818902b205240dc81a903b047218bc084423981d203947d24227844e34ac11c822700ce06cc96188070ede2f4c9d591ae84732dc4113c1bb00cd083e183890683eb237446c871e80cf000c03341ef9d8239ac3e741ed85364a846df86170386393a0f4c3072a31078648294ea80cf006c0f587d91429006e00d806683b716dc061401b80062a0400d8a1514f619f444b8a448037006c50a8a552a6228342f98a81258620148a2867d148a0c1c96d81db09a21bb20edd2e106fa1e220d0c2512845006e00d8a748327153c9b5401b8382006c033c02114ed006e00d81a100ce536436b81931c6e0de42db82531501006e0d0806729b2008434f81930dae0bbc71b81c3003655bc127401b85de11ac0438961052a006ca2f4193832628520d0c02114ee076c0c981a083b70bf436b85f70536161c1b68e37038652ac47d945f0c32129c95041a180ce536450a40678382019a0c9d5311419041647d926280cf0084033819314ee000c50a87d903de07d45168a7b0d060c142a886a3123a3d34403880d100a1f9499386f50eee38ec08283b9068a1b8c3d893e70c022a020c9c02114ee019c18a95310006064c51686830d462474403880d12661dfc37a836d230e094452295231501019e0338a7c8327064c0108a7914ee134c8894193838224f4001938d0d42201c3b78a151dca28b2033c5b300cd063601484b082eb1a3445940d58be203520aec6ab1f7504de00181e0825b06ac23c412780860a02084c3b70f6d03be89e886481ab03645114077a6ca2852033c5c10042050c53b8a7907b6444a023c3db1a4100862d6801f8b7a03bc34f8047025a16e436c80670d3e011c077812d0b721b6403b95b1273217c42ad81270d3e011c0778021272a1a9c4029145101a1bd42dc84af015203346938d231a56331c8e08ded2546180c3ed801f19020df408440218d3e011c077812d0b72008436c806780ce01de1ba84cb1a25019e03386a7101a349c09786f5044e3202033c69f0d1633b4654818d053a3cf2010c69f025a16e435580ef008e1b64a4580210b7256c42ad85f10341011e2de815d0042155c096804706ea17e40ba815d026e08e403395cd2712199cad48913242603547dc8cc480cf000c2dc823902ea04b40238375256217e40ae81370c424e64489921300ee522c06a854700ce496414b82511a36345c51f8d18826f0dd42fc8b150996563409b93991226028c7498d870a8e147a09bc3750bf209d2023c0ef0b7205d434386a3100a451440686f50e86057400181e903da076c0c981372832180c63e8c87008e31d20f6cd0d1a8e34fc66793431a7107a614286e5031a4ec49ff417581de16e40ae812d0042083c0c6946903d217e41ba81b5135e07b40c29373059a0a5c0ba8d1683d306d40f4420f804216e40ae80ef041d09d6ae6855f1c9a028c489420fa8d2346c63f8d1f1a32312c61a41e9935e272c0f6818526ea500a0aec69f025a16e411c95b12afe03bc0108003056207a4390820f04a205746799417134a23249b692e112cd0576355948b0ab656c42f8812721d6359c8ad854702b907a62ad957f0be219dc13a941722b606e46f681e907be0f84725828d2456036429c86b923f107a60939399261207a2158c5bd025a55fc15880ef0e42097c46d91910d56522c2a3820f047256c42ad86a710221d542f880210006049c875915b02ba05841658d1f18fe515461a42cb88be574c28f415d86ea156cabf86ab26124714915867102b90ac6ad8812d037203bc2ad85b90be20bd411c91c10042072c1274239836a04b20fec503186506869cc90eb039602a406c946f2c42093c03d8eb6826f2c1c61d8b7510963212096c12d01de16e434383170d4504b653a80ef0b72008409b81a10bf256c42ad812d03fa48dc14641fd8d361e720aec6772b9a014c6ea412da82e156cad8957f02b61a6c2fc852d155a04b412f8cf3024e52041cb95d2826f03bc0ae81fd047216f409b423994ea17d407780030cee29cc1bb818a83fb05740108a75034351a4539418d8a1a13aa09bc69f0d0e04dc37287dd27fe1be414286011e79057653a85bd01de000c0ae95b12732156c2f883770e3206342f5953f298d05762ad95b10be203bc0ae85b921d64e640f481910dba09d409b415dab624e640018aa10be2156c077802106ee063405481cb28de50b40ae418d8cee57920aec1370dca4ffc14282d309aa40aa09bc6870d42))))) (q (q (q (ReplayFast.packedGroup 6 0x1a7c9c082450486438c11f82350b8a00cc0a085f703920dd414f819f00ed050603f869f270209147d3823f211e00e412190e301ca08d42e2862d046208bc0a0960525ee106c26480730e0a495cacf8715219d05067d3908f0072438c81c81e10022442413290cf28760a8c8d18ee9099210ac7fc93f3222901fe03f85bf04660f8c09540a5a0720cbc5c783f513a501fe03f82350b8a1a540198245048608fc0e48375014a1aa435b819f053d02961ba89ad00ee438a03fc23505ea348203bd1b720ae05340d690c721f100ce03b85bd00fe01dc33b82e10b7602940a085b90b5a1a1c6b381bb215e1a8409c880502ee25144a6825907364b3c96c911d06f214a47ae8351221253c42c5852100662864a598a48828301fc03b85bb073a08cc0a09213049a092c3e4414180ee16ec05282330b7216b47d3801f095e15fc7b18cc6815b083493e40a580ee16ec0f28d67037604e44a5903880ff01dc2de80a5046a01dc2dd8d67027206ec2dc837300fe08d42dd833d0ab617c40e540a580ee16f411a80770b76359c81c807f0b76359c11a8231045e252c0dd85b9067a156c2f88373015101fe11f801e80ef03ac114807f015a03ac0a080770722232c12683790b8606ec05281770b820552052c39d0676252c813902b206e0a9407480a504de0b643b48f1121be092c81040a5a056409c9538fc301070a9419d824b20421d2c86f407f80ee050407580ad00fe1b5c71b8083037602941a885c302c200ac10d9245088a112c00d89c5129640dc81c9033206247b47e14077815a03ac0a08077075208aa0aac5b702a908ae05680eb028201dc1bc85b70376093c0f585c1053a05dc05685c3062e03aa03bc6d70b860e740dd83511c6e53c4115822d04a6252c8f9894d00ee24ca129c33b204e40bc80d8361205108b636b8e370ed600ac18c87c084571b5c71b82fe828303ac0568141045306ec09c4177a07223249b692db12cd05564a6839b229105060a081bb0462170c4a582432072170c81588cb2662170481b82f3192e18bc81d4141837608fc00d40eb815a170c19d8229139203ac09087a70636044c086810f20ae41d412283570cf6190429e8d7122362e0c8e48445291e0552075c229049a02b42e189c920723c5c114806d04560b840a085c313920784041839101b601fc1ce824b248a11143e4800501d6497a0a0cf1705c20d44ae4814129e219042858d710cf61a844eb880f0dee05da115c245045302b42e1822905de08ac4e4839d075242bc19d835121f253c483a8361219e20043b5422b848608a605685c3084208a41c88281049e27248718fa7045620c409c87bd20ae00ac116422b9f4e438c1c8839d045640e41a7803704a6530c991826c85c3198c188428184520e4405685c308420e7411785191392438c7d39057045604e4116c0e51e2e10846fb80a7036e41d47fc80db299202340d3803508da4d7c15482a3223a433c2ec951484573e9c87180e520ae05347bf80c1035e4c7c88d87050a82121c24a925718f20b82114c0ad0b8608aca13835129e24804114422b815a170c21082310456272487c90e31f4e415c07282a7035a053409c81b7033241d406d80a7011a11b4a958ff8829b415c7d3833b1efe40e477f8101029908ae2e194f12402058408c82298c82272481c81e193ae04945c140c38456169a056c22d015a1a6412982350b0a46f46b38228815b030c8de81bb038602b4ab98087009a006c6b3812a815b030c11683910386036c8de83a90502171425383a70376093c05685f703da082c91a9222815b0ea41278391038617140dd80ad1eae036c2538e731db207847dc8d672106282a140c23f045a0e4406181c3237a06ec2e280db094e39cc29b801b153108b614080c3038608b4043801902c209141a8422d818646f411682fd0b8908b636b8e370386525c11682ff86a2093c0b082e38056006410d422d8462036c17985c5094e0bfa099d0a908fa42c2061d1bd0466030c1b7822d026617142c28699046a094c114d0af07220e7419d83a921c60a941148f110ed209b490995730f9109b685790e3054a3e9c12780e505b209bc7ab9293210504ce1c8839d05fa06dc87180db04da3e9c90995731ff2423c94687ad02660a8c867426d88da438c36a862d1e2e0e74072826d219e04cc13785f705c60f8c89b876722023fe43f58df082671b5409991f684db039402e833b011e14bc15194f9215e1d9c3b285190fd61d8c82b88a5034e3fe40cd9074845b0a049a085c4818754bc8de8233073a3e9c02e80c30b8a18b417e90e301ca08b41bc839104663e9c8ca81c7083a23a407d91091ff2445401a95bb02721c1481c9257129625347709148845b438c1ce833b21f20a9c44591952baa0b8420e911b0eca495c88481b10f0e3dcc23e838f22223ddc88e862b219d030e78b8699046a094c14083910772433c38c856504da17cc94780c30ce2046c2f189290b32184c293822c877308d4857839d06761004788876925aa071c07690e32a123fe2084d2bf02110a7614e91f28757117c28f439b84b225343018944855701840eb82ab24e507962dd8d28831b12fc0c6853b03ca14840cd8a6505290dde342961886e708340108d2886e3187c4534369aa8a036a19bc55b066e56c2008ced90022106c1e4851e86cb4a5c18b435f8d56) (q (ReplayFast.packedGroup 6 0x28661b9079008d001e2da85bf164618840034047808e2c0c6958a751a261ab405096331a4e4d846928601016e2f4c344836f0da2493c6908551073a16d459182ef0366348c1bc81ef06ee02b406a81eb043a094412794f3052902de68986ad14ea0dbc05086d1249e3484b198d2726c22c5469286750d2a30dca46812916e20c1c74481eb16460bbc0d981b7072203ac0c681048143000c09788070efe1dbc61b8a7506de2dc418392cd03d60bcc69480b7025e201c3b78c3716e24b340f582ef00423484689948d1a5620148a286ad14ea0dbc69381311a4a17cc0508029006504c633e8eab02aa20fa05bc227016d011e0238c811a5230dc1ad8d2a825f34a49618d2a816f0bd469040479606344c05b804682531a54695948d14ea0dd46e78313025207ac13a41298d2a0dd433a8dcf237e0c4c02a8332808f349c0988d250b6a348c2a9804717a6000c695812f026a331c2de8d21025204fc39c87430e8e1bd492e891702ea17349f395cf0c6611c452582df01d214ac0fa413f8d12208442e8eaa826b16d4098812f008e000c6928bd316e234ac6918689060a154c09a85bb1a4204a42948e0507b6082209ac5bb1a42182c6824131808e16ec2da800314ea04c409a80a3041607fc11c40a38be60dd414f87fb0146098209ad48d00060b3409a84bb1a42349c5e98b711a56348c34483050c06153c38e41358a3e117c92c41318a5204a66908d2717a62dc46958d230d120c142a792c7103a454499384cf24b9011e00186950b76011c0f585b51a42349c5b88d2b1a460f4c181924c808f16d453a80471a56349c2dd8d21291a0bb469186030a9e1a140848129122e0dac1f7821d02620b3431987f122a249741ed85c3198d04c617685f30d2a0dd414f824f014653cc9798301027d04a630185f306ea1d0c3c288210fe64b1c3198529059a505407780a3053d04262e183e2808f349c02385bb1a41011e6928d2b0c0216d42b686210b860f8c6638047220903562a892ab0c9e0d8a05bcb0314ea58cc3568d12816339041ac40ad9d56208437a92ab23f60b1c39940ab8cee0d7a041c3b708a64eb404e4077890e036a037c42100fe4fac20d923d005a058c3df405b8cfe3fb499a40298366006a00fc0290b5a08342dd8027003d00a62de957f00061aac02d8033282e00a202dc05b0be202c202dc05b004e16ec2dc85ad121e17c42ad8355039602a40ab839101aa51bc0d9826b284e0a4c0c88fe70c8201da02dc5f10ab616e445e82cb0b5a02a2014d57f0b7a16ec01385ad003e517400186ab2afe00cc2dc85ad0051007e00f8d288053505c2f8855b0cee1a6c01386ab005e0074260812900520d2c056824702ba12bc1258ea10d1e331a014c01d0cee16e42f8855b2afe01bc34d805b005e00a43348351078e0efc0a085e480b700c4720908a80530e442f8855b0d5600bc09480a9068e02b2013c05b2432016c1c881bb0052009c2ad85f10b7a16b4195890b1eae0cda013c0030d56070401380330d36016c1c881c301b6020c2b082350651020e36b805b0722070401380030d5600cc01481c301b64a5caa285c48053009c02d8391005207b40e193928053009c02d83910dae070c0f340278382016c0018027002e00940dd957f026a4864041821b005216fc00d88ab104a02da041c36d0fbd00a602d81bb2afe005c00181c12432009c1c8821b0036020c39f80290b8621ec0fb89228053026404b8017004a04d4abf80d3019200a410883e709662094084408381a618a42db821112d1016e02d81c100061aac0198097004a02640b08351290a17ac121949680b7070c34d81c1061a0bfc02d83512ba613ec118848b01b5016e36b8e3703820c34098869b252e070c02d85f1292e0bac1b4824305f6171202dc6d71c6e0704186813105fe06ec34d805b07620bac085848b091e229c041801b06c9020e11d827f2b92242a02dc1bb1bfe1b7436b81c1061a0bfc0e183110462509c02d916322d2471202dc1c10dae06ec0e18e37061a0bfc1d68311046237fc36e92970a9613c402d80030272542c05588ad089e006c4a58fc3204e020c815405b8dae38dc34d83710462572406c81bb03821b5c71b830d02624a5c2e2836500b60a34ab982628623451c7f9854a861b000c01386d71c6e55fc00b821b004a4a5c0dd8825026a408400d887a85ff070434d92970dae38dc0e1813105fe19c432e866f063205742f8949705d61dac2f683691932171217fc6d71c6e04c434d929703860d4c11a82310e2a2cb41b485c483df18240f742fd850237f217ac20d00410bce9a0890d0b0d0a76ab4887e850307ac0104211802e0842136c6a3258619fc67c4259a90e2d42129c063012211dc94e4233854a437a116c227002508ae6b882271ad508a60018b7080ef4e3c03b41e183ba000c10d41a18ca6068482f41c9965a03547ab4177897a19520aac379292d05362cc8f5c8283169411f95b0825711bc3cd400fa48e487c272847d001e2312052d237083901fe20e841b019e56b203bc4c919c1004600885b51a51004603f8033002201dc1199605025501de03f803319c6050434a89ad2212581488083b5215e0cec26487b3223a1dec186401180ee08cc6b880a50022442203bc6950d521ae43d589ad039246dc03b835125de438a0a0c41d01b20e5c18e407f80fe) (ReplayFast.packedGroup 6 0x3f7406f805d214a509ca1482a7019902ce7548ea7016e05a400b90ad00563f7402c8f8912b642bc0b89027018e428c06e92010c1e1a6c05980591f1242bc0b89027016e05a44ad81c703320734900860f0d3604340158fdd006a037c00b90ad1d4e3aa41c8834929923fcca3b90ab22c642c404190a700ae456c427858105cd037621080df0c5a12a425281cd24960e7436a86c1076218e447d8972818f005c8568169016e3a9c75480c70952190c32481c722b20732063c017215a05a405b80c70946328406e83a911ea2cc40e2800306ea4ac206ec017215a151485880591f12256c8578171204e480426e860f00563f7406f805d214a509ca1482ad019b0374290916920ce04b485540c780b23e244ad90af02e2409c900860f0d36005c85681691bd202cea138a970969016600b90ad089a02cc02c90af002e42b40b480b72892021c8138019000605b416d904b0a26058494b894a8167005c8568169018e429c05980c1a04e135c85740b3802e42b402c8545216242bc0b480c7214e51240cc84430006419c85481ab24661e7c3d3922701fe062202cc017215a05a402c9027089a512202cc017215a05a409090af02da412c8bf80b72496546c01581a5022a51aca7891bd09ba48ac9ca84bf0842110c8e290a9242e292c855402b8056067c8138017215a05a485781711f121134909402b88d600aa00bc0cd002e57ec0b480b7019a04bc0e281370166030436b839d1d523a9c00b846b00b242a4137911f05220a3c8519505023904de06680172bf63aa475380b702d2005c066812f08d63e2407386d7073a0164854847100c60a4488f907d05160a3c09b412f819a05a405b81c6819b005c0cf9027025e033209bd0a323de427a098cecd075d04be00b8169033e04a6813811ba15e02dc8e080b189ae429a04dca4d0bb5016600b816900b211149094059802e00ae06680a7204d005e0158017214e05a405b895b23823e22015c017214e00ac900811a8057005c8538169016e02c40af82990032409c01590af02e23e2421f808680573f740b480b10532409c01e805902be0094082801909ba038c24c80b72152018c01590ab1c36108404388b6805705a414c9027007a51ac833815f01fe00ac09490a50352061c84f82b7013504a60af802507521ffc47a40b1802e429c058811ba04e05a405b91c1019b03347c440b189ba016400b90a71fba05a405b91c1023602c404b8099213e42ac7c4803501c6126479684570e1a42cc94c9135215222dc6c2411b9f1200d426e849907820efc85590a9116e386a058c057243202c202cc017214e05a405b91c1002e429c08d80031fba038c0b48ea71d523e2412780352b4201642bf86ff0fd642bc4ad8171204e480430794390d36530409b411b82d202dc8e081179f12012e21a90ae802f3f740718169016e005c2108423086242a47c4824b010e093483e801d214609dc15792690e2242cc92b82a92b49005e7ee804b022e046c0018025002e05a443b813b024a409a08dcf890082041440d411780963e248518fdd02621c343d887b91cbe0abc9f0826f04e641f4859909f03ba484416182672156171cad3404b9fba04a400e804b20fa046c12690a3055e1c4c39893e1216649a408b41299fba05a405b80870237111408bd0af23da42a2082c47508e642cc78190b081db000c09c409b81160994201826f2166026c15a921c81d7000c09d40cd82e242ba05bc0ed1fba041405b81290cde19947538ea901e63e2408b80c9019e033459790a311d23f740798f8901d6540437f87eb025203343cc82af04de09cc83e909f03be099208bc1690a16256a06ec12f215d02de07d90ad09ba02dc85380dd01e63e24a5386fd243e491c3ab9225215213c4825811b0f1e42948339553204e543c28d8e792155037607984dd016e429c07d90ad1f120374854803b06150376278895a816f03ec85680dd08ea11c405b90b281bb42bc06e8129022e3e2409e895b02e20d243079026822f04a433286710192013408b84fb077e39048ef413d81ba046c7c44135800604f208dc4dd025203ac06780cd11d23f74a8086fd248e045c825878f20ce046c0db8396822f04a41a4811702be06f484840dd89ba03ac07d90ad019e033406490a501da3f740798b2f1f12428c15390af01ba06a40d69067209613c4854812f2a021bf490f82e91b0a0ecc71790aa825f05c46fb902681bb3e2401a808b01d603749af4129825203cc7c490af025e03ec8568135214e04fc0b4895b02e247b481390a909e220c209fc135214e032406780cd165e428c0798f89215e03ac07d90ad2a021e6437e870704de09dc13987570e6241f484f87cb1c7a42cc2e385e32b4e42aa09ac0c9019e033459790a301e63e24075813f0f3209bc13b827320fa427c02c8134827f0324067812f019a2cbc0798f89215e03ec8568ea71d5205a44ad8171204e20c408684f309e213b41e291992152428c83e811d25e20aba09ac57f03c104767c4811d20f904c64819516825f0414094c0ed1fb9041607d90ad216211cc07580f31f1200d440d40eb81f642b4857843501e63e2205bd135215102863cc82af04de09cc83e9211213d011e02380a10d3e000c5b8812f186e54c44038d210ede02b650d8020814308a40f28d211a52011c0f980a10ee61ce476085b51a45))) (q (ReplayFast.packedGroup 6 0x15142a3816101ba113c0168fdd149a0faa012c4dd00d242a40208ea902fe05940b08ed7004a00b4019951b215e137c85885471636043406e809b1fb901a6854904b110a012c85590a900d21cac9b3926080d3012c85590a920960eec23b80690082409c08080630122005c0a888c50f1e554c19d90b120ce4294125907d0086025422c87b10dc6074c718909e812b02dc04a88d1009638c48c14069a09642a402590ab0082409c00b8f89006e03b408380691b09041e7c48105820e42a2076d04b110a42a2024c04b2156005c02440698f464c0c8c7870700d2518a066c545184502ce020902701633894058404b821a012c0768fdc810f066c7ee404ba15e026400b80871f1202cc854842d2a02012c04390af08a204448588041204e146c06e915f016102ce2288087022242c47c490af078e010481384d7020a033485340878182429c05980dc809b42bc0209027016e05fc043804d016104467c480df215642bc08890ad1f1210d423980170082409c01b804e822342bc02090270162028405b8c1681433e24087907d002e02dc31686470c76428c85980e505524c743829257255a028416e410f8afe111c1f140dd821a42b40209027007a005c857810f0222037409b8f8881bb043406e810e822310a406690a8821f42bc08690ad01c60104813803d002e42ac04e87130e62043c7c48111085242a424f824d226a428c31790b282230104813803d215a42ac071809d0e261cc4ad7410f886a04da086d0a70183010406041058132005ca808e2f0097012c83340dd88960372076ce9300a60f042de83ea81bb0f04ad140cd88420f0475080b7019a42b4ab185a907c5033624c84212b46045a025c041204e040c37e86ff04ae1fac0c480b7035606a485890a5091a23ec47a804a81670f0419040a19fba09bc6f64083877e10f420b846d215a3e240738041204e00dc00b90af086a013e03895ab0e0d0126a53934d0255010602080492096020c85692811f1202847ee804f22f9020e0418049209602cc85390af00824a047c484330209020e09790a9090a012482580b3214e42bc02080170e061ca40418115082e13749408f89086614540208049209604bc854841709de04347538ea90f52033400d4083825e110485440498166429c8578047002e012408790670222020c7c4803b01ba42b408e86fd248e215c09e40dd81063e24024810f20ce04bc85480b3214e005c7538ea9025a529c23a86fd2166491c2d084dd0f1d020e024804101da021409790a9016e0104016808301b904460898111005a04bc85480b3214e42bc7538ea9084210bc0a040498166429c8578041026610cc0248f888267010402380b7026642c42a290ad00923e2405080dc826737dc83390af0082005c42b918f0e060554082c041002e0412024c049026904be05b80410b1a3f7409f90ad07de011c0a7904b025e1514099414f827e42b485780b3214e10940208047002e4a047c495010dfa487c919813c825f010485780b3214e109400b84e317de1e8c8c787290f1e1454833801b021e04ba09fd0af0166429c212847101c604b424d8f890f7203ac94c94cd209502ce8578041008e005c05990a9027e42b47128fdd02ba42ac0a78f890056137c09e415d827e42b41e08447293d05567c4818101d904fe05990a9022a42bc21480570082005c0a78f89027e3f74a8083eb0e061ca42bf801b0a2a137427192012095053e08a804101da0214a4f41158082000c72d4105aa0204547ee40b3829e010405940a1802e42bc21a95010e0e1cc437f87eb01be126c23a846f216642ac04c80a1020a428a0a7c041016e03741df843d01070434825810f20ce069c089811101fe42bc00b8ea71d52020c0a7918f0e06338c7c49501086a050685684850f5104fe05b80410b1904b600b94a7269a1e6a020c041033e3f72083c42d215d012e84f88a52145010609f8f89006a01048538047002e06640dd90670096412c90084dd0dba041c09b8117822e42b2083c1b501be017400b854522be42c485790ab005604b485482a1106a121446d404b802e069c0258545216242bc42b872b244e202a025c107034e3e2406f805d0116005c856804b248e05040a7847108de137485490ab087a1c2a025d0ad1f12005c37e804b2a0105060d38017248e095c3b1871b1e1a0a841c2833b0726429209fc041214e011c05b81b523810106023804101c6037c8568f89009206d49224041a15e0104825813f002e09a209fc0eb1f1101060cc9067020e069c020809d124e1c2209ec545216104dea8080df0f7504be00191d4823b3e2400b8074822b02dc2c640eb821a01240be80ea81bb16347ee40cd865a4752063c5bf22ed02ce0019548810713742708417092242c202cc01713ad00ae21686f12a01005e05b816900b23e24857895b02e2409c30780b3002e07348de9394802f000c00b90ad00b23e244ad90af02e2409c9008169021a37d436e8545216200ac7ee803501be4bdc8ad90a70106118c85540b380b23e244ad90af02e2409c0868df5018e428c02c8f8912b6005c85680b3094602dc06688fb213e0a8c2a290b1215e05c4813920109ba183c0158fdd01be01740b48ea71d52419c36e812d2156188c23140cd802e42b405985452162031c85180591f12256c8578171204e480426e860f0056) (q (ReplayFast.packedGroup 6 0x15b4084401d803a170c0f1401da37a00745ee85bb021a007402586d11fe246f42e1811100da330c04383791c6e2b241ed904680db46f400e85c3022201b45e2411197ea06ec51a406d8222043200ec5c30b6a1b447f8806d003a03d42ca923d1eba4acc7d58433220903d602381bb14cd007603691bd0da216d43548661021a16ec182831f009619ec7f880f5002e162400e8cc3100646ba00ec04b0da216d47f88595083648f4016801d257e04ec0d98e5a81eb180c2fe870101ea16546648cf5105236ec57f40f58836107401780f480db012c08a806d0225045602586d11fe246f40a68ce3206240e481984251986138c80b817f02c901b62dd830500960c9408686d11fe21dcc3a6873d00da33240bb8cc280db04343688245002e163c30185fd049a01b47f881150a62502a08acd830871044e671903a821b011c2da81bb14f1012e02381c100961b4435486650242398c2da81051289041e29484991ce5012e025810d024a044c02381bb020e0c1436886a90cf6170c2dd8a6f154a153c30541138da23fc454881b313a90436023804b0da21aa433281211cc606ec512404b8096043402381bb0da21aa433281211cc616fc2e185bb1442284c50e811187b63aea025c10d097a011c0dd81070da21aa433281211cc619ec2da8ff1060a04942df85c30b7607044a1839b0096153c3fe410d808e06ec3688ff1021a04940e0893e821b011c0dd86d10d5219940908e631fe2285a083c105237a28b2082c1bb008d03b62dd8b3e81cf000c5bc4049808e01240da82188093039c0248ccd0a0e2a2a024c0e70092154437c804f2535012607380470df20fe42dc82850c021a7c6b3914903820122073c0e70b7a29da073c01b14f62a040f5933281c722e45bb40ddaad21e4c8b940118d2a1a7c2e185bb00221abc35440cd86ea0a6a003c00725fd021e04392a2818f0e0498593b2800f1aac00340c1890a4b2205bc56105f102ce18d811e816303ec06640a186fa068204dccc9012b16ec0238cd1012a29bc6688095004207aca0d8a42812b16e417a80950b5a16e4667809b04d9025617a8ccf06de1b5c05580950b5a13aca6f409b900e1dbc0568c3118222b54169960b0b5a30b204acccf18622bfc67f85ad04aa28fc67c40878a9e180c40e881f104245443c286f524ba245c211863081071a34301838127a501e63518807101a1d7c37a8071a2760fdc9d840698a1e27aa02cc95d024a2af2029c94b00ce47ca027c1eb003501363018193275e18c2025c2db128a0fd449f40498dca1be41be81fc808306c41c640338ac2227a018c02716ed00ae33f83dd0b2500960728eed00721f4a00cc6cd1fe1005e00c8017018210f48534017821a005c01590ad004a3e248578435198d005e0128f89005642b402590ab003244d4859847b0082409c01b8017006218b425090ae806300c40158019226a42cc0128083077e4a5c20a8a5307c620cc0108b848063006489a90b3077e012c20b8dc91bf24a5c52983e3004208042d480791a8900ae0128019016e121405084b2804b0064484810c803301a40128019089a013200ccf89020a010481380370032012c85590a9002e559a012c0192152012c8558041204e005c85680311b0a4c0c38380251f1200dc26640258062009401581b5008204a2018c0690842013445b402b804a03747ee819b034642b40348ea71d5200ac07380e91f12428c94181312a3500ae03480170082409c02590ab003242a46c293030e0e51147c4817f0235009601290ad003201a4854804b215600ac2358fdd01c6555c210804c80570094856804b215642a423b8f89116e00c2012c01900d242a402590ab0082409c00b8049215e0094015817f00663e22015c04b002e05946fc8940804b01a401580250092151405b80690056071402095c527de409c96894290d3620944a6894b06f20e44a18914922960e6a015d0af003201a4854804b2156005c0bf8f89005602cc7ee4049803201a402590ab21520104813801722fe3e248578033805602c47ee4019a152137485784df216200cc00c94752159006685490af00d20064019917f1f1210b400b8041204e00dc07380710dfa1d5c854804b24c242aa019d0a9215e137c858801909ba01a402590ab08ee1514856842900623e240bf8024806301048138017006e039c0274025808242bc8138017016e07140b291bd2b8a0c3c4a54019804a3e2426e8069215242bc26f90b1006200640b081b5013651d47ee90ad00a601248534031a15242bc26f90b1004a3e2426e8069006600c40da816527de359a018d0a9215e10b402c8069023201048138037009642ac85483bb00c6024400b809b1fba024c0cd947520ce42b408180e7009201c485386fd07861b6c0e7803080b342bc05b938f018e14f406e80870c8100ce85490af09be42c401284dd00d23a9c7548033012a06cc0b294f105c2190402c409589ba009485490af09be42c4019806900960254a7f8edd0a4a42bc26f90b109ba14f204ac069016e137401290a9215e137c8588033039a3e242168041204e00dc02590ab0776018c048801702ae025404d8fdd0126066c833810328ea42b422780e7078601c44308030812b42a485784df2162137404a8fdd013751d406e4095a15242bc26f90b109ba012c0cd85250a7900ce0348ea9036a) (ReplayFast.packedGroup 6 0x1f40638cc9000601c49e180dc810716fc038407d80e2020c03e40dd803a2d4204ac09500062d92063c5bb00e1025603880950b76332204ac07100fa02540638aff01ea037463d40c781ea31d4038807d012a031c57a4115a97a5062063c29d0c0601c42da8cca812b011c04a93ef00e1025635f80710d623a5466785f301ea2f146698ccd018e31d203ec5bf199d01c66688071000601f4664822d007a201c8a8809516ee022c8f1409599a201c403e8cd3199208b4666803d0cfa20144838307184d01f66688071008e02540018a130376000c17a8ab716ee16e46678b5105a601f42d68b6880e3011c66880710286009c6698cd118ea0d6c61341138e1645942b095a88123009c023407199a2000c089811700e216e46674071807a203437a88070ebe024401081eb00e2045208bc56d0136334400182f5156d045600f8b50822733440018113100e1dbc5e2802103d64cbc5b24113979a3342088c213004104360da92b08213163c00b404f809e4b32029c05316f1041e99792cd1735035601e821681770e043e8404188e606c4020838c813b180c2a7833b007a00ac96c960b268e452440682330e861bd4788891726e211c407480ba807b4b0c01e86a30d023442048c00d004100f6351867f258600f40488d94807b4b0c04e86a725861a7ca12803d0e5d027668f86a7258615648a1818481231a8c33f86a7258653b42ac8d1e80830e2c048403d82b6453c0cb400d83d600343b087f300e255fca98862d04de0104128827904fa0b3c16a80d5093200f4a2e8107039100f600f81eb001a207ca0b82b10d46201c3b78323064e194c184803d0139035600f8213040617c40f5800d0fe618c42fe85ad01aa051c63f40d5801a1fcca0b82b10d46201c3b792cd183a4dc4612409d803e505c15886a3101a1d0c19d862f013a1c343848f110446164c2d68cb911761b1c06a92a8808307ac00687610fe601c400f957f2a620ceca638b2d0bfa18cc31882cf05aa1264083945d282e0ac435188070ede0c8c1938309008209f401e809d0e1a3c44111857f021101060f5800d0ec21fcc0389531165a531c2fe86310932041c31982cf008104262de809b24d2092c11f8172820f0f1c1e085bd04963ee404d4041803e55fc2e381eb001a207c19d945d282e0ac435188070ede4b34191830904ba1d6c3c58c250d8e0104954400d8ee2202400640ed81721bba004c0091385039e004812681af002456640d58012571a05ec00926bd02ee0048f6a8173002436f40b580121b6a057c0090169025e004929c81230024960408f80121b8a046c009081502260448f1680df484c11291372c6601ba045c3db16c900d601a94fc81131354715406b8b321712029c1e900a5019634491b2801b471c19140098006003400492c310fa1a9c45784d5012d003640380030efe21d471f889c80170a04997400980160024433400b8012041c42c800910a6002c046808f06ce1d44411941911c616d4475400b8012217c2df88ea801323ac0238107011a0244047810929ea0dd406b92f500120a2c005819b20d9002ea7a86cf01da53d406b931106ea4bd4145808d011e2c54005851b0a6a58bc822906b011e023483784e311a9002e36794f503360432004d4f501ae58cc035808b011e00247e78dfb26222a74005851d0a364b140da8feb29e23f1c27288b511e2228447e88f911ee0df430080d4801737ec36780ec80130024048808b29ea035c367963301124034006900f0a96544c7b780c1200a137c0058fdf057e232c073400b8122022c80280af017a02e405d8e0b0015003604580910012403456d837529ea035c97a828905063fbcb19800d1ffe06d40dc81990a8a00547e1900b202218bc420892f024a000c2e1850f04b1003633a800d05823b5434a8148801353d4004808d01164c440328fd3037249d47e68111002a4de47eb8fd90f5e3f42088d4f50d9e04362a592a52626131429040eda76e4d42032d4f5262203b428e851b258a06d4a7894f50d9e035c98892c52c663db493a93212622022c23283cf260e238c08688d5022201947e54111811613842729006821b3f8480a858f201103b697c91d681af0244045808f0d5a035c0868e0101da3842086d22d01ad0426083800310ea06d40848125012e2272084c08b011e20b4413882b1c7e1e0c2d7928904f620dc2dc8840820f007447540eda5f24762073d4f500d6024404788c111c2174c47240978f0238fa026c139009901be9ca8f1680db0e4406d4069812e026406880d32b11014e1918b78809b014c025ce2b1c5a1b0200ec5bf000600748de804b01da01a400e91bd00962d0c08686d11fe22cf402385c316720fd402681072c45012e00e804b0a622592025d1bd0da23fc42da804b021a170c037806d003a2d92037c01d0da23fc45b7406d82d2052c1fa850900de418c9b1904080d3039c00ec531003a16fc36885c30b7601b418f804b1fe204244d681bb027240c466783db00d1042618f804b267a00742df86d100da0c7c02586a90cc616d47f88d6f0222042481c41118b86333c9e08ed922ee22347dc824d048a53cca51902d12723f0c81282a50ed9042609c81990a4101b62df806d003a0c7c086804b0da216d47f885c30b764fac6648d5907ea53ec08490411b1606ecaa441098da23fc42808d5880db)))) (q (q (ReplayFast.packedGroup 6 0x3c0202bc58511fd00fe01d80290cee19d400385c50b0a00fc6eb8def1b9a553c6f184251bca12142cf8dd1017e1f846e1403f8076001c06b80c11d2e10cc745803f00ae023a060c6770cea00a42e2858501ae167c06f80c1007e287c02b84d501c2389a060c0070cee19d42e2858501ae167c06f843301fa3ab4aae92290dfa030206fc48500523be475c80bf0fc2385206bc0070cee035c08640bd80523bbcaae8eb0812f025c2db80bc80eb1084014807300ea037c0b880a71c4d043e0e89214817b02f4078c677000e03c46f7810d9ea2109c085c3e31e8103c6003867701ae3794212954681af001c33b84332ab502f601d86770882001c05e8dcd1d2e10cc74583bf26ae023a05ec0970cee1104003859f090a161405e84b307c603c406b80fd8052375c2198eea81af035c2198dd1017e370a070ce21017e3f0a06bcead017e3832060c50f263902f601480970b3e161477c8eb9017e385407880c0812f01f401d80f9008e1ad432b803b005219dc33a865b0b8a110421084e909ea030c04b80fd01ae3a6477e8f55054e02f40d681a91196395c73a923f1db902f60148efd01ca01cc48180bd04a611fc7b08f751c2e18840868eda81af00a40d880e11dd63cec7a080e5054e11f426f80d681fb00a477380fd01ca384a070c0290362038477c8f5101ca0a9c23e80bc81c306c402e802901c201cc37e921f24663bbc74682a702163dcc7ac8f4b1c2e1884767810d8b8e0092070c02901ca037c05384d51c4d025e0148dd71bc6377c6f78de51be60a9c031847d246606c426a9299012e371c07080a71b85042e0d884810179037e01480e501be380a081c4210c4200ec32b86750cb6111c22080c309ea01cc37e921f02062e140248f510f423ae2081cf591ee23d1c7ba83b50fa903f67918f271e5e48cc79940f9808e03d635e86750cf2043400d8862818703d46f180451b9901f62a2804680d710841f1403f8cee10ea01dc03b021e3c2201dcddb007608fc00b803f0882001c2198f16807f00a477180e51e3e19dc32c86570cea3f5478584210f4100ee014823f007e195c32e8ee31bb6005c78580e50076109c00394c30b6e1bf478b921f24663c6c5da83531e0a01ac70b8ec510d60cfc723860f011101ae78b8ddb00523b8c072865b1e1e295c26e84e31c8e3b7429293a4807f19dc33a844100d500a603e80290cee0f8c7848029000e00fc78e84311e2500fe7858029000e10ac7898029007e030a07ac03b00723a2a061c64710de55da01fc65b0dcd00a601f80c302d210840148085048609246ed80171d0a074401c80750dfa48a49778f052b66391c9008088807f030c0e08657075205a421080290cba196c78280cd1bb6090c1248353002e3a140e8803900ea1bf491495b31c8e3b74320803e819b060404440c380520b3433a824d0b8216dc6ed8f170186051452889c52c164db2061c6bd0d6a1aec0b781711c8e4804025407d849a376a032c65b075500fe33b8675045500a6121824d007e0bac01485b7000e030c069841500ca01f2061c03f11be042a026c6770d7a1ad433a86bb0cf20132047c4d51c3d00fe01485b30052196401f839f0486023c4378f1d2601023e01485b7000e09347898ddb010710d478b403f807e020c1728398807f00a404182f105ca023c78280cd007e03d4061403f8cee19d401f8cb281eb16dc01440c38cee030a066cf050cee1aec0098c2928f6011c0338fc50187001c1f183db1e11023e35d808f002630a48ae8bd0811f19d45d58f048107195c32e808305760ae41a94083810616cc01440838052197435e867901f208d42db91cf000e020c0e292b101b61054126807c810703f403280d30965019632c865710de030a014c08f0052090c04180cd00ca011a06ec621170a3c7a066c6590cae197433a86bb057651bc15e835317562e1479b40658cea19dc0478249005201942e280f522e1020e33a8677011e092401480650486171406e86590cae197435d82bb010500a633a8677011e171435e867905d600a40448139008e4ac47e24029819a092401440cd811e092417582ef0a6219dc33a85c50d7a1ad435d86791d0a21ec06681210111033602580cd027103d617882e51fc9037600d80cd9f8a011a04dc09b0c1217fc6d640c79b421cb46d1409b866a369a047c24d011d02560758088811f19dc6ed86470b823c4c00384312ab1020ea378353002501f66ed80719e2610ac78540658d7a1aec091839e800f001c2da8070800f332c003806519d2025403886ad19e24bd41ba8a6e80cb001c618800715fe000c5b683071b76026a003c06500fa02540388003156e16fc667800716a20964519406580e216fc063808307120c1403e8685199e180c0bc8065103a207c3b7877f0fca1de499786e116220d141a083430086040c0e98221034e204c12d873b0aa646c404783bd2c11020e03e8af51486020c66786030b0a30ac1ba809500e219d436780cd01ea4bd2063c0c70106333a063c07d00e2031c5628ae700fa031c08a8ad4818f180c3168585012a01c433a80c701ba0dd406686c101eb188479040dd94563b4403840c780e21b443678c2b022a31d203ec0c70106333c03e8071013636ec0f98303060e2e6434a83d2818f000c0418ccf0c0601f4342807116722d1c06391bd16a1031e169924280fb) (q (ReplayFast.packedGroup 6 0x401e807d00ea55a45748ad700534784585400180fa15b4000822d008e06d425486ab0bde16c43698bbd072a01d4ab48c7301aa20148a290f9005239742a5407d8ada201c40e803d0002011c0da84a90b621b4c9c6807d0a964cd429494ed174a1b2203ec03d27c901de001807596a62d241ad8b7c80e301c401e88110eaa000c5bc807395722d4c5a48f4316f901c62b6800100062de403882412c5a16dc5ba407196c62d0c0fc868318860dec722406d8a02001a035cfb9089e001a032c5ad1a11003e007895080bb003c0c5405b801e07c202cc00f2a4d015e0078fa880ab003c6db404d801e392a01fc00f232d00e60078672805737f45ee40018002001c1f1850d149d00060008039005628d2000c001000e143401f804b80062dca01fc04b007e25dc97d899c80972ffc82489ee807f00fc403876f260900fe8dc8bb6800304140008227003607ac6fe8a34800300041138b72807700ec00e8c7f008e012c01f804d0b8600ea026cd15007616fc68f804d07022f42026c0070076347c2da8d1b010e345a025c5bb007500fe9f7803b807631fc68e8d1f06b630d200ac37d002a4b82019d2c3100e1dfc73480332a4500ee02381bb14e500de1ed8006806717f4019402b8006019c10f801a802b19f48a492db28361bcc303804304e21d12007c00f011203ac007802b010a3c5c00a86570cea196c22285b7048a3c7c78584fb02122942015c00f19c60222014c51112bd00560238015000e00dc789802b0cee19d42e285991e1610a478b4015806e3c4c0148ee30bfa003c35e86b50cea1aec33c844508963c2c78b854b1e1203cc06680150a523b1401d89c523da381c053824b00963a1414b827100b100ee0078f170cae196c954936d012a13ea01bc00f089a122400780f7096600ae31d8f131e2e00dc0158f0a806f003c89a84451e1200d62178006805710a4012c5c1000d003e00785c10049003e078802b000e00d40238025006e1514007403780521ad435d864b226a3cfa01ac03500fa003a01ac02b000e009401486b50d76192c6f58429085e379489a8de2805737bc33b810b000e10c47b380b1001f009402d8ddb001e00ac33b8f17006e03ec254803b039900ae0158035007705ec0444035894a12a401480fb0d7a1ad41d886570cf2196c0e392b100da05944c484f4805719dc00383e3006a3c5a007c6570cb613e478d8e471bb6016c012867500763c5c0b7802b271e060c21080a71c0e540437e800f08823c2a01dcf170cee12a401bc3e3000e00d62198f08805719d44e484a91acd009601a80290076376c77a802b000e00fc01286770cf2093c2db8055006e1bfc3f5804d01121ef40cf82e31c0e09bc3c64037807600ac6ed80291dea1af435a86bb2a2e01cc7038037014e012a02ac0291dea017433b86bd0d6a19e432d8169263e1bf4382925700aa0e741d881b31e26005c31782a51e3e0b645da805704de3c6c28f82e308e606543e68e6480ab07ac02a80650cea01ac01c8a6280d719dc9a3803914b9019633b86750cf234ec5ae87d91959015637e92291b020b4c1688f13002e18bc78f8047037e3c545da80151e0a3b140eb840106f64bb201ac67916f200a401d8ddb1dea00ac003803f004a093c0f585b7002e0a9401a8169263e1bf491480751bfa088c06a91c303b100d633c8b790cee1af435a86bb006a012c01b8b9329fa01949b2812513d500d633b867900aa04ec09c82e3033e09bc01a8e0680cb04944ff405b9e2a011a02bc0290d7a1ad4a9f83b0805719dc210802b2a8e00ec0158deb085e37ba015c03b010600ac79f8f66807f00a47714039836a011a015c67700d5009601d8f13047e00a401d8ddb1dea00fc33b86750b8a108401587011dc63a147628057004a3c7c2e38620805719dc33a85c50842087401482311dc63a142e587070e62019401582711d8a4f8478f961f08da126a015c5cb0e0e1cc437f87270dfa487c01c80291dc601dc01c80291dc6196435d862f1e3e5704b0f8f6d09263c3c78593850056016c2aa81fa80cb19dc33a85c508423a142e587070e621bf43ab803900523b8c11782310cb21ad435d80710b8e242c04780770c5e3c7cb0f8f6d092a019478795a71e1213a46b8408f8cb21aec13780a880ef468c062849c80eb19d46a240718cea037201fcddb0076167c01f40578072547a01fc5b700e2001a01dc03b007e128c023403b9e2e376c01f8421012e00ec02b8077088e030c047809900ea00a435e86bb052e487c91480c1016a19d4aae80bd1d5a3a7c1ff9233004a09c426e8ebd0b8e15140248b1c818339ec8ce8e7e816b3bbc7518eeb076a043a047c03b007e025c6ed805700ee111c061808f013303ec47d408f811e01d637e8421298601d2047c2c5088e108490f80b5011e3b2c76783ff24660ed4a8184dd1db60ff4769847f0132232c2f08ede816b10847468e8b2a0648cc7488e9901320672047d21f00ba108401481d3011e3bbc77583b507fe02d426e84e301fe390c1a68166811f108432b86750cb6039401282a304e201cc2e3870524ae0b641ce86250b6e13ec0248d3a80ef110401f4057807e1104023803b012e00fc2c28057005212ac04780f500ee0b14127408f807e12ac6ed8097007600a432c86570cea1aec32d84f501f223ec46585e7058a040c02480e5170a) (ReplayFast.packedGroup 6 0xfe1f98006807b108c003403b8852001a01cc427000d00ce2158006806310b4003402f8862001a015c433000d00a61eb8006804f10940034025886a001a010c4bf0075002602f8008803f001c1038237226651ea000c0011389006e0008a7e802b00045bd40138002322a007c0011a9100360008c408017026c0634001804e0bd402380270062000400f80ab005228b2000c02b004e004c96188070ede002c01d800f00564b0c403876f004e00c40888013003614a401c800d000200840f58024801b00bc01680ee800300c401385b90056156c088957f0b8e004c000804d18fa0084686800d002a2b6200dc00f00564b0c403876f004e00c42ad81112afe16e40099139255217f4a28802128ba07aca0d8327024a006c0198a3b009a2a32019d2a90bfa00840f594510cfa4b640198a0500f228a2019c55b022255fc02680648037131cab0818f040e02cc4c2400f8056009c01885c7002600cc007801b0b5a00ec01c852925b20084006800115da005456f401b806600ac96188070ede00c433e8027002600840f5801b004207ac03c8bb0801f00cc01580310cfa009c01e8021140a003c514403d8026009c0188021001a2832019c0270b7229f401580270066009c14080270b5a12f4281802b006217c42ad85b90026506c01d80390a521d743e18c6903960422019d2c3100e1dbc2dc8003004207ac029403180564b0c403876f004e004c018802103d6041a018c02b004e16e419d8033006230f461f839d258620148a2880d0dea19f49dd93a91d564e6c153847303620e3407481bb0f1621440574033867600ac01385b9006200cc56b8c3f2586203437a833105a64eec2d68c6680674b0c4029145101a1bd433e8ad31132307c61093bb27523aac9cd82cf05aa0102018c02b2586201c3b78031004d00a601480268057009c019802103d600ac00940339886009c01e88070ede00c6056801280530bf400940278052011c0dd8031004e000461c402786b6009a018c001190500a60008a7680270c540018b7d0076011c018800300522de4009852925b2000c01885ad16e9004e0018b79007200cc0248511037612fc4b28e53002500e6088823904060082019d1b910221d5417a8003037601ca018c00300022dca014c0010b72012a013c0011a69009699792cd144d006e99792cd1581003e0f580788003003c0338001045a011c3558057044e006c9fa8d4719121a8c408875528aa30fa00dc00f044e006c5d88c8d000208b42f98c1329c600cc642401b801e019c000822d0be60dd42e3826f00362f7434186a3100e201440891510efe1ddc3aa8c431b822254a9c401ba58620443aa800f017651545cd400f804e003c00085f30d561a7c00d8025007a201c3b78029148a0dd4018830306262d24192812500b62612018ca4500761aac61f809d1876158434c803900020dd42f98069007a20148a2869f098e016426286d90062014401f8517009e17f419c8828809f00049b982cd14ca028a01fce0f273e148a018c5610d561a6401c92391c1e1dec99b4029804a310a013c03d100e454400780250036009c2b784cf000215c44029145101a1bd43f2826f188619f437681d5187a30fc44d80751825009e2a88c3c80370094013801b037630da013c03d100e4544014802503d622e461e40258002009435585f3004e00fc0234027804e2a0402381b5138e14441c3804e804f003c01280010be601a401e8805228a203437a88070ede011c01d806f14aa32241ba809d190a1a642b08031230e009c12f926b0bfa383c22f88da806307ac9668b530626081410a8054804f14a40008375007a203437a91870146097c0134025801e00c402e8025007a201c33e8805228a1f94483806f19123aac1ae95f880df478401e405d9a8600f440391510ede478c26c86e1009f000c5be4031806200f44039151009e350a018c00f007a201c3b7915100ba00c40f592cd01c600041028d73062600f4403915103d615c42a68d3f11ce027469b869900aa00ea02ec03d100e4544027c8b903d600c6082801a804f00042f982350d3200f440686f5059a0bc4319915d0bfa076a007c0030062003c1438b7c801f00f4403800f006207ac8a888b9008e013c36980010bee20148a2877f050e2ddc5a480a1004e15cc254808a809f1dbc0008b5f00ae2952018c03b0002006c1ba85f700ba011a012cc3d190e0d6c6a1400f804a00041b68421006207ac0078003007a201c8a880e307b60fb2018c6d505ee0db42fb801b053e06cc0dd806e804f00f4408875525d24d4ca0840018002089c03b8031008e000c01e88070ede009c0dd8b77009e2b82018c00300ee0004113803d100e011cab4803080ef011c0008227007a201c8a888b903d606ec00d40718a3e00ea014c091044d00060149531000201c2014cae9161600a401e88110eaa0e940008029007a20148a2835b15c6027456f82350cfa0cec16b82d100fa472c36283830c0a01da03ec029007a20443aa83a1000200a401e835b15c60b4416b809d15be08d440686f506760e0c361863108e601de046801680eb19f49dd93a927363aacafc82d7036211cc3754029805231cc72240298cfa1a0c568400180ce01dc56b8001007a201403a8077000600a45798ad3156a2bbc33e820e80ef01f4ab4807680eb011c35585ef177a))) (q (ReplayFast.packedGroup 5 0x17420d802d1cb6474200fc037003e009401d8fae806f3ec48948031225d007e7d9803322550036006801f225644bc01e9124803f007c89480272245007e01a803b22410076006801c802300dc02c400d801a007a000c0110001017600680a480b758bc0004059801a51ea02bc00d12dd015600687aa80a74fbc0004051a52e0002025cff1000101260069184808b1b3c0004041801a073201fc00d038900860068394801700042e180010b6a44540058fa5005643fc00cc1e30001002e006803f048a005c125908d00420cec005841d08361ffc016816712e9002e000803f1d42012c7f880190d6e020403d85bb00821fe402490ff2232002c2f280690b46056405b4021800200fc02585bf010201ec020804922320acc86f804527d643fc2dd824d00164384010874b1fed011600080410092446415995b701a607440308ea1221e16ec7f887e30d6e43fc1db8045001603b48b280ff0b45012624986288043024c02580811d420084ad481130bda0a2c04f40218126020406d8491004101060008ea101a2036420e8419102a16ec7f883cb21fe1adc8b286212232002e01b800a807f000488a804b220e00c40138fa521fe0934870803f0b7609141258753002e42348878049008243dc16482c122324334348858f272d0126006911500623e940258049067605fc1cc8974809344540188fa5049a438400b804b04661d3c8c7804902fe060482a903709c60542020c3bb02fe060482a80e7206d00fe000911500623e942df824d1df63fdc870804b049642340208245002e0a940e880bf0e96437c7de803f223218842e3805105860b2486690f705560dfc3084051801a0cec31487ff02fe25d2025c001222a005402591070062009c7d290ff2426008c1268ff70b7e091412585d521c2005c846823d2231012e000800d002a012c7d2807f252e1eaa025c001001a005488a802b21fe20549f580cf252e0732024c051009a012c024816a809700040259297008d012e0288fa52402012c81b40518002014419d81690b8655cc9098245049a42347fb80170f6a4382028c00101e605a402892970b860594a5190551b7240da028c00d0002546c82a911502da40dc2e18048809f00049f78046809b170c00040398b76000200ec01d00723ebc015912a8073009c01c8fb2803b44947d680312241006e7cf90f9006200ac87993eb21e100562da8000802716fc000400f9f4e440401c910880030004006c01d008d000600d800f0006004c00a800d008e1e5409281b50001012e0b891148093415488a816f19c63e92010c02100e100760dd801d003501067fb90e104ee4232003c3f1000d) (q (ReplayFast.packedGroup 4 0xc01c804d0012014467180010e4a00540da802d00390026a7d9605036a5522000c04d00260e8c0004005807201340028007036a004c38b816920a2442c27081af001a092c03d8181048a4224819801703a2010c080800907660fa426b90fc801b00e400181831f4600ac00690fc800f06d4028804900b653ec0038fa3005643f2003c02700623e82002c1b500a2013400987170072446c884801b000a012402d94fb001d0016031804d002a415c0d784e51a12001c002401b809a00e40018ce3001e0036a7d9548800b415c0b481832072092c122810128c6423c00b872b03a2010c05c4001809e00040b4804d002a002c006817f030209341258245002e006c871908f20ae40e407481d1000a107426e8153004243e2002d057001600540098005221223fcb0f847121f2032c62990ce80370054026800b007200d401d804700a210741f190fc801b00347d3802f0066440440a9108801b00d4012803b1f4220547d14001800201440234001809a005420e800d009a000c0208055019200040b2801a801b00dc00a804d083a00e4001805302ca00f40dc8021001a5814011801f1efe015a01ec015009a107401b8039007e03cc1f1806a806f013400983a28037008401c80150006006cb02801c80373dfc02b801a805b011402580530006) (ReplayFast.packedGroup 3 0x9e011c0008725009a00e40018005295e00040288045019e013401c80132816001c005854b0076009424890fd00463e8a003c71709120f8c8404005800601440008725009a004c0028027006a502c005871709121214885910d0d8643ca002c001009a1c9401c801121f1000e0008725009a00e40da8003000e060c004824b048a005c00290f92072415c84780cb01ce00a451a4005800201340138035001612140024007836a01440268039002a05fc0b3802d29f6001c0074009800605a40008725009a060c1258245002e0024880904f210e43c40e8806d02a5002602680188007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39991 : (runProg 6 (evenMask 217) (s39991,get4 s39991 0) p39991).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4005 := (m.poolC true [11, 37] [2] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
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
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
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
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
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
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  intro h28 h30 h42 h46 h64 h79 h80 h84 h92 h93 h102 h106 h108 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u45 := (R u62 (R u46 (R u42 Z2354 42) 46) 62)
  have u48 := (R u62 (R u46 (R u42 Z2360 42) 46) 62)
  have u38 := (R u62 (R u46 (R u42 Z2365 42) 46) 62)
  have u14 := (R u62 (R u46 (R u42 Z2367 42) 46) 62)
  have good : Claims4 f s39991 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3841,Z7008,(R u1 Z5 1)⟩,⟨(R u84 Z892 84),(R Z4903 u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1790,Z5500,Z1790,Z1790⟩,⟨Z2827,Z6056,Z2827,Z2827⟩⟩,⟨⟨(R u84 Z184 84),Z4317,(R Z7508 u108 108),(R u84 Z184 84)⟩,⟨Z1105,(R (R (R (R Z5011 u14 14) u38 38) u102 102) u127 127),Z1105,Z1105⟩,⟨(R u7 Z1997 7),(R (R (R Z5601 u38 38) u48 48) u102 102),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3021 57),Z6356,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4632 u45 45),(R (R (R Z7744 u28 28) u92 92) u108 108),(R u1 Z389 1)⟩,⟨Z1232,(R (R Z5259 u38 38) u102 102),Z1232,Z1232⟩,⟨(R u42 Z2244 42),(R Z5706 u127 127),(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨Z3353,Z6530,Z3353,Z3353⟩⟩,⟨⟨(R u80 Z583 80),(R Z4812 u127 127),(R u80 Z583 80),(R u80 Z583 80)⟩,⟨Z1560,Z5388,Z1560,Z1560⟩,⟨Z2605,(R Z5833 u45 45),Z2605,Z2605⟩,⟨Z3593,(R (R Z6754 u28 28) u92 92),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3884,(R (R Z7085 u28 28) u92 92),(R u65 Z26 65)⟩,⟨Z935,(R Z4949 u14 14),Z935,Z935⟩,⟨Z1818,(R Z5518 u93 93),Z1818,Z1818⟩,⟨(R Z2872 u127 127),Z6118,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨Z287,(R Z4387 u93 93),Z7577,Z287⟩,⟨Z1129,(R (R Z5040 u14 14) u48 48),Z1129,Z1129⟩,⟨(R Z2055 u48 48),(R (R Z5631 u45 45) u127 127),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6404,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z440,Z4684,Z7769,Z440⟩,⟨Z1296,Z5298,Z1296,Z1296⟩,⟨(R Z2344 u110 110),(R (R (R Z5732 u38 38) u48 48) u102 102),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3412,(R (R Z6568 u28 28) u92 92),Z3412,Z3412⟩⟩,⟨⟨(R u80 Z690 80),Z4834,(R u80 Z690 80),(R u80 Z690 80)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R Z5424 u48 48) u93 93),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2651,Z5853,Z2651,Z2651⟩,⟨Z3645,(R (R Z6840 u28 28) u92 92),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4039,(R Z7154 u108 108),(R u1 Z42 1)⟩,⟨(R u84 Z1002 84),(R (R Z4966 u14 14) u93 93),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u116 Z1850 116),(R (R (R Z5540 u38 38) u93 93) u102 102),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u116 Z2916 116),Z6188,(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4471 u38 38) u102 102),Z7613,(R u7 Z314 7)⟩,⟨(R u71 Z1169 71),(R Z5208 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2123 121),(R Z5652 u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 (R Z3210 u110 110) 126),Z6448,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨Z493,(R (R Z4743 u14 14) u45 45),Z493,Z493⟩,⟨(R Z1363 u28 28),Z5324,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2452 u79 79) u127 127),(R (R Z5748 u38 38) u102 102),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3488,(R Z6614 u108 108),Z3488,Z3488⟩⟩,⟨⟨(R u80 Z803 80),(R (R Z4855 u38 38) u102 102),(R u80 Z803 80),(R u80 Z803 80)⟩,⟨(R u65 Z1692 65),Z5441,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 (R u84 Z2711 84) 116),(R Z5872 u127 127),(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩,⟨Z3713,(R Z6880 u108 108),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4114 u14 14),(R Z7268 u108 108),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1056,(R Z4988 u14 14),Z1056,Z1056⟩,⟨Z1914,(R Z5574 u93 93),Z1914,Z1914⟩,⟨(R u121 Z2955 121),Z6248,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4531 u38 38) u102 102),(R (R Z7692 u28 28) u92 92),(R u7 Z337 7)⟩,⟨(R Z1207 u20 20),(R Z5231 u93 93),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2196,(R (R Z5680 u45 45) u48 48),Z2196,Z2196⟩,⟨Z3320,Z6492,Z3320,Z3320⟩⟩,⟨⟨(R Z541 u79 79),Z4786,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1464,Z5349,Z1464,Z1464⟩,⟨(R u121 Z2544 121),(R Z5810 u127 127),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3530,Z6662,Z3530,Z3530⟩⟩,⟨⟨(R u65 Z847 65),(R Z4886 u48 48),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1754,Z5475,Z1754,Z1754⟩,⟨Z2758,Z5996,Z2758,Z2758⟩,⟨Z3789,Z6968,Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3860,Z7019,(R u1 Z13 1)⟩,⟨(R u84 Z901 84),(R Z4924 u14 14),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1796,(R Z5505 u127 127),Z1796,Z1796⟩,⟨Z2836,(R (R Z6064 u28 28) u92 92),Z2836,Z2836⟩⟩,⟨⟨Z194,(R (R Z4326 u38 38) u102 102),(R (R Z7524 u28 28) u92 92),Z194⟩,⟨Z1109,(R Z5024 u14 14),Z1109,Z1109⟩,⟨(R u71 Z2013 71),(R (R Z5605 u38 38) u102 102),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3031 57),Z6368,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4640 u45 45),(R (R (R Z7750 u28 28) u92 92) u108 108),(R u1 Z404 1)⟩,⟨(R u57 Z1244 57),(R (R Z5264 u38 38) u102 102),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2251,(R (R Z5720 u38 38) u102 102),Z2251,Z2251⟩,⟨Z3372,(R (R Z6538 u28 28) u92 92),Z3372,Z3372⟩⟩,⟨⟨(R (R Z621 u14 14) u45 45),(R (R Z4818 u45 45) u93 93),(R (R Z621 u14 14) u45 45),(R (R Z621 u14 14) u45 45)⟩,⟨Z1566,Z5405,Z1566,Z1566⟩,⟨Z2626,(R Z5839 u48 48),Z2626,Z2626⟩,⟨Z3609,(R (R Z6808 u28 28) u92 92),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3990,(R (R Z7108 u28 28) u92 92),(R u65 Z30 65)⟩,⟨(R Z942 u20 20),(R Z4953 u14 14),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1823,(R (R Z5524 u45 45) u93 93),Z1823,Z1823⟩,⟨(R Z2876 u127 127),Z6128,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4402 u93 93),(R (R Z7590 u28 28) u92 92),(R Z296 u102 102)⟩,⟨(R u7 Z1139 7),(R Z5048 u14 14),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2073,(R Z5636 u48 48),Z2073,Z2073⟩,⟨(R (R Z3120 u92 92) u108 108),(R (R Z6412 u28 28) u92 92),(R (R Z3120 u92 92) u108 108),(R (R Z3120 u92 92) u108 108)⟩⟩,⟨⟨Z467,(R Z4707 u127 127),Z7777,Z467⟩,⟨Z1319,Z5303,Z1319,Z1319⟩,⟨Z2401,(R (R (R Z5736 u38 38) u48 48) u102 102),Z2401,Z2401⟩,⟨Z3422,Z6576,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4838 u38 38) u102 102),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u80 Z1640 80),(R Z5428 u93 93),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u116 Z2693 116),Z5858,(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3653,(R (R Z6845 u28 28) u92 92),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4048 u127 127),Z7185,(R u65 Z63 65)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R (R Z4971 u14 14) u45 45) u93 93),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1857,(R (R Z5558 u93 93) u127 127),Z1857,Z1857⟩,⟨Z2924,(R (R Z6196 u28 28) u92 92),Z2924,Z2924⟩⟩,⟨⟨(R u71 Z318 71),Z4492,(R (R Z7643 u28 28) u92 92),(R u71 Z318 71)⟩,⟨(R u71 Z1175 71),Z5213,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u46 (R u42 Z2137 42) 46),(R (R Z5657 u38 38) u102 102),(R u46 (R u42 Z2137 42) 46),(R u46 (R u42 Z2137 42) 46)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6460,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z500,(R Z4748 u14 14),Z500,Z500⟩,⟨Z1379,(R (R (R Z5329 u38 38) u93 93) u102 102),Z1379,Z1379⟩,⟨(R u80 Z2500 80),(R (R (R Z5752 u38 38) u102 102) u127 127),(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3498,Z6628,Z3498,Z3498⟩⟩,⟨⟨(R u80 (R Z807 u79 79) 80),(R Z4869 u48 48),(R u80 (R Z807 u79 79) 80),(R u80 (R Z807 u79 79) 80)⟩,⟨(R u65 Z1700 65),Z5451,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2735,Z5964,Z2735,Z2735⟩,⟨Z3754,Z6910,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4120 u14 14) u127 127),(R (R Z7333 u28 28) u92 92),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1073 u93 93),(R Z4993 u14 14),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R Z1922 u102 102),(R Z5578 u93 93),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u121 Z2959 121),Z6260,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4546 u38 38) u102 102),Z7704,(R u7 Z344 7)⟩,⟨Z1212,(R (R Z5236 u38 38) u102 102),Z1212,Z1212⟩,⟨Z2213,(R (R Z5686 u45 45) u127 127),Z2213,Z2213⟩,⟨Z3325,Z6500,Z3325,Z3325⟩⟩,⟨⟨Z546,Z4794,Z546,Z546⟩,⟨(R (R Z1472 u30 30) u61 61),Z5358,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 Z2551 121),(R Z5815 u127 127),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3547,(R Z6676 u108 108),Z3547,Z3547⟩⟩,⟨⟨Z859,Z4890,Z859,Z859⟩,⟨(R Z1762 u106 106),(R Z5480 u127 127),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2769,Z6008,Z2769,Z2769⟩,⟨Z3806,(R Z6978 u108 108),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3864,Z7026,(R u1 Z17 1)⟩,⟨(R u84 Z905 84),(R Z4934 u14 14),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1803,(R Z5509 u93 93),Z1803,Z1803⟩,⟨Z2842,Z6080,Z2842,Z2842⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4344 u48 48),(R (R Z7530 u28 28) u92 92),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1119,(R (R Z5028 u14 14) u127 127),Z1119,Z1119⟩,⟨(R u71 Z2021 71),Z5620,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z3046 121),Z6378,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4650 u48 48),(R (R (R Z7755 u28 28) u92 92) u108 108),(R u65 Z421 65)⟩,⟨(R u57 Z1251 57),(R Z5287 u45 45),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u42 Z2258 42),(R (R (R Z5724 u38 38) u102 102) u127 127),(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨Z3378,(R (R Z6548 u28 28) u92 92),Z3378,Z3378⟩⟩,⟨⟨(R (R Z646 u79 79) u93 93),(R (R Z4825 u93 93) u127 127),(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨Z1584,(R Z5411 u127 127),Z1584,Z1584⟩,⟨(R Z2634 u52 52),(R Z5844 u48 48),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3614,(R Z6814 u108 108),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4006 u38 38) u102 102),(R (R Z7129 u28 28) u92 92),(R u65 Z34 65)⟩,⟨(R u84 Z948 84),(R (R Z4958 u14 14) u45 45),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1831,(R (R Z5531 u93 93) u127 127),Z1831,Z1831⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6144,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z303 7),(R (R Z4426 u38 38) u102 102),(R (R Z7594 u28 28) u92 92),(R u7 Z303 7)⟩,⟨(R u7 Z1146 7),(R Z5054 u14 14),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2078 u102 102),Z5640,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u126 Z3197 126),Z6422,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z480,(R Z4732 u127 127),(R Z7793 u108 108),Z480⟩,⟨(R Z1336 u92 92),(R Z5309 u127 127),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨(R Z2426 u48 48),(R (R Z5740 u38 38) u102 102),(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3428,(R Z6588 u108 108),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z725 7),Z4846,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1654 u92 92),(R (R Z5432 u38 38) u102 102),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u116 Z2698 116),Z5863,(R u116 Z2698 116),(R u116 Z2698 116)⟩,⟨Z3665,Z6851,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4065 u14 14) u93 93),(R (R Z7250 u28 28) u92 92),(R u65 Z67 65)⟩,⟨Z1023,(R (R Z4976 u14 14) u93 93),Z1023,Z1023⟩,⟨Z1871,(R (R Z5563 u45 45) u93 93),Z1871,Z1871⟩,⟨(R u57 Z2945 57),Z6212,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z325 71),Z4502,(R (R Z7649 u28 28) u92 92),(R u71 Z325 71)⟩,⟨Z1191,(R Z5221 u127 127),Z1191,Z1191⟩,⟨(R u46 (R u42 Z2143 42) 46),(R (R Z5661 u38 38) u102 102),(R u46 (R u42 Z2143 42) 46),(R u46 (R u42 Z2143 42) 46)⟩,⟨(R u126 Z3303 126),Z6468,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z517,(R Z4770 u93 93),Z517,Z517⟩,⟨(R Z1388 u92 92),Z5340,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u57 Z2512 57),(R Z5798 u48 48),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3505,(R Z6638 u108 108),Z3505,Z3505⟩⟩,⟨⟨(R u1 Z814 1),Z4873,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1706,(R (R (R Z5456 u38 38) u45 45) u102 102),Z1706,Z1706⟩,⟨(R (R Z2743 u54 54) u61 61),Z5978,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3776,Z6924,Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z163,Z4248,(R (R Z7353 u28 28) u92 92),Z163⟩,⟨Z1077,(R (R (R Z5003 u14 14) u38 38) u102 102),Z1077,Z1077⟩,⟨(R u7 Z1984 7),(R (R Z5585 u93 93) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2963 121),Z6276,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z364 71),Z4599,(R (R Z7733 u28 28) u92 92),(R u71 Z364 71)⟩,⟨(R u84 Z1220 84),Z5244,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2233,(R (R Z5692 u48 48) u127 127),Z2233,Z2233⟩,⟨Z3331,Z6508,Z3331,Z3331⟩⟩,⟨⟨Z561,Z4800,Z561,Z561⟩,⟨(R u126 Z1544 126),(R (R (R Z5366 u38 38) u48 48) u102 102),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z5821 u45 45) u48 48),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3566,(R Z6698 u108 108),Z3566,Z3566⟩⟩,⟨⟨Z881,Z4894,Z881,Z881⟩,⟨Z1768,(R Z5485 u45 45),Z1768,Z1768⟩,⟨(R u126 Z2803 126),(R Z6016 u108 108),(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3827,Z6987,Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3880,Z7054,(R u65 Z21 65)⟩,⟨Z910,(R (R Z4944 u14 14) u45 45),Z910,Z910⟩,⟨Z1814,(R (R Z5514 u48 48) u93 93),Z1814,Z1814⟩,⟨Z2855,Z6100,Z2855,Z2855⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4369 u93 93),(R Z7542 u108 108),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1125,(R (R Z5034 u14 14) u45 45),Z1125,Z1125⟩,⟨Z2030,(R Z5624 u127 127),Z2030,Z2030⟩,⟨(R u121 Z3059 121),Z6390,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4656 u48 48),(R (R Z7762 u28 28) u92 92),(R u65 Z428 65)⟩,⟨(R u121 Z1276 121),(R Z5292 u48 48),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2334,(R (R (R Z5728 u38 38) u45 45) u102 102),Z2334,Z2334⟩,⟨Z3385,(R (R (R Z6556 u28 28) u92 92) u108 108),Z3385,Z3385⟩⟩,⟨⟨(R u80 Z679 80),(R Z4830 u45 45),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R (R Z1604 u79 79) u127 127),(R Z5419 u93 93),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R u116 Z2645 116),(R (R Z5849 u48 48) u127 127),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3619,Z6831,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4028,(R (R (R Z7133 u28 28) u92 92) u108 108),(R u1 Z38 1)⟩,⟨Z969,(R Z4962 u14 14),Z969,Z969⟩,⟨(R Z1843 u52 52),(R (R (R Z5536 u38 38) u93 93) u102 102),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z2907,Z6168,Z2907,Z2907⟩⟩,⟨⟨(R u7 Z308 7),(R Z4444 u48 48),Z7604,(R u7 Z308 7)⟩,⟨(R u71 Z1161 71),(R (R Z5197 u38 38) u102 102),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2082 u102 102),(R Z5646 u127 127),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u126 Z3203 126),(R Z6434 u108 108),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R Z489 u106 106),(R (R Z4737 u14 14) u93 93),(R Z7823 u108 108),(R Z489 u106 106)⟩,⟨(R Z1340 u92 92),Z5315,(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨Z2432,(R (R Z5744 u38 38) u102 102),Z2432,Z2432⟩,⟨Z3443,Z6600,Z3443,Z3443⟩⟩,⟨⟨(R u80 Z799 80),(R (R (R Z4851 u38 38) u45 45) u102 102),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R u1 Z1668 1),Z5437,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z5868 u127 127),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,⟨Z3691,Z6858,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4071 u14 14),(R (R Z7254 u28 28) u92 92),(R u65 Z71 65)⟩,⟨Z1044,(R (R Z4983 u14 14) u45 45),Z1044,Z1044⟩,⟨(R Z1897 u45 45),(R (R Z5569 u48 48) u93 93),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R u121 Z2951 121),Z6224,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4525 u38 38) u48 48) u102 102),(R Z7678 u108 108),(R u71 Z332 71)⟩,⟨(R Z1203 u20 20),(R Z5226 u93 93),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u46 (R u42 Z2154 42) 46),Z5676,(R u46 (R u42 Z2154 42) 46),(R u46 (R u42 Z2154 42) 46)⟩,⟨(R Z3315 u127 127),(R Z6480 u108 108),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z523,Z4779,Z523,Z523⟩,⟨(R Z1392 u92 92),(R Z5345 u48 48),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u57 Z2525 57),Z5804,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3521,Z6650,Z3521,Z3521⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4882 u45 45) u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u42 Z1720 42),(R (R Z5460 u38 38) u102 102),(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨Z2749,Z5988,Z2749,Z2749⟩,⟨Z3783,Z6931,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4306,Z7367,(R u84 Z179 84)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R (R Z5007 u14 14) u38 38) u102 102),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1992 7),(R Z5591 u48 48),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6292,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4611,(R (R (R Z7737 u28 28) u92 92) u108 108),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1224,(R Z5251 u48 48),Z1224,Z1224⟩,⟨(R Z2238 u108 108),(R Z5701 u127 127),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3339,(R Z6518 u108 108),Z3339,Z3339⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),Z4808,(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨Z1553,(R (R Z5370 u38 38) u102 102),Z1553,Z1553⟩,⟨(R u116 Z2589 116),(R Z5828 u45 45),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3575,Z6723,Z3575,Z3575⟩⟩,⟨⟨(R Z886 u20 20),Z4898,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1782,(R Z5491 u48 48),Z1782,Z1782⟩,⟨(R u126 Z2816 126),Z6036,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3832,(R (R (R Z6997 u28 28) u92 92) u108 108),Z3832,Z3832⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3854,(R Z7012 u108 108),(R u1 Z6 1)⟩,⟨(R u84 Z894 84),(R Z4921 u14 14),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1791,(R Z5502 u127 127),Z1791,Z1791⟩,⟨Z2830,Z6058,Z2830,Z2830⟩⟩,⟨⟨(R u84 Z186 84),Z4319,(R Z7518 u108 108),(R u84 Z186 84)⟩,⟨Z1106,(R (R Z5021 u14 14) u45 45),Z1106,Z1106⟩,⟨(R u71 Z2007 71),(R (R Z5602 u38 38) u102 102),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3022 57),Z6360,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4633 u45 45),(R (R Z7745 u28 28) u92 92),(R u1 Z392 1)⟩,⟨Z1235,(R (R (R Z5261 u38 38) u48 48) u102 102),Z1235,Z1235⟩,⟨(R u42 Z2245 42),(R (R (R Z5717 u38 38) u45 45) u102 102),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z3355,Z6532,Z3355,Z3355⟩⟩,⟨⟨(R (R Z596 u92 92) u108 108),(R Z4813 u93 93),(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,⟨Z1563,(R (R Z5390 u45 45) u48 48),Z1563,Z1563⟩,⟨Z2611,(R (R Z5834 u45 45) u127 127),Z2611,Z2611⟩,⟨Z3594,Z6755,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3886,Z7086,(R u65 Z27 65)⟩,⟨(R Z938 u20 20),(R Z4950 u14 14),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1819,(R Z5519 u93 93),Z1819,Z1819⟩,⟨(R Z2873 u127 127),Z6120,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨Z290,(R (R Z4390 u45 45) u93 93),(R (R Z7578 u28 28) u92 92),Z290⟩,⟨(R u7 Z1132 7),(R Z5043 u14 14),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2061,(R Z5632 u48 48),Z2061,Z2061⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6406,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u42 Z450 42),Z4688,Z7771,(R u42 Z450 42)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5300,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2345 u110 110),(R (R (R Z5733 u38 38) u48 48) u102 102),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3413,Z6570,Z3413,Z3413⟩⟩,⟨⟨(R u80 Z692 80),Z4835,(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),(R Z5425 u93 93),(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨Z2656,Z5854,Z2656,Z2656⟩,⟨Z3647,(R (R Z6841 u28 28) u92 92),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4040,(R Z7169 u108 108),(R u1 Z43 1)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R (R Z4967 u14 14) u93 93),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1851,(R (R (R (R Z5541 u38 38) u93 93) u102 102) u127 127),Z1851,Z1851⟩,⟨Z2920,Z6190,Z2920,Z2920⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4472 u38 38) u102 102),(R Z7614 u108 108),(R u7 Z315 7)⟩,⟨(R u71 Z1171 71),Z5209,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2125 121),(R (R Z5654 u38 38) u102 102),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3231,Z6452,Z3231,Z3231⟩⟩,⟨⟨Z496,(R Z4745 u14 14),Z496,Z496⟩,⟨(R Z1364 u28 28),(R Z5326 u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2453 u79 79) u127 127),(R (R (R Z5749 u38 38) u102 102) u127 127),(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3489,(R Z6616 u108 108),Z3489,Z3489⟩⟩,⟨⟨(R u80 Z804 80),(R (R Z4856 u38 38) u102 102),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u65 Z1694 65),(R Z5442 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 (R u84 Z2712 84) 116),Z5954,(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩,⟨Z3716,(R (R Z6891 u28 28) u92 92),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4116 u14 14),(R Z7274 u108 108),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1062,(R Z4989 u14 14),Z1062,Z1062⟩,⟨(R Z1919 u102 102),(R Z5575 u93 93),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u121 Z2956 121),Z6252,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4535 u38 38) u102 102),(R (R (R Z7693 u28 28) u92 92) u108 108),(R u7 Z338 7)⟩,⟨(R Z1208 u20 20),(R Z5232 u93 93),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2198,(R Z5683 u45 45),Z2198,Z2198⟩,⟨Z3321,(R (R Z6494 u28 28) u92 92),Z3321,Z3321⟩⟩,⟨⟨Z543,Z4787,Z543,Z543⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5351 u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u121 Z2547 121),Z5811,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3531,Z6664,Z3531,Z3531⟩⟩,⟨⟨(R u65 Z849 65),(R Z4887 u48 48),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1759 u102 102) u106 106),Z5476,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨Z2761,Z5998,Z2761,Z2761⟩,⟨Z3801,(R (R Z6972 u28 28) u92 92),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3861,Z7022,(R u1 Z14 1)⟩,⟨(R u84 Z902 84),(R Z4925 u14 14),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1797,Z5506,Z1797,Z1797⟩,⟨Z2837,Z6068,Z2837,Z2837⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4327 u38 38) u102 102),(R (R Z7525 u28 28) u92 92),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1112,(R Z5025 u14 14),Z1112,Z1112⟩,⟨(R u71 Z2016 71),(R (R Z5606 u38 38) u102 102),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3032 57),Z6370,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4646 u45 45) u127 127),(R (R Z7751 u28 28) u92 92),(R u1 Z405 1)⟩,⟨(R u57 Z1245 57),(R (R (R Z5267 u38 38) u102 102) u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2252,(R (R Z5721 u38 38) u102 102),Z2252,Z2252⟩,⟨Z3373,(R (R Z6542 u28 28) u92 92),Z3373,Z3373⟩⟩,⟨⟨(R (R Z623 u14 14) u45 45),(R Z4820 u93 93),(R (R Z623 u14 14) u45 45),(R (R Z623 u14 14) u45 45)⟩,⟨Z1568,(R Z5407 u127 127),Z1568,Z1568⟩,⟨Z2629,(R Z5840 u48 48),Z2629,Z2629⟩,⟨Z3610,Z6810,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3995 u93 93),(R (R Z7118 u28 28) u92 92),(R u65 Z31 65)⟩,⟨Z943,(R Z4954 u14 14),Z943,Z943⟩,⟨Z1825,(R (R Z5525 u48 48) u93 93),Z1825,Z1825⟩,⟨(R Z2877 u127 127),(R (R Z6130 u28 28) u92 92),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4416 u93 93),(R (R Z7591 u28 28) u92 92),(R Z297 u102 102)⟩,⟨(R u7 Z1141 7),(R (R Z5050 u14 14) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2074,(R (R Z5637 u48 48) u127 127),Z2074,Z2074⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6416,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z469,Z4716,(R Z7778 u108 108),Z469⟩,⟨Z1320,Z5304,Z1320,Z1320⟩,⟨Z2420,(R (R (R (R Z5737 u38 38) u48 48) u102 102) u127 127),Z2420,Z2420⟩,⟨Z3424,Z6580,Z3424,Z3424⟩⟩,⟨⟨(R u7 Z720 7),Z4840,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u80 Z1642 80),(R Z5429 u93 93),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u116 Z2695 116),(R Z5859 u127 127),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3656,(R (R Z6847 u28 28) u92 92),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4060 u14 14),(R (R Z7217 u28 28) u92 92),(R u65 Z64 65)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R (R Z4972 u14 14) u48 48) u93 93),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u116 Z1860 116),(R (R (R Z5559 u45 45) u48 48) u93 93),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2928,Z6200,Z2928,Z2928⟩⟩,⟨⟨(R u71 Z319 71),Z4494,(R (R Z7646 u28 28) u92 92),(R u71 Z319 71)⟩,⟨Z1177,Z5217,Z1177,Z1177⟩,⟨(R u42 Z2138 42),(R (R Z5658 u38 38) u102 102),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R (R Z3235 u61 61) u64 64),Z6462,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z503,(R Z4749 u14 14),Z503,Z503⟩,⟨Z1381,(R Z5335 u93 93),Z1381,Z1381⟩,⟨(R (R Z2501 u108 108) u110 110),(R Z5792 u45 45),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3500,Z6630,Z3500,Z3500⟩⟩,⟨⟨(R u80 (R Z808 u79 79) 80),Z4870,(R u80 (R Z808 u79 79) 80),(R u80 (R Z808 u79 79) 80)⟩,⟨(R u65 Z1701 65),Z5452,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2738,Z5968,Z2738,Z2738⟩,⟨Z3756,Z6916,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4236,Z7336,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1074 u93 93),(R (R Z4994 u14 14) u45 45),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z1923,(R (R Z5580 u93 93) u127 127),Z1923,Z1923⟩,⟨(R u121 Z2960 121),Z6264,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4547 u38 38) u102 102),(R Z7708 u108 108),(R u71 Z361 71)⟩,⟨(R u84 Z1213 84),Z5241,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2226,(R Z5687 u48 48),Z2226,Z2226⟩,⟨Z3326,Z6502,Z3326,Z3326⟩⟩,⟨⟨Z548,Z4796,Z548,Z548⟩,⟨(R u126 Z1539 126),Z5361,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2556,(R (R Z5817 u45 45) u48 48),Z2556,Z2556⟩,⟨Z3550,Z6680,Z3550,Z3550⟩⟩,⟨⟨Z864,Z4891,Z864,Z864⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R Z5481 u45 45) u48 48),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2770,Z6010,Z2770,Z2770⟩,⟨Z3821,Z6979,Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3866,(R Z7027 u108 108),(R u1 Z18 1)⟩,⟨(R u84 Z906 84),(R Z4940 u14 14),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1805,(R (R (R Z5510 u38 38) u93 93) u102 102),Z1805,Z1805⟩,⟨Z2848,Z6084,Z2848,Z2848⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4359,Z7531,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1121,(R (R (R Z5029 u14 14) u45 45) u48 48),Z1121,Z1121⟩,⟨(R u71 Z2022 71),Z5621,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3047 121),Z6380,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4651 u48 48),(R (R Z7756 u28 28) u92 92),(R u65 Z422 65)⟩,⟨(R u121 Z1265 121),(R Z5288 u45 45),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2262,(R (R (R (R Z5725 u38 38) u45 45) u48 48) u102 102),Z2262,Z2262⟩,⟨Z3380,(R (R Z6550 u28 28) u92 92),Z3380,Z3380⟩⟩,⟨⟨(R (R Z649 u79 79) u93 93),Z4826,(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,⟨(R (R Z1600 u79 79) u93 93),Z5415,(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨(R Z2635 u52 52),(R Z5845 u48 48),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3615,Z6821,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z35,Z4014,(R (R Z7130 u28 28) u92 92),Z35⟩,⟨(R u84 Z950 84),(R (R Z4959 u14 14) u48 48),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1833,(R (R (R Z5533 u38 38) u93 93) u102 102),Z1833,Z1833⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6148,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z304 7),Z4434,(R (R Z7596 u28 28) u92 92),(R u7 Z304 7)⟩,⟨(R u7 Z1148 7),(R (R Z5055 u14 14) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2079 u102 102),Z5641,(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u126 Z3199 126),Z6424,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z483,(R Z4734 u14 14),(R Z7799 u108 108),Z483⟩,⟨(R Z1337 u92 92),(R Z5311 u127 127),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R Z2427 u45 45),(R (R Z5741 u38 38) u102 102),(R Z2427 u45 45),(R Z2427 u45 45)⟩,⟨Z3430,Z6590,Z3430,Z3430⟩⟩,⟨⟨(R u80 Z796 80),Z4847,(R u80 Z796 80),(R u80 Z796 80)⟩,⟨Z1659,Z5434,Z1659,Z1659⟩,⟨(R u116 (R u84 Z2699 84) 116),Z5864,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,⟨Z3670,(R Z6852 u108 108),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4067 u14 14) u93 93),(R (R Z7251 u28 28) u92 92),(R u65 Z68 65)⟩,⟨Z1027,(R (R (R Z4978 u14 14) u93 93) u127 127),Z1027,Z1027⟩,⟨(R (R Z1893 u38 38) u45 45),(R (R (R Z5565 u45 45) u93 93) u127 127),(R (R Z1893 u38 38) u45 45),(R (R Z1893 u38 38) u45 45)⟩,⟨(R u57 Z2946 57),Z6216,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4510 u127 127),Z7652,(R u71 Z326 71)⟩,⟨Z1197,(R Z5222 u93 93),Z1197,Z1197⟩,⟨(R u46 (R u42 Z2147 42) 46),(R (R (R Z5662 u38 38) u102 102) u127 127),(R u46 (R u42 Z2147 42) 46),(R u46 (R u42 Z2147 42) 46)⟩,⟨(R u126 Z3304 126),Z6470,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z518,Z4772,Z518,Z518⟩,⟨(R Z1389 u92 92),(R (R Z5341 u38 38) u102 102),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u57 Z2518 57),(R Z5799 u48 48),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3506,(R Z6640 u108 108),Z3506,Z3506⟩⟩,⟨⟨(R u1 Z817 1),Z4874,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1712,(R (R (R Z5457 u38 38) u48 48) u102 102),Z1712,Z1712⟩,⟨(R (R Z2744 u54 54) u61 61),Z5980,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3778,Z6925,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4252 u127 127),(R (R Z7357 u28 28) u92 92),(R Z164 u20 20)⟩,⟨Z1079,(R (R (R (R Z5004 u14 14) u38 38) u45 45) u102 102),Z1079,Z1079⟩,⟨(R u7 Z1986 7),(R (R Z5586 u93 93) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2964 121),(R Z6280 u108 108),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4602,(R (R Z7734 u28 28) u92 92),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u84 Z1221 84),(R Z5246 u127 127),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2234,Z5696,Z2234,Z2234⟩,⟨Z3333,Z6512,Z3333,Z3333⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R (R Z4802 u38 38) u102 102),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨(R u126 Z1545 126),(R (R Z5367 u38 38) u102 102),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R Z2584 u52 52) u58 58),(R (R (R Z5822 u45 45) u48 48) u127 127),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3568,(R Z6700 u108 108),Z3568,Z3568⟩⟩,⟨⟨Z882,Z4895,Z882,Z882⟩,⟨Z1771,(R (R Z5487 u45 45) u127 127),Z1771,Z1771⟩,⟨(R u126 Z2807 126),Z6018,(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3828,(R Z6988 u108 108),Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3881,(R (R Z7058 u28 28) u92 92),(R u65 Z22 65)⟩,⟨Z915,(R (R Z4945 u14 14) u48 48),Z915,Z915⟩,⟨Z1815,(R Z5515 u93 93),Z1815,Z1815⟩,⟨Z2858,Z6104,Z2858,Z2858⟩⟩,⟨⟨(R Z268 u14 14),(R (R (R Z4377 u38 38) u93 93) u102 102),(R Z7548 u108 108),(R Z268 u14 14)⟩,⟨Z1126,(R (R (R Z5035 u14 14) u45 45) u127 127),Z1126,Z1126⟩,⟨(R (R Z2052 u38 38) u48 48),(R Z5627 u45 45),(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨(R u121 Z3060 121),Z6392,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4664 u48 48),(R (R (R Z7763 u28 28) u92 92) u108 108),(R u65 Z430 65)⟩,⟨(R u121 Z1277 121),(R Z5295 u48 48),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2336,(R (R (R Z5729 u38 38) u45 45) u102 102),Z2336,Z2336⟩,⟨Z3386,(R (R Z6558 u28 28) u92 92),Z3386,Z3386⟩⟩,⟨⟨(R u80 Z680 80),(R Z4831 u48 48),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z5420 u38 38) u93 93) u102 102),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨(R u116 Z2646 116),(R Z5850 u48 48),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3620,Z6834,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4030,(R (R Z7136 u28 28) u92 92),(R u1 Z39 1)⟩,⟨(R u84 Z997 84),(R Z4963 u14 14),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1845,(R (R (R Z5537 u38 38) u93 93) u102 102),Z1845,Z1845⟩,⟨(R u116 Z2910 116),Z6172,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u7 Z309 7),Z4449,Z7605,(R u7 Z309 7)⟩,⟨(R u71 Z1163 71),Z5205,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2083,Z5647,Z2083,Z2083⟩,⟨(R u126 Z3204 126),(R Z6436 u108 108),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4739 u14 14),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1341,(R (R Z5316 u38 38) u102 102),Z1341,Z1341⟩,⟨Z2438,(R (R Z5745 u38 38) u102 102),Z2438,Z2438⟩,⟨Z3445,Z6602,Z3445,Z3445⟩⟩,⟨⟨(R u80 Z800 80),(R (R (R Z4852 u38 38) u48 48) u102 102),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u1 Z1672 1),Z5438,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 (R u84 Z2707 84) 116),Z5869,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,⟨Z3694,(R Z6859 u108 108),Z3694,Z3694⟩⟩⟩,⟨⟨⟨Z87,(R (R (R Z4080 u14 14) u38 38) u102 102),(R (R Z7256 u28 28) u92 92),Z87⟩,⟨Z1046,(R (R Z4984 u14 14) u48 48),Z1046,Z1046⟩,⟨Z1908,(R (R (R Z5571 u48 48) u93 93) u127 127),Z1908,Z1908⟩,⟨(R u121 Z2952 121),Z6232,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R (R (R Z4526 u38 38) u48 48) u102 102),(R (R Z7688 u28 28) u92 92),(R (R u71 Z333 71) u79 79)⟩,⟨(R Z1204 u20 20),(R (R Z5228 u48 48) u93 93),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R (R u42 Z2160 42) u58 58),Z5677,(R (R u42 Z2160 42) u58 58),(R (R u42 Z2160 42) u58 58)⟩,⟨Z3317,Z6482,Z3317,Z3317⟩⟩,⟨⟨Z529,Z4780,Z529,Z529⟩,⟨Z1393,Z5346,Z1393,Z1393⟩,⟨(R u121 Z2538 121),Z5807,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3522,Z6652,Z3522,Z3522⟩⟩,⟨⟨(R u1 Z828 1),(R Z4883 u48 48),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u42 Z1726 42),(R (R Z5461 u38 38) u102 102),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2751,(R (R Z5990 u28 28) u92 92),Z2751,Z2751⟩,⟨Z3784,(R Z6955 u108 108),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4308,Z7369,(R u84 Z181 84)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R (R Z5008 u14 14) u38 38) u102 102),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1993 7),(R Z5597 u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3018,Z6350,Z3018,Z3018⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4618 u127 127),(R (R Z7740 u28 28) u92 92),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u84 Z1225 84),Z5253,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z2239 u108 108),Z5702,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3341,(R Z6520 u108 108),Z3341,Z3341⟩⟩,⟨⟨(R u80 Z573 80),Z4809,(R u80 Z573 80),(R u80 Z573 80)⟩,⟨Z1554,(R (R Z5371 u38 38) u102 102),Z1554,Z1554⟩,⟨(R u116 Z2598 116),(R Z5829 u45 45),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3579,Z6726,Z3579,Z3579⟩⟩,⟨⟨(R Z887 u20 20),(R Z4900 u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1787,Z5495,Z1787,Z1787⟩,⟨(R Z2821 u102 102),Z6040,(R Z2821 u102 102),(R Z2821 u102 102)⟩,⟨Z3833,(R (R Z7000 u28 28) u92 92),Z3833,Z3833⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3858,Z7016,(R u1 Z7 1)⟩,⟨Z895,(R Z4922 u14 14),Z895,Z895⟩,⟨Z1792,Z5503,Z1792,Z1792⟩,⟨Z2833,Z6060,Z2833,Z2833⟩⟩,⟨⟨(R u84 Z187 84),Z4322,(R (R Z7522 u28 28) u92 92),(R u84 Z187 84)⟩,⟨Z1107,(R (R Z5022 u14 14) u48 48),Z1107,Z1107⟩,⟨(R u71 Z2010 71),(R (R Z5603 u38 38) u102 102),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3029 57),(R (R Z6362 u28 28) u92 92),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4634 u45 45),(R (R Z7747 u28 28) u92 92),(R u1 Z396 1)⟩,⟨(R u57 Z1239 57),(R (R Z5262 u38 38) u102 102),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u42 Z2246 42),(R (R (R Z5718 u38 38) u48 48) u102 102),(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨Z3357,(R (R Z6534 u28 28) u92 92),Z3357,Z3357⟩⟩,⟨⟨Z599,(R (R (R Z4815 u38 38) u93 93) u102 102),Z599,Z599⟩,⟨Z1564,(R Z5395 u45 45),Z1564,Z1564⟩,⟨Z2613,(R (R Z5836 u45 45) u127 127),Z2613,Z2613⟩,⟨Z3596,(R Z6760 u108 108),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3976 u14 14),(R Z7091 u108 108),(R u65 Z28 65)⟩,⟨(R Z940 u20 20),(R (R Z4951 u14 14) u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1820,(R (R Z5520 u93 93) u127 127),Z1820,Z1820⟩,⟨Z2874,Z6124,Z2874,Z2874⟩⟩,⟨⟨Z294,(R (R Z4392 u45 45) u93 93),(R (R Z7588 u28 28) u92 92),Z294⟩,⟨(R u7 Z1135 7),(R (R Z5046 u14 14) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2062,(R Z5634 u48 48),Z2062,Z2062⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6408,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u42 Z456 42),Z4696,(R Z7772 u108 108),(R u42 Z456 42)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5301,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2346 u110 110),(R (R (R Z5734 u38 38) u48 48) u102 102),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3415,Z6572,Z3415,Z3415⟩⟩,⟨⟨(R Z703 u110 110),Z4836,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5426 u93 93),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2658,(R Z5856 u127 127),Z2658,Z2658⟩,⟨Z3649,(R (R Z6843 u28 28) u92 92),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4042,Z7176,(R u1 Z45 1)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R (R (R Z4968 u14 14) u38 38) u93 93) u102 102),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u116 Z1854 116),(R (R Z5551 u45 45) u93 93),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 Z2921 116),Z6192,(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨(R u7 Z316 7),Z4478,(R Z7623 u108 108),(R u7 Z316 7)⟩,⟨(R u71 Z1172 71),Z5210,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2126 121),(R (R (R Z5655 u38 38) u45 45) u102 102),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z6454 u28 28) u92 92),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z497,(R Z4746 u14 14),Z497,Z497⟩,⟨(R Z1365 u28 28),(R Z5327 u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u80 Z2489 80),(R (R Z5750 u38 38) u102 102),(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3491,Z6620,Z3491,Z3491⟩⟩,⟨⟨(R u80 (R Z805 u79 79) 80),(R (R Z4857 u38 38) u102 102),(R u80 (R Z805 u79 79) 80),(R u80 (R Z805 u79 79) 80)⟩,⟨(R u65 Z1695 65),(R (R Z5443 u38 38) u102 102),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2713 116),Z5956,(R u116 Z2713 116),(R u116 Z2713 116)⟩,⟨Z3729,Z6904,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4118 u14 14) u127 127),(R Z7283 u108 108),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1070 u93 93),(R (R Z4990 u14 14) u127 127),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R Z1920 u102 102),(R (R Z5576 u93 93) u127 127),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u121 Z2957 121),(R (R Z6254 u28 28) u92 92),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4539 u38 38) u102 102),Z7697,(R u7 Z340 7)⟩,⟨(R u84 Z1209 84),(R (R Z5234 u93 93) u127 127),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2207,(R Z5684 u45 45),Z2207,Z2207⟩,⟨Z3322,(R (R Z6496 u28 28) u92 92),Z3322,Z3322⟩⟩,⟨⟨(R Z544 u79 79),(R (R Z4788 u38 38) u102 102),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5352 u38 38) u102 102),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u121 Z2548 121),Z5812,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3545,Z6672,Z3545,Z3545⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4888 u48 48) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1760 u102 102) u106 106),Z5478,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2766,Z6002,Z2766,Z2766⟩,⟨Z3803,Z6975,Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3862,(R Z7023 u108 108),(R u1 Z15 1)⟩,⟨(R u84 Z903 84),(R (R (R Z4926 u14 14) u38 38) u102 102),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1799,(R Z5507 u127 127),Z1799,Z1799⟩,⟨Z2838,Z6070,Z2838,Z2838⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4334,(R (R Z7526 u28 28) u92 92),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1114,(R Z5026 u14 14),Z1114,Z1114⟩,⟨(R u71 Z2018 71),(R (R (R Z5607 u38 38) u102 102) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3033 57),Z6374,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4648 u45 45) u127 127),(R (R Z7753 u28 28) u92 92),(R u65 Z415 65)⟩,⟨(R u57 Z1248 57),Z5283,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u42 Z2256 42),(R (R Z5722 u38 38) u102 102),(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨Z3375,(R (R Z6544 u28 28) u92 92),Z3375,Z3375⟩⟩,⟨⟨(R Z625 u45 45),(R Z4822 u93 93),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1574,Z5409,Z1574,Z1574⟩,⟨Z2631,(R (R Z5842 u48 48) u127 127),Z2631,Z2631⟩,⟨Z3611,Z6811,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3999,(R Z7124 u108 108),(R u65 Z32 65)⟩,⟨(R u84 Z944 84),(R (R (R Z4955 u14 14) u38 38) u102 102),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1827,(R Z5527 u93 93),Z1827,Z1827⟩,⟨Z2878,(R (R Z6132 u28 28) u92 92),Z2878,Z2878⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4418 u93 93) u127 127),(R (R Z7592 u28 28) u92 92),(R Z298 u102 102)⟩,⟨(R u7 Z1143 7),(R Z5051 u14 14),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2076,Z5638,Z2076,Z2076⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6418,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z472,Z4724,(R Z7783 u108 108),Z472⟩,⟨Z1322,(R Z5306 u127 127),Z1322,Z1322⟩,⟨(R (R Z2423 u45 45) u48 48),(R (R Z5738 u38 38) u102 102),(R (R Z2423 u45 45) u48 48),(R (R Z2423 u45 45) u48 48)⟩,⟨Z3425,Z6584,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z722 7),(R Z4842 u48 48),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u80 Z1646 80),(R (R Z5430 u93 93) u127 127),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z5861 u127 127),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,⟨Z3661,Z6848,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4061 u14 14),(R (R Z7248 u28 28) u92 92),(R u65 Z65 65)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R (R Z4973 u14 14) u93 93),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u116 Z1863 116),(R (R Z5561 u45 45) u93 93),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u57 Z2939 57),Z6204,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z321 71),Z4498,(R (R Z7647 u28 28) u92 92),(R u71 Z321 71)⟩,⟨Z1182,Z5218,Z1182,Z1182⟩,⟨(R u42 Z2140 42),(R (R Z5659 u38 38) u102 102),(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u126 Z3301 126),Z6464,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z514,(R (R Z4750 u14 14) u127 127),Z514,Z514⟩,⟨Z1384,(R Z5337 u93 93),Z1384,Z1384⟩,⟨Z2507,(R (R Z5795 u45 45) u127 127),Z2507,Z2507⟩,⟨Z3501,Z6632,Z3501,Z3501⟩⟩,⟨⟨(R u80 (R Z809 u79 79) 80),Z4871,(R u80 (R Z809 u79 79) 80),(R u80 (R Z809 u79 79) 80)⟩,⟨(R u65 Z1703 65),(R Z5453 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2740 u54 54) u61 61),Z5974,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3763,Z6919,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z141,Z4240,Z7337,Z141⟩,⟨(R Z1075 u93 93),(R (R Z4995 u14 14) u48 48),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z1977,(R Z5581 u93 93),Z1977,Z1977⟩,⟨(R u121 Z2961 121),Z6268,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z4548 u38 38) u102 102),(R Z7714 u108 108),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u84 Z1215 84),Z5242,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2228,(R Z5690 u48 48),Z2228,Z2228⟩,⟨Z3327,Z6504,Z3327,Z3327⟩⟩,⟨⟨Z550,(R Z4798 u127 127),Z550,Z550⟩,⟨(R u126 Z1541 126),(R Z5362 u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2560,(R (R Z5819 u45 45) u48 48),Z2560,Z2560⟩,⟨Z3563,Z6688,Z3563,Z3563⟩⟩,⟨⟨Z869,Z4892,Z869,Z869⟩,⟨(R (R Z1764 u102 102) u106 106),(R Z5483 u45 45),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨Z2771,Z6012,Z2771,Z2771⟩,⟨Z3823,(R (R Z6982 u28 28) u92 92),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3868,Z7035,(R u65 Z19 65)⟩,⟨Z907,(R (R (R Z4941 u14 14) u38 38) u102 102),Z907,Z907⟩,⟨Z1808,(R Z5512 u93 93),Z1808,Z1808⟩,⟨Z2852,(R Z6086 u108 108),Z2852,Z2852⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4364,Z7538,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1123,(R (R Z5030 u14 14) u45 45),Z1123,Z1123⟩,⟨(R u71 Z2023 71),Z5622,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3048 121),Z6384,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4652 u48 48),(R (R (R Z7759 u28 28) u92 92) u108 108),(R u65 Z424 65)⟩,⟨(R u121 Z1270 121),(R Z5289 u45 45),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2267 u48 48),(R (R (R Z5726 u38 38) u45 45) u102 102),(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3382,(R (R Z6552 u28 28) u92 92),Z3382,Z3382⟩⟩,⟨⟨(R Z650 u93 93),(R (R Z4827 u38 38) u102 102),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R Z5416 u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨(R Z2637 u52 52),(R (R Z5846 u48 48) u127 127),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3616,Z6824,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4020 u45 45),(R (R Z7131 u28 28) u92 92),(R u1 Z36 1)⟩,⟨(R u84 Z952 84),(R Z4960 u14 14),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1836,(R (R (R (R Z5534 u38 38) u45 45) u93 93) u102 102),Z1836,Z1836⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6152,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z305 7),Z4435,Z7597,(R u7 Z305 7)⟩,⟨(R u7 Z1149 7),Z5195,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2080 u102 102),(R Z5642 u127 127),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u126 Z3200 126),Z6428,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z487,(R Z4735 u14 14),(R Z7808 u108 108),Z487⟩,⟨(R Z1338 u92 92),(R Z5313 u93 93),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2428,(R (R (R Z5742 u38 38) u102 102) u127 127),Z2428,Z2428⟩,⟨Z3437,Z6592,Z3437,Z3437⟩⟩,⟨⟨(R u80 Z797 80),(R Z4848 u127 127),(R u80 Z797 80),(R u80 Z797 80)⟩,⟨(R u1 Z1663 1),(R Z5435 u45 45),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z5865 u127 127),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,⟨Z3689,Z6855,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4068 u14 14) u93 93),(R (R Z7252 u28 28) u92 92),(R u65 Z69 65)⟩,⟨Z1032,(R (R (R Z4980 u14 14) u38 38) u102 102),Z1032,Z1032⟩,⟨(R Z1894 u38 38),(R (R Z5566 u48 48) u93 93),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6220 u108 108),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4519 u38 38) u102 102),Z7659,(R u71 Z328 71)⟩,⟨Z1198,(R Z5223 u93 93),Z1198,Z1198⟩,⟨(R u46 (R u42 Z2149 42) 46),(R Z5673 u48 48),(R u46 (R u42 Z2149 42) 46),(R u46 (R u42 Z2149 42) 46)⟩,⟨(R u126 Z3305 126),Z6472,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z519,Z4775,Z519,Z519⟩,⟨(R Z1390 u92 92),Z5343,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u57 Z2522 57),(R Z5800 u48 48),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3517,Z6642,Z3517,Z3517⟩⟩,⟨⟨(R u1 Z819 1),(R Z4875 u127 127),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u42 Z1714 42),(R (R Z5458 u38 38) u102 102),(R u42 Z1714 42),(R u42 Z1714 42)⟩,⟨Z2746,Z5984,Z2746,Z2746⟩,⟨Z3780,Z6926,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4271 u38 38) u102 102),(R (R (R Z7358 u28 28) u92 92) u108 108),(R Z165 u20 20)⟩,⟨Z1082,(R (R (R (R Z5005 u14 14) u38 38) u48 48) u102 102),Z1082,Z1082⟩,⟨(R u7 Z1987 7),(R (R Z5587 u38 38) u102 102),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6282,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z366 71),Z4603,(R (R Z7735 u28 28) u92 92),(R u71 Z366 71)⟩,⟨Z1222,(R (R Z5247 u38 38) u102 102),Z1222,Z1222⟩,⟨(R Z2236 u108 108),Z5698,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3335,Z6514,Z3335,Z3335⟩⟩,⟨⟨(R Z570 u28 28),Z4804,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u126 Z1546 126),(R (R Z5368 u38 38) u102 102),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5824 u45 45),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3570,Z6706,Z3570,Z3570⟩⟩,⟨⟨Z884,Z4896,Z884,Z884⟩,⟨Z1773,(R Z5488 u48 48),Z1773,Z1773⟩,⟨(R u126 Z2809 126),Z6020,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3829,(R (R Z6992 u28 28) u92 92),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3882,Z7083,(R u65 Z23 65)⟩,⟨Z917,(R Z4946 u14 14),Z917,Z917⟩,⟨Z1816,(R Z5516 u93 93),Z1816,Z1816⟩,⟨Z2863,Z6108,Z2863,Z2863⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),(R (R (R Z4379 u38 38) u93 93) u102 102),(R Z7557 u108 108),(R (R Z269 u14 14) u38 38)⟩,⟨Z1127,(R (R Z5037 u14 14) u48 48),Z1127,Z1127⟩,⟨(R Z2053 u38 38),(R Z5628 u45 45),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R Z3069 u127 127),Z6400,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4666 u48 48),(R (R (R Z7765 u28 28) u92 92) u108 108),(R u65 Z431 65)⟩,⟨(R Z1282 u93 93),(R Z5296 u48 48),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2339,(R (R (R Z5730 u38 38) u45 45) u102 102),Z2339,Z2339⟩,⟨Z3388,(R (R Z6560 u28 28) u92 92),Z3388,Z3388⟩⟩,⟨⟨Z683,Z4832,Z683,Z683⟩,⟨Z1606,(R Z5422 u93 93),Z1606,Z1606⟩,⟨(R u116 Z2647 116),(R (R Z5851 u48 48) u127 127),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3642,(R Z6835 u108 108),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4032,Z7137,(R u1 Z40 1)⟩,⟨(R u84 Z999 84),(R Z4964 u14 14),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u116 Z1847 116),(R (R (R Z5538 u38 38) u93 93) u102 102),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 Z2911 116),Z6180,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u7 Z310 7),Z4464,Z7607,(R u7 Z310 7)⟩,⟨(R u71 Z1165 71),Z5206,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 (R u42 Z2086 42) 57),(R Z5649 u127 127),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u126 Z3206 126),Z6438,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z491 u106 106),(R (R (R Z4740 u14 14) u38 38) u102 102),(R Z491 u106 106),(R Z491 u106 106)⟩,⟨Z1355,Z5318,Z1355,Z1355⟩,⟨(R (R Z2450 u79 79) u127 127),(R (R (R Z5746 u38 38) u102 102) u127 127),(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3446,Z6608,Z3446,Z3446⟩⟩,⟨⟨(R u80 Z801 80),(R (R Z4853 u38 38) u102 102),(R u80 Z801 80),(R u80 Z801 80)⟩,⟨(R u1 Z1677 1),Z5439,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u116 (R u84 Z2708 84) 116),(R Z5870 u127 127),(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩,⟨Z3696,(R Z6865 u108 108),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4092 u14 14) u45 45),Z7258,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1049,(R Z4985 u14 14),Z1049,Z1049⟩,⟨Z1909,(R Z5572 u93 93),Z1909,Z1909⟩,⟨(R u121 Z2953 121),Z6240,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z334,(R (R (R Z4527 u38 38) u48 48) u102 102),(R (R Z7689 u28 28) u92 92),Z334⟩,⟨(R Z1205 u20 20),(R Z5229 u93 93),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2189,Z5678,Z2189,Z2189⟩,⟨Z3318,Z6484,Z3318,Z3318⟩⟩,⟨⟨Z535,Z4782,Z535,Z535⟩,⟨Z1458,Z5347,Z1458,Z1458⟩,⟨(R u121 Z2541 121),Z5808,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3524,Z6656,Z3524,Z3524⟩⟩,⟨⟨(R u65 Z843 65),(R Z4884 u48 48),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u42 Z1732 42),(R (R (R Z5463 u38 38) u102 102) u127 127),(R u42 Z1732 42),(R u42 Z1732 42)⟩,⟨Z2755,(R (R Z5992 u28 28) u92 92),Z2755,Z2755⟩,⟨Z3786,(R (R Z6961 u28 28) u92 92),Z3786,Z3786⟩⟩⟩,⟨⟨⟨Z182,(R Z4311 u127 127),(R (R Z7491 u28 28) u92 92),Z182⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R (R Z5009 u14 14) u38 38) u102 102),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1995 7),(R (R Z5599 u38 38) u102 102),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3019 57),Z6352,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4619 u127 127),(R (R Z7741 u28 28) u92 92),(R u71 Z370 71)⟩,⟨(R u84 Z1226 84),Z5255,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R Z2240 u108 108),Z5703,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3351,Z6522,Z3351,Z3351⟩⟩,⟨⟨Z574,Z4810,Z574,Z574⟩,⟨Z1557,(R (R (R Z5372 u38 38) u102 102) u127 127),Z1557,Z1557⟩,⟨(R u116 Z2599 116),(R (R Z5831 u45 45) u127 127),(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3589,(R Z6727 u108 108),Z3589,Z3589⟩⟩,⟨⟨(R Z888 u20 20),Z4901,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1788,Z5496,Z1788,Z1788⟩,⟨Z2825,Z6048,Z2825,Z2825⟩,⟨Z3835,Z7001,Z3835,Z3835⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3859,(R Z7018 u108 108),(R u1 Z10 1)⟩,⟨Z899,(R (R Z4923 u14 14) u93 93),Z899,Z899⟩,⟨Z1793,Z5504,Z1793,Z1793⟩,⟨Z2834,(R (R Z6062 u28 28) u92 92),Z2834,Z2834⟩⟩,⟨⟨Z189,(R (R Z4325 u38 38) u102 102),(R (R Z7523 u28 28) u92 92),Z189⟩,⟨Z1108,(R Z5023 u14 14),Z1108,Z1108⟩,⟨(R u71 Z2012 71),(R (R Z5604 u38 38) u102 102),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3030 57),(R (R Z6364 u28 28) u92 92),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4636 u45 45),(R (R Z7749 u28 28) u92 92),(R u1 Z398 1)⟩,⟨(R u57 Z1242 57),(R (R Z5263 u38 38) u102 102),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2250,(R (R Z5719 u38 38) u102 102),Z2250,Z2250⟩,⟨Z3359,(R (R Z6536 u28 28) u92 92),Z3359,Z3359⟩⟩,⟨⟨(R Z620 u14 14),(R Z4817 u93 93),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1565,(R Z5397 u48 48),Z1565,Z1565⟩,⟨Z2625,(R (R Z5837 u45 45) u127 127),Z2625,Z2625⟩,⟨Z3606,(R Z6802 u108 108),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3983,(R (R Z7097 u28 28) u92 92),(R u65 Z29 65)⟩,⟨(R Z941 u20 20),(R (R Z4952 u14 14) u93 93),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1822,(R (R (R Z5521 u38 38) u93 93) u102 102),Z1822,Z1822⟩,⟨(R Z2875 u127 127),Z6126,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4396 u48 48) u93 93),(R (R Z7589 u28 28) u92 92),(R Z295 u102 102)⟩,⟨(R u7 Z1137 7),(R Z5047 u14 14),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2064,(R Z5635 u48 48),Z2064,Z2064⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R Z6410 u28 28) u92 92),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4706 u127 127),Z7775,(R Z461 u14 14)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5302 u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2347,(R (R (R Z5735 u38 38) u48 48) u102 102),Z2347,Z2347⟩,⟨Z3417,Z6574,Z3417,Z3417⟩⟩,⟨⟨(R u7 Z716 7),(R Z4837 u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u80 Z1635 80),(R Z5427 u93 93),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2665,Z5857,Z2665,Z2665⟩,⟨Z3651,(R (R (R Z6844 u28 28) u92 92) u108 108),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4046 u127 127),Z7179,(R u65 Z62 65)⟩,⟨(R u84 Z1008 84),(R (R Z4970 u14 14) u93 93),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u116 Z1856 116),(R Z5554 u93 93),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u116 Z2923 116),(R (R Z6194 u28 28) u92 92),(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u7 Z317 7),Z4490,(R Z7639 u108 108),(R u7 Z317 7)⟩,⟨(R u71 Z1174 71),(R (R Z5211 u38 38) u102 102),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2128 121),(R (R (R Z5656 u38 38) u48 48) u102 102),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z6456 u28 28) u92 92),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z499,(R Z4747 u14 14),Z499,Z499⟩,⟨Z1378,(R Z5328 u93 93),Z1378,Z1378⟩,⟨(R u80 Z2490 80),(R (R (R Z5751 u38 38) u102 102) u127 127),(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3495,Z6626,Z3495,Z3495⟩⟩,⟨⟨(R u80 (R Z806 u79 79) 80),(R (R (R Z4858 u38 38) u102 102) u127 127),(R u80 (R Z806 u79 79) 80),(R u80 (R Z806 u79 79) 80)⟩,⟨(R u65 Z1698 65),Z5449,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2719,Z5958,Z2719,Z2719⟩,⟨Z3752,Z6905,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4119 u14 14) u127 127),(R (R Z7322 u28 28) u92 92),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1072,(R (R (R Z4991 u14 14) u38 38) u102 102),Z1072,Z1072⟩,⟨(R Z1921 u102 102),(R Z5577 u93 93),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u121 Z2958 121),(R (R Z6256 u28 28) u92 92),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4540 u38 38) u102 102),(R Z7701 u108 108),(R u7 Z341 7)⟩,⟨Z1210,Z5235,Z1210,Z1210⟩,⟨Z2210,(R Z5685 u45 45),Z2210,Z2210⟩,⟨Z3323,Z6498,Z3323,Z3323⟩⟩,⟨⟨(R Z545 u79 79),Z4790,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5356 u48 48),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u121 Z2550 121),Z5814,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3546,(R Z6674 u108 108),Z3546,Z3546⟩⟩,⟨⟨(R u65 Z856 65),Z4889,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1761 u102 102),Z5479,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2767,Z6004,Z2767,Z2767⟩,⟨Z3805,Z6976,Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3863,Z7024,(R u1 Z16 1)⟩,⟨(R u84 Z904 84),(R Z4928 u14 14),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1802,(R Z5508 u127 127),Z1802,Z1802⟩,⟨Z2839,Z6076,Z2839,Z2839⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4340 u45 45),(R (R (R Z7527 u28 28) u92 92) u108 108),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1118,(R Z5027 u14 14),Z1118,Z1118⟩,⟨(R u71 Z2019 71),Z5619,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3034 57),Z6376,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4649 u48 48),(R (R Z7754 u28 28) u92 92),(R u65 Z418 65)⟩,⟨(R u57 Z1250 57),(R (R Z5285 u45 45) u48 48),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u42 Z2257 42),(R (R Z5723 u38 38) u102 102),(R u42 Z2257 42),(R u42 Z2257 42)⟩,⟨Z3376,(R (R Z6546 u28 28) u92 92),Z3376,Z3376⟩⟩,⟨⟨Z632,(R Z4823 u93 93),Z632,Z632⟩,⟨Z1578,Z5410,Z1578,Z1578⟩,⟨Z2632,(R Z5843 u48 48),Z2632,Z2632⟩,⟨Z3613,Z6813,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4005 u38 38) u102 102),(R (R Z7128 u28 28) u92 92),(R u65 Z33 65)⟩,⟨(R u84 Z945 84),(R Z4957 u14 14),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1829,(R Z5528 u93 93),Z1829,Z1829⟩,⟨Z2888,Z6136,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4419 u93 93) u127 127),(R (R (R Z7593 u28 28) u92 92) u108 108),(R u7 Z302 7)⟩,⟨(R u7 Z1145 7),(R (R Z5053 u14 14) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2077 u102 102),Z5639,(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u126 Z3195 126),Z6420,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z478,(R Z4727 u127 127),(R Z7787 u108 108),Z478⟩,⟨Z1331,Z5307,Z1331,Z1331⟩,⟨(R (R Z2425 u45 45) u48 48),(R (R Z5739 u38 38) u102 102),(R (R Z2425 u45 45) u48 48),(R (R Z2425 u45 45) u48 48)⟩,⟨Z3427,(R Z6586 u108 108),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z723 7),Z4845,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u80 Z1652 80),Z5431,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u116 Z2697 116),(R Z5862 u127 127),(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3663,Z6849,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4062 u14 14),(R (R Z7249 u28 28) u92 92),(R u65 Z66 65)⟩,⟨(R (R u84 Z1017 84) u92 92),(R (R Z4975 u14 14) u93 93),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R Z1866 u108 108),(R (R Z5562 u45 45) u93 93),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u57 Z2941 57),Z6208,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4500,(R (R (R Z7648 u28 28) u92 92) u108 108),(R u71 Z322 71)⟩,⟨Z1186,Z5219,Z1186,Z1186⟩,⟨(R u46 (R u42 Z2141 42) 46),(R (R Z5660 u38 38) u102 102),(R u46 (R u42 Z2141 42) 46),(R u46 (R u42 Z2141 42) 46)⟩,⟨(R u126 Z3302 126),Z6466,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z515,Z4769,Z515,Z515⟩,⟨Z1386,(R (R Z5339 u93 93) u127 127),Z1386,Z1386⟩,⟨(R u57 Z2509 57),(R Z5796 u48 48),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3503,Z6636,Z3503,Z3503⟩⟩,⟨⟨Z811,Z4872,Z811,Z811⟩,⟨(R u65 Z1704 65),(R (R Z5455 u38 38) u102 102),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2741 u54 54) u61 61),Z5976,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3775,Z6920,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4244,(R Z7339 u108 108),(R Z162 u20 20)⟩,⟨Z1076,(R (R Z5001 u14 14) u127 127),Z1076,Z1076⟩,⟨(R u7 Z1981 7),(R (R Z5583 u93 93) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2962 121),Z6272,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4594 u48 48),(R Z7723 u108 108),(R u71 Z363 71)⟩,⟨(R u84 Z1219 84),Z5243,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2230,(R Z5691 u48 48),Z2230,Z2230⟩,⟨Z3328,Z6506,Z3328,Z3328⟩⟩,⟨⟨Z555,(R Z4799 u93 93),Z555,Z555⟩,⟨(R u126 Z1542 126),(R (R Z5364 u38 38) u102 102),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z5820 u45 45) u48 48),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3564,(R Z6692 u108 108),Z3564,Z3564⟩⟩,⟨⟨Z873,(R Z4893 u127 127),Z873,Z873⟩,⟨Z1765,(R Z5484 u45 45),Z1765,Z1765⟩,⟨(R u126 Z2800 126),(R Z6014 u108 108),(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z3826,Z6986,Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3875,(R (R Z7043 u28 28) u92 92),(R u65 Z20 65)⟩,⟨Z908,(R Z4943 u14 14),Z908,Z908⟩,⟨Z1813,(R (R Z5513 u45 45) u93 93),Z1813,Z1813⟩,⟨Z2854,Z6092,Z2854,Z2854⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4366 u127 127),Z7539,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1124,(R (R Z5032 u14 14) u45 45),Z1124,Z1124⟩,⟨Z2024,Z5623,Z2024,Z2024⟩,⟨(R u121 Z3058 121),(R Z6386 u108 108),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4654 u48 48),(R (R Z7760 u28 28) u92 92),(R u65 Z427 65)⟩,⟨(R u121 Z1271 121),(R (R Z5291 u45 45) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2332,(R (R (R Z5727 u38 38) u45 45) u102 102),Z2332,Z2332⟩,⟨Z3384,(R (R (R Z6554 u28 28) u92 92) u108 108),Z3384,Z3384⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),Z4829,(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),(R Z5418 u93 93),(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨(R u116 Z2642 116),(R Z5847 u48 48),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3617,(R (R Z6829 u28 28) u92 92),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4027,(R (R Z7132 u28 28) u92 92),(R u1 Z37 1)⟩,⟨Z961,(R Z4961 u14 14),Z961,Z961⟩,⟨(R Z1839 u52 52),(R (R (R (R Z5535 u38 38) u48 48) u93 93) u102 102),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u116 Z2905 116),Z6160,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4440 u45 45),(R Z7601 u108 108),(R u7 Z306 7)⟩,⟨(R u71 Z1158 71),Z5196,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2081,Z5643,Z2081,Z2081⟩,⟨(R u126 Z3201 126),Z6432,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z488 u106 106),(R Z4736 u14 14),(R Z7814 u108 108),(R Z488 u106 106)⟩,⟨Z1339,Z5314,Z1339,Z1339⟩,⟨Z2429,(R (R Z5743 u38 38) u102 102),Z2429,Z2429⟩,⟨Z3441,Z6598,Z3441,Z3441⟩⟩,⟨⟨(R u80 Z798 80),(R (R Z4850 u38 38) u102 102),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R u1 Z1666 1),(R Z5436 u48 48),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 (R u84 Z2702 84) 116),Z5866,(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,⟨Z3690,Z6856,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4069 u14 14),(R (R (R Z7253 u28 28) u92 92) u108 108),(R u65 Z70 65)⟩,⟨Z1038,(R Z4982 u14 14),Z1038,Z1038⟩,⟨(R (R Z1895 u38 38) u45 45),(R (R Z5568 u48 48) u93 93),(R (R Z1895 u38 38) u45 45),(R (R Z1895 u38 38) u45 45)⟩,⟨(R u121 Z2949 121),Z6222,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4524 u38 38) u45 45) u102 102),(R Z7663 u108 108),(R u71 Z329 71)⟩,⟨Z1202,(R (R (R Z5224 u38 38) u93 93) u102 102),Z1202,Z1202⟩,⟨(R u42 Z2151 42),Z5674,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u126 Z3306 126),Z6476,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z522,Z4778,Z522,Z522⟩,⟨(R Z1391 u92 92),(R Z5344 u45 45),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u57 Z2524 57),Z5802,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3519,Z6644,Z3519,Z3519⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4876 u45 45) u48 48),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1715,(R (R Z5459 u38 38) u102 102),Z1715,Z1715⟩,⟨Z2748,Z5986,Z2748,Z2748⟩,⟨Z3782,(R Z6928 u108 108),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4272 u38 38) u102 102),Z7362,(R Z166 u20 20)⟩,⟨Z1088,(R (R (R Z5006 u14 14) u38 38) u102 102),Z1088,Z1088⟩,⟨(R u7 Z1990 7),Z5589,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6284,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z367 71),Z4607,(R (R Z7736 u28 28) u92 92),(R u71 Z367 71)⟩,⟨Z1223,Z5249,Z1223,Z1223⟩,⟨(R Z2237 u108 108),Z5699,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3337,Z6516,Z3337,Z3337⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),Z4807,(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨(R Z1547 u93 93),(R (R Z5369 u38 38) u102 102),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z5827 u45 45) u127 127),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3572,Z6708,Z3572,Z3572⟩⟩,⟨⟨(R Z885 u20 20),(R Z4897 u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1779,(R Z5490 u48 48),Z1779,Z1779⟩,⟨(R u126 Z2813 126),Z6028,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3830,(R (R Z6996 u28 28) u92 92),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3883,Z7084,(R u65 Z25 65)⟩,⟨Z932,(R Z4947 u14 14),Z932,Z932⟩,⟨Z1817,(R Z5517 u93 93),Z1817,Z1817⟩,⟨Z2864,Z6114,Z2864,Z2864⟩⟩,⟨⟨(R Z270 u38 38),(R Z4386 u93 93),(R (R Z7568 u28 28) u92 92),(R Z270 u38 38)⟩,⟨Z1128,(R (R Z5039 u14 14) u48 48),Z1128,Z1128⟩,⟨(R (R Z2054 u38 38) u48 48),(R Z5629 u45 45),(R (R Z2054 u38 38) u48 48),(R (R Z2054 u38 38) u48 48)⟩,⟨Z3071,Z6402,Z3071,Z3071⟩⟩,⟨⟨Z436,(R (R Z4672 u48 48) u127 127),(R (R Z7767 u28 28) u92 92),Z436⟩,⟨Z1288,(R (R Z5297 u48 48) u127 127),Z1288,Z1288⟩,⟨(R Z2342 u110 110),(R (R (R (R Z5731 u38 38) u45 45) u102 102) u127 127),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3390,(R (R Z6566 u28 28) u92 92),Z3390,Z3390⟩⟩,⟨⟨(R u80 Z689 80),Z4833,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5423 u45 45) u93 93),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2649 116),(R (R Z5852 u48 48) u127 127),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3644,(R (R Z6839 u28 28) u92 92),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4036,Z7144,(R u1 Z41 1)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R Z4965 u14 14) u127 127),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1848,(R (R (R Z5539 u38 38) u93 93) u102 102),Z1848,Z1848⟩,⟨Z2914,Z6184,Z2914,Z2914⟩⟩,⟨⟨(R u7 Z311 7),(R (R Z4470 u38 38) u102 102),(R Z7608 u108 108),(R u7 Z311 7)⟩,⟨(R u71 Z1167 71),(R Z5207 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2121 121),(R Z5651 u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3208 126),Z6440,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z492 u106 106),(R Z4742 u14 14),(R Z492 u106 106),(R Z492 u106 106)⟩,⟨Z1358,Z5321,Z1358,Z1358⟩,⟨(R (R Z2451 u79 79) u127 127),(R (R Z5747 u38 38) u102 102),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3447,Z6610,Z3447,Z3447⟩⟩,⟨⟨(R u80 Z802 80),(R (R Z4854 u38 38) u102 102),(R u80 Z802 80),(R u80 Z802 80)⟩,⟨(R u65 Z1689 65),Z5440,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 (R u84 Z2710 84) 116),(R Z5871 u127 127),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,⟨Z3708,(R Z6874 u108 108),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4111 u14 14),Z7262,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1053,(R Z4987 u14 14),Z1053,Z1053⟩,⟨Z1911,(R Z5573 u93 93),Z1911,Z1911⟩,⟨(R u121 Z2954 121),Z6244,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4528 u38 38) u48 48) u102 102),(R (R Z7690 u28 28) u92 92),(R u7 Z335 7)⟩,⟨Z1206,(R Z5230 u93 93),Z1206,Z1206⟩,⟨Z2194,(R Z5679 u127 127),Z2194,Z2194⟩,⟨Z3319,Z6490,Z3319,Z3319⟩⟩,⟨⟨(R Z540 u79 79),(R Z4783 u127 127),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1461,Z5348,Z1461,Z1461⟩,⟨(R u121 Z2542 121),Z5809,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3528,(R Z6660 u108 108),Z3528,Z3528⟩⟩,⟨⟨(R u65 Z845 65),(R Z4885 u48 48),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1741,(R Z5473 u45 45),Z1741,Z1741⟩,⟨Z2757,Z5994,Z2757,Z2757⟩,⟨Z3787,Z6965,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4314 u93 93),(R (R Z7502 u28 28) u92 92),(R u84 Z183 84)⟩,⟨Z1103,(R (R (R Z5010 u14 14) u38 38) u102 102),Z1103,Z1103⟩,⟨(R u7 Z1996 7),(R (R (R Z5600 u38 38) u45 45) u102 102),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3020 57),Z6354,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z387,(R Z4630 u45 45),(R (R Z7743 u28 28) u92 92),Z387⟩,⟨(R u84 Z1227 84),(R Z5257 u127 127),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2241,(R Z5704 u127 127),Z2241,Z2241⟩,⟨Z3352,Z6524,Z3352,Z3352⟩⟩,⟨⟨(R u80 Z577 80),Z4811,(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1559,(R Z5383 u48 48),Z1559,Z1559⟩,⟨(R u116 Z2602 116),(R Z5832 u45 45),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3591,(R (R Z6738 u28 28) u92 92),Z3591,Z3591⟩⟩,⟨⟨(R u84 Z891 84),(R Z4902 u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1789,(R Z5498 u127 127),Z1789,Z1789⟩,⟨Z2826,Z6052,Z2826,Z2826⟩,⟨Z3839,Z7003,Z3839,Z3839⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39991 ok39991)
