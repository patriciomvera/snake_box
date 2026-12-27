import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s38886 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195205) (lf 104464745218086) (lf 57349)) (node (lf 29140078338053) (lf 9150548914451132366872) (lf 29140078338053) (lf 29140078338053)) (node (lf 13490495621) (lf 119859250413626) (lf 13490495621) (lf 13490495621)) (node (lf 15906676933) (lf 1130517865746268182) (lf 15906676933) (lf 15906676933))) (node (node (lf 9740205143287027277830) (lf 3187075) (lf 122059750096976) (lf 9740205143287027277830)) (node (lf 129205167022243) (lf 1026915279752036396) (lf 129205167022243) (lf 129205167022243)) (node (lf 114362766885004) (lf 1008916274136907848) (lf 114362766885004) (lf 114362766885004)) (node (lf 131407411994831) (lf 1130525564072607792) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1712273) (lf 1116998270033264704) (lf 1712273) (lf 1712273)) (node (lf 132503030833297) (lf 1026919677798547508) (lf 132503030833297) (lf 132503030833297)) (node (lf 5704818709) (lf 9150593984532266614870) (lf 5704818709) (lf 5704818709)) (node (lf 2039929) (lf 104462731952136) (lf 2039929) (lf 2039929))) (node (node (lf 10268893321) (lf 8412490000317058220056) (lf 10268893321) (lf 10268893321)) (node (lf 12685107381) (lf 12214501430) (lf 12685107381) (lf 12685107381)) (node (lf 52232909840411) (lf 1130484879457419272) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195157) (lf 107762072190996) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1335429) (lf 3211601) (lf 7969786166841337839658) (lf 1335429)) (node (lf 12148056197) (lf 8855473066865280729112) (lf 12148056197) (lf 12148056197)) (node (lf 48933166964805) (lf 131953878499386) (lf 48933166964805) (lf 48933166964805)) (node (lf 16711999689) (lf 1130525562596212762) (lf 16711999689) (lf 16711999689))) (node (node (lf 1206973497100812292) (lf 10200743947) (lf 936856480001867844) (lf 1206973497100812292)) (node (lf 95119232770189) (lf 9150566939844758159404) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966989007) (lf 9150593976835685220424) (lf 14966989007) (lf 14966989007)) (node (lf 141303419363537) (lf 16846274670) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 7748434236364146507923) (lf 128652189450324) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550856883) (lf 8486511179185817124916) (lf 12550856883) (lf 12550856883)) (node (lf 999917878962176150) (lf 9150593986731289870426) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 2105533) (lf 909801896486158344) (lf 2105533) (lf 2105533))) (node (node (lf 14698373275) (lf 8412535036313332006936) (lf 14698373275) (lf 14698373275)) (node (lf 96111964126363120197550110) (lf 8412724203990356328502) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123710025195727) (lf 137997836664840) (lf 123710025195727) (lf 123710025195727)) (node (lf 3326235) (lf 8191120063133374562326) (lf 3326235) (lf 3326235)))) (node (node (node (lf 2483101701) (lf 3424613) (lf 111062486171696) (lf 2483101701)) (node (lf 11745419427) (lf 7379517379178834346028) (lf 11745419427) (lf 11745419427)) (node (lf 119311039013001) (lf 1116998268757901376) (lf 119311039013001) (lf 119311039013001)) (node (lf 1630363545428901930) (lf 1130500274633703462) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 647185) (lf 98961684070411) (lf 647185) (lf 647185)) (node (lf 7449468967) (lf 819754093865517108) (lf 7449468967) (lf 7449468967)) (node (lf 16174948559) (lf 1117010363385823316) (lf 16174948559) (lf 16174948559)) (node (lf 2056437) (lf 134705073340486) (lf 2056437) (lf 2056437))) (node (node (lf 12147957909) (lf 1008926172358901850) (lf 12147957909) (lf 12147957909)) (node (lf 1098977826827436180) (lf 8264979114614571089974) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 53332287332425) (lf 8486529217773582450784) (lf 53332287332425) (lf 53332287332425)) (node (lf 3227907) (lf 7453232280287582666764) (lf 3227907) (lf 3227907))) (node (node (lf 6375596059) (lf 7896071238244798824472) (lf 6375596059) (lf 6375596059)) (node (lf 175926223028272) (lf 7379562422871689527354) (lf 175926223028272) (lf 175926223028272)) (node (lf 17248821471) (lf 16442818572) (lf 17248821471) (lf 17248821471)) (node (lf 3375405) (lf 7453232287984164061210) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13221666949) (lf 3441009) (lf 13153910852) (lf 13221666949)) (node (lf 58827026571307) (lf 8855274919476792344620) (lf 58827026571307) (lf 58827026571307)) (node (lf 15772377291) (lf 8634085138372831739968) (lf 15772377291) (lf 15772377291)) (node (lf 16175177957) (lf 1130511270018580522) (lf 16175177957) (lf 16175177957))) (node (node (lf 1695919) (lf 1116992772475125814) (lf 1695919) (lf 1695919)) (node (lf 62126769446929) (lf 7896071253637961613364) (lf 62126769446929) (lf 62126769446929)) (node (lf 5839151123) (lf 1117018059967332436) (lf 5839151123) (lf 5839151123)) (node (lf 2007269) (lf 7969624018563054534664) (lf 2007269) (lf 2007269))) (node (node (lf 963853893275631750) (lf 15436144742) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1107989974220062870) (lf 7896107283534492270646) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 119311441666201) (lf 8855491123045232099428) (lf 119311441666201) (lf 119311441666201)) (node (lf 3260681) (lf 7453340366678639755276) (lf 3260681) (lf 3260681))) (node (node (lf 3422855203) (lf 109961363914776) (lf 3422855203) (lf 3422855203)) (node (lf 15235326147) (lf 1026922976333430842) (lf 15235326147) (lf 15235326147)) (node (lf 15369789635) (lf 1130507970007253012) (lf 15369789635) (lf 15369789635)) (node (lf 3522871) (lf 96768029491236) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 548869) (lf 3211591) (lf 114360350015526) (lf 548869)) (node (lf 10773132750418740527108) (lf 9150566928849641881624) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 56630151028807) (lf 9150593969139103825978) (lf 56630151028807) (lf 56630151028807)) (node (lf 61029808136231) (lf 1130493676758532122) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 13490135177) (lf 100064618266635) (lf 130856782774366) (lf 13490135177)) (node (lf 8633913990596238000266) (lf 11543412780) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1695823) (lf 13422461000) (lf 1695823) (lf 1695823)) (node (lf 8855513644349823500462) (lf 16443277380) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1812111379) (lf 1008916276754251848) (lf 1812111379) (lf 1812111379)) (node (lf 8855301943827497320592) (lf 1116991671688134708) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 52232775720983) (lf 8855464093750886432854) (lf 52232775720983) (lf 52232775720983)) (node (lf 25233924184) (lf 114358336749576) (lf 25233924184) (lf 25233924184))) (node (node (lf 14563877013) (lf 94568200896536) (lf 14563877013) (lf 14563877013)) (node (lf 12953559213) (lf 8486466144289054965814) (lf 12953559213) (lf 12953559213)) (node (lf 1126021967331868826) (lf 1130493675550572552) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3211543) (lf 118757188632596) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1335431) (lf 3195219) (lf 111062083518506) (lf 1335431)) (node (lf 125906229502117) (lf 128653061865496) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933166964745) (lf 8043681241621995257920) (lf 48933166964745) (lf 48933166964745)) (node (lf 1974501) (lf 1130500274499485732) (lf 1974501) (lf 1974501))) (node (node (lf 9731940485) (lf 837764092583575563) (lf 8191291225207982391364) (lf 9731940485)) (node (lf 8707709976289488486540) (lf 8855446056262632734764) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16040845519) (lf 125357748158536) (lf 16040845519) (lf 16040845519)) (node (lf 132507057660081) (lf 1130525565012131902) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 29138736029701) (lf 136348770959444) (lf 29138736029701) (lf 29138736029701)) (node (lf 12550824083) (lf 8486529193584326639668) (lf 12550824083) (lf 12550824083)) (node (lf 1108007568553951382) (lf 9150612001129799385178) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1153058959936815292) (lf 1071931485487415304) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 1269901) (lf 100065759117336) (lf 1269901) (lf 1269901)) (node (lf 106115691405487) (lf 9150593966940080570422) (lf 106115691405487) (lf 106115691405487)) (node (lf 123160269373654) (lf 1130517864806744072) (lf 123160269373654) (lf 123160269373654)) (node (lf 3309861) (lf 107762206408726) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630618117) (lf 3359079) (lf 7453340386469849055280) (lf 4630618117)) (node (lf 127005875298467) (lf 8264961094718503436332) (lf 127005875298467) (lf 127005875298467)) (node (lf 1663051) (lf 8486466149786613104704) (lf 1663051) (lf 1663051)) (node (lf 131407411962027) (lf 1130511269750145062) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 385055) (lf 12080021515) (lf 385055) (lf 385055)) (node (lf 12819243183) (lf 8412535051706494795828) (lf 12819243183) (lf 12819243183)) (node (lf 14027399313) (lf 1080983764853276756) (lf 14027399313) (lf 14027399313)) (node (lf 2056439) (lf 1130522267282505802) (lf 2056439) (lf 2056439))) (node (node (lf 1237015) (lf 1035947770391609434) (lf 1237015) (lf 1237015)) (node (lf 30239992635415) (lf 8855274924974350483510) (lf 30239992635415) (lf 30239992635415)) (node (lf 48933972287513) (lf 8634112177562782056544) (lf 48933972287513) (lf 48933972287513)) (node (lf 3293443) (lf 7969759128750899150860) (lf 3293443) (lf 3293443))) (node (node (lf 1253521) (lf 8486367048604578218008) (lf 1253521) (lf 1253521)) (node (lf 141300197744817) (lf 8412580091001303466042) (lf 141300197744817) (lf 141300197744817)) (node (lf 17248821457) (lf 137998105100300) (lf 17248821457) (lf 17248821457)) (node (lf 3522861) (lf 111061009776666) (lf 3522861) (lf 3522861)))) (node (node (node (lf 73735) (lf 3359091) (lf 122058944790596) (lf 73735)) (node (lf 90068884478223274941366282) (lf 8265006130714777223212) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8634058124478159274122) (lf 8486529200181396406336) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15906676909) (lf 1130522265135022122) (lf 15906676909) (lf 15906676909))) (node (node (lf 3288473613) (lf 981886982408585274) (lf 3288473613) (lf 3288473613)) (node (lf 91882494649641645491191824) (lf 9150449850652492824628) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14698602707) (lf 1117019159478976596) (lf 14698602707) (lf 14698602707)) (node (lf 8121147479) (lf 7453160220494521352200) (lf 8121147479) (lf 8121147479))) (node (node (lf 1253401) (lf 15704342539) (lf 1253401) (lf 1253401)) (node (lf 32439015923739) (lf 8633977046484216512566) (lf 32439015923739) (lf 32439015923739)) (node (lf 1117015867454570696) (lf 131956697071716) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3195149) (lf 8781532961585907662860) (lf 3195149) (lf 3195149))) (node (node (lf 3422904355) (lf 1026904284635758616) (lf 3422904355) (lf 3422904355)) (node (lf 1613893) (lf 1116994970223018042) (lf 1613893) (lf 1613893)) (node (lf 15504007331) (lf 1130534358286712852) (lf 15504007331) (lf 15504007331)) (node (lf 3473723) (lf 107763145932836) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 548875) (lf 3342663) (lf 7453367402570055188518) (lf 548875)) (node (lf 12148056227) (lf 8855446045267516456984) (lf 12148056227) (lf 12148056227)) (node (lf 56630687948871) (lf 8855464078357723643962) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040911075) (lf 16442933274) (lf 16040911075) (lf 16040911075))) (node (node (lf 352267) (lf 837753097467133963) (lf 909831583300108350) (lf 352267)) (node (lf 26941055131661) (lf 8634040091381441675308) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449747535) (lf 9150548940839411433544) (lf 7449747535) (lf 7449747535)) (node (lf 1974385) (lf 16845979722) (lf 1974385) (lf 1974385))) (node (node (lf 10134659219) (lf 117657073008724) (lf 10134659219) (lf 10134659219)) (node (lf 3557187619) (lf 8855401024664405458996) (lf 3557187619) (lf 3557187619)) (node (lf 52232641372183) (lf 126458199326806) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056427) (lf 7231979435594699227144) (lf 2056427) (lf 2056427))) (node (node (lf 1269787) (lf 7896017195049270280216) (lf 1269787) (lf 1269787)) (node (lf 1548461) (lf 117659958689846) (lf 1548461) (lf 1548461)) (node (lf 745557) (lf 1103478674856214536) (lf 745557) (lf 745557)) (node (lf 3326231) (lf 7969930269934786052116) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1597579) (lf 3359063) (lf 130853293113386) (lf 1597579)) (node (lf 1368103) (lf 6715425585324827770924) (lf 1368103) (lf 1368103)) (node (lf 48933703852041) (lf 109964048269376) (lf 48933703852041) (lf 48933703852041)) (node (lf 2040049) (lf 134701180829732) (lf 2040049) (lf 2040049))) (node (node (lf 11610988677) (lf 1053936877918584843) (lf 999917870841004102) (lf 11610988677)) (node (lf 3288719403) (lf 8855464070661142249516) (lf 3288719403) (lf 3288719403)) (node (lf 62128917192777) (lf 131954818023496) (lf 62128917192777) (lf 62128917192777)) (node (lf 141303419117745) (lf 138001863196740) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10182836929063844724740) (lf 1008923973335646294) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 169328347856932) (lf 126455917625396) (lf 169328347856932) (lf 169328347856932)) (node (lf 66526426882133) (lf 9150621008329054142554) (lf 66526426882133) (lf 66526426882133)) (node (lf 17248952545) (lf 81373255860236) (lf 17248952545) (lf 17248952545))) (node (node (lf 12684845197) (lf 8264979098121896673304) (lf 12684845197) (lf 12684845197)) (node (lf 105565935583414) (lf 8855464076158700388406) (lf 105565935583414) (lf 105565935583414)) (node (lf 1843297) (lf 1130525561388253192) (lf 1843297) (lf 1843297)) (node (lf 3260711) (lf 118757322850326) (lf 3260711) (lf 3260711)))) (node (node (node (lf 9463472261) (lf 3391851) (lf 8781623053369664536624) (lf 9463472261)) (node (lf 1368229) (lf 8855256905078282829868) (lf 1368229) (lf 1368229)) (node (lf 12175328513094792527882) (lf 117660629778496) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 9224444023324234498218) (lf 1130517866820010022) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 1187979) (lf 100061195714571) (lf 1187979) (lf 1187979)) (node (lf 16040452267) (lf 837768492375031860) (lf 16040452267) (lf 16040452267)) (node (lf 123709085524113) (lf 1035951066443415636) (lf 123709085524113) (lf 123709085524113)) (node (lf 2056419) (lf 1130522267685158992) (lf 2056419) (lf 2056419))) (node (node (lf 84022336846697872777953286) (lf 14630871130) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11437512780695877238806) (lf 7896071254737473241142) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 66526963769369) (lf 128657893703776) (lf 66526963769369) (lf 66526963769369)) (node (lf 3449251) (lf 7674638245168773726220) (lf 3449251) (lf 3449251))) (node (node (lf 1843345) (lf 105563317338136) (lf 1843345) (lf 1843345)) (node (lf 1153027620231151792) (lf 105565599039546) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7181475939) (lf 1130525561656688652) (lf 7181475939) (lf 7181475939)) (node (lf 3309873) (lf 8191210137324945391642) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1122439) (lf 3252619) (lf 14496235590) (lf 1122439)) (node (lf 102816082665643) (lf 7896107278036934131756) (lf 102816082665643) (lf 102816082665643)) (node (lf 15906463941) (lf 125357211287616) (lf 15906463941) (lf 15906463941)) (node (lf 62129856929871) (lf 16845766704) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 5436219409) (lf 1116994971498381370) (lf 5436219409) (lf 5436219409)) (node (lf 106114751783085) (lf 8265042163909842763828) (lf 106114751783085) (lf 106114751783085)) (node (lf 14698569875) (lf 15704342612) (lf 14698569875) (lf 14698569875)) (node (lf 7986667575) (lf 90169080578056) (lf 7986667575) (lf 7986667575))) (node (node (lf 48929945329673) (lf 16644137080) (lf 48929945329673) (lf 48929945329673)) (node (lf 105015911276699) (lf 963870381587464246) (lf 105015911276699) (lf 105015911276699)) (node (lf 9150593986187843141784) (lf 9150666050922397696102) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 3326221) (lf 82473304375316) (lf 3326221) (lf 3326221))) (node (node (lf 11476983971) (lf 1116976278525345816) (lf 11476983971) (lf 11476983971)) (node (lf 55531042054213) (lf 8634040099078023069754) (lf 55531042054213) (lf 55531042054213)) (node (lf 1876069) (lf 1130496975025029142) (lf 1876069) (lf 1876069)) (node (lf 3350935) (lf 118758262374436) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260747) (lf 7969930279830390702118) (lf 77978150488493595035746308)) (node (lf 125906229436579) (lf 8634103130781108699160) (lf 125906229436579) (lf 125906229436579)) (node (lf 98531217821735768226848774) (lf 8855473085556978401338) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15504023753) (lf 137999044624410) (lf 15504023753) (lf 15504023753))) (node (node (lf 1400971) (lf 1026904284635267083) (lf 7969903271426765963326) (lf 1400971)) (node (lf 1351106279510458380) (lf 8265123224305089069100) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 6375989319) (lf 9150566955237920948296) (lf 6375989319) (lf 6375989319)) (node (lf 202317723467824) (lf 16846094424) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 10403111059) (lf 125351037141003) (lf 10403111059) (lf 10403111059)) (node (lf 12282405043) (lf 8634058110177997701172) (lf 12282405043) (lf 12282405043)) (node (lf 119311441748119) (lf 136353804124246) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056429) (lf 882780298453483528) (lf 2056429) (lf 2056429))) (node (node (lf 10404369013426501148682) (lf 98966247473176) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 35738356244511) (lf 8634058111277509328950) (lf 35738356244511) (lf 35738356244511)) (node (lf 53332690001951) (lf 1103486371437723656) (lf 53332690001951) (lf 53332690001951)) (node (lf 3195163) (lf 7010456384819777716246) (lf 3195163) (lf 3195163)))) (node (node (node (lf 7158066364012550996100) (lf 3318163) (lf 8191327239711350259754) (lf 7158066364012550996100)) (node (lf 10847144907794593103878) (lf 8855247897879028072492) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14564270277) (lf 1026926274868314176) (lf 14564270277) (lf 14564270277)) (node (lf 1925227) (lf 1103500666968145956) (lf 1925227) (lf 1925227))) (node (node (lf 139275) (lf 11543085063) (lf 8781650096957661364312) (lf 139275)) (node (lf 3154468903) (lf 128654404042796) (lf 3154468903) (lf 3154468903)) (node (lf 12396716473473078771728) (lf 1026938369496236116) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 811059) (lf 1130534361507938372) (lf 811059) (lf 811059))) (node (node (lf 10268876947) (lf 1080981567373705302) (lf 10268876947) (lf 10268876947)) (node (lf 99517816152213) (lf 136351522422836) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332287348761) (lf 128657491050586) (lf 53332287348761) (lf 53332287348761)) (node (lf 3162371) (lf 7010501415318493364236) (lf 3162371) (lf 3162371))) (node (node (lf 12684796045) (lf 8855274908481676066840) (lf 12684796045) (lf 12684796045)) (node (lf 1581121) (lf 8855491097756464660534) (lf 1581121) (lf 1581121)) (node (lf 123710025179345) (lf 1130493675819008012) (lf 123710025179345) (lf 123710025179345)) (node (lf 3195179) (lf 7969849206241004863510) (lf 3195179) (lf 3195179)))) (node (node (node (lf 10000375941) (lf 3285391) (lf 114361960628286) (lf 10000375941)) (node (lf 1351817) (lf 7896044227642150830124) (lf 1351817) (lf 1351817)) (node (lf 14698537163) (lf 9150566950839874437184) (lf 14698537163) (lf 14698537163)) (node (lf 16175177963) (lf 1130500274902138922) (lf 16175177963) (lf 16175177963))) (node (node (lf 1433739) (lf 1008906381418037302) (lf 1433739) (lf 1433739)) (node (lf 8781505959783715651750) (lf 8486340042399976734772) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6107603027) (lf 15033172052) (lf 6107603027) (lf 6107603027)) (node (lf 1859763) (lf 1130534362850115672) (lf 1859763) (lf 1859763))) (node (node (lf 100615582834835) (lf 15033491552) (lf 100615582834835) (lf 100615582834835)) (node (lf 855784546461073558) (lf 8633941017687197483062) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 123709622509769) (lf 8634112179761805312100) (lf 123709622509769) (lf 123709622509769)) (node (lf 3383707) (lf 111060070252556) (lf 3383707) (lf 3383707))) (node (node (lf 123158188458128) (lf 8265042148516679974936) (lf 123158188458128) (lf 123158188458128)) (node (lf 5570601027) (lf 109963645616186) (lf 5570601027) (lf 5570601027)) (node (lf 6913024035) (lf 1130496974890811412) (lf 6913024035) (lf 6913024035)) (node (lf 3473717) (lf 8781397866791225835556) (lf 3473717) (lf 3473717)))) (node (node (node (lf 9739988966106397196292) (lf 3449251) (lf 118760812511306) (lf 9739988966106397196292)) (node (lf 129205167038635) (lf 109962706092076) (lf 129205167038635) (lf 129205167038635)) (node (lf 14027366541) (lf 131954281152576) (lf 14027366541) (lf 14027366541)) (node (lf 110620845065368920025317422) (lf 1130514568956166192) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14026940557) (lf 963875879145439239) (lf 14026940557) (lf 14026940557)) (node (lf 11879686289) (lf 109963242962996) (lf 11879686289) (lf 11879686289)) (node (lf 46734814781461) (lf 8634058128869695373398) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577781975) (lf 8781397851398063046664) (lf 16577781975) (lf 16577781975))) (node (node (lf 1261056275853246472) (lf 7379472332187444281368) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 9224227824150620029082) (lf 1035927976699134006) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6376087579) (lf 136355146301546) (lf 6376087579) (lf 6376087579)) (node (lf 3260687) (lf 7453232284685629177876) (lf 3260687) (lf 3260687))) (node (node (lf 1351717) (lf 8412679151501408124952) (lf 1351717) (lf 1351717)) (node (lf 97926681115941660810297348) (lf 8412697184591615311930) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1603336999258325028) (lf 1130507970141470742) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3473729) (lf 93469628776486) (lf 3473729) (lf 3473729)))))) (node (node (node (node (node (lf 90117) (lf 3227973) (lf 107763280150566) (lf 90117)) (node (lf 55528894341157) (lf 117657945423896) (lf 55528894341157) (lf 55528894341157)) (node (lf 15369543813) (lf 8412724206189379584058) (lf 15369543813) (lf 15369543813)) (node (lf 15369543845) (lf 1130522263792844822) (lf 15369543845) (lf 15369543845))) (node (node (lf 10268778629) (lf 3219847) (lf 130855843250256) (lf 10268778629)) (node (lf 6862972516324592599178) (lf 1053936877918912556) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 129756332376204) (lf 1026930672914825288) (lf 129756332376204) (lf 129756332376204)) (node (lf 131407411994799) (lf 1130534360165761072) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 14027202705) (lf 12886007872) (lf 14027202705) (lf 14027202705)) (node (lf 12953460881) (lf 1035926877187506228) (lf 12953460881) (lf 12953460881)) (node (lf 12544182333624451366932) (lf 123159664394326) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 206716307161176) (lf 107761266884616) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 14563877015) (lf 8486276976612030644248) (lf 14563877015) (lf 14563877015)) (node (lf 12685107373) (lf 8043744286519220420662) (lf 12685107373) (lf 12685107373)) (node (lf 122610245001371) (lf 1130485978969063432) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227925) (lf 9932685332) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1597573) (lf 3244369) (lf 104465013653546) (lf 1597573)) (node (lf 15369412773) (lf 9150620972045170425880) (lf 15369412773) (lf 15369412773)) (node (lf 40136939708425) (lf 136351925076026) (lf 40136939708425) (lf 40136939708425)) (node (lf 2040039) (lf 1130534358689366042) (lf 2040039) (lf 2040039))) (node (node (lf 9887652990688889487364) (lf 10201686040) (lf 972885277557702724) (lf 9887652990688889487364)) (node (lf 6936768500368374268044) (lf 119858310889516) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16040730831) (lf 123158724870216) (lf 16040730831) (lf 16040730831)) (node (lf 132507191877809) (lf 138001460543550) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1220629) (lf 131950455947348) (lf 1220629) (lf 1220629)) (node (lf 12282388643) (lf 8855446060660679245876) (lf 12282388643) (lf 12282388643)) (node (lf 9076798002144061571222) (lf 123159932829786) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2007277) (lf 936823494653034504) (lf 2007277) (lf 2007277))) (node (node (lf 120409073868947) (lf 8633895965198249279512) (lf 120409073868947) (lf 120409073868947)) (node (lf 11732417495893667069982) (lf 8486511180285328752694) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 123710025162959) (lf 1103492968507588616) (lf 123710025162959) (lf 123710025162959)) (node (lf 3178789) (lf 96767089967126) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630585349) (lf 3457381) (lf 114361021104176) (lf 4630585349)) (node (lf 12282290339) (lf 819749695819005996) (lf 12282290339) (lf 12282290339)) (node (lf 14027399305) (lf 12885590080) (lf 14027399305) (lf 14027399305)) (node (lf 1630361895557480490) (lf 16443031590) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 253963) (lf 963869285364187188) (lf 253963) (lf 253963)) (node (lf 7449600047) (lf 7896026217641687826484) (lf 7449600047) (lf 7449600047)) (node (lf 123709085573321) (lf 14362001492) (lf 123709085573321) (lf 123709085573321)) (node (lf 2007267) (lf 138003608223814) (lf 2007267) (lf 2007267))) (node (node (lf 99516071190661) (lf 1008926172627337306) (lf 99516071190661) (lf 99516071190661)) (node (lf 9002857884217955877012) (lf 8412553067204515938358) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 66526963769429) (lf 8634103170363527299168) (lf 66526963769429) (lf 66526963769429)) (node (lf 3252619) (lf 93467883945996) (lf 3252619) (lf 3252619))) (node (node (lf 4228112407) (lf 8043645190834743672856) (lf 4228112407) (lf 4228112407)) (node (lf 21475369008) (lf 864793388674187322) (lf 21475369008) (lf 21475369008)) (node (lf 141302345441489) (lf 16845471756) (lf 141302345441489) (lf 141302345441489)) (node (lf 3391789) (lf 7453277323980437848090) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13221798021) (lf 3457393) (lf 111063828348996) (lf 13221798021)) (node (lf 58827831877675) (lf 9150422824656682041388) (lf 58827831877675) (lf 58827831877675)) (node (lf 129206509461699) (lf 8855446067257749012544) (lf 129206509461699) (lf 129206509461699)) (node (lf 1974509) (lf 138000118366250) (lf 1974509) (lf 1974509))) (node (node (lf 927837190414745734) (lf 12214919222) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 11215908654132681342992) (lf 8043645206227906461748) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6107586627) (lf 15301640276) (lf 6107586627) (lf 6107586627)) (node (lf 2007221) (lf 81372987424776) (lf 2007221) (lf 2007221))) (node (node (lf 7896026202252887867526) (lf 15435874315) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076653868811560468630) (lf 8265042165009354391606) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136903762043033) (lf 9150639028225121796196) (lf 136903762043033) (lf 136903762043033)) (node (lf 3293449) (lf 7674701295563557027852) (lf 3293449) (lf 3293449))) (node (node (lf 2886000675) (lf 963853888913047576) (lf 2886000675) (lf 2886000675)) (node (lf 14161633475) (lf 1035930175722389562) (lf 14161633475) (lf 14161633475)) (node (lf 15369789603) (lf 137998641971220) (lf 15369789603) (lf 15369789603)) (node (lf 3359035) (lf 7010555471708161441828) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 548871) (lf 3227975) (lf 118758396592166) (lf 548871)) (node (lf 10773348927599370608674) (lf 119856968712216) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 56630687899719) (lf 123157785346106) (lf 56630687899719) (lf 56630687899719)) (node (lf 13208400242012121219142) (lf 1130494776270176282) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 7379382255801213173892) (lf 9060384779) (lf 882809985267433534) (lf 7379382255801213173892)) (node (lf 8633913991695749628042) (lf 8043744281021662281772) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5436465227) (lf 8265105225299742343240) (lf 5436465227) (lf 5436465227)) (node (lf 1080995317913600174) (lf 2007110) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 5570207763) (lf 13422878792) (lf 5570207763) (lf 5570207763)) (node (lf 1466419) (lf 12080283700) (lf 1466419) (lf 1466419)) (node (lf 48934106488855) (lf 125358687682646) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712130777) (lf 118756383326216) (lf 16712130777) (lf 16712130777))) (node (node (lf 119307280490633) (lf 6715425574329711493144) (lf 119307280490633) (lf 119307280490633)) (node (lf 1581245) (lf 8634040096878999814198) (lf 1581245) (lf 1581245)) (node (lf 1126021967331803290) (lf 1103473177297993736) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3227927) (lf 122055723565076) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1597575) (lf 3277139) (lf 114360618450986) (lf 1597575)) (node (lf 125905692565637) (lf 9150666008041444212760) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933703852101) (lf 8265042170506912530496) (lf 48933703852101) (lf 48933703852101)) (node (lf 2040037) (lf 16443015204) (lf 2040037) (lf 2040037))) (node (node (lf 11611021453) (lf 94563637493771) (lf 8191327254005001420868) (lf 11611021453)) (node (lf 8707709974640019669132) (lf 9150593961442522431532) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1071978771065200842) (lf 8855473093253559795784) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 17248952529) (lf 1103512763341062206) (lf 17248952529) (lf 17248952529))) (node (node (lf 46730922074117) (lf 1106004) (lf 46730922074117) (lf 46730922074117)) (node (lf 6863008549520194945170) (lf 8855464075059188760628) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1777753) (lf 125358956118106) (lf 1777753) (lf 1777753)) (node (lf 17249018097) (lf 7969930263337716285448) (lf 17249018097) (lf 17249018097))) (node (node (lf 1548443) (lf 7379535382582227583000) (lf 1548443) (lf 1548443)) (node (lf 106115691372719) (lf 123157516910646) (lf 106115691372719) (lf 106115691372719)) (node (lf 123160269373646) (lf 1103500665089097736) (lf 123160269373646) (lf 123160269373646)) (node (lf 3162407) (lf 10066903062) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2483200005) (lf 3408231) (lf 7674701315354766327856) (lf 2483200005)) (node (lf 8486322024707295297670) (lf 8412535047308448284716) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 58829979639883) (lf 8634040102376557953088) (lf 58829979639883) (lf 58829979639883)) (node (lf 131407411765419) (lf 137999849930790) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 647199) (lf 12080734260) (lf 647199) (lf 647199)) (node (lf 16040468655) (lf 8855256909476329340980) (lf 16040468655) (lf 16040468655)) (node (lf 16175079633) (lf 1117012562409111636) (lf 16175079633) (lf 16175079633)) (node (lf 2023651) (lf 1130525565817438282) (lf 2023651) (lf 2023651))) (node (node (lf 47830433718291) (lf 1117012563684425818) (lf 47830433718291) (lf 47830433718291)) (node (lf 34638307581975) (lf 102266795671606) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426865689) (lf 126458870415456) (lf 66526426865689) (lf 66526426865689)) (node (lf 3318163) (lf 96766418878476) (lf 3318163) (lf 3318163))) (node (node (lf 1581209) (lf 8633941001194523066392) (lf 1581209) (lf 1581209)) (node (lf 17248559295) (lf 8486367067296275890234) (lf 17248559295) (lf 17248559295)) (node (lf 1153045214564909264) (lf 1130514566540247052) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3178801) (lf 114359544709146) (lf 3178801) (lf 3178801)))) (node (node (node (lf 188423) (lf 3391859) (lf 130855037943876) (lf 188423)) (node (lf 90068884532267570048622602) (lf 8633941012189639344172) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14027415749) (lf 8634103152771341254720) (lf 14027415749) (lf 14027415749)) (node (lf 1941677) (lf 1130525563669954602) (lf 1941677) (lf 1941677))) (node (node (lf 5435957261) (lf 1008908580441292858) (lf 5435957261) (lf 5435957261)) (node (lf 11216124835161333678096) (lf 105565196386356) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14430134467) (lf 15435874388) (lf 14430134467) (lf 14430134467)) (node (lf 8121147447) (lf 7969669054559328321544) (lf 8121147447) (lf 8121147447))) (node (node (lf 13745439023113) (lf 16107044875) (lf 13745439023113) (lf 13745439023113)) (node (lf 1414164371814629418) (lf 8855337975369133785142) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1008925627905540248) (lf 136354743648356) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3244301) (lf 909804095509413900) (lf 3244301) (lf 3244301))) (node (node (lf 11476967587) (lf 1035911484024717336) (lf 11476967587) (lf 11476967587)) (node (lf 46734143692867) (lf 12482936890) (lf 46734143692867) (lf 46734143692867)) (node (lf 15772442819) (lf 1130488178931875862) (lf 15772442819) (lf 15772442819)) (node (lf 3162431) (lf 11006427172) (lf 3162431) (lf 3162431))))) (node (node (node (node (lf 286739) (lf 3162443) (lf 8781532975879558823974) (lf 286739)) (node (lf 15369281699) (lf 9150593950447406153752) (lf 15369281699) (lf 15369281699)) (node (lf 98530627489893313900199942) (lf 9150611983537613340730) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16577847527) (lf 16845586458) (lf 16577847527) (lf 16577847527))) (node (node (lf 614411) (lf 864774695634010123) (lf 936853181466984510) (lf 614411)) (node (lf 24741897609229) (lf 8855401020266358947884) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302214727) (lf 117661166649416) (lf 5302214727) (lf 5302214727)) (node (lf 62129856716849) (lf 16443375696) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10403094675) (lf 119855827861588) (lf 10403094675) (lf 10403094675)) (node (lf 3557187603) (lf 9150548929844295155764) (lf 3557187603) (lf 3557187603)) (node (lf 103367511432038939215151174) (lf 128657222615126) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056411) (lf 855758700689211400) (lf 2056411) (lf 2056411))) (node (node (lf 50031738740763) (lf 8264952076524132401176) (lf 50031738740763) (lf 50031738740763)) (node (lf 1564735) (lf 8265123229802647207990) (lf 1564735) (lf 1564735)) (node (lf 794709) (lf 1130500272620437512) (lf 794709) (lf 794709)) (node (lf 3408153) (lf 8191291198819703324692) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1335443) (lf 3408215) (lf 7674701312056231444522) (lf 1335443)) (node (lf 56628540137507) (lf 7379508371979579588652) (lf 56628540137507) (lf 56628540137507)) (node (lf 119311039013061) (lf 963875879145603136) (lf 119311039013061) (lf 119311039013061)) (node (lf 1974473) (lf 137999715713060) (lf 1974473) (lf 1974473))) (node (node (lf 1155205) (lf 1053936880133685292) (lf 1071975465952673862) (lf 1155205)) (node (lf 3288719399) (lf 9150611975841031946284) (lf 3288719399) (lf 3288719399)) (node (lf 53331750363153) (lf 136352864600136) (lf 53331750363153) (lf 53331750363153)) (node (lf 9445818464107209818288) (lf 1130517868833275972) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10182981044251920580612) (lf 1008923973604081750) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 169328347856916) (lf 128654940913716) (lf 169328347856916) (lf 169328347856916)) (node (lf 48934106603545) (lf 126458467762266) (lf 48934106603545) (lf 48934106603545)) (node (lf 17248952513) (lf 82472767504396) (lf 17248952513) (lf 17248952513))) (node (node (lf 1220749) (lf 8412553050711841521688) (lf 1220749) (lf 1220749)) (node (lf 105565935583406) (lf 125356540198966) (lf 105565935583406) (lf 105565935583406)) (node (lf 6510338129) (lf 1130534357481406472) (lf 6510338129) (lf 6510338129)) (node (lf 3309863) (lf 130851950936086) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10000343173) (lf 3441003) (lf 107764890763326) (lf 10000343173)) (node (lf 1450151) (lf 100067101294636) (lf 1450151) (lf 1450151)) (node (lf 12175328519692063694858) (lf 8265123235300205346880) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 9224444023324234301610) (lf 1130522264866586662) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1187975) (lf 100064886947894) (lf 1187975) (lf 1187975)) (node (lf 12819226791) (lf 7896044232040197341236) (lf 12819226791) (lf 12819226791)) (node (lf 8855446076609906933904) (lf 1053965465221333076) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 2056403) (lf 1130525566220091472) (lf 2056403) (lf 2056403))) (node (node (lf 84023517438318590189256710) (lf 1035951068658057312) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015642841239) (lf 8265006136212335362102) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526426767385) (lf 9150666047623862812768) (lf 66526426767385) (lf 66526426767385)) (node (lf 3482023) (lf 7969786150348663422988) (lf 3482023) (lf 3482023))) (node (node (lf 1843393) (lf 900803493995544600) (lf 1843393) (lf 1843393)) (node (lf 1597507) (lf 8043681238323460374586) (lf 1597507) (lf 1597507)) (node (lf 6778806339) (lf 1130534357749841932) (lf 6778806339) (lf 6778806339)) (node (lf 3375413) (lf 7969930273233320935450) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1237127) (lf 3375481) (lf 14898937926) (lf 1237127)) (node (lf 129204361732267) (lf 8043681230626878980140) (lf 129204361732267) (lf 129204361732267)) (node (lf 13624713357) (lf 8634112159970596012096) (lf 13624713357) (lf 13624713357)) (node (lf 62129856897071) (lf 1130507971886301232) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 9731940489) (lf 12483354682) (lf 9731940489) (lf 9731940489)) (node (lf 12953460911) (lf 8486403092794760036404) (lf 12953460911) (lf 12953460911)) (node (lf 981902380672499858) (lf 1117024657037197396) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16712130791) (lf 8781388844198808289288) (lf 16712130791) (lf 16712130791))) (node (node (lf 1261056275853262868) (lf 6641602569237720039448) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 105015911211163) (lf 981884780365381686) (lf 105015911211163) (lf 105015911211163)) (node (lf 1117015867454455960) (lf 131956831289446) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 3162383) (lf 84672327663636) (lf 3162383) (lf 3162383))) (node (node (lf 12013887651) (lf 10201235480) (lf 12013887651) (lf 12013887651)) (node (lf 55531042021381) (lf 8855401027962940342330) (lf 55531042021381) (lf 55531042021381)) (node (lf 55531981545509) (lf 1130500273559961622) (lf 55531981545509) (lf 55531981545509)) (node (lf 3375425) (lf 130852890460196) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1106053) (lf 3293515) (lf 96768432144426) (lf 1106053)) (node (lf 12148121765) (lf 8855464059666025971736) (lf 12148121765) (lf 12148121765)) (node (lf 98531217821735768159698950) (lf 126456320278586) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892581) (lf 1130514567479771162) (lf 1892581) (lf 1892581))) (node (node (lf 1663115) (lf 1026904287253135384) (lf 7969930293024530235454) (lf 1663115)) (node (lf 1351104630041640972) (lf 8412697176895033917484) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 7449731143) (lf 119860189937736) (lf 7449731143) (lf 7449731143)) (node (lf 17248952559) (lf 16443490398) (lf 17248952559) (lf 17248952559))) (node (node (lf 12013723795) (lf 125353654517844) (lf 12013723795) (lf 12013723795)) (node (lf 12550840499) (lf 8855419039062914973748) (lf 12550840499) (lf 12550840499)) (node (lf 122610110881943) (lf 8412724223781565628506) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056381) (lf 7674728314962298044424) (lf 2056381) (lf 2056381))) (node (node (lf 85232590957989897410068490) (lf 819738700702728216) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 35738356211743) (lf 8855419040162426601526) (lf 35738356211743) (lf 35738356211743)) (node (lf 12913153249393756454942) (lf 1130507969201946632) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3244315) (lf 8191048005539336503318) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1089541) (lf 3514795) (lf 104465416306736) (lf 1089541)) (node (lf 10847144912192639614982) (lf 9150395803058917769260) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 119310502109321) (lf 1035933474257272896) (lf 119310502109321) (lf 119310502109321)) (node (lf 61030076604459) (lf 1130525563267301412) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 139271) (lf 11543863340) (lf 139271) (lf 139271)) (node (lf 4228243499) (lf 9150666019036560490540) (lf 4228243499) (lf 4228243499)) (node (lf 101553901350691461298454544) (lf 1035945568885194836) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 679987) (lf 138002265882694) (lf 679987) (lf 679987))) (node (node (lf 99516071190675) (lf 1117010364392734806) (lf 99516071190675) (lf 99516071190675)) (node (lf 103915996881045) (lf 837769591886659638) (lf 103915996881045) (lf 103915996881045)) (node (lf 66526426882121) (lf 9150666044325327929434) (lf 66526426882121) (lf 66526426882121)) (node (lf 3187075) (lf 7453223273088327909388) (lf 3187075) (lf 3187075))) (node (node (lf 103364428988556) (lf 102264782405656) (lf 103364428988556) (lf 103364428988556)) (node (lf 175926223028272) (lf 128655075131446) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101321433) (lf 1130494775330652172) (lf 15101321433) (lf 15101321433)) (node (lf 3244331) (lf 8191210135125922136086) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11074117765) (lf 3309935) (lf 118760007204926) (lf 11074117765)) (node (lf 1450121) (lf 8043618180232095678508) (lf 1450121) (lf 1450121)) (node (lf 15772278987) (lf 119859653066816) (lf 15772278987) (lf 15772278987)) (node (lf 15906726117) (lf 16443064362) (lf 15906726117) (lf 15906726117))) (node (node (lf 1695883) (lf 1080963973643681799) (lf 1695883) (lf 1695883)) (node (lf 1450033) (lf 8855274923874838855732) (lf 1450033) (lf 1450033)) (node (lf 5704933443) (lf 1035953265466703956) (lf 5704933443) (lf 5704933443)) (node (lf 1728691) (lf 1130534363252768862) (lf 1728691) (lf 1728691))) (node (node (lf 118209782161559) (lf 15033524320) (lf 118209782161559) (lf 118209782161559)) (node (lf 1107989974220161190) (lf 8855301946572114755638) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 136904298930391) (lf 8855473108646722584676) (lf 136904298930391) (lf 136904298930391)) (node (lf 3178761) (lf 114358605185036) (lf 3178761) (lf 3178761))) (node (node (lf 1335331) (lf 8486403077401597247512) (lf 1335331) (lf 1335331)) (node (lf 5033746499) (lf 963872580610719802) (lf 5033746499) (lf 5033746499)) (node (lf 7181459523) (lf 1130500273425743892) (lf 7181459523) (lf 7181459523)) (node (lf 3506485) (lf 93469494558756) (lf 3506485) (lf 3506485)))) (node (node (node (lf 79791760533807327459983364) (lf 3473785) (lf 122059347443786) (lf 79791760533807327459983364)) (node (lf 102816082649251) (lf 963864884029325356) (lf 102816082649251) (lf 102816082649251)) (node (lf 15906513037) (lf 136352327729216) (lf 15906513037) (lf 15906513037)) (node (lf 13503521126143666798638) (lf 1103496269726875696) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 1187977) (lf 963875879145439243) (lf 1187977) (lf 1187977)) (node (lf 16174686381) (lf 963869282075836468) (lf 16174686381) (lf 16174686381)) (node (lf 5973385285) (lf 9150566962934502342742) (lf 5973385285) (lf 5973385285)) (node (lf 16577781943) (lf 93467615510536) (lf 16577781943) (lf 16577781943))) (node (node (lf 10268893333) (lf 774702704428941336) (lf 10268893333) (lf 10268893333)) (node (lf 9224227824150619963546) (lf 1053942375477051446) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6107586635) (lf 136355548954736) (lf 6107586635) (lf 6107586635)) (node (lf 3293455) (lf 93468420816916) (lf 3293455) (lf 3293455))) (node (node (lf 29140078338083) (lf 8486466127796380549144) (lf 29140078338083) (lf 29140078338083)) (node (lf 13490495683) (lf 8486484160886587736122) (lf 13490495683) (lf 13490495683)) (node (lf 195719848296484) (lf 1130511268676403222) (lf 195719848296484) (lf 195719848296484)) (node (lf 3522881) (lf 7453250308979743342630) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 155653) (lf 3342661) (lf 11140644902) (lf 155653)) (node (lf 55528357404677) (lf 8412697165899917639704) (lf 55528357404677) (lf 55528357404677)) (node (lf 1026930679425286276) (lf 8634085135074296856634) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9003074083391570215076) (lf 1130525562327777302) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 13490004101) (lf 3416479) (lf 122060286967896) (lf 13490004101)) (node (lf 8633859947400709554314) (lf 1080958476085788716) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 129755929673868) (lf 1080973869248577608) (lf 129755929673868) (lf 129755929673868)) (node (lf 1080995317913796814) (lf 16443228222) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1204243) (lf 12885426187) (lf 1204243) (lf 1204243)) (node (lf 16174817457) (lf 1053941275965423668) (lf 16174817457) (lf 16174817457)) (node (lf 1761367) (lf 8486529212276024311894) (lf 1761367) (lf 1761367)) (node (lf 25233924214) (lf 9127378952) (lf 25233924214) (lf 25233924214))) (node (node (lf 119307280507017) (lf 8633850929201975492632) (lf 119307280507017) (lf 119307280507017)) (node (lf 1548475) (lf 8265105215404137693238) (lf 1548475) (lf 1548475)) (node (lf 120410684874907) (lf 1130488177992351752) (lf 120410684874907) (lf 120410684874907)) (node (lf 3277077) (lf 111060607123476) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1138823) (lf 3293521) (lf 107763548586026) (lf 1138823)) (node (lf 15369281669) (lf 126454038577176) (lf 15369281669) (lf 15369281669)) (node (lf 48933703852103) (lf 900825484228100160) (lf 48933703852103) (lf 48933703852103)) (node (lf 1892553) (lf 1130494776941264932) (lf 1892553) (lf 1892553))) (node (node (lf 1206988890464952330) (lf 810742494416699403) (lf 999906875724578884) (lf 1206988890464952330)) (node (lf 8707709976289488486564) (lf 8412724198492798189612) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14966972619) (lf 8634103157169387765832) (lf 14966972619) (lf 14966972619)) (node (lf 16175177937) (lf 1130514569895690302) (lf 16175177937) (lf 16175177937))) (node (node (lf 29138736029715) (lf 131950724382804) (lf 29138736029715) (lf 29138736029715)) (node (lf 12282388627) (lf 9150593965840568942644) (lf 12282388627) (lf 12282388627)) (node (lf 1108004270019068054) (lf 8634103167064992415834) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 2007229) (lf 972852292208869384) (lf 2007229) (lf 2007229))) (node (node (lf 981886983751221386) (lf 8855256894083166552088) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 11732412989545260630046) (lf 8634085132875273601078) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 122610245099727) (lf 1130514566271811592) (lf 122610245099727) (lf 122610245099727)) (node (lf 3195173) (lf 7453277321781414592534) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1409392645) (lf 3506533) (lf 118759067680816) (lf 1409392645)) (node (lf 12282355879) (lf 7896026213243641315372) (lf 12282355879) (lf 12282355879)) (node (lf 14564270217) (lf 8265105220901695832128) (lf 14564270217) (lf 14564270217)) (node (lf 131407546245347) (lf 16845684774) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 385035) (lf 981883680853491723) (lf 385035) (lf 385035)) (node (lf 11879702699) (lf 8043600170231632674868) (lf 11879702699) (lf 11879702699)) (node (lf 15101206729) (lf 1026940568519524436) (lf 15101206729) (lf 15101206729)) (node (lf 2007251) (lf 138004682096710) (lf 2007251) (lf 2007251))) (node (node (lf 12147925125) (lf 1035947770123173978) (lf 12147925125) (lf 12147925125)) (node (lf 1098981675319459988) (lf 8486340043499488362550) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 53332287332377) (lf 8855464099248444571744) (lf 53332287332377) (lf 53332287332377)) (node (lf 3260675) (lf 7010528436916257636364) (lf 3260675) (lf 3260675))) (node (node (lf 6375596055) (lf 8265006119719660945432) (lf 6375596055) (lf 6375596055)) (node (lf 12953575613) (lf 8043645209526441345082) (lf 12953575613) (lf 12953575613)) (node (lf 15101272273) (lf 1130507969470382092) (lf 15101272273) (lf 15101272273)) (node (lf 3440941) (lf 104463939911706) (lf 3440941) (lf 3440941)))) (node (node (node (lf 7231862348606289805445) (lf 3482023) (lf 114362363281476) (lf 7231862348606289805445)) (node (lf 58827831894059) (lf 102266124582956) (lf 58827831894059) (lf 58827831894059)) (node (lf 129207314800843) (lf 9150593972437638709312) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175177901) (lf 1130514568553513002) (lf 16175177901) (lf 16175177901))) (node (node (lf 1187857) (lf 102260219002891) (lf 1187857) (lf 1187857)) (node (lf 11216124835161333678124) (lf 8265006135112823734324) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 6107586579) (lf 1053968763756265556) (lf 6107586579) (lf 6107586579)) (node (lf 2023543) (lf 7453151213295266594824) (lf 2023543) (lf 2023543))) (node (node (lf 963870386017198214) (lf 1080992562758418538) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1531963) (lf 8412616117599299239990) (lf 1531963) (lf 1531963)) (node (lf 136904298930377) (lf 128658162139236) (lf 136904298930377) (lf 136904298930377)) (node (lf 3326217) (lf 8781505939988143390732) (lf 3326217) (lf 3326217))) (node (node (lf 3422871587) (lf 981868287690965016) (lf 3422871587) (lf 3422871587)) (node (lf 15235375299) (lf 1053944574500307002) (lf 15235375299) (lf 15235375299)) (node (lf 15772475619) (lf 1130514567077117972) (lf 15772475619) (lf 15772475619)) (node (lf 3391803) (lf 7969786163542802956324) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 155659) (lf 3260743) (lf 122056931524646) (lf 155659)) (node (lf 10773348923200854310916) (lf 8412724187497681911832) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 56630151012419) (lf 8486529196882861523002) (lf 56630151012419) (lf 56630151012419)) (node (lf 13208400242012121219110) (lf 1130496975293464602) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 106507) (lf 117656804573195) (lf 7674728344649111994430) (lf 106507)) (node (lf 1417261) (lf 8265105209906579554348) (lf 1417261) (lf 1417261)) (node (lf 5436465223) (lf 8486466154184659615816) (lf 5436465223) (lf 5436465223)) (node (lf 1080995317645164718) (lf 2056262) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1812127763) (lf 13422362635) (lf 1812127763) (lf 1812127763)) (node (lf 3691421747) (lf 8265105214304626065460) (lf 3691421747) (lf 3691421747)) (node (lf 47834326425623) (lf 8634112172065223917654) (lf 47834326425623) (lf 47834326425623)) (node (lf 17249018073) (lf 122054918258696) (lf 17249018073) (lf 17249018073))) (node (node (lf 14563877001) (lf 7379508360984463310872) (lf 14563877001) (lf 14563877001)) (node (lf 12685058221) (lf 8855401025763917086774) (lf 12685058221) (lf 12685058221)) (node (lf 1126020317460381850) (lf 1130494775062216712) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3277079) (lf 130851816718356) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1204363) (lf 3391829) (lf 118758665027626) (lf 1204363)) (node (lf 125906229436549) (lf 131951596797976) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535120437257) (lf 8855337980866691924032) (lf 44535120437257) (lf 44535120437257)) (node (lf 1876169) (lf 16845668388) (lf 1876169) (lf 1876169))) (node (node (lf 1187981) (lf 981879282806915083) (lf 972891874627551302) (lf 1187981)) (node (lf 8707709976289488437388) (lf 123156845821996) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1712209) (lf 126457259802696) (lf 1712209) (lf 1712209)) (node (lf 17248952497) (lf 1130534361105285182) (lf 17248952497) (lf 17248952497))) (node (node (lf 46732801155093) (lf 688139) (lf 46732801155093) (lf 46732801155093)) (node (lf 1482805) (lf 125356405981236) (lf 1482805) (lf 1482805)) (node (lf 53332287348821) (lf 8634112174264247173210) (lf 53332287348821) (lf 53332287348821)) (node (lf 17249018081) (lf 8191291192222633558024) (lf 17249018081) (lf 17249018081))) (node (node (lf 10403094669) (lf 837753099212242968) (lf 10403094669) (lf 10403094669)) (node (lf 105015911309487) (lf 8486529194683838267446) (lf 105015911309487) (lf 105015911309487)) (node (lf 123160269340878) (lf 1130522262853320712) (lf 123160269340878) (lf 123160269340878)) (node (lf 3211559) (lf 111060741341206) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630683653) (lf 3457383) (lf 7969930285327948841008) (lf 4630683653)) (node (lf 11879637157) (lf 8486322023603420708908) (lf 11879637157) (lf 11879637157)) (node (lf 58829979607107) (lf 8855401031261475225664) (lf 58829979607107) (lf 58829979607107)) (node (lf 129207851638955) (lf 1103492970520854566) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 647215) (lf 100061195714567) (lf 647215) (lf 647215)) (node (lf 11745452199) (lf 100067638165556) (lf 11745452199) (lf 11745452199)) (node (lf 15101206673) (lf 14630469716) (lf 15101206673) (lf 15101206673)) (node (lf 2023635) (lf 1130534361910591562) (lf 2023635) (lf 2023635))) (node (node (lf 47830836387863) (lf 14630838362) (lf 47830836387863) (lf 47830836387863)) (node (lf 11437512784544503578662) (lf 7379562420672666271798) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526963769417) (lf 8855491120846208843872) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326211) (lf 7010555458514021908492) (lf 3326211) (lf 3326211))) (node (node (lf 1843353) (lf 8855301930079440338968) (lf 1843353) (lf 1843353)) (node (lf 12953559217) (lf 8633941019886220738618) (lf 12953559217) (lf 12953559217)) (node (lf 1859683) (lf 1130517865075179532) (lf 1859683) (lf 1859683)) (node (lf 3211569) (lf 118757591285786) (lf 3211569) (lf 3211569)))) (node (node (node (lf 319495) (lf 3424627) (lf 13556596806) (lf 319495)) (node (lf 90068884532267569981440010) (lf 105564659515436) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 15906513099) (lf 8855464081656258527296) (lf 15906513099) (lf 15906513099)) (node (lf 1957999) (lf 1130534359763107882) (lf 1957999) (lf 1957999))) (node (node (lf 3288473609) (lf 1026922976333217803) (lf 3288473609) (lf 3288473609)) (node (lf 11216124835161333661712) (lf 900818887158333492) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 14430134419) (lf 1080992560946430036) (lf 14430134419) (lf 14430134419)) (node (lf 7986798679) (lf 84671522357256) (lf 7986798679) (lf 7986798679))) (node (node (lf 48929945346069) (lf 16644104312) (lf 48929945346069) (lf 48929945346069)) (node (lf 1414164371814629402) (lf 9150485880549023481910) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1117015867454570648) (lf 8855491124144743727206) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3260685) (lf 999876089399001100) (lf 3260685) (lf 3260685))) (node (node (lf 12013838499) (lf 1053925882802634776) (lf 12013838499) (lf 12013838499)) (node (lf 55530236715075) (lf 8043744288718243676218) (lf 55530236715075) (lf 55530236715075)) (node (lf 15772442787) (lf 1130493676490096662) (lf 15772442787) (lf 15772442787)) (node (lf 3211583) (lf 111061680865316) (lf 3211583) (lf 3211583))))) (node (node (node (node (lf 548883) (lf 3195211) (lf 972868784883286054) (lf 548883)) (node (lf 99517413499043) (lf 123155503644696) (lf 99517413499043) (lf 99517413499043)) (node (lf 98531217785703672605851654) (lf 125356808634426) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040911015) (lf 1130507970409906202) (lf 16040911015) (lf 16040911015))) (node (node (lf 1155211) (lf 83571944095768) (lf 972881979022819390) (lf 1155211)) (node (lf 26941055082509) (lf 9150548925446248644652) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989323) (lf 8265123239698251857992) (lf 6375989323) (lf 6375989323)) (node (lf 202317723713616) (lf 16846028880) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 12013707411) (lf 119856096297044) (lf 12013707411) (lf 12013707411)) (node (lf 3959873587) (lf 117659824472116) (lf 3959873587) (lf 3959873587)) (node (lf 103367511432038939215151126) (lf 9150666042126304673878) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056379) (lf 7674701293364533772296) (lf 2056379) (lf 2056379))) (node (node (lf 10404224882845061103626) (lf 8486313005409049673752) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 35738356244535) (lf 8412697182392592056374) (lf 35738356244535) (lf 35738356244535)) (node (lf 1826911) (lf 16442785800) (lf 1826911) (lf 1826911)) (node (lf 3490073) (lf 8191327227616722354196) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1597587) (lf 3277145) (lf 7969849217236121141290) (lf 1597587)) (node (lf 56628540203047) (lf 810742496564248620) (lf 56628540203047) (lf 56628540203047)) (node (lf 14027399365) (lf 981890277923520576) (lf 14027399365) (lf 14027399365)) (node (lf 2040009) (lf 1130514568150859812) (lf 2040009) (lf 2040009))) (node (node (lf 11610988677) (lf 1080958477897957420) (lf 8191327257303536304202) (lf 11610988677)) (node (lf 4228259887) (lf 125355869110316) (lf 4228259887) (lf 4228259887)) (node (lf 12396644407632502259728) (lf 981902372551442516) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 974947) (lf 1103500669115629636) (lf 974947) (lf 974947))) (node (node (lf 10182981059645083369476) (lf 1035945571099918422) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1387137825643986964) (lf 9150666023434607001652) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 53332287348809) (lf 8855491117547673960538) (lf 53332287348809) (lf 53332287348809)) (node (lf 17248821441) (lf 693631313126834188) (lf 17248821441) (lf 17248821441))) (node (node (lf 1548437) (lf 8486340027006813945880) (lf 1548437) (lf 1548437)) (node (lf 105565935550638) (lf 8855473083357955145782) (lf 105565935550638) (lf 105565935550638)) (node (lf 53332690018385) (lf 1130485979237498892) (lf 53332690018385) (lf 53332690018385)) (node (lf 3326247) (lf 855766397270605846) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11074084997) (lf 3457387) (lf 12751257662) (lf 11074084997)) (node (lf 1368201) (lf 7379535393577343860780) (lf 1368201) (lf 1368201)) (node (lf 99740291233317385788735498) (lf 8412697187890150195264) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9224435015574619766954) (lf 1130525563401519142) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 1433745) (lf 963870384875814966) (lf 1433745) (lf 1433745)) (node (lf 16040452263) (lf 8043618184630142189620) (lf 16040452263) (lf 16040452263)) (node (lf 1728595) (lf 1080987063388209236) (lf 1728595) (lf 1728595)) (node (lf 2056371) (lf 1130534362313244752) (lf 2056371) (lf 2056371))) (node (node (lf 84023517546404981246148614) (lf 1080987065200279648) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105015642742935) (lf 8412580088802280210486) (lf 105015642742935) (lf 105015642742935)) (node (lf 103971162662587912732344344) (lf 131956428636256) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3514795) (lf 104463000387596) (lf 3514795) (lf 3514795))) (node (node (lf 15101075609) (lf 7896107267041817853976) (lf 15101075609) (lf 15101075609)) (node (lf 4765294659) (lf 8486403096093294919738) (lf 4765294659) (lf 4765294659)) (node (lf 7181492323) (lf 1130485979774369812) (lf 7181492323) (lf 7181492323)) (node (lf 3391797) (lf 91270471270436) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1368199) (lf 3408249) (lf 15972810822) (lf 1368199)) (node (lf 102815948431523) (lf 8633977040986658373676) (lf 102815948431523) (lf 102815948431523)) (node (lf 15906463885) (lf 126456722931776) (lf 15906463885) (lf 15906463885)) (node (lf 61030076833871) (lf 134701986136112) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1187981) (lf 12482723851) (lf 1187981) (lf 1187981)) (node (lf 16174686383) (lf 8855337974269622157364) (lf 16174686383) (lf 16174686383)) (node (lf 5704933445) (lf 16107044948) (lf 5704933445) (lf 5704933445)) (node (lf 16712130775) (lf 91268592222216) (lf 16712130775) (lf 16712130775))) (node (node (lf 10330573011789929414664) (lf 6715389545532692463640) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 102816351084699) (lf 1008906378532257846) (lf 102816351084699) (lf 102816351084699)) (node (lf 1794139) (lf 136354877866086) (lf 1794139) (lf 1794139)) (node (lf 3211535) (lf 90169885884436) (lf 3211535) (lf 3211535))) (node (node (lf 15235113123) (lf 8043744270026546003992) (lf 15235113123) (lf 15235113123)) (node (lf 11953868501719538221060) (lf 117660227125306) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 195719848542276) (lf 16442900502) (lf 195719848542276) (lf 195719848542276)) (node (lf 3408193) (lf 8781505953182282924068) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1138821) (lf 3342667) (lf 7010555475006696325162) (lf 1138821)) (node (lf 11611185285) (lf 125354526933016) (lf 11611185285) (lf 11611185285)) (node (lf 1646665) (lf 8855491099955487916090) (lf 1646665) (lf 1646665)) (node (lf 16175128777) (lf 1130517866014703642) (lf 16175128777) (lf 16175128777))) (node (node (lf 1155085) (lf 1080947480969019403) (lf 8191327250706466537534) (lf 1155085)) (node (lf 97318390292645) (lf 8634058105779951190060) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449862223) (lf 8634085142770878251080) (lf 7449862223) (lf 7449862223)) (node (lf 16175194321) (lf 16846143582) (lf 16175194321) (lf 16175194321))) (node (node (lf 14161207443) (lf 126452897726548) (lf 14161207443) (lf 14161207443)) (node (lf 12148170915) (lf 119858847760436) (lf 12148170915) (lf 12148170915)) (node (lf 135804250415255) (lf 8634085152666482901082) (lf 135804250415255) (lf 135804250415255)) (node (lf 2105589) (lf 7969876220142187741192) (lf 2105589) (lf 2105589))) (node (node (lf 12550627475) (lf 7896026202248525037592) (lf 12550627475) (lf 12550627475)) (node (lf 34638576148527) (lf 9150566945342316298294) (lf 34638576148527) (lf 34638576148527)) (node (lf 12913148743045081579550) (lf 1103489669972656136) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3277083) (lf 91269531746326) (lf 3277083) (lf 3277083)))) (node (node (node (lf 872488965) (lf 3375461) (lf 107763951239216) (lf 872488965)) (node (lf 10847144912193109417990) (lf 98967589650476) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 13490495625) (lf 1053947873035190336) (lf 13490495625) (lf 13490495625)) (node (lf 1630363545429098570) (lf 1130534359360454692) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 253969) (lf 819754097288069172) (lf 253969) (lf 253969)) (node (lf 7449468971) (lf 131952938975276) (lf 7449468971) (lf 7449468971)) (node (lf 14027448521) (lf 1053959967663112276) (lf 14027448521) (lf 14027448521)) (node (lf 1666396739890462770) (lf 138002668585030) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 12147925139) (lf 14362402902) (lf 12147925139) (lf 12147925139)) (node (lf 1098981675319574692) (lf 7896044233139708969014) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 48934106505241) (lf 131956025983066) (lf 48934106505241) (lf 48934106505241)) (node (lf 3195139) (lf 7969732107153134878732) (lf 3195139) (lf 3195139))) (node (node (lf 2080595991) (lf 7379562404179991855128) (lf 2080595991) (lf 2080595991)) (node (lf 21475369022) (lf 131953610063926) (lf 21475369022) (lf 21475369022)) (node (lf 141302345490641) (lf 1130496974353940492) (lf 141302345490641) (lf 141302345490641)) (node (lf 3260715) (lf 7969930271034297679894) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13221601413) (lf 3375473) (lf 122058542137406) (lf 13221601413)) (node (lf 96768164659336) (lf 8486340038001930223660) (lf 96768164659336) (lf 96768164659336)) (node (lf 14698504387) (lf 8412724209487914467392) (lf 14698504387) (lf 14698504387)) (node (lf 1941739) (lf 16845717546) (lf 1941739) (lf 1941739))) (node (node (lf 1433735) (lf 1080963975187660854) (lf 1433735) (lf 1433735)) (node (lf 62126769446959) (lf 102266661453876) (lf 62126769446959) (lf 62126769446959)) (node (lf 6107619411) (lf 1053967664244621396) (lf 6107619411) (lf 6107619411)) (node (lf 9224480056518695862450) (lf 76974940848136) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 118209782145171) (lf 1080989262411497483) (lf 118209782145171) (lf 118209782145171)) (node (lf 1107989974220161174) (lf 105565330604086) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 123709622509721) (lf 9150621013826612281444) (lf 123709622509721) (lf 123709622509721)) (node (lf 3211529) (lf 118756651761676) (lf 3211529) (lf 3211529))) (node (node (lf 2617548835) (lf 8633977029991542095896) (lf 2617548835) (lf 2617548835)) (node (lf 13624713411) (lf 981886979388637242) (lf 13624713411) (lf 13624713411)) (node (lf 15504023779) (lf 16442884116) (lf 15504023779) (lf 15504023779)) (node (lf 3522869) (lf 7010528450110397169700) (lf 3522869) (lf 3522869)))) (node (node (node (lf 9740205138888510980100) (lf 3506553) (lf 130855440597066) (lf 9740205138888510980100)) (node (lf 129204361715875) (lf 981879282807242796) (lf 129204361715875) (lf 129204361715875)) (node (lf 15906414733) (lf 963880277192114248) (lf 15906414733) (lf 15906414733)) (node (lf 132507192090831) (lf 1130517867491098672) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 14026940553) (lf 1008911878707740736) (lf 14026940553) (lf 14026940553)) (node (lf 106114751766673) (lf 981883680853753908) (lf 106114751766673) (lf 106114751766673)) (node (lf 5973385237) (lf 119861129461846) (lf 5973385237) (lf 5973385237)) (node (lf 16577650871) (lf 96766150443016) (lf 16577650871) (lf 16577650871))) (node (node (lf 84122774184073) (lf 7895981166252251250712) (lf 84122774184073) (lf 84122774184073)) (node (lf 9224218816401005428890) (lf 1080963973643927606) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6107586587) (lf 1103458883646619656) (lf 6107586587) (lf 6107586587)) (node (lf 3326223) (lf 96766955749396) (lf 3326223) (lf 3326223))) (node (node (lf 55528357404707) (lf 8634040080386325397528) (lf 55528357404707) (lf 55528357404707)) (node (lf 15369543875) (lf 8855419042361449857082) (lf 15369543875) (lf 15369543875)) (node (lf 15369789637) (lf 137998776188950) (lf 15369789637) (lf 15369789637)) (node (lf 3547567) (lf 96768163708966) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 286725) (lf 3162439) (lf 111061815083046) (lf 286725)) (node (lf 55528894275589) (lf 8634058094784834912280) (lf 55528894275589) (lf 55528894275589)) (node (lf 56629748359235) (lf 8855446063959214129210) (lf 56629748359235) (lf 56629748359235)) (node (lf 1892455) (lf 1130534358420930582) (lf 1892455) (lf 1892455))) (node (node (lf 13490069641) (lf 3383707) (lf 130856380121176) (lf 13490069641)) (node (lf 8633913991695816810634) (lf 1116987273641623596) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 129756332327052) (lf 1117002666804412488) (lf 129756332327052) (lf 129756332327052)) (node (lf 1080995317913796782) (lf 16845881406) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1543675923) (lf 109960223162440) (lf 1543675923) (lf 1543675923)) (node (lf 16174686353) (lf 1080962874132299828) (lf 16174686353) (lf 16174686353)) (node (lf 52232775721031) (lf 8634103164865969160278) (lf 52232775721031) (lf 52232775721031)) (node (lf 206716307161176) (lf 111059801817096) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10268876937) (lf 9150359763266782461976) (lf 10268876937) (lf 10268876937)) (node (lf 12953559221) (lf 8412679167994082541622) (lf 12953559221) (lf 12953559221)) (node (lf 1126021967331868874) (lf 1103472077786349576) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3162391) (lf 114359142055956) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1204359) (lf 3342673) (lf 11409080362) (lf 1204359)) (node (lf 99517413499013) (lf 8855491081263790243864) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535120453641) (lf 7896107289032050409536) (lf 44535120453641) (lf 44535120453641)) (node (lf 16175112393) (lf 1130496975964553252) (lf 16175112393) (lf 16175112393))) (node (node (lf 1206988890263601156) (lf 819749699241558060) (lf 7969930296323065118788) (lf 1206988890263601156)) (node (lf 8707655931444491223180) (lf 8634085127377715462188) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16040714443) (lf 9150611991234194735176) (lf 16040714443) (lf 16040714443)) (node (lf 16175177905) (lf 1130517868430622782) (lf 16175177905) (lf 16175177905))) (node (node (lf 46732801122323) (lf 136348502523988) (lf 46732801122323) (lf 46732801122323)) (node (lf 12550824099) (lf 123157382692916) (lf 12550824099) (lf 12550824099)) (node (lf 1108007568621101206) (lf 8855464095949909688410) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 1941693) (lf 999873890375745544) (lf 1941693) (lf 1941693))) (node (node (lf 1269909) (lf 9150404799263056248856) (lf 1269909) (lf 1269909)) (node (lf 106115691405495) (lf 8855446061760190873654) (lf 106115691405495) (lf 106115691405495)) (node (lf 1008928926708973774) (lf 1103496267042521096) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3227941) (lf 104463671476246) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2483134469) (lf 3539301) (lf 130853695766576) (lf 2483134469)) (node (lf 15503646887) (lf 8043600165833586163756) (lf 15503646887) (lf 15503646887)) (node (lf 972891882211803272) (lf 8412679173491640680512) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 131407546245291) (lf 1130507971215212582) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 253959) (lf 1116991672695062580) (lf 253959) (lf 253959)) (node (lf 11879702695) (lf 8264961099116549947444) (lf 11879702695) (lf 11879702695)) (node (lf 16174948553) (lf 1053962166686400596) (lf 16174948553) (lf 16174948553)) (node (lf 2007219) (lf 1130517869235929162) (lf 2007219) (lf 2007219))) (node (node (lf 810731505810817156) (lf 1035947767908483083) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1499191) (lf 8633913996089433210934) (lf 1499191) (lf 1499191)) (node (lf 66526426865737) (lf 125359358771296) (lf 66526426865737) (lf 66526426865737)) (node (lf 3285391) (lf 7231889365801174908940) (lf 3285391) (lf 3285391))) (node (node (lf 6375858207) (lf 8412580072309605793816) (lf 6375858207) (lf 6375858207)) (node (lf 12953575601) (lf 8265006138411358617658) (lf 12953575601) (lf 12953575601)) (node (lf 17248821465) (lf 134699570216972) (lf 17248821465) (lf 17248821465)) (node (lf 3457325) (lf 10335338522) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1105927) (lf 3539313) (lf 118760409858116) (lf 1105927)) (node (lf 90067113590792198824411146) (lf 864785692092792876) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 129207314768067) (lf 123158187999296) (lf 129207314768067) (lf 129207314768067)) (node (lf 1941733) (lf 1130517867088445482) (lf 1941733) (lf 1941733))) (node (node (lf 1140957193) (lf 102263910203450) (lf 1140957193) (lf 1140957193)) (node (lf 11216124826914795126800) (lf 8855301945472603127860) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 102157552558725185994768402) (lf 1080990361923141716) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8121147495) (lf 82472499068936) (lf 8121147495) (lf 8121147495))) (node (node (lf 963870385950048390) (lf 1117021359777448042) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 34638576050203) (lf 8486403093894271664182) (lf 34638576050203) (lf 34638576050203)) (node (lf 136904298930329) (lf 9150666049822886068324) (lf 136904298930329) (lf 136904298930329)) (node (lf 3178765) (lf 7453367388276404027404) (lf 3178765) (lf 3178765))) (node (node (lf 6644097059) (lf 1008889885857841176) (lf 6644097059) (lf 6644097059)) (node (lf 1017928978064244931) (lf 1080966172667183162) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 15504007363) (lf 1130517865612050452) (lf 15504007363) (lf 15504007363)) (node (lf 3440955) (lf 104464611000356) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 286731) (lf 3293511) (lf 130853024677926) (lf 286731)) (node (lf 11611185315) (lf 8486511163792654336024) (lf 11611185315) (lf 11611185315)) (node (lf 56630687883331) (lf 8634103149472806371386) (lf 56630687883331) (lf 56630687883331)) (node (lf 13208400238163494748198) (lf 1130500273828397082) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 221195) (lf 774702701744422923) (lf 7969876249829001691198) (lf 221195)) (node (lf 26941055131685) (lf 8412679162496524402732) (lf 26941055131685) (lf 26941055131685)) (node (lf 6376005711) (lf 8634040106774604464200) (lf 6376005711) (lf 6376005711)) (node (lf 1076488969238724782) (lf 16443326538) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 5570224147) (lf 117656804573268) (lf 5570224147) (lf 5570224147)) (node (lf 3959857203) (lf 8412679166894570913844) (lf 3959857203) (lf 3959857203)) (node (lf 65427317907527) (lf 9150621006130030886998) (lf 65427317907527) (lf 65427317907527)) (node (lf 1153058410315284696) (lf 130851011411976) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 972861642219094152) (lf 810731501447970840) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1548469) (lf 9150548930943806783542) (lf 1548469) (lf 1548469)) (node (lf 794715) (lf 1130496974085505032) (lf 794715) (lf 794715)) (node (lf 3293463) (lf 7453340371076686266388) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1335435) (lf 3490133) (lf 122057199960106) (lf 1335435)) (node (lf 8412526040113556504708) (lf 136349643374616) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933166948361) (lf 9150485886046581620800) (lf 48933166948361) (lf 48933166948361)) (node (lf 16712081609) (lf 1130507971080994852) (lf 16712081609) (lf 16712081609))) (node (node (lf 11611021453) (lf 1035922481624170540) (lf 999913472794427462) (lf 11611021453)) (node (lf 1433647) (lf 8634103141776224976940) (lf 1433647) (lf 1433647)) (node (lf 62127843434569) (lf 128656283091016) (lf 62127843434569) (lf 62127843434569)) (node (lf 16174948529) (lf 134703328313412) (lf 16174948529) (lf 16174948529))) (node (node (lf 46732801122309) (lf 981902375571374166) (lf 46732801122309) (lf 46732801122309)) (node (lf 29140480991253) (lf 9150620987438333214772) (lf 29140480991253) (lf 29140480991253)) (node (lf 48934106603593) (lf 8855473103149164445786) (lf 48934106603593) (lf 48934106603593)) (node (lf 17249018049) (lf 8191327221019652587528) (lf 17249018049) (lf 17249018049))) (node (node (lf 12684845205) (lf 7896044216647034552344) (lf 12684845205) (lf 12684845205)) (node (lf 864796144299327662) (lf 8634103147273783115830) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 122610177982670) (lf 1103503963624030216) (lf 122610177982670) (lf 122610177982670)) (node (lf 3227943) (lf 114359276273686) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4630814725) (lf 3359083) (lf 8191327243009885143088) (lf 4630814725)) (node (lf 11208532105) (lf 8633895976193365557292) (lf 11208532105) (lf 11208532105)) (node (lf 12175256455500754599946) (lf 9150548936441364922432) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 9224444023324234498250) (lf 1130514568285077542) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 81605370723245044590002182) (lf 100064618512438) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819226795) (lf 7084387492795500675124) (lf 12819226795) (lf 12819226795)) (node (lf 16174948497) (lf 1026943867054456916) (lf 16174948497) (lf 16174948497)) (node (lf 2023603) (lf 1103500669920936016) (lf 2023603) (lf 2023603))) (node (node (lf 47832447000599) (lf 14630469643) (lf 47832447000599) (lf 47832447000599)) (node (lf 11437512784544503578646) (lf 864791189650931766) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332287234073) (lf 9150639026026098540640) (lf 53332287234073) (lf 53332287234073)) (node (lf 3350935) (lf 792710504929165324) (lf 3350935) (lf 3350935))) (node (node (lf 1581201) (lf 9150449835259330035736) (lf 1581201) (lf 1581201)) (node (lf 17248559281) (lf 8855301948771138011194) (lf 17248559281) (lf 17248559281)) (node (lf 6913040483) (lf 1103500665357533196) (lf 6913040483) (lf 6913040483)) (node (lf 3244337) (lf 122056126218266) (lf 3244337) (lf 3244337)))) (node (node (node (lf 581639) (lf 3539315) (lf 13959299142) (lf 581639)) (node (lf 96218878664867) (lf 900814489111822380) (lf 96218878664867) (lf 96218878664867)) (node (lf 14027415693) (lf 9150611986836148224064) (lf 14027415693) (lf 14027415693)) (node (lf 62129856929895) (lf 16443113520) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 5435957257) (lf 1080966174479351866) (lf 5435957257) (lf 5435957257)) (node (lf 11879702701) (lf 8043681235024925491252) (lf 11879702701) (lf 11879702701)) (node (lf 14698569923) (lf 1117021358502264916) (lf 14698569923) (lf 14698569923)) (node (lf 7986798647) (lf 7969687068957837836296) (lf 7986798647) (lf 7986798647))) (node (node (lf 48929945346057) (lf 16643981323) (lf 48929945346057) (lf 48929945346057)) (node (lf 1414162721943142426) (lf 109963377180726) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1117012018962432152) (lf 128658296356966) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 3293453) (lf 8191327223218675843084) (lf 3293453) (lf 3293453))) (node (node (lf 15235063971) (lf 1080947480969510936) (lf 15235063971) (lf 15235063971)) (node (lf 55531042021443) (lf 8486466146488078221370) (lf 55531042021443) (lf 55531042021443)) (node (lf 8634112179769926238370) (lf 1130494776001740822) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3244351) (lf 114360215797796) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 548899) (lf 3244363) (lf 1071947978161831974) (lf 548899)) (node (lf 125905692565667) (lf 8486529178191163850776) (lf 125905692565667) (lf 125905692565667)) (node (lf 98531217821732469624815622) (lf 8634112156672061128762) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1108016365720846502) (lf 1130511268944838682) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1269899) (lf 963853892201398296) (lf 999903577189695550) (lf 1269899)) (node (lf 1351106279510458404) (lf 117659287601196) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 7449731147) (lf 8412697192288196706376) (lf 7449731147) (lf 7449731147)) (node (lf 202317723713584) (lf 16443441240) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 14161191059) (lf 123154631229524) (lf 14161191059) (lf 14161191059)) (node (lf 3959840787) (lf 8265123228703135580212) (lf 3959840787) (lf 3959840787)) (node (lf 103367511405016791359471638) (lf 131955757547606) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2105595) (lf 7969849198544423469064) (lf 2105595) (lf 2105595))) (node (node (lf 10404368998033136959498) (lf 8855247886883911794712) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 35738356244527) (lf 8486484158687564480566) (lf 35738356244527) (lf 35738356244527)) (node (lf 53332690034775) (lf 16845438984) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162395) (lf 84672461881366) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1597603) (lf 3277151) (lf 8781505956480817807402) (lf 1597603)) (node (lf 10846928735012479320070) (lf 7896017206044386557996) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 114912455598217) (lf 1008911876090396736) (lf 114912455598217) (lf 114912455598217)) (node (lf 1117024664420122824) (lf 1130517866685792292) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 1417357) (lf 1116987274916986924) (lf 8191327260602071187536) (lf 1417357)) (node (lf 7449485359) (lf 126455380754476) (lf 7449485359) (lf 7449485359)) (node (lf 12396716465226540187664) (lf 1008923970718318676) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 974899) (lf 1130522266879852612) (lf 974899) (lf 974899))) (node (node (lf 10182981059645284720644) (lf 1035945568885194763) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 169328347742228) (lf 131953475846196) (lf 169328347742228) (lf 169328347742228)) (node (lf 66526963769431) (lf 9150639022727563657306) (lf 66526963769431) (lf 66526963769431)) (node (lf 1157561459784024256) (lf 90169349013516) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 1548429) (lf 8633913979596758794264) (lf 1548429) (lf 1548429)) (node (lf 105015844192430) (lf 126456051843126) (lf 105015844192430) (lf 105015844192430)) (node (lf 6510288977) (lf 1130488178260787212) (lf 6510288977) (lf 6510288977)) (node (lf 3162411) (lf 7453340372176197894166) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221568645) (lf 3162479) (lf 111063425695806) (lf 13221568645)) (node (lf 1450149) (lf 837764094328520748) (lf 1450149) (lf 1450149)) (node (lf 13893198019) (lf 8855419045659984740416) (lf 13893198019) (lf 13893198019)) (node (lf 9224444022773874507946) (lf 1130534359494672422) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 1695889) (lf 1008906381149601846) (lf 1695889) (lf 1695889)) (node (lf 16040583343) (lf 8264979113515059462196) (lf 16040583343) (lf 16040583343)) (node (lf 5839167571) (lf 1117015860944044116) (lf 5839167571) (lf 5839167571)) (node (lf 1859795) (lf 1130525566756962392) (lf 1859795) (lf 1859795))) (node (node (lf 84023517546408279781031942) (lf 1117015861950873696) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 135802505322647) (lf 8486367065097252634678) (lf 135802505322647) (lf 135802505322647)) (node (lf 103972048106303450790821912) (lf 136354475212896) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3547567) (lf 9395814412) (lf 3547567) (lf 3547567))) (node (node (lf 15101075601) (lf 8043681219631762702360) (lf 15101075601) (lf 15101075601)) (node (lf 5033730115) (lf 8855337977568157040698) (lf 5033730115) (lf 5033730115)) (node (lf 6913024067) (lf 1130494775867523092) (lf 6913024067) (lf 6913024067)) (node (lf 3424565) (lf 7453232293481722200100) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1122313) (lf 3424633) (lf 114362765934666) (lf 1122313)) (node (lf 129204227498147) (lf 9150485875051465343020) (lf 129204227498147) (lf 129204227498147)) (node (lf 15906513093) (lf 128655746220096) (lf 15906513093) (lf 15906513093)) (node (lf 61030076833839) (lf 138000521019440) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 11879456909) (lf 105562445086784) (lf 11879456909) (lf 11879456909)) (node (lf 12953460909) (lf 9150485879449511854132) (lf 12953460909) (lf 12953460909)) (node (lf 5704933397) (lf 16643981396) (lf 5704933397) (lf 5704933397)) (node (lf 16712130743) (lf 7969741112153366380552) (lf 16712130743) (lf 16712130743))) (node (node (lf 1261056275853262856) (lf 6862963498122637312024) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 9224227824150620029098) (lf 1026920777310175286) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6376087627) (lf 131957099724906) (lf 6376087627) (lf 6376087627)) (node (lf 3244303) (lf 91269397528596) (lf 3244303) (lf 3244303))) (node (node (lf 8338730055520019054755) (lf 8265105198911463276568) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 11953940559313576148996) (lf 8265123232001670463546) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 195719848542244) (lf 16845553686) (lf 195719848542244) (lf 195719848542244)) (node (lf 3440961) (lf 8781532974780047196196) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1204357) (lf 3178833) (lf 7453277332776530870314) (lf 1204357)) (node (lf 15369347237) (lf 8634112137980363456536) (lf 15369347237) (lf 15369347237)) (node (lf 44535120453701) (lf 128655343566906) (lf 44535120453701) (lf 44535120453701)) (node (lf 1974503) (lf 1130522264061280282) (lf 1974503) (lf 1974503))) (node (node (lf 9887652990688889487364) (lf 10201653272) (lf 8781623061066245931070) (lf 9887652990688889487364)) (node (lf 97318390292621) (lf 8855419034664868462636) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027448523) (lf 8855446071655795523656) (lf 14027448523) (lf 14027448523)) (node (lf 16175194289) (lf 16443621486) (lf 16175194289) (lf 16175194289))) (node (node (lf 12013756563) (lf 128651921014868) (lf 12013756563) (lf 12013756563)) (node (lf 12148170899) (lf 8412724202890844700724) (lf 12148170899) (lf 12148170899)) (node (lf 1108007568621101266) (lf 8855446081551400173658) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 2105581) (lf 8781532959386884407304) (lf 2105581) (lf 2105581))) (node (node (lf 14698111123) (lf 8264961083723387158552) (lf 14698111123) (lf 14698111123)) (node (lf 34638576148511) (lf 119858981978166) (lf 34638576148511) (lf 34638576148511)) (node (lf 123710025195735) (lf 134699301781512) (lf 123710025195735) (lf 123710025195735)) (node (lf 3293467) (lf 93468555034646) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1409359877) (lf 3391845) (lf 11811733552) (lf 1409359877)) (node (lf 88859811120685952352403462) (lf 6863008545114027376684) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14564335817) (lf 1080969471202066496) (lf 14564335817) (lf 14564335817)) (node (lf 1630363545429098538) (lf 1130496976098770982) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 385041) (lf 98965106884660) (lf 385041) (lf 385041)) (node (lf 4228243495) (lf 136350985551916) (lf 4228243495) (lf 4228243495)) (node (lf 15101206735) (lf 1080981565829988436) (lf 15101206735) (lf 15101206735)) (node (lf 2023669) (lf 138003205521478) (lf 2023669) (lf 2023669))) (node (node (lf 10268876933) (lf 14362435670) (lf 10268876933) (lf 10268876933)) (node (lf 1098981675319574676) (lf 8043618185729653817398) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 66526426882073) (lf 136354072559706) (lf 66526426882073) (lf 66526426882073)) (node (lf 3219847) (lf 91268860657676) (lf 3219847) (lf 3219847))) (node (node (lf 4228112411) (lf 864774696976515096) (lf 4228112411) (lf 4228112411)) (node (lf 175926223028272) (lf 136351656640566) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101321425) (lf 1130500272888872972) (lf 15101321425) (lf 15101321425)) (node (lf 3309867) (lf 91269800181786) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11074183301) (lf 3408241) (lf 130854635290686) (lf 11074183301)) (node (lf 1400875) (lf 8633913990591875072044) (lf 1400875) (lf 1400875)) (node (lf 15772246211) (lf 8486511185782886891584) (lf 15772246211) (lf 15772246211)) (node (lf 15906726061) (lf 1130507971483648042) (lf 15906726061) (lf 15906726061))) (node (node (lf 1695879) (lf 1080963973643681803) (lf 1695879) (lf 1695879)) (node (lf 62126769446957) (lf 864790090139303988) (lf 62126769446957) (lf 62126769446957)) (node (lf 5839151171) (lf 1080989262411497556) (lf 5839151171) (lf 5839151171)) (node (lf 2040053) (lf 7453115184498247565320) (lf 2040053) (lf 2040053))) (node (node (lf 819738705199775878) (lf 15301640203) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1107986125593821334) (lf 900819986669961270) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 136903762043081) (lf 126459138850916) (lf 136903762043081) (lf 136903762043081)) (node (lf 3227913) (lf 130851279847436) (lf 3227913) (lf 3227913))) (node (node (lf 2885984291) (lf 9150485864056349065240) (lf 2885984291) (lf 2885984291)) (node (lf 14161584323) (lf 1008908577555513402) (lf 14161584323) (lf 14161584323)) (node (lf 15772459235) (lf 16845537300) (lf 15772459235) (lf 15772459235)) (node (lf 3359031) (lf 7969759141945038684196) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9740205143286557491204) (lf 3539321) (lf 118761215164496) (lf 9740205143286557491204)) (node (lf 129205167055019) (lf 1008900880974118956) (lf 129205167055019) (lf 129205167055019)) (node (lf 129756332376260) (lf 981894675970031688) (lf 129756332376260) (lf 129756332376260)) (node (lf 132507192090799) (lf 1130522265537675312) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1450129) (lf 1008911878976176192) (lf 1450129) (lf 1450129)) (node (lf 132504104607917) (lf 1008905279020630068) (lf 132504104607917) (lf 132504104607917)) (node (lf 48933972254741) (lf 8855446079352376918102) (lf 48933972254741) (lf 48933972254741)) (node (lf 1117028512710705334) (lf 7969786148149640167432) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 119307280507029) (lf 8264916047727113371672) (lf 119307280507029) (lf 119307280507029)) (node (lf 12953559227) (lf 1116992771199762486) (lf 12953559227) (lf 12953559227)) (node (lf 6107521051) (lf 1130480481410842632) (lf 6107521051) (lf 6107521051)) (node (lf 3178773) (lf 104463537258516) (lf 3178773) (lf 3178773))) (node (node (lf 55528894275619) (lf 8855401009271242670104) (lf 55528894275619) (lf 55528894275619)) (node (lf 15369576645) (lf 9150566947541339553850) (lf 15369576645) (lf 15369576645)) (node (lf 15369789605) (lf 1130514567211335702) (lf 15369789605) (lf 15369789605)) (node (lf 3178821) (lf 7453277330577507614758) (lf 3178821) (lf 3178821)))))))
set_option maxRecDepth 524288 in
private def p38886 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x35b28e7c7b31072203a6b6c09123ba1b243688617056e1c6438b86b3239e477c8e887ab0f5e1cec3a187cb0eee35b43498ebd1c3a3b4c24d81c1019d35b638a87111ada306413182e6a3bf024415b87150e2239447058e5509221a4c0e08d6d1832033c131877b235e0b9a8eec06d00de392a8e7c091056e1c543898711239e12443498d6d1a5e306413182e70f961cec3b987ab019e47448ecc1931c15473e3898e511d7a474424d91dc817703cc04a841d11763a8473882b70e2602ec06080f1239e47642218e511d7a47448eec7b30e96203c20a841907b6141476391db894a16ba8ecc71321b6475603987151cce394475e82cf076e038c1a384a5047a3b1c3d983db0e96203c20a51cf81e202ec0288095056e1c5438891d323aa473c2218e671ca20b3c8ebc23903b60a2a8eac4431da5474e74e80bb056e473c72291d183c608e28e7c0f1018202ec3d9874b101e3a3420e841508320f5428391cf086e110475b51cf9d6610ec76851cd87b610528e5c443011547261ed85110835470e019828aa33301b438a8711046e45640ed8e59059e0a2a8aac057011538de04b915491773a8438a82d3233246148e491cb07660edc1aa8e71077202f415e809100ea1c4c6e1829111760b8c3e587cd0e761cfc3db87691c6e436c08091ad01c6069c24f809f000e0114134863b1bc938de38c87170d662af43498251238638da8e5cea1239246648c282d300ea1c541d983b706aa39c46e183b90e260a448d384890922127445d80e30202075c2d58ed2a34f024414880e9234d47268cc918522da39728e3c105021a450c70651c580f200140a842e985d2033a8e1c0e9008e470604f82e3237f1da48dec8830f9946ee04d91b9893e038a8d8d1b1019d46de438878aa36b1e2c8d9c8710eed46c63bc90ff02a14666128919885d31dec17491af8e961f428d6d1ab1c4207146f551ab837a070470251a9801210528d3c2b722a601ac0378dfca34b18ec6ff51a3811e024470651a181e203b46d4519985a602548cb80751d421c5436a86d323320ecc1db83b906aa03d407181a9036604848d08e5d1bee39c470982bd037a023c24486d30da201ac8a980f101da3a546cb8051093e43ec23c83e6a34339c4716828f1cb91e1e4408786a33f01e4067914da29a1d6a8cec51102ad466e42c879ca3330b4c38a8243076d465e38a871103e20a2a8cac347077246328c9c2b300da1c5406791530eee0ee43a183b10f5e0d1c11b5191a2b20ee41a383b0a2e745cc3d5518f837a05428c6c2e3221208da8c5c8810f5546268bf9184a30f220c3cc51858e361c6438a871105520ab404c82cf230707ac14551819102201a40cc197019e1e643a3c8830ee9002e0cb87990f3a1cfc3a387751032033c005844ea2ff1c548bec2c9078e0eca8b1d1630ef5452636a86c900e601d41af9148a2f71cec3ad8078a2f304440af517782a201e48bac78722e722043ad517191061e028b7c88710d145b638a871122bb02648ae516b9daa11bc6e95169a1b63b5287cc09b21f1459e0d48dd2a2cb1e3c0f19163846e45863a587b290a32214428515f8f66033c3a5877aa2ab1c543899154a2bb0b3c143515ba1b63b6a063c0c9018e45660f18236a2af074c2d55155823206928a9c2e322a3033c8a7c7cb229b22043b9514b89323b128a4c71501ba0eda8a3c71510c703541db47538ea6218a8a2c2232215450e38a87131537025c0d24a819536164454051418e2a1f8616b83b28eaf1d5c3f05123a2461f8a3aac75510f944fe0ad835ea27b02b4243513b87d2121a89cc6e70e05446e88d87e2a26f0c3c89ac70722670ccc898c8750fab22143ea512b8dc644aa3a8c8770ea21fdc1dd512f85b60eea896c38f0e51144e376840b0a2544ae18c833ea2531bdc3f9c6df0e5e1c3a3acc7590fe544961c281412249449e1de834f0fe61f7e44387dea24b1b7c18d833ea247221c3e95121861a0cca88fc14f069d21b643686bca23b053c0b947958eaa1e5288dc88710e520c64438830a2331c541bc837b064e0a123ebc8790fad445e36886c321a144561678282a2270b841e144e5859a0a1226cc4d909ca0fd400c87ff11021ce2888c65d08c211fa887c1ed03d64412886c379220a02640f582cf0509442e3718387067944263d5910791021f2a1bec71507060df2882c71506f91fae44087eaa20701c407d81870115440640690ff90b21e3287ec38106360cf287dc0db01be00e20f7c1ed03de1b7287cc4a508d100062128000a1ef01c4080818d0882022a87ac4a901c510ee07d8071031a10ec04550f38aea436c86e50f1831215ca877c5bf21db128426950eb8e221c5460f50e981fe0c22000c48d0012000428385b50826439e25a90e5900e438e440881e8a4f0b2c34645218a4e1b3429050e18b921ca286fc5bd0e5143766d285811b61436e2df84a10b55436603880fd086e022a10cc22d043200e286bc66b0da61b1486ac3910e51434e36986c521a30e2c39450cf85a20a1a866c1f10505432e38285f7219321d441fc885107d134636d86cd048e0d7a261c4c309a2038a863c6e90a7e1c1a67fd0c719aa14c467f50c78a6e150c65f50c58dd61c1a861c7070d6e0cc2860c2df0d3142fe18a839506d542f60f882cd04952d8685e8b610a9a2e1285ec5370a762d8a85dc2df052d) (ReplayFast.packedGroup 6 0x1a3c25484a701220ba48d681c522863b0c6d88e3b1d9604140ef804107b60062172d1a11be20ac41728e011bfa1f3c6f68d83084e01bc43880410ebe01f2906c1132285482e347861f0d150ba638886870d1e1a4424482e8a41309a4903c0cf0e8e1ee28a3c8810f6d36e68a38db91b79464e04c82cf0e2a1c44143828b051a076c8c95203a3ca00f405051fb929245628fcc8710f5d47ae6f88dd91b1e469e0b58150a2af03b40748d7ea28f0a541488e269c0721c43af4dfb80da47ea3a5c63b1c9d1d0e03580cf236a055a39dc7130e9502ee45d8ea11ce202ec8ab87430e76393a3a5c5050a2216bc72a473b9c96126c6f7806b23d60adc38a86d50d920d7c1d891f70772038416791f91c7e469c0488dbb019e11bc3b98e510e761a4c3e582ea8e8702ec7508e71056e22ec38a87130e221b54364806d22920d7c1d8914723ee036407082cf240611a4011803507a60f748a187431bfa37ec6f8849b0c1247443d9874b101e105420e84230842360c701818d01151d0e8d183b900da0adc72e8e8d1c26078c24d8609037a08e48d387af1b861d0c23787771d2a481607880cea407455c7485201910e1f8a8ffc1010b8a07628fec3dd090d464616783b28e7f078c036871504d21edc3dc873b0e7e1f2c3d6919105c5479e8988704a3671ee48de82e6a2af02ec6fb88bb017647dc07087150d921b541af83b12366071438991571d3946ce45d80bb23ee0b3c38a86c90daa0d7c1d883b923ce3a8424b80931ce20adc38987110da6397431d91a71b8606a4709810d2366436c74e858123fa03b46cb805121ee3a64291850919f147f60368818a3673a8445d80bb23ee0b3c72e863b23ce125c0498e71056e1c6438b86b31d2a03c434991b29b730a3c6dc510380a6440a8fdc03f00f147e638981c522ae3952899d1330e0947de38a86d50d920d7c1db40bb91763a8405d8e8d23eb182472251f39c9e182475d51f1a37e028a8f6c8830ed145468a882e6a3d703c40748e5108de36ea8f3c8bb1c89479675e846f1b9146ce0f1806d0e2a1c4c3888d35183a46cc0c9873b019e1f2c3bb82eb0e860ee43d783b123c30d1c8ac51d39c16182470c51b38ee61edc067819304d945be2fb90f38d7a45bc41e4dd1812201b40f191d104d21eb460cc8830f7125268d987ae83af01b48e840bb91761b443648617129202ec388915504c635ba05dc1d7016e02ea0ebc8bb0d921b4430b8ab6817702ec7388ea10e2630640eb8491093a126c75e8d6da1b63b0a60cce3701ca03b407490f283af46144a488bb23ba1b2436886171c6e3a8473882b70e2a1c4c6b680d501ae0ecc55b81d7052216ac60c4d6da30a252405d88bb0d921b4430b8e371ce23a846e88d6d156e0a446e48dcd084e43ce6978d7e9ba3477471b82b70e26436c8f88c19812236ec6db8dd123d647424a4c8bb23ba1b2436886171c6e3a8473882b70e2630648798e3f1c1a398c6c7849b01da474c6de91cd084e10a42118e671cd239842358e650202436c8f091ed1cd616044a451e19c6e01cc38d81830b8a07641d591790375477e06780a123b31dcc4408766a3a7306445d90f31b1e398c8f384270846399c23c8e60a1e71c543888099059e0a1c8f29184983302ec03987150e22306404c82cf050e0a2c8c2802101e643ca60cc0bb1c6e306407e8d2ea2ab1c5460d4d2f80e634bc879c181011534be38d8cab80a2014c0dd4c199d42398c24d8e37234602ec45d91dd0d921b4430b80731ce20adc38c87170e2a1c4c3598e6701e21a4c6978c1919564764212841f01aa39a4730818522a902ee45d91dd0d921b4430b8e371d4239c415b87190e2e1c54389841d017646148b691a321e636f471f8e6301d2126c8e68d8f08861acc73386931a5e30648f091d8a39b00f4673807d04721d6c00b873b100e1052879ce370176461420e88bb0d921b4430b8ea11ce20adc87991cd23be474c8f8c291156d474e8ee8dbb1b9235fc8e8849b19cd473638980ed01d235fc86d808523a543ce6b680f101d2373205dc41d11761b2436886171c6e39c475080bb23ca468c8f390f3234235b2879c46f056e1c4c38891ef239a03b46c28da521e618ec69651ef892e126c75d51cda3ba1c543898711239a392c70c8ebb23a218ec3d78c171a5a1d0c0c991e8a39b47bc8e887b319ce1d2c6d2880f239947be38a87130e22382c727863b07b6305c696841503261d3e40880cf0e9e1df2673c7ab0f661cec3a5875b101e339a8f3c8bb23ca477436486d10c2e38dc7508e71056e38fc7318d8f093603b48f3846f1cca0f6c20a8807101e1cec3a5875b0f6601f40038238a3db38dc70691a300e61c541db80e3068e128411e8e6b23d71ebc0e0874323d31ddc06751e78e321c5c35991d4a3cb025438a8711059e0a1c150825ca3ab468415b87150e26468c7068e631cce363c24d86931a5e30640c991a9819e1dcc3bb873b0e861d6c4058ce7a35201f205dc09511761b2436886171c6e3a8473887190e2e03cc04480bb23be110c35991d519cd478e438880aa3c30b3c72e51d99c6e1c541d983b707720d1c17587cb0e761dcc3d580cf047a47626b8c2a1050d339e0448a21088a18d46b88ce70a963a628eac41d23ba01cc15b87150e221b4c36486931d7a399c24d82cf088a4754145851f006605828efc41d0886)) (q (ReplayFast.packedGroup 6 0x4b9607b8486a59f127c08192cf08d14a9e0348ec5254e3ae28d4c60923514b8e0349158a5c3380c3dd52cd8136129c389871108d200ac966868aa2130bac8849158a5bb122c03483db25b94b7e03492dd884e105296dd1590f56339c96cc8810c0e1f2c96886869c7701a43888715246a0a2c72a81eb057e4acc71d52d781da039c6df40f98e221c5404c828b005203e2966c09b259903e638d87190e221c5404c82870516038c0f580f8a5ab104c03d92d38a0a05a40b052d18d220baa8ecd1d9013d4b3e01580e2a2c7458c06752cd899e038a07cc0f905594b2e38a80990e220b4414580370e26129c23452c98c0e457a71ac0690e221c547328ec7013248d416880ef1c694b1e251871105a2437271ac28b084e393c0f582bf1c6a4ace067804125654a362e2928ca58b0d9c60052c39db6144470352c18da61b2429487131be239ac95fc51119f94a7e38a929ea57b1df406752bb9c0a16046ff52b990e21d02756d1771cbe0af475652b78e261c5460083671be239ac288859ca56b033c959c77311021d6c03e52b1884e05ac03d52af82d6054a956c5111bfd4aae1728d851c454aa631d8454a2ef0aec8bb52a78086108c03e52a5903e12da951ce0310454a8615d8367002a005c0cd844d04d94a7e2888bf4a35301a48d4529d8a221d0a8f7d1ef1d8a124c766529b8ee6033a94cd26f056a397a8a7d14f019d4a5e8d18e0d252b078c8af514fa29e0baa949c4991d454a4617d8286a51f4a3c16082c31c8d4a3e72b82bf1d594a3635784d2a51718248e8515fa2be08e2944c015032d4a1e11e910905d521ae442886b0d794a16389871524da0e5460052838e26316a93cc06924f14a061b383a0a4ff380c3e7527d80d2020293dc5050b6216a293cc04100f149de01e809ea4eb181c34752739cda493c71e527180d2467a937c2bb056239ca8bdc06922f5471601e803f1b7606b46eb5177858639b28a5c6150d1d1e3e034878f10721ecc11b8013000e45da3c7c0690ec61e3c8e2449d893a452a4a4c949047949b63898b9ea2f745ec3b9526b9ce60d2c6f952698e2a499e16483b68e8f006406787470e79460e41c87be9c531c4438a8e291cb202648c15263a4c6388a927c1eb249d4996039851b02c1498e1b38e6ca4c321c4401525f858a38fa408c7f11021497604a87110e2a0a7c143525b85961a7c34551d9a3b2033a92cc775019d495e25a90e30ee5495672c83671ce5494e04c9234a4a348dc1e1524f8e221c5404c829d0511492e03480e7249549360b58ddea497027c03d92499c061daa133c36704cd491e16483b2a48b02441335243858a0a2a91ac7110e2a48d23f2c8850fc9490641387f10ee148fe134923d813e48ee3df88390edd48e68bf8e0ea46f21dc3fb523583e20b34145523390721d22918c427229b033c8a6807aa45f1a8c34547558eaa20ba43bc87910ed48ae3bd80cea443385471b8df8a43b37dc8cbce371c2520b6442882ca20f0c3c19942e5a43a0b947098e871c6e1c6c38b9197220e1b54364835ca32f1b54364835d077243ae91790eaa20f0f448cb47b78f6e441c1715213a1b638728cbc7110e2a48bc5e6473f816e0ab2172c715242a0ecc90e92132442383c1728e0b056601b40609185012a02ec90a87110e2a0ee48a480f5076e038c1a384a70946386c70e809301e21cfc1718e0d0f9e0a2c43881db0f5e08da172c0c1230a025490a919705c9488690a86d50d921c4438a80971c6e48848a1803306be0a2c1728e70a43b484c8bf90eb0daa1b249158e1524620bdc90e922ea4631c4455c522f8e2248bc1ca8c76a45f1c445dd522d973216445bd47e387761d663ac87e2a45738dc388922b05ee2ae2915c71118ee1b54364835d21d61c447438395177548a6126835aa427484c8755227a2620cc2912c4cb0d65486e3488686a4270a3436a86c9243645b47098e37244248441af82532426396414982511c51486e90d8e86a4470c3c198521f812e1c4438a921ea4431c5490a83b6a43f0a240199142a437486c709521d84a60d6a90dc71124360e5463b87130e2234e40e9858f1aa1486e71b83930daa1b24388835d177548662e790caa42f00f401f8dc5035a378290ac2d7059202ea909c1a91b7d484671b86d50d921c5416d80bb05ae0edc1af81a904a236e28e3c71105ae128c86ec69d0d151e063c088830eb93616706863b1c351f4686e8d8481830b6c38a80bb05ae0edc8b682e505b602ec16b91490daa1b2438a834706be0ecc1dc8e37234620948ee87d101ca030407480f1238e483c25384a30952394470e8ed31d8e3af48ac83db0b021ecc41c881b089d483e388920aa38f36f473380951c4f128c071482585620acc71f47d1a3ba38dc17187cf10e21ebc3e8882522b23912412d1dd1c7e08dc0ee82591c4d1f4617187cf10e21ebc3af91dd23461c443e8823d22b208dc3038d8f1cc6001c343807d0d3a109c73347d185c61f4441c882523ba1c447058e4b1b1a471c348868b091212a48a981c11ca9471e8e38e5102021a7425188b501c5471e389848d084e454425d81c10b6239548d0c4a90b550b9616d80bb05ae1c4438a914107720edc1a3824706aa1a1c34786910d3a12a4128825523420b9417687cf10e21d043c5919d0562483a8cec06b1cd6398c8e381c52339483e03582d70e22) (q (ReplayFast.packedGroup 6 0x3acc2238bd4a62301d416380e29d7315e42528eb89b9b1c4c86d8dcc9d6f1c4c97f90db1d8e3b5431d8eb6a61b1c4c86d8e7ca5e71c4c86d92039b9a49747334dd39cda49746e94eb99c6603bc2bc84a10afe3b1a75bc6d10d921c4438a92f31ca138ce75c8e331d6d47963888491261a3b1275bc09b0e261c442bc84a508d20f7475883d32636010c034842d00fa1d7444188010b220fd2719ce330af2123438990db1d293ace21484231d6d38ce38985791d7212942d585b10b5e141404d871108d20f741e98e33057606fc0478069019e1dcc3bb888110e21d9c40f880b1d663ac402192031c964b9473b92f523ca0a4405152f5885a12d2972c09b0e261c4423483dd00561c6416392cf25ca038a901ceb901361c4c3888579094a11a41ee85ab07a616bc2828e330576023c0df8069019e1dcc440881f0eee21c44058eb30ece16c494a8dfd0a36480c75fcebf086212d2759c0691c7a104c21484231d6e16e47594eb98af23ae497a8ebb0af23ae497a848b25fb1c4c98d52f58e26124c24693109d733ae498f52cd8e224c32964c06925914a560df808f25f947c62548ec49d7338cc15d808f037e01a4067877710e2202c3ba888306ce15e4389857f1d7216bc2d585051d9247c42094ec98852109c76485b91d8d47c63cc808f002a065275cce330576023c0df8069019e3ae42bf91f10ee6220440f857909423b1c21382531cf249ee34984b6a4b701a4004807ca3e33ae471982bb011e06fc034857f1c9e3b468f992949d7315e43888ed11d723b34254930c9d7338cc15d808f037e01a4067877710e2202c3ba88830f721e642bc8713254249ec07082d50b5e16ac28284130852109c75c4ed1a4b63a4471982bb011e06fc03480cf0eee21c4405877511061ee43cc87731102207c12f83930af21c4c38892a11c7a39a48f885af0b560b642828413083610a430386850d3a16ec768527b9c660aec04781bf00d2033c3bb887110161dd444187b90f321dcc440881f0af24a8471e91f0a4b715e4388927b1d9a12a492d527b9c660aec04781bf00d2033c3bb887110161dd444187b90f321dcc440881f0af21c4c9508e3d1cd247c42d785ab0596141476a84130b723b662148ed8a3e301a438987111cd216bc2d585050826106c21486070d1e3ae676a85b91db139a625084a91da938f60348713084e104c93d84b49c6706fc2bc808f0e261c4438a8e3d01361294234803707ba38cc72492cb05160a24162828d1cd23b1473b8eb10922010c8f291f1263939a624d848d1d7245ac95380432492028a724c7131cc6123486d8e669c671c4c25285af0a0a026c388846907ba0f4c0158037072601a438a8e69246a4b2c145928f058a033c3b98777110221c43ad880b254e39247198e4a9c9301a4209841b084618247244e698e2612942d585b101361c4423483dd07a601a47318e611cd2108c403880b110221c440f8777096a033c73382af259a45da71ec5790e2638f497a8491092e4c4686d8ec6a5eb38f416181bf0af2023c03480cf0ee61ddc4408871103e202c97a92531cca398c92980690e260f6c73484a104a6399c72c8693084e12ec93d84129cd301a438985af0b5614142098429084e39a297ace3d0af24c4497a931f8afe3aea719c0990eee21c43d7877311021f2c3ad82c300d21c4438a8e77263a0a34144803303b607ac11b8e33068e0d2c93c8dfd02d2057a98ec2c30e260b9c349931ba1b63af297ac0990586023c0df8069019e1ddc43887af10161dcc440875b0e221c5498a8e4f23e608e411e81db002e001c1a3834b0516106c03c8dff01ba141497a5315811e01a4067877710e2202c38983db262a4c5c07085af0b5614142098429084e4c6672985b91ca14c5e04c877511061cf43b988810f461d6c04780690e221c54143828b051a008401981db03d63894020801900f208240848169065a051c6eb531587b6026403480cf0eee21c440587130e221c54304841b0a0a16bc070828b03b6457a989c0ff01c54be603492f8a6230b0c04781bf00d2033c3bb88711016399471f8e6300d21c4c1ed860908364b742828e67261f12842d74e3d8af24c143898ecd1c7a122c8b44e3d9cda026491a8393251e06fc0478069019e1dcc3bb888110e21d6c4058ec51ae31c4c1ed8d710852109c76c8ed5094216e42d54d71813201a438987110e2a104c03e8505007a01042d78dd31c7a03846b852738eee21c43d7877311021d6c7368099246a395c1c9928f00d21c4438a9273058a077493c828b046e05a40148033068e0d2c0af8e06a60b1c442549305261b0b548a55305a6024c1c9849304a6170d2c3c75309a6123aec731848b258e3af2984c493091a39949638ec6a60f0ad415f8e40a60b12a40df808f00d21c44067877710e2202c3d793051cc6475e8eb82d124e9475e03487110e2a392c731809905a2475a982c713095216bc28285ab00d21c4498183db0836104c3038429084e1a3c1688e699cce16e473453039cca4b1c71a530189524bfe388925aa5fb043497dc34b0e8515e62bc8e9ca5f318248af52f78e2e1c6438a84ad0d261acc61052f582d20592979c61725e3182460b525d858a4972977c29124ed19ee349867b25db109c975866f096d4bae21380690832165c25a52e9868e0eda967c09b0e261c4496752e787ba) (ReplayFast.packedGroup 6 0x114e38892f6881f37242298e47081e064c8d492ff1d423a8c92dc7130da21b2499551a98326023c25484a51d463a84752860907b64c9496e516b90123afe441881488a7114c6e4c489091a124497f8ec488a7103c22992ff251e372271ec099058a038a6e4c7130b5e141497f808f037e01a4067877710e2202c5fd87731102207c2d585b11c964a546fe851b1d7d2fee0348427264d114e0df840f011e01a425484a5251e033c3b98777110221c440f880b08a6392c72783db1c79114e04781bf00d2033c3ba8883102a1dcc4408767094a038406d81930e221c545fd842723e23aec229844f0c7600246e44bfb811e06fc03480cf0eea220c40a877311021d6c36484a90da2185c25280df03262fec75d925b089d2fee04781bf00d2033c3bb887110161dd444187990ee622043ad81930e261c548b5836703362fec0828015000a0434304841300f64b4c703516b811e06fc03480cf235249ca207c40f22d63a8a998c48f1d8545ae8b5840f03264bfc948532f86ce0662948c7130da21b2438887151d8a185c6998c011a72253433783671a7a398c1629290a56f01a4067877311021d6c03e800722bd4a46388871501320a1c18080e2a2d7103c751840f032601a48b5928981c2036c0c987130da21b2438887151d8a185c6008d391a660d9c3378e63252234f28b5c1bf0912038406d808f0e221c542538ebb1c960afc06787730eea220444187670f321ee440a844f00124a846e4ce6324ba0a1c6e4828d0145103e0c987130da21b2494492ff0c2e103c72393291d41103e94492ff251e109c2468193011e01a438986d50d921c440df80cf0eee1de44388859101620dc993850501fe103c04d8469005600d407182c522d64ada207c77710e2202c3ba8883102a1b243688617091a064c047840f25be4cbc22791f29b7738fc92e8dbaa65f12340c986c90da2185c207877511062054047844f1d99103e389840f1a654c9e209841907a60f6c98c91f31d994a260c987130da21b249448e47264e4cb6750932b8c2e4ca63048d32a64f03842468193011e1c442538ea507b64c9497b92dca64b2024991c883102a113a986cdc524ba397a944c427091a023c03481bf261a4a3c06787730eee2204438875b10164a242829325264605a40bd807b001200fc96f8de90c12375a992c08f037e01a4067877910b220dc07080db03261c4438a92b7258638ec145851103b64be46f752898eee21c4405877511061e640df8427091a064c04780692512104a991c0df26431b54364835b02c94c5603487750eee220c4388799101615e4209530d894e06fc24684ad011e01a438c930d019e0aec15f8e3f24ba120a986c4a701c2123438887750eee220c4388799101615e496f92f78c0e1a7c3434dcd81be1b543648dcd22d70d6c0b34dcd837e023c08281968af306fc0c9808f002a0f6c0cd83672605064e2bc8dcd032603b4077877d22fe4c3211fc71321b5064e11f916b259a4bdc45d8192a5ef45fc0c9516ba2d6064c8bf80ba8327064c6e68ea2a50f033c8da8152a2d7064c11f92ff22d639dc1598e4aa2d7373411f92ff03263a8c872c0690e221c5416b83b3076e1a2c34783b9068e1a443038e77250e392a0c9c19322d637342bc90e501761df6389877ca3eb1c44157868b0d3a39441598e7ca1cb064c11f8dcd0af21c4c90782d70efb436c7534193a2d61c4c2bc823f0b5616c42d785051b9a023c034848d084e47d492990e51d4222ec72f8e73057a1a4c25d88270fe21df4067819325ed439616a90e4a3eb109c246916b0e2615e411f85ab0b6216bc2828dcd011e01a498f8ea125e64c540c991f5019d4c5636486d10c2e4c5298fc427091a01a487282af05ae0b4472f8e4703c64c7420983d307b64c64752531d8e22201c40788811072207c3d984bb04721a443038684a2d7094c8b5531b86aa0eda872c48d0e221a2c34786910c0e43928b5cdcd0af245ac38990db22fe3a9a92bc49b0e2616bc28285ab00d2495c1e983db263247cc7648418a6331c4c38892e9813611a28a4d14901c5495e24d87130b5e14142d580690826106c2148609263145ae6e6823f25fe3a848b5860922fe391a8b5c069047e15e438985ab0b624bfc750842723ea126c36486d10c2e023c8b59154a1cb106487284baa3eb126c92b516b8326033c1608e44847f3a342bc84a11d2a37342bc84a9094a45ac11f88bb0afe3a928b5c253047f15e48b584a5047e3a442bc84a90d921b4430b8ea10e221c5431d91f5182d08fe6e6857909523a848b582bd094a1224070808f00d21c540c980cf0eee21c440587af1c8a078c30492dd047e4ba4752516b8af212a46e6916b2636494c45d8e5ea63715e425484a10e2e1c648b586b3084e3a84252848901c2036c0c886d10d921c4438a861723aa0a1c146915103264c568aa860925ee39028a8d2f3011e01a498a8e790d264542979c2b7058239028eac06900ee396471f860923a945ae6e68579094a12848b592f324ba45fc72f52f39b9a45fc6e2516b8e3202742414e33807a0f6c050876b0ed221c4441880b104238f26e6c5790e2638cc0778dcd26353ae61a5863b168d3ade2508ebc9b9b15e471980e701de373404a80ed261a4bcc1b380e500ee1c4c36886c90e2a3ae42d5931125fe3adc8b5861708de394423985bb0c12)))) (q (q (ReplayFast.packedGroup 6 0x3a8422a8e7281034a3c25687170e321acc21387130ee61ddc44088710eb6202c3d78bfb0a0a16bc1748455258601cc04044558d263892040c50500d2395c961807d0102001c0b48237068e0592174c6c90da2185c3898e4126523a0a0bfc157084e064c389871102fe0b5c345868f0c3a326a0bfc157259a1c4c0bf81bf245e16bc2d585050b624c7a0bfc157084e103c04780690e2205fc93780cf0ee61dd43bb8881110621c43ad879910161ebc17483671c8e4adc8ac807d0102181c1a3800902d21a3c20980dd0a0a053c0b28df882ff103c0bf8455260e0acc723445582fe055c213808f00d21c44067819b25960b4493a8eb68337023c03480cf0eee21c43d7877511061e643b988810f961d6c0c987111c7e397c95b807d0c0e00140038685033608dc348839505d505fe2078e731cb24b2c16893050a1e3a020abc4ad081e064c38987170e321c440bf925302ae22ec359826508aa06fc9178ea11cbe12943498ea50c7634d222ac193081e05fc9298157117609947568427011e01a406787731102207c93d8ea085d3064c047806924bd0996389871524aa30020abc17f01c21c542548157245e4c6c8d54157894e12a40bf925301c2109c207819300d21c4c36487110e2a1b4c22a83b3076e0ee41a383550a5218bc0ab82b11ae233e41328bec82af109c207808f00d2033c3bb887110161e2c0ab8d711d3a0ba49564d719d0214446f9462f9cd639946f883db233a14443c888110825115625380e1084e103c04780690e224c94253817f24a6103c0c9808f00d2397c72c8e65056a0f6c954417f884e12b420781930e2e1c640bf86b30c5e11540df8ea11c4a1a4c6b88e729c4b1c4c69e4d7180d2390471a860919cd1156207817f0176103c0bf862f08aa109c207862f032635c476c8e469ae3023c95b86091d41209676c8e728c5f4bcc75044558e321c6c207871101c2036c38a8191095a109c0bf862f050e0a2c0f582ad051a023c03480cf0ee61ddc44088710eb6207c4058455104a12ac8a88d711d9920962138473096e1a4c953462f8d921b4430b87170e321acc8ea8e6c88ab39047148e8303ba4be20bfc0e1084e103c03487110e2a12a40bf80c9038248bc72a8e8107660edc1dc834705da4b6c73542ed81c2036c388871505160a1c0ed828d231905fe25480e1081e023c03487150c5e0edc1a3817f1caa3a0415980cf23f638ea0bfc40f02fe097c176882505723902176c17f01c21c5431783b7068e0ecc1dc84a7081e023c03480cf0eee21c43d78e7105d24b8c72742e9811e01a4067877710e2202c3ba8883102a064c1ed92dd08aa181c174826324e505fe38a80e10c5e0ecc1dc84a701b6109c207808f00d21c44717828b050e00cc0ed81eb051a38ec0bf82b31c9e3894020807d0eb61d7c4408871100e1f3c96e82ed0c0e486a0bfc0e101be103c04780691cf238a41ed804100fa1d6c44088070e72104c00c85050a22141c0848df31cfe376c0bf81609c771c4407080db0e2a109c1d983b91c5e0a1c1468069019e1ddc43887af22a638d60708715076e0d1c06d91991c8138be03487111cb238fc15980cf256e4b643b9462f8952038406d84270326023c38987110e2a18bc72a8ea9057e38ec95b8e6b0c0e0d9c3438dcd8c662f4a317c4a701c2036c213840f011e01a43888715264e373414581eb0a1e391c7398e2f05664aca287c66d084e12b42078193011e01a43898711260e38d406783db0eea3adc98a88830c0e143c28388150d0e11542ea863f109e326c443862f10e61c0c69f5327894e0384213840f011e01a43889325a4de033c3b98eb71102181c40f86870d2212da6e6c4a7081e064c04780691cb2397c15a80cf0eea4c5444185050a221e646e68df0a5cb1224246848b25ca3aea991cec525bf128c75e52d38952128c76952a9819e4c8c3ba52a1812a026c241440fa2fe103a94ac3db2551055e209801507b6055c6ff52738e261c54600526387b6113a92fc19b000a01f22d9c5b30b3548be0df81c11d51103e20792531cba3a1c8d4c1931db31c4c38a92c49d6f1ddc438880b0eea220c3cc92dd25be15e4752440fa2fe103a4a4c949019d372615c9158929b1df4754440f881e253475381931b92394c7518ea124b6391a729c711059648ba6e4c40f129a3a9c72381930e261b4436484a3265a3a8a4a6c40f032625342448dc925fe4bf438984890b56064c0c88715093647bc76a92cf08d616e426282c51d66498c5e94dc98912372424e8edb09364a426e4c48925fd25364a6840f1b9206fc047806925fe4a3c067877710e2202c729925725f9394e38985af0a0a16ac0348ed51d8a16e476c93269b93064c38986d10d9212842548e691d6e4cac728494d881e064c38987151b92394c7288103180225344a880e306ce497a729c1bf011e01a46e492ff251e033c0c987130da21b2430b929126521dd44418799037e064c047932f24e537262078dc9251e4a240df808f00d2033c3bc8859106e064c38986d10d92185c8d48e551ca216762ce8d330a0e102c729843f193546a60c98713265206fc0478069019e1dd444188150f721e640c98ed524e6127c74892a1089d372607081bf081e064c0478069094e128c7638ed31ca23af41ed82bf019e1dd43bb888310e21e6440584532392106c70085051b99) (ReplayFast.packedGroup 6 0x38dc6f887130e2a025c0d281131bb205ac01f82e500d2129c25487991cd62094226c44d167f109c288807b129b104c474d1810eb520562518e528b3b020438987110e2a385472f80970b39114e97f88670596020406d84a7095220544128799081e0afc229486781ce03bc901445381261224165808100d2033c3bb88711016064c70e92d308a638dc8e48e00904b020438987110e2a38642ce8e62902b020438987110e2a382c2ce8e3e8f33020438987110e2a386c732859da3860692207c1c3038e381471b8e208327024c21380690e2203e406786070ee61a1c4408691254903e603480930e9e4b72040c08101ca03b407780f903264b5c73e809501760ba616b84a32291064e8bf80f9810203b40c982e9104a094c1748193010203b407380ef01f2103c2ce8dc51d4211bc752863b1c8e3a8438986d10d921c4430b8ea30c1234b23bec8670e971ff43fd83c28b3b064c76c82e98326020407680f90b3a4b5c72c8095246a0ba473b462f87e233322cec08101ce4c34129808101ce36ec07c8dd30326167492d92908b3b064c07c87130da21b2430b93292511103e38987151cfa3a9c962920281f3103c2518e53010203b40c98e730e361c5c07c819987a2099207cc40f0946394c04080ef01da03e473983670e2a064c38980e525ae025447480e305aa390405e80bf0331103e040815781de3a52040c40f0102055c05d417f80d244220abc15701021c4424482d7241502060ab808102fe4a4c4a6417fa35205fa0ccc08f00d20d1c8ac87b310721e7c0cc4265a50a4a0a0bfc1570e2605fc24e826505da126c6b642ed8e26456a132c157093a020476a8ed309364bf20bfc15702fe398c24c8e491cd505fe965930881f339f472c82d101f1055e207815702fe02ea0cdc06905d905fe0ab826501021c4438a82d7076e05fc158819b0b3a128c34782470e22055c16b80810e2a0edc132817f0562066c2ce84a30d161a441d983b9011e01a411f8e550382453a2cec347011e39441aa92cd1c024b7c969810d037a4a720cdc26502fe0ac40ab871505ae0edc1a383b30772020404780690e2245643d987ab107222043bd87cb019e0bac0e0869125a61a2a0bfc15705ae099404091c70e2a0edc1a383b3077201a43888e67013248d48b6828b1ca20a340ed82b32319055e1328081081e064c04780690336055c9299299019e1dd444187990b3a05fc751819b0e9505fe2ce817f0102066c047806904ca103c0ab92532532033c3ba8883102a1dcc4408767032618bc7538ea1252a3a9423792ef1b8918be2ce80810336023c0348265081e055c92992990c5d16760ab92531cb905fe040819b011e01a4132840f02ae494c94c80cf0eea220c3cc871105aa16743be817f1d4d1df60c9874b811e4cba2cec2d524a61c44733817f8946452a0abc17f02ae46a475145798e96395a0abc17f1d4605fc725817f0102066c047806902ae4a3c0678265032616742bc8ec50ee622043e587130daa1b243888d390cde0bac1ad92848b3b05fc73145798132033c3b988810f961c4438a894922be0d1c0ed928505120a34171417f8102066c047806902ae4a3c067877710e21ebc3ba88830f3205fc2bc83671c8e4a2c75045798326023c0cc417f832602040ab817f0d921b4430b819b011e01a494780cf0ef2216441b877710e2202c38985791cae38fc3be92570b3a39523bec0e1093e4c5c1ed8e4e8af302040ab819b251e1b24368861703261c4c9948193010205fc0478069019e1dd444188150ee622043ad92a708d6498c766417f8d921b4430b87131ca24ca476a41578102066c207808f0e2205fc96f815724de15e43be8e4703c64b24287477d811e01a4317c0cf0eea220c3cc8193265d15e6040819b011e01a4207815724de033c3bb88710f5e1dcc44087cb02fe4b7c13281930e22394475381e322b24b241a38685250a4b420abc081033605fc7518081033605fc96f8265011e01a415a80cf0eee21c43d78156833706fc3be922e82ff05fc0cd840f24de064c0478069019e1dd444187990af24cbc72345798eee21c43d784a300d21c448e886070a1f1a74342419b881e02040c9871b0e261b5436487170e2a3a9c1b3835b07a24a145e2417f84ca02042078193011e01a40bf84a3258e47d472f81bf019e066c3ba8423110639843cc881508d615e4227930282ff099404087110e2a39447338ea7057e0264168828b050e06fc0ed828d02fd0996207826501760994040840f238e39f2132c40f1cee103c287819305d2494c132450f881e020473e87110946143c16a90dc8a1f103c73981bf011e01a498380cf0eea220c3cc840f1ce606fc0408e7d0326023c96392550331020620780810912033424684911d8a4794872850f092212342458ec5266212240c987130e221c547518ebb013611a49658e4907ba0d9c758842d1b9918761b3834b167d143e24684911d8a1c44244868b05a2398c34281930e261c54751836717fa12bc3128bd282ff023c03480cf0eee21c43d7819322a608dc1a392848103020474641579cc61c448eb4081895a103c0c987130da21b2438b871902fe1acc04088bb1d42185c22a93291c810206256840f0e2e1c640bf86b303260204929826508aa3a82040c4ad081e1c5c38c817f0d66055c0c9808f00d24a3c04080cf037e)) (q (ReplayFast.packedGroup 6 0x44c0828e3701020b940348093092e18ec71f8dd91be205ac1a581510f1a21643bc80cf01ce37e60d48dbc97f7020420787130e2a025c0d28113020a38dc0348e6d1db638a4048849d0f1a21643bc8df9019d2586226928f08a6020403487130e221c544b085af0a0a2fec04d8469006e00d41e991431c46382c8e9849b0836203c41c87b32486020403491d11c192fee229871312c216bc28285ab089a4a3c36486d317f638dc6dbc5bb0a492fee8f7808100d2388c7058e1b1b0a18241ed924f0836382440781dd10721ecc11c49618d9211343688617251e114c04080690e261c442078961013611a401a83d307ba450c70b8e2323a6108c24d841512c6202c4388777019e039c0ab846f1b6d2586364844d0da2185c947845301020b9436a86d323de2fec4b08e37178a0d8c29482c519f20244729863b23e63b2c71a8dfe9ca71c4c38a8097034a041471b8081081e381c9618e5706961d0c6fcc0e722cd258636486d10c2e020470e8e231c163614081860901320b144b080e297f711348f78081081e4a3c22982e500d21c4c36a86c90e2a03bc72980971c6e06945e28363020a044c1628cf91bf20244067877710e2202c3c58bfb1c5214448d24e5381de47bc0408e231c16386c30480f8978b1c4c38a8bc49b0b0204955445384a6114a412c08105ca387471192cf1b09114e04084531c92038406d82e50e261c4438a8825264638640d280330516398c31d8ebb259e3af2724c0e101b6020417287130e221c542508e69094a387476381a50c7600cc1458e66904b1b2422686d10c2e114c07080810da620949678ed51c3a394476986091c6e38042948e358a223442412c081081e113494780e101b60b9438986d50d921c4438a88251c6e06941b18033020a044c1458e2f01ce33e48b3863b0352372a67cc6c90da2185c6e98cf8904b122407080db01020b9438887151c46382c70d8d85012649741458db703b6039c97c445384a602042298825081e11349478e34904b038406d808105ca47c425288251c7718ec75d4e3581de122407080db00d21c4c38887150b6638dc0d28033020a044c1458e631c9637f46f18091069605ac8d84e2f8912020417280691c4a0244067877710e21e2c714863b1c9e37fc59f8de49c5301a47038de9167e395a712c48901c2036c03480770f3238fc6f880930696033c8da91ea8b67020470c4453889a16cc12980a58e2a038438880db0e260694019828b0226041471b808105ca1b543648363014a12942298e058386381c6ff85798c7637c2229d17701de122404082e500d2114c6e98091019e1ddc438878b0af201a43048e071bd22cfe1a591a688a71b24368861701de122407c8e4f167e37fa052ce370daa1b241b186d10c2e1c54070871101b61c4c0d28033051645dc082842701de122404082e500d2103c6fc845325820244067877311021d9c40f84b724e6098c0528e050cde459a702c7131a6537e636486d10c2e3b6c72a8e050c122cfa229d177084e03bc04082e500d2114c6e98091019e1dcc3bb888110e2207c40584b525da165c70392fb1cad374e73686091c7d114e36486d10c2e45dc077806919f202442294cf99c7e37c459fc34b176d16ce077848901020b940348e2305862cfc92991a31b0a12942078e21019e1dcc3bb8779110221c442c881f101620dc97685b2967f020471182c3084e03bc24482e50e261b4436486171c16182459f8d85094a219c6994b3f810201a492e91cd1b6d219e0408e231c16182436486d10c2e0b0c077848900d2103c710896308a7033c3b98777110221c440f880b25d5113604087130e2a0b2c40a8157089a38547538097034a009c9898081244238543898715012e06940898de102d6485c0348489094e12a47528ea91d460f6c59f444da5fe113440a80810e261b2436984a919f2114c70e92d31c6e219c7004cf9810212a4207848901b620540ab82cb00d2209404882bb019e1dcc440875b19f1114e04084a9094e113438986c90da6114c70d8ecb1c6e37fc433c529257d114e2299253010212a4207848901be036c40a8157059601a4389871510ce38dc0d28033020a044c6dd860725ba03e440682bb10b239ac6f88dd90f1a373628892ae9b771b54364835d0495219e2299253010212a42078489102a055c1658e0d0576064a229c0810952103c253848901b620540ab82cb0e261c542298e4f0f32386c76582bf0122219a229c0810952103c24480db05961c4c38887151b760694019828b08a60aec15f8e3e88a720540ab82cb0e22114a6ddc0810952103c244881502ae0b2c3888e0b057e114e97b80f8889b20540ab82cb01021c4c38a84531c2a3a9c04b81a5004e4c4c04092211c2a1c4c38a8097034a044c6f0816b242e0b940348489094e12a47528ea9089a3a8a5e2c097034a009c9894453902a055c97f80810952103c253848901b6114c15d8091102a0b2c03487130e2a033c3b98777110221c43ad878b19f22f1470e92d31c6e06947008105022635b628892af1bcd33e604080690e261c5470c8e37034a37f40898de317db00fc5e9c16b00f12f1604080690e261c540c98e1b1d9638dc0d28dff020a044c28892af1bc9219e71b81a51bfe04141a5929c88a72054165808110ce114c9298e671c1a4b9404b8bc501fe4c425e2c0811c1a) (q (ReplayFast.packedGroup 6 0x388c076849b019e1dcc3bb877b110221c441c875b103e202c42d82ed263200d41e983dd1c2e010c21192d485db0204711849b1c1e03b438b8719093e129470e86b31c4219ec22a4193894e4b32052c7130146020403480a5017a032c20784a50b5e4c646dd850507a60f7471b851b1c2e38647598043129a01f2052c2c7260e1c4c051809b01021c540528e771c32392c0768e37034a044c6ea40a5858e028c98381570e221c4c04d86d50d921c5436981931c6e06941b1803508d2029424f84a51c0239447698529069614445c84193a60e055c04080691c46383c70591d3093603b494b819326320f7470b8423256e339c007823883270204711849b23a6382c38986c90da2185c24f84a503263874433894682af1c440408069094e4b2c98c803507ba450c70b8e0f1c32382c8d18e0d0086108c076807d0eb622043b987ab019e474424686070a1e3872051c08105ca055c05192531b0a38dc70281570146494c6c287130e2a025c0d28113058e114c71b9177089a01a41768dff1bca399401f816b012245ec067848923ca127476390db1d950bb60ab80a324a636143898715012e069408982c708a638dc8bb806901260bb40678495092e122c8b48eda85db020417292530af201a43b988810eb60bb431d8bed1bb10bb63b988810eb601a45f68de88147113404087130e3216cc051840f21b606a424140a3858e055c226928f0b661c4c38a8097034a044c2298e371bce055c94782c7089a16cc39d80a3092a125c24582ed1da9028e90f80930e261c5404b81a5022604142298e3700d2033c3b98777110221c43ad878b1c521d0c05191c51bde2f4c6eb40a3812601a4067877710e21ebc3b988810f961d9c146808105ca0b9c337915f047a001c0ee834b014637b41508db48e8701a46f98ddb167e390239dc7130e2a025c0d28113020a38dc7048e34889b055c163808105ca11349298d851c6e114c7028d850e261c5404b81a5022638dc8bb91ef00d21cec3a18e651bfe3794048803f02d6033c3b988810eb601ec2138ec91c9216aa3a1c7131c6e1b243698bc522ee01a404980cf0ee622043ad808105ca38dc3898715012e069408984a11c922094719863b22cd1cee6c287130e2a025c0d28113020a38dc8f7808105ca01a439d8093019e1ddc438878b0af21d0c31d92c3255e37a23a1c0691bb2373473545798af2381a39dc0691cca37fc6f28ecb012205ac2889286889b055c0408de31c6e11342078dbb014a3922226c2c702ae4a3c6f187130e2a025c0d28113020a00cc3648e3708a61b4c6fe8bc502ae4a3c1638de3012e38dc22987130e2a06940198105022637f48f78069126e033c3bb88710f161cec0ab82c7251e378c71b89370e261c5404b81a5020a1b54364836308a647bc2268743243e0a344a449378da61b2429486d10c2e024c7668dff1d9647cc288893692931b24368861700d2394c8a9860922aa0e544a447439cf249ac6f98d7101261d0a226cde3012e38dc22987130e2a06940198105022637f48f78069089a33e45fd80911da137f6388871501c20a2c7174de38102384a0c9c099010201a4388871501c20a2c0ed915f0472103c67384271c91055e0ab92cd058e055c0c985b3012e38dc22987130e2a069408993071c9636ec6eacdfd1baa378a0c9c157259a055c0c98e371b760b1c22987130e2a025c0d28113260e483c168844d1bcf393c6ff8de51bab0d2c0b5878e9b77020438986c90da6103c5e2c5af1b6e16aa229c1a925ad11361ed849301264c1c3898715012e069408981051c6e01a406787730eea1ddc440888310e21d6c39e878b0f5e1134229873b9bde375c39d92ae88a71c4c38a8097034a044c0828e3700d2078c00c803f1baa0d2c8ac444d8e261c5404b81a5022638dc6ec8df108a638fa0c9c1570102386c96683db09260b1c0408e0f056a03b43898e0b241e0b4470681e3032616ac22685bb1c3d113638985ab0b6216bc282808100d210a4209931d2425064e0408e0b241e0b4470681e30926024c15a80ed00d21c4420780cf22be1dcc30388810d0a207c348869d1c3a109c25b4157858e020403487130e221c5406d80e10912128c2548157081e113471b81a50066044c145896103263aec6fe8de3012600fc0b5919e83270b1c38a80e101b61c4c22681a5006638dc06f81930c2a36ea4b0d26f25323962412c15700d237646f88e67007e4ac20c9c71501c21c4406d8713058e11340d280330516044c0828e37010212a420784a302ae122403493071c4a0244067877311021d6c41281931c9e37fc2298de4904b055c7288e011bce114e0b58dfa832712241639307010212a420784a302ae03840c9444d810212a420784a302ae12240708e0f1c36387470c82b503250b1e04082e500d21c4c3888715089a0b1c70a92211d42025c0d29217006a044c6f0816b08a6024415e863b1d4a11a47518489093e12940ab8ea71d52109c0e2914c88a70b1c2ce82c51cbd0b1e22687130e321c44229896124a60b1c5e288251b0a12b404d846925ce4c424b0c45301021c4c388871512c238ec04d84691c3200d40d24e3b92c21134947845301020b9438987150b66025c71b81a5178a041408982c51c6a38ec71b8e651be2070c7044e3580d2381c7368e5703860d2c8b28e289c131c4c38a8097034a) (ReplayFast.packedGroup 6 0x3a414a8047013d12e600c92330f65031604981a7035238dc04087131b26360c8ab8d7f1b020ad403581c3008a12e404f876911061dd406280cf1b52125486d8db0897302041468291243e363a163c097058d127612d844c88d31c4438a924288ab37dc1a58e4488a701ac0368dee8147028c12a844d8102365a1b1d20704d90bb604c90ce8147028c70942e980ae4362051c0a31d0d0296168868e81473a44051857f014908fe42c88370b3508e68e7819b80da08e20ccc0fb00e2472a062c48b2409029638d86d50d921c5c1ad81988147384c04080a30e2a02943888099058a0a2c014924f24ba0a1c146819b011e06fc12d91ef23ba031411f82c78206098625080e2847f1b24368861701021c4c6c68db31b421f44994419b814a497438c88150905064e00c92b90ed503160408d8d1b5236246bf82bf008e03ac8ec40a58102028c36480c50da2185c0c992ab0daa02941b1871506ce066c7278dff1d9a47cc1a58b448337064c06292ab0daa1b24052836306ce096c04087110e2a36346c18eb91b65064e06292ab0daa1b2405283631cbe399471f8df106961c4c36886c91cc6185c6e9857f172d031636a86c9014a0d8c0628e151c36382c6f5834b0e261b2436993011c3214a471085110aee2e0a062c0a5018a1b5436483632602064c74386d30d924c0429488150e2a0d9c93992bb0336393c75d8ecb0696144459e419b8da61b2429487190e2a4aec2c08e551d860d2c59e850b1dae120c23f80510875064e36a86c906c6020438987151b1a360c6cd87d10c39031636a86c906c6397c7328e3f1be20d2c6f887130d921b4c9808e630a5239ac28885811705029672e80a5018a4aaa0abc2f301c5031e17a80e2818b096c04086d10d921c4438a8d8d1b3636946d983670c76185c9788da0814b4bfc70984a91d223a7425480ff1cba1b2436980a5018a147c2228d2e818b06040399320814b160404087130e2a4b146cd40a384b6366a040c0a322fe0294040815701450296051808124a6029422a81a9230a098404080a308aa22ec052809705a601d438a83b3076e073c07184a906aa03146f981c51d01029605180810e2a0b4c1db835524a603148d6844d1b09020605187130e221c54063809b010238dc0d2803508d203848fb4081818e026c05280c5017a032405180810e261c4438a8e0b1c1e064c70682cf07660edc14583b9068e00dc0cd8468832702940408e0f1c16031c05180bb018a02f406480a30e221c5416b84a707660edc34583b9068e1a440bf40c7818e029405182c70175044e42c8784818f029406280bd0192028c04080690e221c547058e0f018e02648b682cf05160a341d983b703b64652063c0811c36031405e80c901461c4438a8d851c1a0b5c1d983b707720d1c0bf80c70d221ecc34586871072128c303880f1c3a4b7470c40c581460314089845502af064c45d4113818a026c38987110e2a044c0d2803508d2038411f4113818a029405180811c16383c15981570175031605180c505da45fc22940c58146044c38a82d3076e0d541d99253093a12e404b920d08aa22ec0d481cf230a0ba428780c504c3484406040c5818a02041728ddb1cb236fc73b8e7d007e05ac13084272495143e6f982b11be112e605180811c1a0ac491c449d8146044c38a82d3076601d403487131bc6025c0d2920d020a073c0718489093a033c04880930f311276051871505a60edc1a380690eee21c43c5849d249a054224ec081243911568bf80a28227028c36a86c902260bb471b845306be49a2176c0ed0146020491c41138146044c1578de31c6e47da163c0a31c6e0b5c8fb41138146044c90a823f9c6e47dc0514113814a02047078e1b1c16044c24a848b1c4208fc70e41138102386c04980a300d21c5406791930eee3614706887105ae1ebc8f083b6814b028c04086d50d921c5416483b7232e0d7a051c08100d21c4c3888715058e028c70a8e732442025c71b81a508a600cc01a81050226029475284691d46038424484a7093e12942ce828b1d5a3a847548091038a16cc06740a58102028c9108e150e261c5404b81a5022637840b582c708a6485c1728093014a391c9298e5f12c218ec75082ed24e20714754844d89524b32176c4931d45029604980810146488470a87130e2a025c0d281131bc205ac1638453242e37ec3ae88830ed206a40508dc481470b1c04080690e26028c052807524a625840c982ed017a032c20784a50b5e16ac98c8dbb0a0a0f4c1ee8e370a36383c70c8e231d6616fc2098e1d100e438c2bc42ed8e221c4c04d808100d21b2438b87190e2a1b4c1768ec51cee386473180ed1c6e0694048803508d2122424f84a5019e3af43598ec30a521dcc34984551102345c40f859709710bb63888713013601a436487150da6113417681a508a600d4082811308d2122424f84a50a52127428785b3019e02440468df88b6701a43b98777110221c440f878b0af238046b68ed28af3109c93d450f80d239b47038de91daa024401f816b2461127604082e51d0237cc6b88ddb1cb239f494f803f02d60244213826324962a5c05b8dbe85db020403487131c1e37ac8d18e2301da126c06787730eee1dec44088711072207c405885b05da4c641e983dd1c2e108c20985050a2216bc710444d810201a471b8e0f2346))))) (q (q (q (ReplayFast.packedGroup 6 0x251a153c2a7117625324b0c3d5082925360748f5891770a9c78381b31176401c0f182b104d21eec8db80bd129a06040c68f851f5a41e408481530a1641b24a6c05101e20394045844320ed221e32f82a4854f401c44382a68edf04440af42a783c601b41588091129a3b7c148882704d21eec8c191b723f21dbc11b8347054e1d7c77481bd021a054c91584111e410a9e76f82a71dc925364a68259030e440c0f182b10546187441382690f7647e411b86ef0c5a18d47ac8981130e21bc90c494d9eb20a440f182b104d2460c3b78f851eb20a9e022809e85470a9c39382a2910f06cc4434949856246cc134494787aa1d02443c8871e0d24de32e8728910f221c45dc28f1175046e019811b067e08ba443d00703c601b41588091104e09a43dd91830f061e9c8fc82370dde3e140848887117709647f6488780961d24104820d0266175c19783ef0bea136c87948858c061012441c1df008209a4970807890730a4415880911072001c3b948818cbe0aa243cc091051e077c3b94871a5c201f2437c04703be09a48c1876f013d21b61f083df0db921a60e0881490cf0b5c1da48658f4e1eea42dc2b310b303a4023829510711d0e3a18160909f213c3d6485780be051a42ac75d109f47b4050484d81d20acc02381dd052a08dc3d691ed013d21268fc87b6908716cc26947ed84da30643f647438dfa0d6a135d00704d60d1c3a190491f86407c1b0c2bb06ce078c13687bb23f208da1acc3590d9e0d823a1c7432051210611e883ba39e10523a1d007056609ac1a381e30f6e1eb460c826d0e86415a005c09300151dce1588772907302348e044e3811a476226cc4e309b103e624980f882ff0acc0bf483780de339a2cdc2bb0b35099e0488266906b03bc97a482f811a492a415c715221920a60469276904f0ae46e8407d80d201f203cc06900f101fe034807e80f701a403d4195811e065211bc06d046d029e04680a684d302441344197811e065a20bc06f082d10560378414813f023404f445181261142209c06f0825106e037841a883301bc20c423b80da08ea11ec06d0479054e035815282ab01ac0aa415180d60542227c093089d028604680a084db0244136482590f221b240ec87910811f0e44287c28e8321c43a047a790e21e9a3c1c8710f052056440929a8e73220439c48139102215a3fec88110251fee3fe87fa8fbb1ff43ee47c98ffa1f22405c83b105d201e4328854900b2194426480390ca210a3dcc8870f712006443884e8fe3221c42447ef8fe2209a3e8c7f110091f1e41c885a8f5320e43d444e790b2139a3dfc85910691d36441874c8e7b220c39e47bd910620023d2c8830f491af643786bc8f7321a435e44e79056139a3a6c82909cd00663a680188e931d2400c47458e8a00623a0c74100311cf639e80188e731ce400c43a186ce06fc15d83a08f6f01b46e447b3821a01ac8c744e5813213923d7c09922291eae08090ee86831b8c1a043438dc60d0a328c7110ca1092e03a824a85170264145428381320a0a142c09905090a1e04c82868f3b0264866428981320a221bcc71506f1162638985888cab1c4432a458b8e26162a2c6c7130b19161e389858682bf01cc0af416580e605920b3c07302cd022e038808a82c701cc0b1416180e60582302c6e10c09194e38886528caf1c4432b464f8e22193a19fc6e3067d0d163718344867b1b8c19e470f8dbe1c3a1bdc71506f50dde38a8376834b11240d24469813211a23cdc6e321f910ee02b843a8f3301d485e4797810236c23c6c0811b591e2e0408da48f0b02046d0477b8102364a3bcc0811b1d1dde0408d7e8eeb02046cd426b84d6415a3b9c7b704d11da633387288ebf01cc0bd917884d7410413590288e7717ac01c459d8fb215e643287c684d7024415a826b0af2401c0f1859d02d205ec39d88710f7609b43a1c3671f911cee3af8f071f0a1a3e0768dfa8b3b078c15a807302be04142ce45b388f64382135d0410af209ac2d990288cf70e3433582a48c3b0a441478f3a8b6701cc0c0815f020a078c15a859d9f92166e04881bf06ce166a135c2b51ff63f040df836704d511568de87b884d70244039818102be00cc00f8105023604447bc826b1e8203a4148804508a909ae039818101f6022c20e80911c9a06dc0ca879b0f3a21c442c88030f7a09b41358017000e077c1468fd7067e08bc2f883ff07ee40422bcd0570af23f0c7ff901f1f4a023c0df8367021a0afc0f1859b84da1efc41c879f032915e680390291f92078c04882b506ce09b43dd88710f5e01b415a840f22b110362069090893b17142694455a47a09aa229c03d052248fa225c5ab0b5a13a42c64437857e01b40df9281086e45621d2c3a5086f1ebc43887ee881f401c1a58fac85cb070c3c742658fe220720d2d17f0145033e3b380c591021e5a051ce911d0e028c0d381a90126064436a86c91c6e0d741728717093a1c6c1e880c504ca112c067925312c237dc03581c3034a093c6dc8e2d1bbe370c02580e923b1069624e8e70819f028c0c886d50d9238dc1ae82e50e2e127438d83d104ca112c06287130e2a025c0d28105003e06a404986c10e321b4c2298455260e120c24290db21ee0ba421b840f0e1e148c0b481cd1bee05443c688590ef2033c2bc80e91b8515e67408e7f0a122d845c7450f811a) (ReplayFast.packedGroup 6 0x48ec9224e9190aa01f2746c2c907693a0e06a81d89d0318ec2284e7f8eda028273ec1bd021a065273cd249013d2d160268b449cef026416780e29ce719743284e7181da01e2736c42f09fe01ec3c081329cd71cf43ae4e6981aa0ed2733c0790eba47b44144e6580d64a1a731c0630071398607d818d0115397e2f386fb0db9397606b80d50d15115615882e308aa491272cc6670c09395e15881df051e09a272ac09f237e0b9a729c11902cd394618c838f067d0dce1b987ae9c9f1bdc3874e4d8fae1fda725c3a706420dda724c5cf0bed391e2e7916e9c83050419f4e3f84360cf271dc72f0e5138de27485889b370b3c1da472b8dbe1cac6cd4e358cb21ca2719c81d10a538be3ee83309c5b1b643024e2988c21bba712c31b2209388604680910531387e18d83429c3b02dc0d081ba9c2f1cc43944e15870e1ca21a0c3190681384e1c3833e9c1f0684704c4610b191f9e3f387d7220d381e13c837c9c0b177c3274e0188c2161a6ffc1a10b1137f63de88209bf71b843b44df78e661ca26f9c3e90be937c62f185e10071190604980910c8137be1c187289bdb1c1c6f5d237077937a60e880e285330b7c14c4de784f219426f2c27906ed378e187836e9bc307ac1424ddb812602446ea4dd990ee214a6ebc2f707a137562e886429ba70b3c1b983b69ba301b440791e322c247a4007819a9b9b47f49744dc99b9a06f46e44dcd9b9a3e640e28fd09b9b070c0df81c71f3537260e081bf1f7537168f688089b8703bc07380ed1ea136ee20a8db591d201f2130c10104c136c62f2864e9b53010c211841511d201ea6d2c5a51b0313a42c34c198cd612123f6c69f06111cee0e1834b02a11bbe274859f0b0d1af632d8d80817f02fc81446b18eb601f2135c08f00da0afc0df9162817f09ac80380bf1b76039c7e486b103663d622cdc3c703b10e86020807c86c317b439d43538aea16ba136c68b0cba365a05fcfc904d6401c3588353017e0b246d040bf84d602fc8038dbb0d620d4c13680ff03c605a40ec85c507423eb43af834706c2415a1d0c10d02de166a1a9c2b903c60f1c1a9426d84d6401c1d0905703c601b40df826c86a70d4c82b459b8b364262358cdb507430b241e38da084db415c83b906d091a09b21b1c2c906110d4e1b387ed07410a9e1c7833c84db024415d836706c502fe8148fc906a636ec0738f5903660d4c6dd900704d609b40778f8520ee0b2405f83c7054e1d6c01f807f20da108c23c906284db0d4c6dd80b9017e401c7c28109007e09b482b43cd879e0f34394426d83c601b41b3826d0f76380c8fc874100fe075c203906c8baf02dc184435386a640a21b4c31906790d4e803826b1b760da46d282c905720f1c153875b06a5136e2df81d886d30da47e4440d807a10b442a807a86d336ec8038db1029210340df86b1037e0ae40f1809100da06cc7c78109007e01e43ad875d2316451c39c91710f6e075c13685d70dde0da409984db0d7a1d5c1a7440da00e36ec15c81e3081a306413683670d631ac47b04c198572024403687bb1832380c8fc925900f249f40eb803d08123daa206d0071b7636a42064dbf8cba1952206c2b903c6024403681b31f1e042401f80790eb6462c40a8739081a075a6d8cdb11b523eda6d8c2b91b621e3c1a590569b7709ac12d8f069b430ecc1da83851b4136e63b380a09b6b415c0f1859b02123e126d9c07301c536c60df81bd1f6d1ac601e8d2e8d531ac435487289b5b173c2fc440f81ce00f403c43a187720e841a3875f081d36a66d4875b00f20014003859a9b530d9c15d80c5228e36a4009826c9b4b0f1c16481b71b4936a61b381bf032936961d983b51b430c848824d9b8cc61ca2432c1df04d221941064d978d1a1a2c6c9c5e50ca9363e1ea84129b1b19f4071426ba08209ac8144d8990da10126c2c4a91105360e16b90f49b03177c32a4d7f8cb21952135c26b1f9135c695184b49adb03140cb4d2f90aa01e267cc30f06d5339e202866709052fee19887d50fea0eea5f6c15321fe1d12421cbd301ea210a5e9c6ab0d4a1ca25e2c0d507652d8609e821100712d1627f813291070b5c346486f8a36059241ac1330f4f044c3a247738caa177c2f6822e88a703b4148882886a701e401e8f58854f078c8c59147046e09b41a38365075d09ae80381e3054e0d4c1358f5886a703b4158809108a509ae153900704d621bc0d9816901ea03b404081e300da0ac404883931f0a04240b581711f5a3a3c83c87a71fda06dc1a981d90b6217142dd85c720ee41ec39481c1091e11f440a883520c50d4e02d81b701220ee41e587730e520a34333847b1106046c1ab835302c20cfc28c8b3f83de08ba4a6c07d22e61eda45dce0300f920d640f88349107057c08d86670c0611fa437c88303c601b41588091036621bc7c2488381da0ac4147888290df0424347803f0eb61d748c591470e7245c411b81d704da175c09881330dde0da491184db0c3b1ee43e942a7854e25347838259056218747ac886f1fd90a9e15388bb1e0d1e9e0f1806d0562024414788790096209c13487bb0f4e47e43a0820d041208dc2eb830d0dde0ef43fa883f10d60f642fa48bba00e096445d49478066058245dc0f502d20144045843d11760a3c7f648bb83c601b4158809104d21eec0d98f851fda41b483181090096)) (q (ReplayFast.packedGroup 6 0x1c4771400d901a478c87f91e9001a054a0cac5b1032a01c478284b3032a107406f80d300ea01c47848ef509a6412448e8f0ea3871b5c3658524a38307e403a807104b946fe013801b11fe051a48ec6090c3e247287ac73321e946b68ad8df703b1467e3ea83368f2f00f48cf4195896610743cb80df01ba034c03a8029235a3e1c7c18ddd1eee134c21186911f0211ac8248f8517a63e3424983db058218240ca86390c763dec1458383050946b68d68189237d46b6259841d0f2e037c06991ad1d2e41fc26986a50d5606d439451ad920e46b28dfc41d120e15ca8ded06f2357108c83248858056006c4424dd19ba2004420d44b3883a241c03889231e0a10c483884b321e23e0a259c92300e23c14218907100e63eac259841d120e05ac08391bd0eb61d743c391ed237e3d5c0d48fc7037a46ac0a951bf80e23c1401f80a0a37b01c4782803f00e63eac0b58078a36b43f438451b388c2193a8d6c54d0a82249a8d5c5050ad146a62c185aaa34719ac05b8486924712c48d185931245468e20f842700e2468c78151a787b6113a790c1bd1e41469601391471535468e015801b083a18a4202479781be01c438985ab0f2d46762e785f4a05340a43845199840617ea8cbc0d302d207628cac071011a024c76e84731e0d463603880731dce06f40d58eeca29b0b041598f0f0d3e3bf2483c909120e1074038802b00364634782914d22f1463620e80710056006c213841f2319464e8bc8f04a2f745ec46b49078c6a241a6ddc017000e36ea8c7c3f70f7a1d728c6d14d1e0545fe0388f02927318c449c517b896223728bcc427085a41828bbc75b2302104a6e2cdc5014145d6015801b0c0210128b7c6690e512fee1868bfa9b530f546d451698c3a0cc28b3c9171c91459693f82e6a2c3037c03985ad22c216aa8b1c7bd07e945862748524a2bf05ac7d7515b81a645661c581d88d4b037c06986a4a2af034c0ec838b01be2f4c269491d8b2624728aac7d506651e063c08078a2a30e0439449098c6a2422716ce2d0679453e03a807306320d7a484c02b003618c4315840501be034c269807120de3c248328423120f241c2c98908a29b18ac202504981be034c8244dd18566374241bc8370335449e0de81bf224d452e1c18378a2930f5421084129d3b077445dc2c10335206e25a88bb10451f1e02880f301151e7e06b818303b10d9e169931a832b114433c87c71035004e1b382910f3e065400280131d391e7e3cf919b23061db41338007013d451e1c287289d3b0ac474e512d89d6447e1f286dca22b05ec0b0510d88b23692884cdeb0e11130e2ac85cb1d7a130a725c37f1c9543f643a883f0be943d638a837f0e5143be37e86dca1cb0fc4871c5d10be9437686e88030bee1ad435c870522620cd286ec7d910f60cd435b8704a1b3118424250cf8dfa147a866c71f08b6120a85ec66f0baa18f2848c3910cd602dc1544d93813602646c94f43a0d63c3c21190749c5f3bd480184232009339e7fc90070c76403a4a1c81d10c124ce2e885f7122f38bc42348eb812a026433482290555239e10d82a291a7234c47381d311d5239e2c988e691a7074c469491581360254018801d19ce1202488c2951e85234e4698f8f1222250c48b491191a63e3c2c9858f1229234e46989330b262442469c8d30b2a25447e7c09b012e162a7d0c2b91029234e469850511c2036c06c83b70b5a072c04c80971f9e41741b388a3029e3e824a8c9510b2e256a831c3db0e8d412634e84d28d4b1a9426948d383a6234a820c55b0fe5407e04d80990d7a0254018801d0cba407a4a1c5911285195e32a86570cb21a32814c8750faa441a811c54b025a44d27e8c6631fa1407e2428483098a1012808c6eb21953ffe2fb8ffb90061f627f6c095012e06ea7f3c6f90a49236606d809b012e3e3c2d6858a91a723642c988d29fc7080c8654f4d85260a3c7a64fd790ea1f549114f399e720a447f14fd18136025426584829f87098c31f4fc18de2447a308c6110db93e961c68fa4900f098c1b7863f100e1fa27dbc5d10bed3e9610d82aa8eaf1bac1a787070eae21fa70ac6e31c293e6e0f187389f33134c2414f8f8136025c47bc4e90b1923867c7802d02be05240c188e111ee00b40af80d903960eba47bc1cb11ed23fe371912c91ef3e647cd890111ee150c0e688fe9f37234c2a181cd11b13e6604c80971f9a40b41b3905a92031bac18a8395224d2386016815f03063e3c0b380d91f321c9c390839107160e3c1d7809b012a007404c87f311c2240445b839520463d54131829312ce1dcc7f34f99812a025c3af81ba9f1f00b40af88e7039a164c47547f38dea1c3a2b1c6f50ac61fca7bcd17502a107ce0f981f50db93d8636e81f522093d462dd85ac9e8301b40ee87389e77125c1ed860908353c860868e649dd3024c24a88149dcb0afc0e391e89dbf18e41424edb88e21ca276cd067085a41fa76bc2c5053a3b560f582829da740fc93390549da30ef43fa87f70faa21dc8614ecd80aa022a765cec919ed34ee2c88d3a9d93164469f4ec78b223262762c5fb1d8743243824ebd80e6148275dc4e91bfd3ae62e885f89d6f018c6c44eb39cee038c04b91049d63376431f4ead8d2e3aa63a9887a9d4f37ac862401984ca0062752c48d084e36d420c4ea38b02113a74ec291013e) (q (ReplayFast.packedGroup 6 0x19c1ed844f08361cf42ba8233234a3efa259c151084e10742828373921215a219dd08920f618ec81742a180e211340a8800502461074039818f22ae16fc75e90850a22225a0ebc1c50a22054a0d7c151084e108c214906720ca17140a8842300ea400c21390650ec646bc3ad88132316107406f80dd01a601c401484d320921a443578f43207a126c30482b705ce075c33c828d1dbe40920a8c005083a037c069807500e601c43c281af007e3a2c8028fab02d60cec0a8917920de171426986af207e03b4347875d23da2f4c05081b71ead054600280731f5606bc0b5803f128a41bc0778913035e00140398fab02d6041c01f833b128a41bc07784b30b7641cc0e2848f11120e4c2e38e8b00e21e143c38151068e0a8481f8ed3078e16f48a342a180ea4014038806700520b6c15988150122023404790271eae3f1c12e82a106e522260398fab00ea4014033835920aa0afc1a58889236112ce0d78005007e01cc7d5816b06762514837852b00ea401448384b312ae374447e839306960d6446b48fda07e41541e388fd07830f0470fd2370e11374620e807500e20b6c442825c928b11e47ab894181ce34ba19dc1af000a01cc7d5816b1d1601c43c28123083a3b04838818f22ae16fc75e833b20e524e63148736926b0e1470f492f85be0f0a48ec3f10a5e428a2dec0dd01a6198c2de488d836e1ca219dc509112d06be0388f04832b02440f1873c81033e843b3400581be0204069841d111a134c00281af032a01d4039807100ce11346ca8ee31e0a3bd47738f030932071428883d520921abc7a18efd0c12106c408833b1dba06e45e9488d800a06bc0388f051e06107c784433b811a0acc07492bc810300140d7833b00e23c14781841f0b8a3c22002c33b111a1714446800501020cec20e8f831d1606248ab488d911a10b4002906e92271d6c03c46a58b8a1a92446c005035e41823c7c87b0e1100160d7833b084e00142e291bc800b00142138423035e05a4040841d237a3a248ab4005884e108c0ca8499035e0cec20e80df01a601d403880670f1e071428891bd2006171426990490d5e3d0c81e860901da3744002478f80e63ea23c5c1dd046d1d5613190be8b871d5438441af883a473419d819501be034c038844d0f1611ac2e18f830b8a134c3c781af17a51e3e83685951f8e162c2c089130b2625022e1c78b083a11ac23b8071089a473419d81950b2a01cc3c78ee31dce3c1c288888d0b861ca48df81af0aba3bb42c58581125d223603880df01a6134c44286af23823bc23c7c78f0f161074015801b08d6101423b8071089a473419d81950b2a01cc48e85c3111a1ca42058511035e3eb47cb858b0b02186c4a2491d81be034c7c9488d88d611dc8e685c30e5246fc0d7855d0b16243c2c8892e8f1f1e2c20e84790676065406f80d300ea01cc0338f711eee3cc40e2803d01ce22147ba91d3251a3df23c5c071089a0cec20e878f0f163e1a3c7c78f083a01c4226833b084e1e2c771478f80e2113419d841d1f061e2e0c491bf0b8e1c342b946a988521084781433b86763e52002c0ed05662054732875b000a01e219dc91d032a165475e841d01be034c039833b09a6412435484291f5614243c546a98b2a3af403a807320e23ec480590870a22182430f89348677247404086a9032a165475e807500e601c4033878f1f1241c47d8900b208a12642118eb5038a144415980ed20ce223440a825d0ece180c0db833b1eba24c614688288f1f02040ca85951d7a037403a807300e210bc21490611f0640fc7d590051d1611dc07681c502de1424159878f2616225c12e834720aa075430183af21c20e0c19d491d832a165475e8071123a11347828f0b1b2a141c2108f0308ee1e2c0da90e08f17107406f80d309a624c4348854d127224ea354c0710d523b8c3548f8308523e22354c1b50f16107406f80d300e23e548e58f051e16365421086a91e06472426951cb9f2a1e2c20e80df01a61abc2698eb520e23a2c21791c920c13ad67ca841d084610a475a9067239311dc8704f95a3b23b068e4842912a7109c83f45bd8cd60c220cac953032a3e548e58ec1036a16f219dc01b00520cec11750ab84060cdc767cffb0bf516f620e842308523ad42de90ab1d9d3ad68e68eb4a15710a421180810e5211dc2df90aa9d9f10a421184270102107476790a722ea1ca2760cf9523963b048e4d071214b10c48374ec1832a254c7ca91cb0b7e16f404090b11d8210bc21890a5239242ba2dec5bd084e10a42e085c9216d16f68389073086216f483751cb9f2a472c8ecc0711e0a3c2c2128f08a39706542df91caa3af1e943e651d58cca1ca28e9c2b303ba0a54271809f08121dac8fc819aa3a31bac8f39120a39b00ac00d86e10809472e0388f0ca39306d423b87289f2b3e540388f0d0b7606528dfd175237d1e2e06f807100564c640d2878aa153068419083789f2b06547ca8423085a17142dd90ae9f2b06544a985bb01021074015801b20e6109c2e390a903123e5420250a98b8a42a27cac667237d06560ca89589f2718a42694f9190ea1f5489049539f0624740ca841d1f223e4c06f80d300ea134c8248f8d1eee182430f89529f27109c7c34f91923a10a42138f911f2a17147c94f918b7e16ec7c841e783ce07943dc51c78e0647163dc8872923b) (ReplayFast.packedGroup 6 0x409601480dd051538ee36f8e3a9f3f378c89192229c6738cc32142cd87221c4c13881a104ea382c75d8589022e445436286cd0db60b347cf914b1cee01d41af83b49f5b19bc6754fa18816182a7cfc3891bed3e5e0f586049f2b0bdc1564f93898a15942e54f9180c6121a7a6c401090d3ce67c890c49e1b100c1158604859b034c05782cd00710c062018486859b133c180848700c60ab20f8c1f1059a0a2a778c5410a8614b46484eed8a8214b44ea4ee58a6e278a76fc2f905593b76168868a9da71bac5664ec18a82150c57b481b81de206a009c2b500253a9638a91469c8315448844b6184422d8208dc111023506be24c81ae9c473d3479c4e1d80da3b9270dc0ef1d4920e6074883881f303bc07c417f81da05fa442c6e9110903ce04a80f28967197c259459b81fe166a0cac06d0329386607580a09c1b0b249894e0b870a3872206c0eb0819099e15d8266905f00f441746a589161a924a1c38f1c8120a607388288da3023c0498e1b1c32024470692531c164b2c71186d10d92250a75ac71101ba01cc015871301be4ba403a91f70145242618d89089c0b196c70248eb871a23aa738c72d2081399e0a08e508f3b0b343ce4dfd80b608ba41bc609106d37460d0858a9b7706842c486db2209255e04780911bc5251625482d101c5250e304861712c5248e101829a92270c841ad48c5918a1644460490987020dda47ec01f006a101246bc6991d521c2245dc0ed106d225e36d835e91130c6c1c08378882f0f5420b4689894e0b443258688906f36ec41b48858a62135c28b48438dda1ba46ba4813995a19bc657468f807a1a3a3a7c5fb12861a5a079c07101e6360a356c18508821f1a354c1dd057e08da353c5e900711a961eb844e89cb07c4272468f81ce399a343c4a523511a1632e85eb08be193a33cc3910e6247522ebc03f1ce116f634280e10d0d12ce13c82a488e31e943d6437388560124075848d07aa0dcc8a4880923c61ef441183f50a8a12d21b9c42b009203ac299853907ea37f425a42a18a6614e429f8cd6835f023c037850703821d3c8a4419380ae10f404541518dce173c87e87048197471438240c38c1222ea040c6c50d7e14a2033c7ad046d001600280710186019c040816b02da3c2a040c06702a201cc0388ee708523ec2033c005018605a4038844d02a2107403980671dce37d4213837322bd019e00280c302d6019c0388d95018605a42268151083a45fc20f83731e11019e0d78071018600140b58d9502d211340a8841d00ea0dcc784848d0542032c8cb85c70b763c340e2919500ce1ca42de825c80cf01d40388ef501ba019c01481b707220e1476e828301d602840408efa819701d403880c3000a05ac77a841d089a05a46ca83731e120a8477881dd035e074c061800502d64654083815100e2019c065847d08e23b7478380eb01420f6c0c940cb818605a4002915b00e205ac6ca844d01950dce06f80d30d4a17148d684d28543107444240cb9bee01d403880c3000a05ac77a8d9502d21134039915b0e520f2c06541af80ea01c4061800502d63bd46ca8169089a034c0398045009a3b7478181b708f211f43948f090b8e07641e5873301970d64780834b22f5030e0a8800500e601c40618ee7020e032c784841f091a3c0c15081c50a2212cc77e81af0bae01c4061841d000a01cc773810701963c240a8848d083e3c0c15081c50a2212cc77e83730f1247b403a8ef51b2a113406e80d300ce45d44428ef103ba1cf41ed8f0708e60f3476e80eb013e3994146914d0611175e061807102a2032c784841f232a3c0a259c07100e63b9c03a8ef5056603c48ca8e648543030c038815101963c241508f9486e7030c038815101963c247ca800500e63b9c08381d705433c342dd892312b106be02582571de1032e0a880710196030c20e86a91e1617148248f430936037c06984d30d5e3bf403a8ef5229a0014781804d1b2a113403381af1dba02340748bd3231a477a0d7c0df036e210a065c00500e201cc0618ee7020e36542268151083a037c06984791dba01142358f0709260f6c06584d305421e240d781bd1dda06ac5e942a1811a01d40388ef501ba019c0148ebf23da1cf40ca845103ba3bec31c8ef1050a0a3414e809f01d23bf20d7c0c300e200140398ee7083a054406584ad020e054c282850b06e63c2a065c0c302a20014091807300e217142df8f0b031e3af47868507112d030e06180ed01ce054421384230196410c81e84791e95032e06180e702a2108c214841d01be034c06586af09a606bc23c85c520cd06be2e28f5c8197030c0738151084e01c42268e931eb6032c35386ad1119032e0a88427237a030c0738f5b1d2601c422680dd01a611f41e685d68187001401f80790eba06bc06180cb000a054421391ed007e11cc0508f5a819700140a8842700e63ebc083807520121d6c01f841d20ee024c1ed8f41110a3fba061c1af0eba47b43ad8813000a00fc0a88429083a037c06e80d300ea01cc014847901863e747d88f330b8a134c824846b0d221abc7d9809f1f5a3e8c24d8609056e19e431d828d0c720a147cf40c3883a11dc8e6875b0f0e001401f8151085201c422680df01a6041c15085c509a611ac3558bd30966054c0aa80c3019606f434781ab1f911a3e3ad87fd23021d74038844d00ea)))) (q (q (ReplayFast.packedGroup 6 0xffc26a80e122320e4c2ca81e7254e4ab667b92a98b26355a953c70910e621fc41887fb077a47ce6288c310a2631d2891c4a108b211fa7ccc66723e637427cbc4a50b593bc604a809b01a2036c7cc4b179f2e2c5c57ec58f15f90f8e2ea866f246d00ae015840307fa4a0449c83e3254d009604b802525390f8e1c281cb0796069c0a380272539079e1f18ef12246079a664c58f19914a9e0158603070a3fb4370866712720ffc20183fd25021c540e583cd039e0f2c045825d00ea1394951d28f06ed4a0e01481f704f6038a93bc3e31de24a644f882a119810f8e941927707c54a569519294a50732dc66b853b190149de2988547191532566408591192924e649c9280a2bf025c017925e9f2f2c5c57f42e59f62402c78590451f12416c15f834b02d603b417243e3994214bc680402b8c5a00aa1bac30d0195079e6608535190d00ae2d492a703ce4a0439b8667006200ac0e783cb06ea0e14242847f0352134c070911886eb16a42c9927684d71bac3738bb683cf16a495392810e6e199c1c291d9012a02cc0568f9722be4a3c1e58376805716a495392a925021cdc2b48667070a1b8438a92ad006200d401185e1028e181430d825104ae09642de83e32562058c37f86dd005645d41e5911901c2134c1f392771aae4a449418703210a41fc833905b1f623f348058f0b1f1221cc24780ef09f2079c1a5826a805700ac018837106ea0b640e781a901c6115c24252b1874e4abe0b0835887c700dc1c286db07c6497c0d48484a55b199c8ec8095016602b48af92ab2529457e06f915f09a611fa955c5e3042618127cbcf9701ba09ec94a52a9a502072c39b52a78cce0e143708715059a2f4c23f52a58baa19bc31f52a381ba0a1294fc38525154a761bc837b01324a3a94dc09701320dea94cc5510a6e15344ea529781a2076294ac385251e00e4949c19d24bd4a46948853f0aa6322a948c9d90a7627da947c327065200e2946c6eb0dd22d42945c1bb01ea0762944c2df148947668ec8484a50f0b7c1dd5285858a0a12941c6e90dd62e12905c6fb241549de93b9256a5031b843338ea48fef1bdc190838506ee139448947d78fee0f0a3e2c7d70f89437610192710a02437293dcd510b2633c293bc66723e549ce93992758b26163c66352739a3a334a8eec6eb17752fee16f820317f50cde8ee8336a4e3080c762919924df1adc48b526b8f8621d2934c15f0a51499e3328dee85eb0bd412e5263954248145ce45e98df617a436e42498dae1b34124525fa20a0de416782848493092430b525da1921c0a92dc1b3090d430e37c86dca0f7483c75c42cd8c620b32820c6df0e2a0c8437b86dc9f2f3e5c1424b7396e6163c5ba47518ea21c12166c62924b61cc416684cb2082172c295866320f6430a92dd041059a495a92ccec321c5495e92b8ccca37f46fc61a52578b1e336292accc50b1e333a62cc59118b134962c88d24a083198c82082cd2495493e0969108a497164469c4f978bc63e5a68ec5910b263472820c629059a492c265924f24aa1cc482091f505b616446958aa30ba2080c0e985f718b61d2e3a58846a4ab0b3491f5041a2be026c6e681b71d4a06a4363910520820de2929c0630809493e9258731059a41ee05b907b05f647d28e3c30d238d34862c985911a41493626391a2962f16442c98b16a4970b34924c5912487164c691523f8b222c7291ec6f50db90b3633182cc9c970c8472583a70dee13941ad52398dee0d6a91bc40b0a7648dc38347f18fe221ca91bc87b100a182a91ac2030b9e3ffe7ff9202a467080c918c5cf0dce432a917c543164144be1c9912ea45721d43ea83310d72432a861cb0b19e22a246718cf704063edc42388030fba21ec8615227860a0f42907cffb066d47ce1c291f308b206846dd85890dae1b6c41583790c0a0b3c201920f0509488637d835ea43b164c632521b8b26353a90cc20323e347c486252178406484e18692270e0d48462c98c5c859b0b3422c91f3034236ec2c486db070a0de416782850042483e0148e7722eb02b48ba81ba860f132c2e540c7860e031a906c6f90a3d482e123835aa40f1b9c38252058406480e18683309b770e146dd511f87c6447a8fec203066d47ee1bf8321074e0de2166c3831b76116422e809b05990cd67fd8334a3ef0b6c15243e587ca17ba8fac49f094e1aca8f9c4f1034616228f8c30d244d47be16b86b29bdf1c546f751eb893e134a8f2c6f30c2d2d0e8838333061a2d0a8f0c6f90c2d3e561c48f94a3bf1c2443a87d5220e0ccc1868b46a213442438351dda2621c228ecd2e9093e121a8eac3891c75474e429881d21c547361ca8ea69217001448551cb806600d414580e125d147260c88de2a38300d40118146a37f163c61b51bd87fe468a8d6c4c901c546a68d182db095a235a8afc02b22bd469636f872d0e5146562758038a31b0b6c1e1517fa4a21c0a8bdc2fb05592176400885ca2eb07240a3515f81be4ba2065c5d50dce032a8adc80b1089327e2a18547193d455e36b86cb0a3d453608084d2a297489c384514790be1a523ebc7d7066d3bb62a28eeca24714dc2a68c7c9c3f387c1e15109a33e21d287ec0390652422627686dc9c67174471990e49c9b39341e14ed99db23c2a68dc5911a3541ee2658dcca0931afc3945041859e37a2817c12d136d) (q (ReplayFast.packedGroup 6 0x1b6c976831b15f920ae93785f68d4f1be436e84e58bce1a9a1d4d3131aa2484c27283a926164c4c98881cb244d139690983a926224bb426a930b262606848fd85d122ea471c5d543a9a626241c1d4930b22ea0cb4989838503423acc4158379220a4b349778393075a139476881e70112097431990e89a0714c46814ed1955a319c1018ed0a5ef06841bc4eb39d664bba96bca7f0a9625fa913c9f7196e14fc4f35175a2ea15d4909d313120d45d69898385164e348c0d092d68f1f1e3c2fb4a8b8406484c97b4a7d94fa291c54584d7238d3d8639992269d83080c2e88f609d673b041c281a11d760de492f85a5075a008401491751d6532d629b854319694c7e29b854314f54c760d08d9a922f245c75c461d84060c3430e5311870a457c0d0882b24be44142729310a6371ba43758b82a62f08441108038a5ff4bfc41553138b264c4c968531583f2442a989ccf10ba24c4c985838522be06848fd91051056497c5c084e526224bb466184d50a6e471c8858b0aa6274b449858593070a0684882925f03ea00a401084e504be0de44158ec122be310c5448cf10f362c2c101912319ea45d4331928308b213042c68dd108fe1b346c183e90c2e0544675530b87524c2c6ab5311870a068488281f51d7616940e79282a61b1bf489f530b8b264c2a72fc4eb1cbd4c2e1d48cf6a6131adc4995241a48212d2891d12321754c163fe8766a28f07e48a353018b222a723c7c8030f1d4bce1108342a597174480852c9a3a64bca8f2d1e50e11471e37591c6a0f713ec27e907aa5271c0c8f2d0c91f6d27de2a5853113ed45a63318ea48f3f073c07143a98f3e00ac6a3879f0752354268fcd1f0b2233527b0c30d22d13b061c2803325252a6654c859114fd392e128835e87531e7c1d489079a46164466c482584060c3426e861d8de21874901481d8de20c3430e43a9870a06841d48f8f1d761694483881d0e5e4c0240ecebb120e0e1436f84e903421bd47b083210b4a1c542258f8f223203540ec83850dbe13a40d086f51ec23e3c29cc1a1070a1174978928e875306842e8879f070a20747258539260a4bb426a86d70db6073c8af8379220a497c1d4825f09ca00a407184591ba212a48f2912525e62eac6818b27104a214a40ecec1065a06843cf83850e2a4bb436b86db09e24b2c395915f06f2441492f882b25e2097c27282cf22ea446494184591ba212a4124912525e62ab46a58853040620747245125a5923552760c79f1d82449459353038b26337291ac30d025a0cca3cfd2d10f3e4c0c91a802b0b26338a982c3850e2a1caa91ad3050f3e392c91a858f15462e7c101830d22ce188c6994825861a1bc44125235a60a1e7c97686d70db60e140d0925f005244142728379039e39dc22c8dd109524794725859315122e0491a8ceaa60b4c14983c59316154c161c2853903424b42981c72f070a06847c78ebb0b4a241c980c1cf01c60ea41bd8e3d07a14bfe0d3833ea5fb07e419e52fb8fea24ba97cc7fb125d4bde2c98b72a5eb163c2c98a7c8f3f1e7c96852f38ba218fa3e2c2030f8a0a6a891d2f31f6d1e7e0d086df070a1e7c37a8f8f09d21634483845d1ec20c84947911925e23a0a7b0c7151ec2497a3cfc635034200ac1c292ed0d9a1b6c277925f220a0084272840525ee16b46cd912325ea1e7c1af52f7870a068497686db24be00842788ec1224a45d41bc91050052162c22c8e769d830e140d092ed0db6497c010882b09e21e6c76052f58d9a1c7c38752f38f92211a978c13f016606ea977c1a1070a366a976c1a10b1a37fc22c85ac9a4f349c2c88cde992f325c2c88c82a577164c95d4cc58b263312664c59319913fee9018ffb1f6d4bae18692e9840624ca3bec77d0d31451e40e8fb6a23b19bc8a34b5998962d6488e89ca95fb164c57e52cd870a4b3492f4cc58b1e33128d6c4bd23594b5638a925f220a00cc01b84f303e514e618d92d680b301640a345358a6a31f429c89d299174b54645853313b10f8e37483e2a5cf035c2d652e5a4ea334a971c54f190d4b863a987f8a5bf12a42d3514589d60f9a49cc31b128500ae315802b0636451449c52db89d61b7296cc1ad068524e63158938a5af20ac19e52d58a5e15244fb45358a6a153c4f152cb83420e1496552d380ba06ea968c58f0b2633326cdd1051b360de2967c2df0d2d4b3601080331d814b2e36d84f124be008476052c98cde352a963c2c506ed44661da9118a58b21ec402860ca57f04b44ef52b987fa181294ad2b91f3147162a185470a962762758ceb10e092e4e2c88593172543d637385d5238a44e2015c62d12724afc0e786e10cce43d40159281249213a4886858d09a6117418083cb25294b0e2a1854719450c0633380b306014b0633380230166100c8ec52bf8342492292bd23f161534866908cf6a493492492b52bb8b1e31fa95cc5450a92328295bccd90a9a3222959ccd90aa227ca958cba90a822db22e1c5c30a054a7e9588c36a52b0e141bc837b004a0c9c94a4ec1828e4a7a578caf115ee2c942a08b0895e32bc4760854d15d92bc6578854715fd4ac62a68c24a54f2dd42a38b6298a7164c2c88c529f33284c4ef854113e100ae1c2802b03423e6494085ad01b6038488c83cb0cce00ac7cc8385034216b489184590b1a036c36d91050d9a12a436b84e50c2e) (ReplayFast.packedGroup 6 0x313e27d927097331cac73389f493bf277c2e88b0b04064c2486549df8642273e1c289ce89bb0cd44ef84dc8e570c843954ac5958a14c42a58a0296b314fc4f74ac593e614fc6614a2b986614fc4df49df819e14ac5628334939f4bfc19e491f99f6277c2a4853319211fe66798a2b0a6634523a5cc4f0a66273a26ec3210e950cd619a80cf199613743fc891e94134c04541491f9e9e2a223fcc02b0fee073448f44dd99960cd4067802b039a00ac26e87f70ff2282253ac98f0aa62bb2504ccf10a9628a23fcc9f50ff127f627d925893eb152c2c88a0a93c7278c2a3854b12f1278e537855312f525f62a3855313c51f6e01687da923f1374412c8250a62152c4be482594f614fc4bd44dd904a13742e88cbd0a7e27b226ec4dd15f62dc41019010904b14c42a589fd13224bac4ce44dd8dd214fc7f1898e866b033c66584dd157e00ac5ac83348c3b11b439443358056073419a8a090b2233da19acd79070a06846cd830b16720cd467b44dd89ba00ac66580cf0c3a2a0c41287f72601209626e80cf199618745418a910c6a14bc53a461d805618743fb8f4f146a290c186891e8c3b00ac31a8a89039a437226ec02b1996033c26e87f70c3a492c01587f7247e080c83d461d8ff233c226ec02b1996033c26e861d0c6a0734860461d89ba18d430e830b25d22be42978b148c3b137431a802b173207342c88c9b0a5e15244fa44dd99e2137418592e91615137631a8cf100562e646668b0b039a17444128cc309ba14f430e899aa18343044fe852f13b9437686e897d0a5e25e286ec5490a6629c2860c5490a66323a67dccc113e214f464349df93be14bc5004ccb86360e1458ccb19067d2a565438a950a66261a504cccb19f614cc5044ecf9d9e0cc2828c15f0a493e863758bbc9243097c4904f938342163258cc385160b069c6cd4ac58056291e3968e4e9243112432147d784860d7a31ec5d10c791bc63eb802a877f09ac38140cf8056074c1df86f106360c8452380cf12422b142c88f92958b16445824a4796321bc4190831b06160efc7d08a470b222b12523d2e90b22174452386eb238e13d492c4ac58ba22b1437590c524b221d427a886a9f43033c3784ec9829e3ec258cc6f1077e0c6c76440cf80561fdc067492192422c627c9ca8324322dea765c02b1d771cc43719168953b164469e46f18e560efc3788ecb153a3aec7a7c59115453aee2e88ebb247d3b2e6788ec99512174475d8b0a9d83164454f4b1b8b222c6a54ec5911632437454e4ebb84061e3a378c3bf0e561bc240ed31706791bc640e86f09d731c0c759d2f910fd20762e8838525fa1e3a3ebc73122d10efe1df87d7005620745acc7f71d95207601581d306420c6c59c8cf7019e20742e88d78819f0c8419486db00560e141b281a11bfe163404d845d02ce446406e928f007602cc2dd85bf1eba41fc7d88fcd1c32033c73e481d8b2233ec26b881c8fb700740a38fec8faf00ac3ed87f70de200ac3fb831b061618d448f923f0b221f5a48fcb0b1266080c54447db8056074c48f8cf11d66492c363802b0e5a45a41c28715234a0c8418586db0342163423a81bb0246073419987db0faa1e543fa8b59078635dc16f8ab89d670c6c5994b358b222c6248fc02b03a61b1c015872d22d20c6c185891f166a164458e8eb30faf2a8c10187d719352cd639686cf0db637fc2dd870e957719bc7d048258ba231f44128b5e923f0c8418d8a890ff32c2c9758b808fef167c75d43bf877e1fdc3fc49179576080c59a47f98ff2074c01547f9923e3b2a3fbce7100551f5e1f88916877f0efc3a5ccf71d921cae1c281a106f244141678a7c877f00ac0e983be8de334e42c88cf0877f1d2c2c88cf10b2200ac1c2871517321cac66184dd1d72322438a838500561cac67a8c4315120b7c4958cc317321b7c8af81d10de21bdc3fb83ad25aa0e4c18483a903520efc3fa87f9107e21443a98fb72182438c1f4848108923754149841f1e9d1bc662183851702366c3788ec1034e2c2c3eb914706853ae667a8c4315120b7c75c866f0c4233aa75cc72d0aca3e4c0e885af01c212a418490508e9700ac1c2871517321cac69c8aa3199a316c69e82df1d66326c3a590e49d6734f45518c5b05be1cb42b28f9303a216bc07084a90612414433786211a652e661c281a125de0de4545c3ad14fb0e148af802b0342497c0e8802901c611642d08dd0920f43cc724481d973a207493143a9899a12fc071402b875200ac4838d46923f0e1438a81a109d24bbc759925f220a1bf437181f2920f164c1d4802b19c50ea648f8d51123e241c53e8a8b2616247c1d4832106162e6410192cb16ea0cd627d84fd06692e661d486db034216349768f8f0d9e2a2c2958dff22c24c2c48f853925ad2a2e53e930b123e0ea41908aad040647c45d54a7d923e0ea418d8b2692432e6490c8a9c923f29f41d486db26162a2c2a8854313da248448f9275034214e42c64a8b87520c849858a7d23ba2a2c2c98b7b242e2a0a19ac203066a3ae253eca7d25a13b465238591148529f60d083a90db6163453e8ebb1f1e4c2c3678a8b1da214ac2a8854322c214e44f94ed186423b448bac59315113b46101859323e22e02545c3a906364c1a53eced107521b6c976930b0ba20c84545931f0b1e29f2545c58f263632d45454ed18752))) (q (ReplayFast.packedGroup 6 0x4ed623e888ca76700f495a53b181da0ac40ef8041051e0b8c8eb8208a75f00dc017802900420e149515391a72249e29d6c7130e514eae872854724b94e6e254939aa7531eb48f6850ea74f132c23f53a581320b449964d0f9a1e288c2998ce8a74711741f34c658d9a319241bc49b106d4e86073807ca73f0b4414547e3a17e0e543f1539d8d76145a754cea90d314e6e16b868a82a704340a95399821a065a9cbc1f305054e5614882b105c54e4e0f987aea72349fc171538f857e20529c6c3db092610529c5c03d00f54e2608e816686db0c541b6445583be0a3c22a48398c7620e28a9c09105620a3c8a9538785620baa3e8c7d10ee14e161c8865f23494e0e31a87c6a70304640b0537f80a6051a9bec0fb03b14dee035806d06a14de63e3825ca36f46dc3a084df25a94dde0888162a45704b48aa482ba4561ad4415522ba4561c128b2c0ed22ca01f29bac48b096d4dce031822ea6e3458401c813b067d25fe9b7897f0a8625ea555ca87155615144c3536f8aa2152c53f4a95904a2a529b6c7110cba38ea9b5c38706d14da61c3936784460da29b2c4670b0d4d8e0318fde91770acc45d4c5d98ba164c61c536184c2147a9afc27f04e200aa8dcc097020246e295ac06925694a760cb929d00f54d760e2850925a939b624c9148850f124c1ed841283eb0a1c14181f50c9d0f2e01f8e6c878b0f2c1e28728a6b70f5421084ff07e93b763258edca6974d2c3fa5359a0160d2c82d535781da01f21cbc39707754d56190835e846b08d43065353a0be182482a535183424d3e1c283789077126c0ee883aa6971f949a5534d840639229a5c30f06d94d2631a890aa68f24ac2c989589d533aa438253458db21b2c1af5343861e1ee27a0cef50c123c12358c0411e821ac29a0c48d10354cfe735807c869b0c541ca834c9bcb0e0c6f24de78cbe379a25cc1dd09721aa260cc0b718313d3e1c78f4e9e1b19ac78644b3870612ca86cc65d21b14ba61c092e8a22b044488a53318dee1cb499851b180d646c23f6c2cb0fd90036035800ca67b182479d91cf047920ee304883b01854cee216804300f53c860478f20a67340740154e4d9c9a441a17ec2fd05e2038a99bc39123494cd6029808a9c7f0e3471f5333871a1ca2998c5670e1d4cbe18f833ea65b040471350d58cd64352995cdeb0e094ca6044815b0ac2063a993cf891e1605ac7d8485ba08a3fc47ae885b20154c9604a809b09094aee04b809b0b19325695d8c94a64705742925321892a16048d35217a2be485a96dc15906bd00961c28097013203646d08024802703a400952d78db21b2c1ae45e38bc6084c958c24303ed4a768c3875c9b4b36940714c2f9912164464d4b6d96da30ba844c061028d40860cf813903753f0e9588c7a9c6f00e40ce929c94130c8498648438dfa4b6a116c8431411086611682188ef717547e1429784c60a5a3bbc59f1c6d03063bd80c10eed407638a83851c2d406e14783ba9fcb1be48444fdd978a07627edc09701324412488d01b12223f6a7a2d02d208a0a447ae4e239c4640747a282951fb93f7e04d92d69ea70e3c0ce813d03753d2638993209e7b3cf48108f5305263f9279ecf3d051e0a547a44f3d9e7a0a447ef5321a2be43ba98dc8f70b164c4e25085aca62305040ec530b872a2b32584c19f161143be27490eea6130b141658650a6030b1414147799fe23d7414a9044818345b406082910ef14bfe0248e18a5d707ac14452e986360cfa971c11902bd4b5e1ee8038a5ab041c0a942ff85fe0ab24d8c9b10a8626b2966c2cf05154b2e98c80a2a54f05841af45278bbe149a5b6d2a70a9a2db210cc38f04314b0e1c786d92386250c19f813d02bd3e5e7cb858ca433486455f52b78a223c82958cc23072a2efa94fc52b0a42079a94cce6706321d0a94ac45d08fd1d0e3a1835896db2d7c5b1854316d9086610c9161027a0cfa90ed21d1881307e1ca8c1ea52300fc03d52758b26328a938c8010c7d49be5e8826318ed498e94c9290a47f0d7c08e86dca44f41147f8828f205948666bc82631845485e37e9088a42704f401c5161863a0c7c01c515f8646457a592c07501ba2c9228ec51d0a321b72293c5270ca1457e1928038a28f06b422549d993b2274c2a88c8093b3152c2a189d89f334a547cc92e319ad03e683f90792016416c8388f0b210e3f341608609037e03e24efc19f0b191d2e4ef874aa2331bf427683250db9437654d81ba9ddb3bb4860d2c3256d41ee5f592231615404605b84829fc73c2c3478f5c9e9f05041a24c658db60d6a617d2b116fd30ae6158c2f188215046324c2ba53e151c2a18c2a9ddb32cc67b85411aad33ee1ca89ba8a6b3bb429a4ccb8b2e280a648c6f71731045608a81170db9313e06b81d897330c941ad4b358392038a34fc30f061a2d02293c5df0cbe19542538391043e0a9434f8526964b01cc1d98358961313c42c44a2b8a8e2c2a504c6e71a21149e1c882a50c36149a503cb090b262c92297c65f04f20e4405b821f0555137650384dd0a9214bc5014a07998627cc29e8c888e971d2c62049df945614c4515854b13811376649853313c10cd601581d3066a1cac4ef8a09019e0cd44ef84dd19e2281c3958c4f1669281e678854b0e56399c2c88a0693bf0cd406784dd13be2a243958f4e93bf1cac4ef8b99247e) (q (ReplayFast.packedGroup 6 0x19bc34a52158e2a48541d954178cd21812926c3e9249950562e891c6a8270c349158875218d504632f82790ca9503e2308dbea02319ac80847c18cde17543e04df785ae038a3d0c38b1bed1db6083834b0971099633391a48013123c0758581032e1e848cd82650eda113c00480a0a81b0e1c8954e8187ae3a02a05c5bd0d1a129c32a5409812a0e140598e36a80f116c9fb54058a6e150c6195403808610b48e2540183060582853c2b1214d4ffe21391c492c3123420f8960a7fb177c302449d82021a74251849c9c4f040c71345a7894a169a9fdc34b046d4fe61ed8450a7ef19746d853f58086206a124c323049217a29f9c491058647a2713c2cb1c4d4fc60c191fe801b003420953ef883e363a351c6a309a54fb60f9828a893b10fc24e53eb81de4ad29f4c0ff1b654f9e24583d708a145ce11b917324f949960c192649cc721b473151c581de01f2853c28f05cd3e6607882c1084e20da6dbc28f104d184e6db85288c23184c3084f1d9f323c7421390a69f33107c2118f2a93b33e644ec91c50aa615344f34ccf8a96154466753e598ea306c1ca8bb6a7c72ecc6388395182933ee5368a53072a29924a4c0f112912aae4d48cfb13a125fe4bf8aaa8577024415d51b1a3620aaa9f0c3dd08094f7e732800d002a104a9eecac71492080c5d04d478b26351a9edc5ab11b2038a9ecc0fd26694f5e27f842113a531465c08beb072a310a5facbf517220e5462853d5804200dc20253d182823fb2938c09b013235fa3f1c2df0fc53e96862911b217d246e04a80991f49226e44d854b123546c600e802f05f608ba15dc2bb236137be3358dee91a723bc46947c1852e098c93887c09b2f365c32953cd82d63dfa831c49320c53bc63338ef107fe4c92712c3211fb5259604c809706420df24a5c7331c2924a64a585911251195e06d80d90136026432b48ef8132025c1c08e24916b22d44b2826311dd4f2601b803506554f1e10d8f4ea04b0aac15690251c794f0692e90e2a6df026404d86bca69b1b8436186bf0dbe18dc1298616a3cf116c23f51cf85ae194289dc0fb1d9943ce22d864e9cf73f6c4694e1b8c2e18da66bc4a70b0d169e2c185a699a303bc0768e7a82ab041c0aa4c8383ba07941984b2f83ba08ea474c6eb1077479c901473f8d720cc22f9c1a123f5001e27e80068a9f01fc28fc8e9050d001e3718b0b190617cc00386e10e4a1b7c391851f13d227c42a689d30c4a27ac9dc92310e7e25ea28fc6df0be616c4641852b165e001c9e086bf0e4a1c7436281710a9e15446438cc11b2a10f412a808704b24df4745851f1d12390c71583d107aa20ec6c18e9e990717cc2d880070dc21b7c39182db190633442a78551190e3384679862519d2173c66b8aab05ee31041e1877d0fea12b441f85f5016e44ea66bc2031c9220fc42f85b70d31334600385f30dc21b7c4f489f10a9a274c31289eb05b64ee4903897b10fe0bdc3fd83c3137d320e37086df05f6320c4f489f1277225ea641c6df0a9e15443198c868be714ac59780070dc21b7c2f989e719ae333c2a989d90c4a334464182db240e21d443f883f0ff60f0c61b82f7269a25fa641c52b165e17cc00386df19ae279c2a989d90c4a33443708ccf240e4ee443a936f024620fc3708ccf0e4a1c8c05b909103760ab412f819103f23e7c7db8bdf04f2334a597cb2f121d17ce00385f313e61b7c67b855319111cfe0fc873e8be717cc64186251975320e00386df19821b8465c93b9104a481c43f87fb19060b6c17b83c30e95320e3708cb90dbe330491881f9000e4ee441287250e461cfa2f9d3c10c661b8436f862519ea338c675874d19ee48c49dc81f90be62a223a6c1d1098517ce37387250e460bbc152825f04e63ac467845a3a1e617d2261c71d0986038a2aac20322cd0cbe12983d0800f001c9e48083065e1b8420283dd07a6168c36f863704b2095412d86071c56390c7378e8b1d1e077415984930336473c20d432fa78e3a2400393c90b4605a437086c70dbe1b8c27f8c7d190e2bb4641882b03fe17cc197863704aa096c3038e43261a39bc5af82b30dd6066c38287ad0f6221d43df886b0aaa163c08583d90e99369e0ee84198566066a11cc1cd03cd001e6ca85a32792001c0b482390dc21b7c74486370c0e3a2c2148e1b00fe3a4c3ad846b279908e66ca85a32792001c0b486e10dbe10bc03f875b0c6e460430384171d15001e37086df000e00fc022804d009636746be8d870c6e11cc12882570c0e11e46cf8da31b1636446d384930566109411c8418a79f46043ff53c9811210740b4852b024607349e48e8b1b2a00fc03f875b23020a1c74793cf08de4f442234dc581d6371414353cf8e4a4f3a9e9c24b04b94f463ad8123083a1c949e68473279f1a1c0dd53cda3020a1c74753cb83864b529e4d3c90a561afc362851ea79313f4661533b81de4cea9e3ce8908423a2a2d1c1cd0c66168a995c6eb26554f1622e85aa8b471b7c77644c38b46130a9e1ccd10aa227aa507c5430a96283a508c5430a9628429e0c1230e4a3fb2597c6bf0d8a01cc2924b13962604b450049f98a9627e2511ca23025a2cba9adc04d26b54efe187826306dd3ac62ea866f1d6147de1ca90bf0776097c8fb512384c6448a9dec11500714eee1c78368a773080c4155217a42e00e29dbc4611ba1) (ReplayFast.packedGroup 6 0x3bc2478f890b6a000440d4fcb9f063e1c247841d1f96478c41184451f1216d425a80f104b63df27e5c43d1f0239b42228f888c9707ac14e82850c9618e49fc8f849f3714240a948bb884e22ea76bc0e7106d37662cb8c92971f3f5c3814781a2723764952454580e2014c9de452389d2148a05cc465017107b60f68545134e14c44ce45458a66152c5c741ed93362dc429f8b7e826f33dc2a28d56817316842c5407987f64a5202dc259068900161c7834504b20e3c19f831f068a4ba47c3832d1e1201a401f805b1f5e280408381310efe044c3b0807900fe175c05c80e7000a410c7ad8ed7049a025481590091f364c5a02dcf87007e0e3c19f831f068a07b4728832d00e6016c9718e53035205a40c185051eb641fca41923f0eb61d748c09171026e41949b1948520ed016e1c7833f063e394402d816902bd016e72892e911c201cc7c38fcb0212023c01f8069071e0cfc18f834503da0cb4098877f0f02039c0768f5b2086016c1268ed7007240248158f9b87a63e6a3c0cf87065a00fc7e581090f0204c2a42c28720dd520e214906ea903024415891e8882b421c7f8907f20e21054805516ba34e45ac1434fb58a0e14247da547f816e19ac8ec5417843e505a958c2770bda4ac2a3ac46127ed4d2e0c8934aa2ab19b48d941f78bda07da35bc6b722a9446e6f1911b0e054d2e9a583bca3df0ecc16491eea85f1bf4a174db18d0636c2a17c525283a0b4c44b53ff841e087401c530ba6162b721b6c39506d94fee82c903b0d26417a9f7c30f12654e9e17782f927b54e861588864a72b1b3c36386d50db64fb25c8c6eb17210e8e0e383a2a717516ca3a53858df250da9aec2bf27f5375e0749394837f0e246eb4013837e004a8d3c493234d1a8e08186a2a67b12349f751858b621342060d18501814ade33193a6a5071c449c2523f81ce4e2a91cc03d274143e60c0937c9dbb129c76e50ef82da4d72736c5071cd900960188024845b1c0411642ff8cca0bfa851c441285d428619392829c6f0e1471b507989324ada791c325247d14e604d85389e3b1ba491b4f1b85824cf24e7c31b139d046e00f811a804b0074012491f8e2643ba17fc38905fd14f629e891e8bd30c8c2f44153837a054a20ac1dd01861ed44088609093625848338f231eba3c6c20e841507b63c72791c1dd0186462c3ad804727fe3c2c9d4825b20893c6e0ee80c30f6a2044304896120ce3c6c78ec47320f13c6e0ee80c30f6a20443048f1d0f5a01bc1ed92dd1e163c6c3e34f1d83ba030c3da88110c1202340498f5d20f211bc83f896108e6419a78dd10303023e247d8804b020e1cf21d1c2c3074537862c190f88c970b443258de09cab03a472a48418582210244bc6cd112d3c6678c8f1d085210942108f1a9e33428c78c842f08563c8a78cd0a108623c62851d2392145464e8c9906e860f1cc4183545d8e5e5172a3ec443087a468aa3dc2db095a1a62a3cc1b1090551de1ca9472a8eb37bc015542b829e50aaa39c3151f8151c60b0933102cd51be262847e9d5b3ab4382546d848e0d620a6c14d02961d1a8b7c6e122dd04ae095881a9d9314fc7645239a47242b265bd4610f320dda645c40500ba120a640cd751af619bc6bc4c7d8cce11741fe84848f2f023403480e70f2d1a8e25186a29083126c304884093cf369423280e293ab195432789d385a21a3229ec53d12fb14ec4be453d8a7a14fc2a58c7c8a7b274c29889d48a6b14d46458c8113ce14f465b520981224822a35c0ff03b151a6292811120a139e69d080e71cf1519e14081f6a8cb0e140d0925ea8c70974a30c2d30495517e0e9856aa8bb0e1c19e86cf0e1d516e32e8ea4a7fb196c9fe5459862a21aa3e8c48d096d0fd602483f50fa2028239fc203107e1f5439f85f6a8af503c36b8e089aff0d846bf545597d6514e2c98c0a98132fa42c98c08a8a333cc2c98d52a89f3554767c59319e93a061878ece892f125c740544d80c24704202544b813a0a444885449828a04f4272544780c23622a22c05d1b11510e1ca8c30826f13fc09b43cb82120f2aa20c2bf27d536d62118db49d4712547515177a7fe12348bb4db59b6a0a1a831c09320c550fe13192a4a32b045c8ca543d9be208a4a0b543b8e6238d2a1cc6e322c24b2c36e513f8df2091c89f815b0db61492a1bc5610a4946ce32e91b2a86b49742fd5433806e0a0c14482d10d0950c62f6940ea85f062c9ec542d8cbe09e41c182aaa853198c70b4227828a089a8bdc665043a45eaa12c145126938d63888e349b1b19fc6c651b5871a45841a1462f870e4dac02f912a89a31ba437386eb0dca348c67e8b9f1a6618bc505815b0aba1344292462fa8521b9c6998625284a34ac35a8c9b0c5e46d2a15c70902e61e5443e54298a963332a13c54719995096373861b1a654cce3359332a7870e3410d8368a4530e1c18c936b24520f42113c227126934061508d010a96154465b4a0f941e4f0aa11c09b094a038aa0fc71f0e4e0f42680c2a1283e3402a10c4c5090d507e1508545198128067d78f8702d63c224fbc9f7142627c42968a00a64f074c9244ee5a64e3b947b881711dcd3b960b7816d1dc527de77289f713cd3b962a18ee4a83b1b3436d835ca8370adc42c52399e3a10b47924f619ec218da197c72f065e48e22cec59d06614cce3719332a833)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x46b600093a693cf00044f340c78002031a6bfc0011afd465e00091b4a32b0004a1e517f8002508a8b0c0012329139600084e48d4f0004353515f800251228a7c001287136360008d8ca1fb0004a0450d3800246ea731c0011cc5431e00093629c4f00047134df7800237da261c00109851e7e000879e9be300046f850a980024f6a3a6c0010e99425e00090fc82af00040ab501b80024e927efc00125450bf600082fc9f7700049964f8b80024d827b9c00126e138de0008e36966b000459a4da5800236927b8c0011fbd3d260008f488433000410c4ee7800245821d4c00107513b6e000915e8a73000429c4ed7800246b275ec001262d3ad6000928e9cef000473b4e3d800238f2706c0011c1937a60008de884c300041304b6180022d826c1c0011b050b1e00082c681c700040714039800200e2735c2570d6539666f7945b066938d6371838f1c6937b60fc8fb6920f173c37689069943164c6504deb800202dc8d18c19237206ea6d8c3bb1917097c16d9090964b17449e08abb89ea51624e7c395265525b60fc8f9492b3072c4ec494b87164db249ec66b23a90a5e14b8fb6927707e47a7492b8cd602dc155492784c642ea14bc297108d02a6054848281ef4c2407b8308921f322c888444b8952112a485c0011a2a4d9401c490383b639aa1b0c00106c12076000881c9203000410893170bd636c2479c92f25c24b3a055c0ab0705238e32e90d31c01237632f872884cf00046dd8dff04ea345204fc0470526077c04f923b04cd235600081452425233e01982751535231e08881609187175455d48bf85823b5a45ec53f2855229e1f48e58800300040e99346913f04b489b48958cc6252a445c263259122260c8836c903f19bc967468b870a42a2284d18b0eb64d5a142c2dd01f107b61ca901b217d04ae33188fe81f31b9c07c412985f601ca07cc66f1d59037e33692ce817b14247dd407585b601ce1c880b70cd60ab2038c3910cd2469200dc0bd00f50006000801b112a07349a34029834e2222013c3950779006e000859312b2073444f400192164d24481807300e2009c00d81690052037c0a38ee5232e47fc2dd85590002231c49d812d1ee23e0c2888f8a800301cc038801b02d2009c0a38ee50ab216ec03a812901f204b40008f7681f301cc03a80f8825301cc038801b02d2009c0a38a011dca15642d8852b083a1bac862887510e61f5441892351186135c0a785151f563b9c7b884990255037e014816912161074481807500e601c4013801b01be22fc0a3888b1dca465c8ff85591402243c863887510fe1f543fd83bd07260d644679121029e0e6c0948fab1dce3e74246944081f322f44618359218e0e4c6f540dfa692249a06ed3591f61034e18d92f680534d244b680d300520d1c40f81a7120603741da888911e6053c49e40d380520d1c0698169103e069c0ec838f0dc6242c75a80df01ba01d403885591d7a136c2e083b5088e1ca4a14865d1db61a2c07c854b125500a60698169103e069c0ec838f0dc6242c75a80df01ba01d4038802903da156475e84db0b82111c394942921aa197476d8285139e1a2c6d08b2501f2152c46741ed81a605a440f81b3024607641c786e312164d24481807500e607b41ac914f07261b946f6854b0a7e243a0f6ceb51ee6235446781ed0e0e135c43a887f105a1fec28183e9097650a4453892f11b9207e069816903b2242c03980711dca4ba4728855911c6240c9a480dd075e25b403888f3103e053c5fa48f3920223ca83cc5cf0b47135c37683f10b453f5e379870e9f97173c9624fb9a3661b5c7004f858a123ee27bfc3e90a053dee14091049eeb01849694f738dd21bac46a4f3784a2386a798c64f0caa0b449cb4a8d81c20eda0bcd17f01da05e253fd31f151a14c453f4ee9806a009c7288b6106d11c9e39384869dc73b8c7ad80f11e953b8e07480eb20850a5e3e482969aa7354c64f8cd49d8f0a3c79b40119d8e321a006d3df00220032758c8ef07650aee08382ba97231ba45c84d019086485a4fbcd0113ed387604790788a13387428885092129387684b850b21390fe627f804d07f136c638986dd1a2b13c4277803896b3421c3499044897719aca10449189221a4c25d42bb83860aea4a2cdb113a918fe382887510a23ab4147863e91771b9c337920710d248c4756887b08aa1d4c078869490d31b9c7584823a822129c6f3482199fe354c68a852d19e5207e9e68f00903701f491c803f1e610e0e1c18279110120668928d4c8f2f05ac3cb464b8a622d62090c4f10241166604c8944800300047c54003811e21a2000cf87091e01b420e8f831f963b8c077800100063df41598f9911763e3430384391f020f54021940322ee206c3ad87651c06166477487ef29023e1425b8f7b0d221a22001c0ef091e01b420e80ff103e12d42d888191fae20248f188111d7e1d944108f71038a000c95e8e1d055e0ae41608f7f1ef63e341e3864b03b23dd40b492788007000c03e482181fe377c6ee81830b3607647bf83cf1c3a02340498f311f0a11d444648198b6201b428285110b32165c7b894010306166c08281191efe3dcc15f808f1031207e03688231042207c8f18ebf1fae14142888f71280200b408c8f73011e070440a82af05824fa47c684a726423e127ebc41d1b1e10e47c040019dc6) (ReplayFast.packedGroup 6 0xfc4a09474f8dd61c0c43a887f0e9e1fec55c8c1f18ed1d3e3f2883f21ca49a2090c5470aa627ca04ec62502420a6c860838f128605047a786d9063e3fb40fc8ebd013a072c0fc86f90e0211748a28f3707d219b49d28ccf286a1d3c37582df14a5048637c86250e0215cc09088d3289200dca34412180561894380857313b21be497b8bf709d2520c389838f252e1b8c36e85e722be0d0c8dc81211d793ae6269848097f30e3c9de4061844201841a24bf797262dcc54c86eb0e0621d443f883f0fca21443fd8bf924e643945fb892f17852fe662e8fa517f10a6e47790c2813b2e4c86e8b7315320274375829b24d61c0a5fccc030b1e2fe268ec81d07020eca069c38f19c631c42c882df01a634aa61acb911d71307e16f8c1f07752fde18a875504c60dbc9628c3497bf2d3c4978a4297bb299c52b8a7b28ee25ea5c9ca99172634741318bf697274b941318bdd0b1e2f7a5b9cb9316e54c562e686d9262a17da553c2df154d3f060a7939d1f81504e871880310f62e042a587089ee73b9c7b94b2ba8262caa995d32b00554efe5bd8ac114864efc59d548f9742164c5bb548d824a176e3ef814f1f820d440ee82bf03361eb439e85db09be1ee29d1c5e707f613bc9d15469a906442c709822128d127fe2ac89fea4d333c45f58c430eaa2a228f8c9eb061a258c37589fb23e23ce4383804b10ea21cc3ef937b197604940a78fc106a2077415f819b0f5a1cf42ed84df10d5034e06983baa41b2e9c2c98b7c9ee73dcc019881c8b3f167c93449ff89d2167c906464b8c9632fc2a589fea8272ec466f8a1b282634225c2d48d170a2dd2a46c5430a6e2dc2a45cac70a862b02586c5430a622c3282ecfa702de3c0282bc2b322c93d560ce8038921324249af80e28013416482b905d1f8a00247aa4b858a622e128bdc391016245ea569cb3315c22b4c51b87551585201e2ea8806972b2e545bb54438dce510aa44cce30a962872a43cceb0a962892a42cceb0a86352a917d22f1605508e5d1854316f14ffe3aa8c0a999f508c5d94a0d999e28323d0c6610dc21e82681d3ff0b26340a937d26f14d95126a3d8221042251225d2cba50b262dea7a6c0b31e9949a62748b0924d151a68b09468a9071b6c18f9050a9032eac2a18b80a8f70e3c1538345028a3b9aa24c38f11aa3b9c19f54458e02198c99c86290255510e37486eb1711358617d8c11843e01ca558cd6117622ac4608932318d951061118f4ea87b00ac6a68c63174e2aa49918c06a8731b8c4a1838f0daa50a2a15c3b127c6416aa11cc711aca2ad460a932384c63e9297acac913422ddc0968b42a5df431490b91f0a0471bac18690228a733e4c29c92eea1871b8c38a831b0f364ba410882210276139486150d18aa6151c4f44b958b222e5254cd2f5153113b6276932299ab1cd48684a11942233542a889eea823089410980389aa715346a95409871e385aa02c8d51ca1446637087110bbe44629ffccd90a6e330a622d405188a14c461b53238dfa4c8a9b2c4cf0982038a4fcd36513f232e28adcc390b2231524fdc9fb197614fc4f549fb8a9614c44fd4a0d941a150c4f445f9a2b617e29fccd4b0b2633aa590cb210b262c0a9f4cc5f0b2630ea9efd11506b107d60fa8652a7b74ef41af53cd875a038a9dec31902c2044419f53a788fe51142414bf78b22164c5fb498d8a96151c4c653a59886164c6335397a72e263c29f8afaa72f14c42a58990963f14c429f89f296032c0458f4b23960e164c5915371987e164c63153658a7e14c44f452db864a4b6a090c19f02414d8e1c9868a9603164c58053619e464a9a9accebd26d54d2626580732022468c03193e0a68f4ba418d910b04220884371871522be430e8b090c2a65b13ac3534aef95da16445774b5996b241fa995c31b1c7d034e1c980d2a5ef4bdc70a8ca916de1bac9958af9061a4ee453c882b226607e417b84b3195e49642808c88a65738543718ca925ee32242c98ca30e6a396298fd12116654c5e10d8072a5ef2dbc70a8ca925ee21d43ea8c89262e2be49dc91210b2229e40918e0b19354c5e64483850636164498e8c9a80eb07e403a527583420e1418d8d9a9c2b04ac65945238b3e148a616c6631c292d8e5af859316c5222622486ee82572dbc4448bd9191249d40958af90dd6227c0e689e0913f152c44f412b8e62164464d871302552c9617b93791f2922266598c8911122f645b78af90dd60c54899812d0b2627840e68ca2911332cc5929317185e2c945ec8b6f191230c4776853125ee324c43a87770fca2222592cbd9185e30b4654838f0dc61c4c5b78c890dd61c0c43a859319461cd449b8b25195d30b65ec92d3263e2dac7538c2ca63f2dbc6188315218a21d443f87e50ff60dac1dd825f05b60b7c8488a78a62f074c4ac52f78e0a1bac5b752e18d021a0c07152d3a5a62d34969944317814b4e5ec839516dd4b260f9828894e351dc85f8a7104c6323a962c57f1ba9006600c844ea57b098c6ea52a385de0be4071528fa8f6468a93cd203247707e48f2521790fe07e4909c7fb23c92176131866f254a217496751e5a31a01ca0c7c167031d47568f28b3294ef29dc57b492b872224aa8ddd381251546e6971928a94ef080c53b41578606055a2ccc1f90251000600085989a2b000468a4d01800234028dac00127fd)) (q (ReplayFast.packedGroup 6 0x1fbc2c984b4873f189420e928d0e0621ec3a9880510ea214431984d90b620e7c6248c4d0baa19bc85e80f92832182c245828701e2439a1cfc4d90c664a34316870310ea0e7c61d8c6909ae17449e0945907d22f2c26291a306690e7e3818873106221d442885d50cea053c47d8869217a097c1cf8c3909ae1454a2c8595179236ec2bb8c54873f1c0c43d88050baa19bc306806d0ea6506407c80f110d2104443987df252622ec8a9839f28e523ee3818875187e31b426b93c128b20fa45e784c511f3468c067467b9382408c570463f843619ea105c5d5046a21a433780f92832077c31f80f105c6475c10544d98c661074946870310f6201443a88510c5a4fa42ea8c8d11f6311c47c8c4d25264f0445d88690cde42f402781df28b2182c26c916a991b18b4380856d251a1c0c43a8bf30ceb17544df89cd138e135c33a4bf382ca3b225ebc6e32811293e5278702955f34d45574675a8b222ea208c5d50cea104430542358baa19dc11a4b1185462daa57ac64121c529c61f4892092f321cc3ef88750fca4c8c538897894ab295440f8bd695e728cc40f8af495272a4c3aa8bf2946f1d4c4028b11103e28da547ca8f103e34224edc96315e6276c2ed8c8c991721a464580f88bb721d43ea88732406176c8904c0d942e3414a3b8c0c9f430a94156879926f1305e93c8b329473343450f9477182d26464cb88c3132128de51b88c314710a8e2ea88690cde03e412f860d05b60a8c11893789dd32ec45d68baf11862e1a758c0e11d611c6e38092f682571c0409542679f9e099a38cc38f1dd112460788490837f1cbc0df44db8202136a234c71b0e320ab423482aa829b01ac0a6410f821e46da3b6c06d0ed93e2e38a9096897301b425c4f3980d24cfa76fc06f20c53ac606d8f8a9d4f00bc8504e9d884e45da6dac0431b69343e16d944a879705c41e549fb93f6343a710c0ed2721384e8b69392906f0b0441b45278cbe149a6f6c8eb2329355694d8fde91871bb44614219843251ea6a3c09d0c36351c186870910ea355467f92ef187248ac4e34d55861a1c2443a92ef1aa730f491589ca9a8f1c2443a8851107e2ccc4ae8b2c9a6b07b46074a6b8e1221cc3ef93b917f229aa67fc709149f21d4428883f12bb17448718fb70c830fa4238c1f9124104965d793b9149d003e303800f10fe1fec43988750f8604942388a1d0bb7012c3ef830d26f65232238ce2112b904964978d08801f2604547804b10e61f7c186937b10ea2144092814f0bb60d4400786411d3a11c410649219256248460c4bf9930a033c5278a9128ee297a1f6c3ed0ba617d25dccb330e1221d43ea883f17f20cdc79c833303f22ebc5dc86b9019e17d41f491a900e530964978ae297f3477c5994b918e62499a558d37702c60c7c7094a9f953e152c2a389bc953f26fc2a98c24935f31844aac593187914fe29f85310a9626ba29fc9ad0a7e2f6a04ec09d04361e6c4aa40af8cd602bc76f4955813a24e610d8e3f063a2492145c2ad05160aaa492c92b00e60a2e177828a813b186c30f809c80cb100405980648d4f1b8ca2392f31b11167e1fd8401229d0d069f18ea6813b0d0473383410396027214dc7011aa502761a0809d053607340158cff17210a6e1a0809d0e020a6c7d0862525ee33d42a38ded15610d0604e87010b3e1bec18c824706be0d041c3936b277a046c31281d30ae624e4492859312a90d062cf83190df6091c1af8bf90c4a0d022cfc09d0b3e1a9c67a859303a63552353c64b0d4e033c6b446a79f42192c5de870310e61f7c35347b98ba2496427a87b88d4f28b463c8d1728ee30822cfc7010b3e074c46986f9289200dc312857328d1167e04e87010b3e00ac31287f725ee1a9c0678d268b3f3e8437c8d3519ea16446a3859f153d37b69d58d769a8f152c27d8a2724b2286a69aca111721315e02785da97fb00ac5c8d43d0b2630fc5be8ced150a4c8c5f34a9f9a6a315c5cd8bfd26462a7a353c5470aa627ba04ec09d1cce1a9a4bec0d91d6114ee29d8c930a623222353c09d0c4a1a9a49cd36b042218bca0691610c5e0c6437d824706b61394867939b23c10d0618c86fb048e0d6c1af92150dc6057472f834111de0e0440e434186321bec123835b242a491c5e283b3068203643a746a786321bec123835f0dc624e41c3936b0c5e4ef408d93270e263e3c27486a692730c6437d824706b60d7c90a893911de0e043cd874f277924e618c86fb048e0d6c1af9215248e2f141d980d906822fe43a7c3190df6091c1af86e302ba397c75e434186824cd412e409d8c4a1c0497b809d12fa2e4449c874f0a761c0c43a883f03aa222493d8bf79bda3d3a3a7cb910a76333c3a78b8127562eea29dc53b0a8e330a4bec09d0c4a2fdc6a3870125ee25f40e9915e9a8f1c0497b897d1f492fde04e86250e024bdc931857100562e443818875107e2fdc1c3888924f643945c08b910e0621d441f90e52526330c4f981f91d924ddc1a248899a8e338a04ec6250e024bdc04e90c324d6075414d8ccf23721d3c4448bbaa4d7151c8dcc29b17d633c45448b8104c61f8c0ea8c42a1870274312870125ee430c47793470242457e8af80cf1765457e06780d38dd61c0c43f87fb01a62ad2861c1211f4b074c5fb48899696294c2c88263173e22247194bf7999e1d3c5c08bbb1352) (q (ReplayFast.packedGroup 6 0x1c044bc839f0e2a23bc18d9425126a048c09e8df10cce181437f83e90dba13542e1439f94aa2f521a8c00f046a0c5e11182858f3624e211ac00f013a08cc38080190c6d003e38080190ade07a4007861b046605d411a8285062e2cc4862887b100a26445f98a36862f431443a87d5061a448491a84f721ea2892142d0c510f61d4c43a87d50dd6276c2ea8af3238e13dc890423583d2003c862887f0ff6087c8f2400f8e0200640f4823302ea431443a87d50dd618dc38d93ab046a2cb4901800f224108d611980190e02351c31b423382ea1bac38080190ade3a5c31482330cc64ce470a93ab285508ce38080190ade18a474b8e9922f60e445e991a327c240420bac1e9218a21ec3a98701003215bc0ba809d050a08cc5f98234850b05d4142809d0dc607a4862887310621f7c43a87e50dd60064331944526722f743aa8be317b626b42058c511f810a160ba8177843604a20bac01903d205dc18b90c510f61d4c43a87e50dd60a140ba861b06a2175440f866f14de48dc53d417582ea0e360679268850b00640bb8317218a21ec40286eb050a186c10f82a306a347c458143178e0215bc4f78bf3197d0a1600c90c510ea214441f895d02e905de00c81e90c5205d486288730fbe21d442887e50dd60df419a8bdd0eaa4ee456841758e0215bc4f48bf319710066319838d03d20d4404e8177073e18b4a21870310f61d4c0f0801902e907865c68b89103e29120bacbb11496207c5d64019a8861c0c2c8887b0ea6201443a885110e6107494985d12782376c1f783f3019e1ee40f0850102ea006461a8bb48033104440f88db1692098c18b80190c8505d6381887f0ff621ec402897514a2293451f911308220a1418b8f3902e90e7e1a88633013a510c381887510a205dc10d862d12560df412f8bb1254a2eb20bac87f0ff621f43ca9113029a05d21c6c1e906a202740bb8b7928861c0c43d87530c662df440f8c8b14850d460bb81e90e1221d441688510c660d444ce8ac316e22e3409685910d6e44d4884913717061ae435d830b03f22cf4281935107d20e4c49092890ea10d46374817706a2262c1c6862d13410e36384887510a20df49dc897486a318b41a884d70dd218cc0f4870910fe1fec0bb838d073e2ec4238c92f14950e7e19a839f146230d4565439f913e4ee451f438d8e1221d4428882d016e164c1be8ac9174204b47bf84ba86fb4a4c2e8864127810d4637481771582082c3168b7684171c2443a8851252617449e093b903f20fa44908a4282ef05dc50181e9218a21ec3a981770416027431982330c5a431443d875306a234246828c8b151d0d46862887b0ea621d442887e510e61bac94985d1278207e41f48921019e2a4c3dc831517de207c52c420984121ea44074233997e32ec40f886901f208cc53d420b82ee431443a87d50dd6082c91a83510c5a2c3a1a8c8510fca4a4c2e893c103f20fa449080cf15a5082e0bb90c510ea21443ea8afb2406082c3168cb8841707e437585d127824ee41f4892114f505de0f490c510f61d4c105809d02ee18cc11a84d70c5a431443a88510dd60d4450b92930ba24f04a2c83e9136a11c419a4351871e431443d875310ea1bac2ea80cb28b20c2c1a88a1b1366207c43480f91302097c16d821b11ce4b641be43518baa431443d875310ea2144375929327820fa423880cf1372207c4bb423593d627bc40f886901f225ec119c25f05b618fa0bbc6330466082c20e862d03d2431443987df013a05dc11a8c0d117a048c974417783d205dc6b482358dd64f0428088bc846707a4105809d083a18cc31690c510f61d4c43987df28ee0d44119823486a30e341c08a5717ce207c5f14235a18a21cc3ef94770dd60d445f18cdb063608d21a8c6eb02ee032c66f830b046b4a4c0fc8343024622f2119c32d218a21cc3ef86eb0d7613849bd823312c6336c9498c57278108ce0bb8cdf0dd6053c86288730fbe1aec1a8823326f6137c270887510a24a4c9e08ddb009e22f43a281130269082e0f4820b09ae18cc11a86250c5a0dd4862887b0ea61364a0c84ad073d13664ca9415142d0e7e862887b0ea621d442885d5103e42f48e38449202225ca1baca2106ea265a11ac633041607a431290c510ea1f5491a88730fbe51dc20e862d17e610e421f823502ee2b6447c8b28846b2b6c47c8b2a841718940f490c510f6201443a88510faa1bac20e8633041627ac4f7898f0baa08d433790bd01f20c349019121238e183430582e103ba012c270850d1dbe0e6c3ab420ba18a1bac67a817712c6176c5814177829e431443987df28ee21f43ca887b0ea6201437585d5046a207c434866f2832183411992450f7622f40bb8e03007e47120f4d28d0e0621d441f81e904162d3c5a690e516aa186c5a68b51251a1c0c43d880516ae230c3148b5a84171c04946870310ea07a42b7883f0416186c38d839f17e630cc8728c46873f26fc87289c684171c04946870310ea07a42b7887b0ea6201441f839f184e30cc62490e5188e19ec19682230c5231341058ff0873f4a3438181e910e620c443d8805073e26fc4e489bd09ae0d262ea80cb0816183c1a48884873f07a4380856f17e507a6312839f16a22d3c26b841d251a1c0c43d8753100a2d5c2ea8411019618cc5ad88690cde03e4a0c82b103d2183407882370f6a) (ReplayFast.packedGroup 6 0x33d45fe835118424c8c55e43518fee2a721a0c223071e1bac381887f0ff621d43f2866923ee0d043cd8c8b18350d0667a8591184249d469e4209829607a406982090c361bac381887b0ea621d43ea834106920d44598881f14790d461869121246a13dc0658a2486932a2440f8cea86832cdc8908cf5246a13dc1ba420982961bac0f4870310fe1fec43d880510ea1f54069821f0c3618b493c86eb166e0a8c598414b83d2034c007814b013a08249d28c43062e31e463a926f0f010c5e3fb859118b50af65338c3f187650fc5e1420984460e3c334891b1c5a0ff410c414b83d2034c007814b0c361bac381887510a21f5462182090fee1bbc22482bd217a31d215ec9cd15ce227c5e742358b7a421a0a5c6eb0e0621d43ea814b188508262c88ae3246a270a0a5c59302962b92102c61b187507a631480d2829748d44e240d3829608d40f486eb040a1c0c43a87e518e2082455a8d690eaa034c60a42098dd61c0c43a87d5041108160a5823503d21bac00785050ba2033c15e90c503fa4a4c9e0887510f620143a98317013a13d4a2c82051842207c60d420594ba08145304317a18a21d437593c103fa033c2e884f528b22b7215ec14b019e17440f486eb0e064f0443a84f528b22f4211fc315159d08d60a5823f046a31c415e8ebb199d0af60158340846b07a40a58234847f052c0f486eb0e0621d43ea8209046b1bac3818875107e439406786330255052e0a58235013a08fc6b48c8b1abd08fe0bb82358296431443a87d503d20826596923514390816027866f10d2506430581df04124cf20fed0c510e61bac0fe40198c6600620fec30d0f7107a667181e9218a21d43f2838c83d3052c67141e594e2438a0f0c6cf2905053e902814e82f330e4533920515bd05d64c087551365053e0278ddb0ba21bac186912103fe471c9bd83d902161d243a2918309ce15ec2be863d1baa0db415e924482971bac527401985f619947d0400f8032003c5dd4019801e344c00780190e0218b42b78bf31451006600c809d2886003c381887f0ff621cc3ef8875029605d40bc81e903ca078438094430e0621d443f87fb03d221cc41887df029e22140fe80cf1ab2102c65241fd9c2a102c51c41e98fca34345488d070b9e1e3c0f680cf17e107960078019013a510c0a5870310ea21cc3ef817509ae079450f8a190b9e516406789b683cb003c00c809d28861c0c43987df029605d40bc86331aca510c38188730fbe51dc43f87fb17f2033c4978c1c82f31c0c43a8c73189631ac2e784d728b2033c5e6417599ba27b461e8cbd28ee033c5f2414b80320274007814b19e205d46868c8f02f2341a0bac00f003202740a58cf102ea07864ee8a1f143205e61f8815082eb052c380856f029e05d20a5c00f1a26003c514814f029605d60b28fb082971c042b6866b016e049621c94208033003c5998019024a052c5bd89a3171604b437484d7245a44d489b85c30cce0c2c5a383e9070a0684955925e8297003c599812500321bac186870310ea21fc3ea8d530ff6052c3148175246a289c497898482eb1c042b789ed17e632f20a5c62d00310496007814b177500660078b330032049459986eb0e0621d43ea8a6b029b337491a8a188033003c599801902962dec4d1812d1771052e007870910fe1fec43a8b33061a354c91d914a8033003c59986330c3e510c3818875105a00645bd8b6913462e2c5d7812d09ae0fc428140198c66187c33282fb001e2ccc186914b03f20e7a007c1e90032003c0a6809d28861c0c43d8753029605d4314823506a2510c381887b0ea607845db84d70e0621cc418887b100a17542088f1d0816032c28986770c1e22140f281c5046e164c3d88591047d05d60a583170299052e0a6809d28861c0c439883110f6201443a883f001e1c0400c856f02ea05dc119814b21ca2e1c5d684d70a261654183948e8297510c3818873106221ec4028875107e266c46688d116e22ddc5bc8a43252617441f68f1d081608140fe86770c1e08dc3d6873d09c2052c28b4175a8861c6c77493ab04690536007801903d21c2443d875302ea186c3149443046a0d240f0835102f22b2c4d2814d249d05e6384887b100a230c5db414d89ae1c2443e879510e620c443d880510ea20b456589a511be2ed4528812d0baa104478e840b03f608040bc85030cee22141f5814c86a32d9c520881f16d50d2630d94430c5217c4384887b100a087c3348349171a0a8c5c443498e1221ec402944306921c042b78ff1051a0d441cfc3911f410d4612d82531e16402c02081dd041a1e8c8c5823b0f16175433b8f1c86932c445b3423596be2dc45bc83e316f905d60f4870910fe1fec43a883f001e00640ba820b046a1c6c8728471165508d6007817504161c2443a87d5107e1c0400c856f1d2e08cc87286f125e908ce09580cf16c9082e5608b772772290a0bac70910ea214441f8701003215bc007871b02ea439456489a1170e04b491586e922123e2435c81f9289a24820bacb7115822ddc374820a801f00640f490c510f605d4119800f013a08d41118351073e0d2468b8d110ea6207c54b4349a18a21cc418887b100a21d4416834907e60fbc60d43f3a18a21cc3ef932328ee260a1f7c4d711de509449a8123027a140c6f888a68693135c3758348873f1b8c862887b0ea6)))) (q (q (ReplayFast.packedGroup 6 0x1c1443a87e5028600ac0f441438b260dd209dc1430722003c09d810b001e050c0a78205039a0e44389916f0e021cda102c6eb0e0a21fc3fd88750faa49e492b414f8c52053a0bac099012a0aaa0a7c14f071e003c0a081cd0216050c0ba86eb0e0a21d43f282050466164c11442338dd61c144398875107e3edc0fc834306161ee20a7c00f0216050c0ba81cd0dd61c1443a87e502d208142c9814f0453300c3aa8aa4829f1bac4fe814e840b003c0a1817503d31bac38288750fca49a20bac1cd0055050e085800f0dd61c1443f87fb10ea1f540e6927904664f1c580410b828605dc0854143801e0734007810b0dd61c1443a883f17ee317209dc8eb02ea050c09d8ded07fa3dca0bac2290cd60d0c0ba86d9257105d611488eb0686465c36c8f0c82170a1400784d502ea05a401581e902161bac382887510a208142c98a6918c62f1c30d943f18bd0816375870510ea214430d82bc82171bac085870510e61ee462e4175801e073438084d502ea081462983910e261cdc8b74205987e322c1024175801e073400786eb02d21c1443a8851021648444fe837c82172b7c18686eb0e0a21cc3ef937b10ea1f5456f8c39186e44cc901810b02e9137e274853889ab18a426a44d998a646fa26ac4d50dd6003c0e6802b0e0a07a44398c5d0f72310a26ac629001e1bac0e6870510ea3174428883f0e020df4871924d185512ee3328099012a46c41544471a4aa331468d44118dd63acc38243f381de01ea18acb0d15f614dc57f414f829e1bac382887510a221cc1be833503fa0c5499187b9146907f6568859315ad053e37592932782013c382887510a2376c2e888730fbe1f943ea830d224207fc8e381fd26f6053c26f84e110690fbe428892087db031c35943e381a2036418443d986164bf21cfc6d9196d0a160e6800e82f335b43bf4177a882003a0bac6eb0e0621d442887d506fa164c0bc400f82ea28a4007854b19e205d60bb8175135105de007854b170205d60bb82850dd6003c1f1870510ea1f941cf83d902ea27cc2a389890eaa164431689ab0fee275a0bac00f050a05dc1f183d9073e1bac38288750fca20fc1f684fb0b22438c50287f702e90fb6142817707c61bac38288750fca25ec4f48755066a26b21ecc6eb0e0a21d43f2870112fe00ac3aa89b0873f003c1ec839f13f10f6600783e30dd61c1443a87e5050a1c0454a875507b10f8e4e88177801e152c2a98c890c5a003c142854b02ee273c5f5833519c50f6619a853e873f1c04316853c862f26fc2a189c4850b003c18b828513e618b42a389e0850b0c5c1428a1c862f003c2a9854b062e18b46444317801e152c67182858dd608ca085c04b0e0a21d442885d11bb649640ff886b02160f643d38b44847f263c2a1899284671c1443a88510ba2496432090ca83d30c3411f4177801e152c621414d8ae641420a5d1a31ee24042069d28f00e5003e069800f1775006691d882a801f034c0078019013a052c0a68233077e21d443d88510ea62e040bb8bbd1696294ca1f8bb682ef1fdc0bb8ed10b222e6c0f492ce8467006410d828482ef0c5c5a7414d81a600640a58b810b220e3c371926d2851052e00c809d01a605dc0a6814b0e1221ec43f87530ff608cc2c98a49174e207c5d1438d96e602dc335910d015e40920bbc0d302ee00ac0a5838d0b262eaa1c6c99b16ea3144720417782ee0066069800f00320e7c5668b8116960e344d4439f8fee2e042c88b9e83d32e6c3378b968033034c00c81e900561c2443f87fb0466164c4cf8b41158e0e36096902884672f7c5be41e98c52003c06980190e1221d441f838d0c661f54105823321ca07a21c6c01901a618a4151c70910ea20fca47820b1f6e08ee2c993dc8033034c384887b100a006411d821f0c3618b45de826b05462eda11dc14d001e034c38488750faa33fc0f4cb77159226840968b430fee2e520a6c0d3029a1c2443a8391051a1c040f485f1043e19a430d862d1f4215cc16d8ff104b6094c785900b0082077410687a3231608ec35486e70ea107a6428883f12ba523a00cc2fb0c5200643199348803318a41c88019291d05360698b5c82972d4c2c98b4e8033174400c878e81a70534069814b0dd61c0c43f87fb001e07a41c68cf11aee0e7c60f8ab8873f1fdc925438d8dd61c0c43f87fb00560e7c1c691cd18390e7e541892f19d90e361c683950b262a9c1dd438d925e297a1a8cbe50693164c60241e983d2053410d86eb0e060d06909887e86630f5474e41e9829a034c375870310fe1fec43a87d5182d05360698c76829718a400780d30dd61c0c43a87e5029605340f4927b0662337475d8c0f06da06443bb8d2486630e3c37180cf28520ec48758e8684132a0c6728be503da39220f4c14d013a034c639814b187a18a4375870310ea20fc63580cf0b9e467455d8bcc829b052c37580d30e0621fc3fd88750fca1f54599830d066207a4104920503da05343708661267226dc91a8be48413261491a8a8283d32ccc4e592351879052e17d931707221bac069870310ea1f545999203003307e430f801881a7034c375800f03d21c0c43a887b0fca21443a9814b041202741a083510692164c2c88375071a1fdc37787770892064485e836d18350e36551881f1a650dd601593ff15590d4600780d303d2052c104809d0682) (q (ReplayFast.packedGroup 6 0x1cbc31183d1039e137c70982330c7e0fa42918e3b0a524e6c23e81bb0322189c00289e10686280429f8f0e800b00142588ece8c4f189c3308d41154a350c601866f100d19862fd883d10022ab46a88c0b287e352a31fc72f07a22a3431ec6d90d9e1b6c8a293c50a510c5e18b814c8b4b095c15386cf070e09a4469834506060bcc36d875f01c614a42d292488c4f351440c8c071552222c6a646118ebe184a2bbc0950136034406d8eb88a9312ac0714539a83e496a28acfaf20b20d2c80444e58df2139430b44df8ebe4cbc0af44d593b21e32236ce35005510b62368627084610b4849446da11a3c44213908a871b1c442f28fe5265a00e21a8c9e3150e15244c3434da276137a134c269220609a41c38345039644ea134c63f069a074c0e583870e5e1c3c367833f0a6a1b347278ab128ba15dc31e86e304a2095c1e881a703664db49c585bd071a09a42c484d50a2a0d2429c8f2e869b11b431e81d3069a180c1fe8ef128f50d360e581d324ee1e341c3846d00c218f431b834f11a651241ef83e107ba198410d8351069a0f841ef8035006e1b8c34285230c220c6ca1943518c7a11b40e581d324ee18dc1a78ab111a651241ef83e107ba198410d82510f1a1b8c77281a706721634308868506a200ac70a867b08ee145233dc3c501ba2e742c88b7e8cc31e34330434d86a20d32330c2a70d9e0e1c1a2879b03a6069c0d9858d0cf61974330467b8dc63e54798866186a23482328c66711fd11b62368667070e088c716446d839618f431b846d0e6a1c7c1a788d32892194423f91a308be3c640158e148ca318dc1a788d32892179c558873503ce1944128821b0cc200ac1a8838d01ba19d65bf85931751198638f845f0d0a121405692e08ca31cd488586db07ce190622b914c88db074c371938b039614f43c688ff0c7a18dc1a788d31c2a512476c86370bce0e1c8a6846d09461b3436d8f37067918f631e863f8396517a31ec7330396074c29a878d1859189e789841f1e290ede76a8655076e507a305d1fb074e176e9c083588a27144c77a457d82d63eaa1a7c247069d15ee131886888db11b41f345778e5e3f5a29fcdc310361d8c8d7853f0aee05ac7d58fa31f323eca2bbcf831efa3e647c6453f9ffa3fe46eb8f3e8a7314dc29c816f1f563ccc45f8fb28a733d7483888bf210d14de805816f1f390c5e3978623062d148e7b88dbe89eb4b8434244d589ea135429185371dde3c947708eff1dd63cbc07482b31c3914de21390708a4741347958fbd215a3f4c85b82b31b86387228ad07112a63c2a289d005084e4022286d40b0ca1118e231864e89eb0d2484244e785a20a0a270c6510ca6026c1b044dfa2060d1226acef7202a109c80c4419a07e40f42118efc871b2a3443184d286fb199c1fe8e2c86eb3d1c7b3863b1ed10db622b80e286a31c0404e8636869f0e1c18c86fb27b50d364f8859314250d2664d8dd919450d0e4098cb0862f518c1e840c181820f42142d193050a46ac7844307a10641dc31d902a857b0af478484251e090af621490a4854707749d4841885371b641f3423b8476419a142d179083e3c0a134ca8d0b5908d6640823484773c2c211907084672a34269420b993e082a114c6fd0aba056c291420b85363212104c71322dd08163f8870483d30c1c8ed92b682f3296c2c88a5682ef34ac2c88ce2829f01cc49582c527d9050e22e819f007104ee0399091234640440f5809900c60f748638e371612472a085d32902b61bf4504824322c250da013c3170aa2152c61b400f850a009c0078ba481a713148de400f850a04ec00794410276009c38080d316da042c30c86272846483464580f905be290c2c98a4881a704ec013800f0e1221d43ea80d30056050c0bb8593029d05de56092231675050e013813b001e034c0158b730aea1c2443a87e50faa05a40a18593158e2d0434f910709ee186c0658ba28287290c5a78ac116764efc100830f220e098c1b581090285034e5b98629072202dc7788c7d01a608ac10b90210071034e314920d0e1221fc3fd887b0ea601cc06982db07fe235c5b184b107862d4a0a7cac724462d0209dc0272902003c013813b291e174449d878e8277009c09d814f291e522c105823b1055053e09d80270545050e099839902f104ee013800f0276523ca458b73170a0e4441584df03f20e3209dc70910ea214441f948f0ba22bd43c7410f83f220aa085cb530a862d3a013c285021605dc013410b821e042c59980270be226bc1a886eb0e0a21d43ea920310fe1fec3f281ed029d043e0a1802a804f0a14375813b0e0a21fc3fd8143021600ac0878027181d043e0a1810b027600ac08786eb0e0a21fc3fd81e90b26009c60241e98dd61c1443f87fb10ea1f9441f809d0411043e00781cd001e05a4085814302762ccc01588e90dd61c1443f87fb10ea1f9455786eb0e0a21d43f288730fbe0c3489988e900964dec9dc81ff1162297c1ca836d217e0d343a8834f224e0ac413488270f76173c0879342829f1bac382887f0ff621d43f288e9061a44cc0258395217e4e841dd414382161bac007839102761c1443a87d50fca050c05b81bb03220db40e68391016e06ec0a792731c160d220a7ccd30b1e2f940d08cc68287048c0a0931e8277042c007813b039a318209dc95502170a1409d810b0dd6) (ReplayFast.packedGroup 6 0x18f606a80d70d19125e2de83610c92191406c84968c770b2c1844233898a08ca317ccf51f5a33c2313c56903ce16a418e909c8b3f16f41a18a791fea40dc1498f6489cf19746df84e70c9d165e45b826311e1046e08d8162869f16f41a74549a0ba416a2a2c9f720b514e61a1905e8a3b3f0c82d4419a13240d431d909e870f1c4449b436d9f860d3e640905e867b18c42b941e186363b9ca1981e0862f0c249e9423387f616920f0c6d908c63b9a002c1cb00090306141850c805314fc051400583a600143198005070e00a419f86350182086ca0688d304423b9c36c92e9044608440f08ab104661ebc312846313ee15b40fc82591dca285419e859313e108ce014940d03c200141c3833f0c6a030410d88d304423b9c97482110c4a095ca0f8233051216f418b825105b10c5e2b685488467117c18b41e1870e00a419f831f0182503446982211dce4ba400281e104662a340af84390c7908ce002838701820884014940d067e234c773831f03c21b3c36c86db046603840af859f0c7908ce21c81cf06da4512014c0050c6608cc1a783a700510ede2d48418869f001411986350a3a27dc2b6834f027a030410d82110a721ebc2a285bd0b2e0ee404a809b01b616b47e78257076e254449f4597818208cc09e851d000a18d42b6853907564d642a4c3fb0c4d0cf6116870310ea20fc19e8a1c8a8b086c10887af075608842a2821b04221ebc1d581488a7309449ef451d8a3a00140608211046614e41d586250dfa088c19c86e30a7e165c2a485ef006221b4313ced70b4b09642234549818214e4119800504220884312853f067215222cbc0c10a7200141088221046604f41d586250a7e086c3d783390dc615142bbc6571a01147600280c104220884119813d0a720eac312821b0dfa0ce4111853f0a3a392a2a4c6e3123e3404968895a8a3b1ebc00286e30a3614742a283e50bde16f401881cf1dae15222a2c65d092d14fe38885bd04ae02ea29cc2330dfa030419c852984a20d6a24bc5eb09c243ec346446388be36fa119c0050c6608ca207c54b14290efe9189486846708cc06088d3042208849248d15034e12021dbd04f216a3dbc85c883920710c5e2f583b68467030410d88d3042223541109161046600ac18b84671f250c5e11980c10436234c10888d5005604f40af8005062e14848d08684862f00ac2f5843908be4512119c2330182234c10888d508ba069c47b42698cde357a119c0050c6a348400282330182088c10d88d304222354961826903f2118c207831684670014119855f1a410ede327865505a20eda1a2cd290b223382119c0050a56030410d88d304222354134822308c60efc43a883f04661b2c2958317862e0fec8a24317877e21d44288449062d08ce06082110442234c8b083450672088c119876f151a16ac2944233870e1b8c1e8871704661b72231c0c10442234c108813d06c22d840028269068a086c2318a8d0f5e220c7394463a83e1d7c24b85210b5646842314497887210fc29c44819f2e162220cc31d210904de09b8a2e881f28349188a0e86eb28347248a0e868b095c060433da526392450f433b9a7633ca060c0050c66030218ecd571a7e165c68c40c1800a442c3678635067a4dac469833b0dc60e1c1a286d50db20c740608545010a021c36d862504aa06640c983e713ee15b429c84571106105219ec00522164dac060844503c10cee12d80c0862f11c45c98dd524e503060028633000a442c31a936b063a1b6c1c38345062e097431294610f32092ca0f82a501c2069c0d980c10ada27dc2d68f3d0b122a62060c0c103c210e42434317800a442c18b936b11a61e6c18e947b0c6a27dc2b682f305ee189412583030db21b6c19d85bd067a0f9c21a8414867b0f74869844686770a0c36c8148862f4dac17980052216234ca3d83030db21b6c0f0843906da0f9a134c625000905ce7608a8481831b3c21f9482817f09ac382405b9d9a022c0298344800b00141c3910300b500160e98005281a4dac05f82570e2e0e1c0d980c0817f225400293c3000a4da400282690dfa0c6431786e31b1215dc05f41498cba143205fc0050c5e0c6413486fd0dc63624a06813d02464dac1a3850528921d3c1e98843225a17ac99592eb0b7a148c39787f3245214ac12b825107560d7c0d981cf034e05246d9851b1b4a122405f8343208e41d4787906b20fa03b46da40bf8b7a10647a18e2f056602fc19e8173062e205c8fc87b7047a182481343179e860c5c7818efb092e3c1a18bc33b00da0acc18b80ed0eb6000c8c08fc71e763f2219ec793107e08ce98a8470817f02fc1198f1b102e21248134317881e0dd42118f6d1ed63a8c79a423388a202fa002c1d3000a1b541c3833f067a1c5c0d98257018108662b984d4800b234c00293c7000a09a41c39449043638fc17b8037006a13ac3678316800b234c0028219070e088c1be414d806a1be40a64005912a234c1348387000a0cfc19e813d028a08cc0158361090209a41c3833f027a05142914481828a0e1c37186f50dba069c887916084670e1c002833f028a04f419e85a511a609a437185230e5e1bd41e88d89039e06cc1198b61225a1202291c6e30c6e4cb4a24400583960c7418d831f0db21b3c18586db0b4a234c134838707721b8ca248023062e07e419c8251029a))) (q (ReplayFast.packedGroup 6 0xa9c06f86fb048e488404e835b277a1c444be874e81bf002418c82a7042207e47288145027a0e3c00286e3052223bca0280df019e51940bb40df8e021c541b0846d1a0208b4381887510f61d4c1c68d2722b62a0406f8684871b20fc2fd83e9070e117c32e873708fe12fc4ea429180120c6415381f907b201841c6817680c30c6415382111ca2051409e834d0cba407c030829087b3002418c82a707b20fb421691391abd10b643a88511abe35a460a8ab5287e35921f6c00906320a9c1088e51028a04f473383ed0d9a1b2c95d829087db0c6400286e3120225f47c7816106b90f660fc83ed07b21066381929310ea20fc7248d6e87db08440fc8e51028a04f418c86e307da1b941168f8f12010fb63818875107e17dc2e6865705230a44a02438d871a0f6635a878e871b1c0c9498875107e3924696859119c90df69708e7286db12a44ea434f8dae4aea1a6c38f000a05042a2433f8b26300a19ccc070b262f9a18fccc91a3d0c5e886846113a90c269718d9a85b3192c3fc429b82060d8c963830884db36341f64233a7ca3f0c55593e3233a09ac2a9925c8437015c0454009871e00220f0c5ed00c1058e984830882370a4401c410d9b1210143658290814747ac242406186c2125c04c84e0801301840048ebb000a0184371800928721cc41d8810d0cc650a47e893ad0146512431883dd03d218cc2b7410d801218cc00280610dc60024a1d800f1ce23f0c1d894390e62198ca148fd109964eb405187752892115c3e38dcc80b71564119400980120c6c97480051609002608d80050762078400785bd001218d41b6400980c20024a248fed024623840e680d103c2001400783b10236016c0b1862b1ce2043448a88a30b8a15220b1cfc307620d3a004c00503c2003c00486351f860ec408d834e80130184136872d001213bc0b1833f0d9e117438785bb0b0d058e00484ef08ba069c2c6410d84360f64086400980c20734030826d006a002419f90dd0daa469423a847d05350026030826d001200141d88e71069a046c0f0862b1c7e048c15381f90436095c01b82890b7a094416c803502c60c5c4d4831f09ba037218fc62b069a1dd438586a70b8a16f42168538862f00c42a485bb0b8a37a422b84aa801301841368e710e5a0d3401a81630c5600dc08d81e1000a0ec418586cf06721c3c20c94331536074418b80e10b5e04340d985c50b3e10b41ee8008821b31449f193e517ea41e496940099b923e9c7e2810d001109b608d81e10b7a001400783b106d90786030871103c219748d2421b98a24f8c96983f10a6507860f0811b00c2086c13686ff0e221b8c436911f0c91086e030821b04db407ca24421b80c205340f082a704420cfc09e80310e22088c29141e182361b6432b94490046086c08d86d90cae5124011806104da4a0c0f0426d82361b6432b944906fa018408d86d90cae51240a686368437086c0f0411b800a046c18d8b18829b0fec32e845f28dd046e136814d1c7e0a9c30d89430236088400283b10c46189412c82511c2a14f42b780dd071a003c18f840504750e361d88fc30a92269a18fc03100c2074427a426d80c2001431181cd04da512480f84de84db053400286230c4a0ec429e856f04da1a14007851c84db188c0a686250ade14f418f8163000a0ec430a80dd04da003c72e8fc3134e016c2a4426d8062018434086831bd10536371814d0e2a23bc18d879b25d25124110813d265905360a6833f027a0a9c11082110c361be40308e71000a189412c838d0132026c06c80db1ce2184436b826d1e6d0e361d886e3071a148c0078fc30ee9137e0078970829b01840e686db0df2137c309406180c223bc18d94491c7e00ac0a6868488db068427784670b190f9e07083b487c313ac91e414d80c20534318831b1c7e00ac97488ef000a1b8c311863d10ce0de448481ad094643349c5414d80c20c6c71f80050dc6053434d846c829b1cdc9c54061800a0f840a68061000a18c4342800f255905360308685029a0f9c00283b120be13963178593224a49ea20cc21b12490f9e0028c510b2618fa0a6c00500c21a1400786231f86186c3128e150e6e0ec437183e707ba0f7c05188ff21aa11dca199451029a079c2b48419213612c46a7414d8c4a188c0118035006213940a682511e9d0f9e31286230bce008c01880370bf245141f38d150c4d17e63128623004600d4018845d0c82189c216825509c914ce6288bf5155614cc2fc429b8db60a6a322c5051d390f86a248141a7a24a5a030c0050762191405180610cc61a6c47f40618c8a050403086230b790186315864900c20f8431a840487c300dc01a83e107f6139c10d814b0d4601ca324c65d264a30642a2d44908c717ac148d43308c5050600283b10c8a028c371873726660e1c47f8651001e0bb42de8e5d1f8618ec2a2847d08ee51443248169128605047a7831f1fda4374a2493a31c2a09646ab84b12066412c7b18f1505221a3a324c00503b115162a2894302821b6c36c8fed07ce51222a2c005252e51242f391450ada1512322c6450c62026ca24800508be003c22e8d208c8b001404d944908be003c22e80350b7a39743248623000a0ec47e187370c8a23fa324c47526224372322c6d50eea096415345f9a7c631449f28bf509ae173c2fc85028c7f302c63383951755) (q (ReplayFast.packedGroup 6 0xf8414680b721aa147474b8dc10d1e36540418e608a3b02dc1468169083a0224291851c8897383c36b844a80cb04fc032455fa46220ac590454395324ee458b438d800a0e321a7cb09069d117e22f83fb0bd64512090c121256514fe32e80e108b607d423fc65d08b6128c23f44eba21a055a18bc65d062d03f607e808a871b17c40e984eb0a7e0e2c0e5866b016e0bdc7ca909103f2097c2a48875107e3edc599919f024647740dd81910a864d7c1c683e91d89152638487050a8b1baca404543907e1f947db8b33233e378c8178be48a7f0e2c0e587db0a73073c33580b705ee3e54848827301c6116c60c9011097a3eec34292528a67470484491d88a5300841454523887210fc8d1451d9b5620bc6e744f58cc61ccc88b44eb83a60f861f0859306770cec54440fd81fa44f2270c6c92091137e3428e73050200e2242c25d0326121423f84430f8d1356380897f277208fe11f854b0aa22bfa02dc65d1ce6193c9af805a896719742d591a121e5112e388846123664edc0d0844a8957197423091b3281e4b84000901b13aa238c2c584978352433222bc65d08c246cc97089d487c30f845934419883238da216cdf71cee39ca1f6c1f907d910661408d54881f1bac76993b914a502d605a840121b10e3e193838e87db379489784b287c34ee455643d9931a29d21dfc82513f24ee49cb438f8bda519a1c6c3911bd50e060028b3e86eb012c3b64369a77a05921a7cfcf12150d36871919d1add0d262b68e96868b1bac5c042798cbe09e46f392e10a190cee9dc8b0a86373924a4242098722082218cc6cb25b637c2176c01d16690a9e1219466849f03841d942498dfa0dd2111c28905da0922110c3a7259908662d4908520e241fc7858427069102ee17b80ba842310d421c85ca83d32c6c583415d97ea4b4c20593e482834c24874413d83ba4ea406141218a86103a030c1211912152c4f0405b88b6038a014c3fb21d9002636b864e800b00a4311802900c21be400286e300120c64123835b242a016c27485e912fa00a418c86e3000a1be4123835b242a397ca02405b8052002418c86e300c2001437c824706b6485472f805b12525122030c0091cce00a400486fb0632091c953802d0e3100a600286e300c204f4738838f02825124014871506360f8471f824e80530184002813d1ce20e3c0a09449004600dc37a86310c561b8c004831906d200a43f986350e3e1c5c12881e91a020d6c8ab8bc521d900a637180610c5604f437a80051ce20e3c0a0944900120c6472883690abe00a40118e67043218c4275825106be0d6c28d8bc50a7e0ecc89680e10b0e134c1428c94805318c4a2383dd005104f6030838f00120c6437b8e671ca20da409e8222828b1014992411b8752120a030c0610702002489593c3063623bc371811b1d76198c8b4944900561a1422f867d0d42120c0d680ad069d046e030838100120da4110821122564d9c9e1831b11de016c37187192892046c19a94650689046e32e945b06c21a1422f89d5094606cc8664061800a1b8c1c7806100120c647338e5126ce0da437e8145027a084408d8663054e0504a0286330ae6086426a8d011cc644b40f49157090a13048a3411b82360e3c004836903f24d9c9e1805b000a0d34954800500b6046c1c7800906d207e49e19367069a084418c80610dc6057419d411b8012046c030c38f00b6001400493c31cce39449b38369028a04f40fc821100c20e3433183bf028251246908d1508ba16342c381ad2626120a1dfc6631ca204f41c783691cce0c645eb82510d924a9a1c6cd7b18f60e3490c8d751c92211c3e490bb157d0e366098d5d15660e346b1433b98b20cec2c88d3117fe2a8469b838d85be1f021a6cbe9069a310208dc11b27750d365438ce119e6448c677429188061812127c5eb0055086612782190115088e12892a682ef3304674840b190d043612182450181016e02d93c30011016e02d82230521016e02d861f021a05dc765805a84332f141ad417780b600240bb82190dfa0a9e3318319000a1cc426582a717ae39ac8a08528843300240bb86fd00b6198c18c8701000a1b8c7338e51071e04f41539297103a18cc10c88ff0d5607a210cc259043107a689693a682ef016c380817703d2073456241e98c66079a0bbc05b0cc6002418c800502ee1cc426591ef1ca204f41538251253105de086800906320a9c0fc8889045a10620aec91f07ca1bba086c05b021a23bc371916928921a6c342410d85220024086811b84a20572030c061023504360bb82910442016c388800906321c043718633021a15bc1a684cb222207a21bac5db06f1057611082110e220c6400286e30dfa15dc1af835b0bd605744be8ebc869f4f341bc411b86c2046a06fc34f24e1027601c84671afd01864be865702c24b5a02dc00906320014371805b0df6091c04e835b0e2217947918e6726c2397c30b868312fa347202dc00901be05dc562806106321b8c728813d054e08441ba838d141a434444d944900b6325a1c6c00901be05dc18c82a703f20efa1bac1f90dfa1c042958713123e3e3c73183e50dde28444ec8a0f06ea169441f927b095a4472030c0df00120c64371871100c223bc3cd8211044205dc56285770bd65122030c06100110a469dd800882ef399c00440df80120c640028e67071e) (ReplayFast.packedGroup 6 0x177c28645e78cda176c272456188ba1582231c4630072504420193fc8bb7177c8d9459f87fa100c76d456189de4a5498985868abf0fa486c4503a43633ba13cc38b07a2073c1d5850281570c846f28e07075a157c13c82f90155157e2f5819d06c246d4058942c8aa74afc57b4143a12202dc0398c1903d606ec10e8142829319740a4810d1daa09722a4c6350a8b15ac894432f86420e9c1bf832e84430aa415681eb0441150e1c58359283e07c40d482a88a0719640718d8d23ea07d21dfc323077d138664892ae873f4e0424041e18cba13840f0839e8803100405990d889eb197423080210166139c24186d709ea1eac70041f78e220c8c12181ef03e607da270c65d062e0786704819f03c1137e37b86df09ab1b5c36d936087c3135c1f0919c89932e64957436d864a04441b644858406241a1f0c3e11089103e23184de880b29e41018af887c3202c28143d98c7a18ea1dfc20f25610e7e70091b3281e4b9c00043838cba3804230831a86db091c91043098e022bc49c2922e85eb017c11742ed88b607d2161c4e9286d0af68ba8aac84ef4c1c593426d86420a9a119c277069d07b6264840483d3026404a82a883631c4446e418fa59a07c41ad41798aba44fa0b9c25b04b201ca0a2c2470df651b45cc8160806300740188144821715840ad942f0dfa042ca1b83b3283905361d580e282570e9c489406580660c8c12192a680b7016c05b8391051a01941c6800f0e220bec0398383076204ac348869d17a6096474f8e6f1b2a370474282c3007a3952095c05b00ca0e3400780b705f60e0c03981f90be2468c1f486330c3e0964095826b057a50d202dc38d001e019402d84cb0a9221d441f814d08c21c4434e91b30dae1734361858d17a606c46f990d8829b0014032805b0996150a09fc1d103d1016e1c68005027e1c04007806500b618cc0a6865d02e6407474b856f070a197480e86c706121b1439884e10c2505ce2f8838d001e0194002863308c6137c09583b1081e1a4431c870310ea495c3f2873f02f233ec5c78cf920b241540ff8949084e40ec12d8f00827f073402d412586c246ca02dc05b000a135402d8701024a15cc83f838d0e02019400285730c3e003c09f844b0a85058e02b8404827f0e3438085f1076204ac82d83e10465016e02d81252181016e032838d001e07242f8865d02e618cc0c78d8d00b6096412a841480b701941c6800f039217c432e81730c66063c6c681e9000a058c09f801f01664bc424184610d0e2a6c8ab805a831f00c406c80db05da4c9209fc06502e618cc0e4800502c6007c09f818e82e70e340078065039207a430f817283d3197439081b70906026c22d826c82e70e3400780650c6606340c481c9000a19747f68d8d02c6008400f80b325e203dc241845b08c2038c54d82f5073e016a0b1c38d001e01946c686850be210141c6800f2222150a092c63300c903de0598f9080cb049405b80f700ca0e3400785f103d20504262871b153e151c2a9899b0bb6273c4d64141a03e05020a6c9e327720f62092c1e9000a01942f880f7077e0e340078e2913ea0cea07bc14d01ee02dc1c88065071a003c32e8711203e3a5c86a90e1219a04920a6c0f700ca0e34007901f0b8a0506808845b024b37a49518273212103de1c68701029a3a5c007806501ee17c438d81250cba1c440a0838521c20e34007865d0e0200140a68e9700ca03dc2f8871b024a050475285e51b2607442e092e102c64edc5ac81728283179432e85f108c60ec482d8c5119f60fc4833840524a602cc0a08778829b0e34007870100ca07a407b81250bca19746c980050ade38a420781730e0e21fc3fd85c503a24b840b193f71ce6116c73b8de927f609fc6288cfb0b224ee461241258be218da07bc6250be20e34007865d000a04942308065098a4444200814d03d2120c05683e90e1221d441f85f50b9a503c07b87990909053611781eb0ee504963128065098a10741c685b1001e1974092907f029a06d40db8f8928423d7421e80451e164d04838414d80ca0e3400281251d2e003c80f84c5029a1974388872903da0db46cd8f4d1d690db6262814d0cba06a40ce9421219a10041b641ed871a1c2443f87fb10ea1f9441f83b120b6314467d93e50b224ee47248ae3159a07b456a4125871a019426285b1001e197438885c70b76151444681248a8b10747498e9b091e10e42228e8927ea3652291c65d0906193c6df80ad000114760ce910489bf118432e890e88bf11b423142ed85da10121f0c3b107e2107c628905483d30734032417382e64ee40f4436d86c2137c441841886370db43274065800a01941c683e1016e1c04007845f08c24364808831b086a147222fc45f07c215142cf445f80ca0e341f0800f0e02117c28ec7110ae63a5c39b90d488bf18941f0845f03f2157a22fc41d016e0a34291947d1fe23d7478580471cf1019628e806506370e34380800f0a8a1c142cf831b08c23e3c8868d8111ee46b40cf80731dda117c8da45db8706095ca16459f8e0a0e345b98b1710fe1fec43a87d524f2474427e91be863721fc3fd88750faa311418a92791709019628e90c1011218941c6840f0a86152443a87d50b3e003c23088f7033e236476190c106360c5c0fc806506c1167e18a8b85240a29fa28ec169071a003c38887010e6e))))) (q (q (q (ReplayFast.packedGroup 6 0x99e0e883910cd21b846e693ad0b822c241338217204908266b08087189e0db405b83910dc218ac0028737271643541049319258200d41b8c14721b90db68088101202230641ff84d286cf0d841c1428184ea0a0419a435786ae048c88387d30faa48043fa8db119f10d5e05b8391269606ea0d1ced7202102760d1809c86ab1b842f5432b9f86016c9f143058e9623cc54a43039b264b8205ec0bd1f0909f61eb8ea3260a02820fbc6e71f96481a0a4c0870c5a4dbc00282490e22072c064911908c64dbc002871103960324314861b22321bf431585df0dc2074c1248021006e0c8c2f1824303ee0c1413e851913b2402c07e830302910c1601c8edb0fad0c0e18189e70492074c276871106c212cc86786c50db615dc121917d0e850bfe0e580c885f708fc50693b912fd09262f9932682570e9c1bf8321049204aa079c6e101e508ae38286e71959085e1158217007104de090813685eb2b1c2c98ac085d70acc3c542e390564752158c38d001d0aae18e838d08e10a0e2258279870a1c4c32e84611c1e4edc36286d721be148a11dc2031b5908d61c9941e84471bac0fc883a84330dc419541b9883e1f420d6d31d0b5d02f67da80bc833309cc15541778e2a0ec43ba815d0f09045e627914c81fb0d1c3e3825b04b23d74055d045109a3fc2032c9e1144a102c5014059822e03241a3856b0156181c3119277201601941b6814710ae016401d8ff11eba03f49bf8f0a81fb2cbc073884e80cb4df43119277076e3a5c22992ed0df6019430f8f891e1600fc3118e9720160d1c39b90d501fa37f49b98f5d21b2039c05082230ed6212481640fda8d60972055c56b022e03240cc80ab24ee18dc838944d02ee198c650823b00a603f2055c56b022e032488186310dee14d4838944d20ce0f548058347035a08ec42090870b7a02ac3f084c88333066493b823520e1066637b84df0e1e1c849be8535249246ec0cc92ed06b2491c82241ad8dee019417a825d09c2231c9aa9246822f06b4380857124c60954129904504a2091c31b80c9022e19941c882ad0366066208bc1ad0e0215c493182551e1609447f8804104a6411407682470c6e1a4474b82450486032413c944d047601f43ae876323da46bc28790a71eba40b40dc80590f3a2f4c08b92ed043109e67858ff1008241140cc9071070a0a0c81692270562459472a823b084e3d7423c907e835b06b4064827904aa18c42b8927705f6411414683b70d2209141218f0b01da0b8c8bd8d1525da0ecc82d82b505ce1f3c701944d20ce08ec021807c85c70e440cc427984aa06b43188247048609e211acf89046a05da13cd2770ae241c40bb82351f120bd4a268ff1047629dc65342358aa6288c2058b12835b06b4129825100e506b612386370dee090c064825504a609442b585350e1e3fc478590450e4203b402081992382513411d8a7900fa489c3bc875b0f3a43f40d680c506ca0d547e68e7d1f6106668dd92491f620bfc0de81c31f9a416c0d08fdc828b128c34640c9810a18b40e980c9010a18ac1dc857124ee05143e3825b04b2216a0a2c0850192199c0a2821f1649051631592770ae23c2c2f8814504ba41143019067008641c411d83d5231e4d5a0a2c60b0dc20ee41c5876907920b8a064c255019103ce1c58768819302143168247048a021431583b90ade14f478580c90c52094c12890451fe203b433381d300e608b492485f30f3a40b491385e905624ec422a85bd1c42227c3179086819318ac29e856f048e091412181d30c52492411a85f30bbe196c060808785ee3042042c1d30192096c0a286350ada27dc74b80c904f2114c175863513ee15b492480870756038c04283b904b2066442d841501e6335a175ce9708a60c1213cc2550193051431a80c905ee09e44fb856d0c160ee41e382e3a0160d1c1ac905b27023f3421b902d128e4c0213cc2530193051431a841d05c60eac1d3836704ba27dc2b690451e16032446388571f6200cc17540c99e1641141d383ab077203247c48357007e01949ab927f04f1114e36684d486cf0b8c1d383ab028a18d420e83b904860d9c4fb856d208a3c2c7d880c905d703b474b841d034e06cc0e78fcd1eba038c1e2808f037a00f424492b5056e0ac4843902d0c8e4e7a064cf0b208a03b47d882ff1dca03240e2927d210a1d8c2d684a1095246bc5ac82ea85c70b8c632830586b24e0411e42e3828a18d420e824505c627dc2b6905b208a3c2c7d880ed056a070c17f81cf034e3f3407181b3011e12249d98f5c85ff3ec478583471dca3e242eb81071ef10b8e9c08161023a08f62409248828b074c0a2417f8066007c11741458a8a15c493b838b028a05fc31b86070df6091c032900b074e0eac1dc8347078e4114159823d23f21f3c13c87c72276216a13cd00b208a0acc785825d01da0b8c1468ed51bfa3d120bfc3ab07720c140e7904501c605fc78587c722763d747f882ff10b209e4158902c82ff122482287330d220e9c74b83b902fe40b486a82798e660e9c13c915c82ff03b40348347012205fc158938720161f343e5836723da20547d88453037a3d740d48fcc828b05147b0454583a6151230ac4650b0d078e03681e28c23056c7f345978b2e259a154d191248e0aa215cc1d313ed078e0f182b9241117e6235931a8bd71c4432d8cd48bd3) (ReplayFast.packedGroup 6 0x18e924838b0e2638ec9564037804e080c924828d006e01e432e8c0927de140a01bc94b006e009c10180630fb2200c7db85fb00ea188c67240758b260fc46a486211939018e013828d00560cb4911945320f500de0138663051a00ac93d80270406392441e9201006e0ce41878263052e0dac16d8234806f073c01382031c9220fc42f88470fba20f4400832d24920e2c337943f217a1a5c22482db283e072c3ed9205005215241d58da480532cec2c98b40804f001403a80291a42009c15e808708e202dc3358b1712da20aa014c10b0176009c15e88d900521b1438e80b70cd60e2c03182f105fa443422c80370901018e11083d08053042c05d80270be61c4c15e866b07164eb401486d70db21b2c0a781ef031e0f3c8484029804e0af4335838b275a236408587330052038406b84590346404460c90ed02f500a601382bd01761c4c46c85f3021600a422e806301621bf47a4821d029d02c633585f30e26072c1e283cd073e150c24040638cd60e2c38980b709d216140dd83c5222a5072014c8d9021602ec15e802700521b3436d84f100c60bf40394063857a306438980271cc607ac17e909080533064808866b07164eb439988d90be61c4c2c385ad05fa1bf448f909100e607cc9ca806301aa00a4058410b804e0af404388d90a7102ee01382bd010e01d4444838d255902d619f8be080eb0af4013894b127a188c31881bf0b7a02ea038c1bb04be4722013c071255a02d403882bd031202dc02d8005004e01d42cc882b026e2bf203ac391006a12ec2c785930cd615342a88075196a31fc4f284c71e9a042a03ac599105648c409c40278312016c05b8075004e07e44159231026e04e611f819f062904de38490c902a1009e0c4859300b601d403982db026e4dc4013870911ae21d4256883f234640441f4846121c630f2013cc2b004e04ec622413780e60b6c2c981390efa2c1c09b88210416284409dc6fd02b60b0a09bc14307824d8c19c407589b22c5c18f882b00ea04ea05ac071057a062409b805b243a19d405a8675243a34840c480050896382c5038d4f02463fec89081f90faa01cc3fa918c826f01c49568071057a052c09b93a4829706244b2814b000a06740fc80730e6e435c924868b25da4434706414b829616640cec82b164d052e4b280b71ea6089c0ce814b042a0a04495419d8982133c9e68908826f302c0388137057905462fd855f05c504de0c4924919b2067443a87d5026e050c0028b26826f492409b84fd09f6340c733910702a2067e274815b0611067638492070a5604dca428d0309d218420c4c0351111050e1878709242e452a09dc77d027316dc70f40d380e60b6c72640b5981202d40028a06816b0e541ab40b19a2a277c01c407180e20af2051c19f09e2382203cc44b005501c6924863111b2188c05880d307221c4c36f80350cd602dc05180b500f2404422c92a3212201cc0389191041e46d409d85ef033e16b40dd86f5022902d646c84bd1dae4a8c848807304de02d42fc83fb033e46d205ac073043a345401a83910e261b7c60c814308ba0f948da819f022a1bd424040a3816e19ac46c80b107221b7c05a813926262c240bd80a30ac246d4057417b816e19ac01a83910e2611ac6e885870d9a1b6c75b85291b1104e601a83912346404447e83dd08b246d44958073015e38f205ac03511b202c406987130dbe13a488686f525464244039807103e64fb410e80d509a6468c47e814a80e30e440d080711bfe1b6c6cd407184e209d40d088d9072219ac6cd826100e20ca407b814a8163188c05a813901620874107834e8163197c1c882ad110e02c4119413991b20be409c86d708c23ee422b84a3202104e62c38465254502d632f846120220c6c25086d703c202d48a640d381a60efc46c8139043a345431181e08273034c1c888d90cbe02dc05784610332279c8088623028a4c4c7dc40d381a6087c107821d072219ac05b88d91a2a04e415490411f26188c1f241398d1604e40f8824d212104e6107821d11b2345464891b50296117460c858707f61eaa069c6f70e261b7c06980731256053c17781f107663192069c39103420c848828071872201cc0578e3d08b24c6c8084037a0220b1c2c34035872200d401b86290dc20e1c043862b0e6d00de01a936f0dc20e441c38711016e19a48708527219a09cc6f440358cd200d40e48037060201c410f8391016e06ec241892b00e638f422c88cf051606740a54071806a05ec0c481c9016e19a401b848323460ff49508139042e24ac180814b04de45fc0398e3d094e46f40e6862b253e0dfa01bc62b02e600d40e686291de201c40e48169016e19a414680d3006e01cc129862d0146167c986856903ce3f8a01bc087001e00d40e686291de201c40b480b7051a034c495807304a6186c6ba901b006e3c3c3478f5e806f3d04347803681a702dc1c88603042e4084a3f407187fa1784a0b40379eae182479f4035816e0e4433486e1041200140388037006a008c63e814b21c21c541b84071800a082405b83910cd21b8403884bf21c246249654071843e0db401980b70cd2120c10483012542099c25380d30dc20e44043807308d20a2c3b480711d6a06746cd85c709da14f41bfc25308290db605b86690906082418092a104ce11641c8821721f614cc49588cf0375)) (q (ReplayFast.packedGroup 6 0x1472280552012028c0588ef50a6e402c0b88f7702d204440da8e43034e16fc80685c91f7e002c79f803d01ce4224801827d0c3a401a009c0552012131401b816900aa40240058f3f01623bd40518537201605c47bb809f1ffa1d7c08881d9034e0ee47df810b20024a640098ff92036403c42b941b1fa9042e0588ef50146402c0b88f77006e05a429b81a71f7e07643af800b1e7e00f407380552012390c72283ab078a434c98d900721b6403413e84772005027e02a9009098a02c477a80a30a6e402c0b88f77222a1d7c37e811100163cfc0738055201205a401b859b034e400463292991f7e3ac471e8ff9013e215c7ea40a380aa40242e2800b1e7e02c477a803d01ce05a47218e450216069c0da8fbf0256400c5e980a3083a3a42051c00b1e7e02c477a803d01ce0154804803721da134c806849f014504ae00285c508665134878833d0cce38ec08b4125800a03240b2410b81623bd47bb816b1f3a0154804800b02d200dc721843f01ef4fc41c585c50ae6039408c81ba8163002c02a900902d200dc72180b10882428c2e290f7003e15cc072c5c5067a045c87684d307161cbc24f81bb27162a6c6c0856a81630154804816905d2400c05880e51eee03dc01b8ecd1faa402c0b68f9d0116007c0b08e7109fe17240058f3f1c86391412d8ffd21aa0a541a88a6e81ef0154221900881cb015480480b102d213149ec40b180aa40240b480b11eee110c9ec40b182d2048c805816d1f3a00dc8ac90f9001606ec08c92e3270204ac894850521ba27642ba84e9083a433c802868722d6401a005c055201205a472281b3035206dc7bb80b1016611bc23d8479200e400c1eb800b1dea1f1c87b841d20164014249935b0ffe4a2c8c08e3b0542104a005c055201211bc803847b016206a47df81b31eee04240b48e431c8a05ac0b88f9d20164fc408580fd078a0f3480690011ffa12542c082b501da002a058c1b700aa40247218e450b650156802848d00aa12b40b480371c8a06cc0d48f771f7e02c477a851302d605c401f8f9d201603940ec810b01ee400c1ea803f036e191404a816902ca0da4064410b82d2070480680fda4ca146c08e839f0b5103de77a808f1c86391423e83c5079a40047fe82b527d5039602a81b31eee02c477a85b1007e12b42899341200902c60b4805503663ddc07280b11f3a05b480580f5888a1f1a072c1d302d201543e3841d03663ddc0d48fbf0212023c8028635088a402c15080b4816301540b487c7088a01540b487c7083a06cc7bb81a91f7e04240479005201602c428280b580de00dc0c9825920063f541ea804d09fe4cf440487bd22e21cf41fc81ff026902c6805805502d21f1c87c863503523efc0db9005006e390c3a5819304b6189431990031ffa0b64170869305ba403c18281af201a17040d885bc80ab01548018169006e064c02a90031dea02c479f803d238a1d748f68e18816312b40b480370326144a02ac055083e401202acf3f00aa3bd4a01875d23da4bfa02acf3f016a01540588fd4817750047ce40b181d605a4058825b1ffa143c3b5877123c61fbc802848d06e64cf425a900b0a0a16c42b540b59e7e05a401b808b016311148058373200902b6222808a814709f48034087800a051a031d24125fd00de07d80f51e7e3bd401b80e500c648e2042c5052679018e01e8854806f040407d8512805311ac803402780c6513c9248027051a01e401b865d08be118401485e50c36139c0108085015a120c0f690d8810b51d432e830280534924014803680eb118432e91b307060c6c4ea86c50b16128ca3c83868053009c1468079000a00a49d2945504ee4fe416f830f0aaa22242ef85e70c560c5c956822d1d5900de013828d249201e401493a524f6515401b885d27f100de31180050c3600da031c6310c52001401bc027255a22249dc8276805300a430f806300ea492446c8713000a00dc0e58084806f01d492488d9221a13ac043871d006d021e1c581cf029a0f4201bc02900ea189492488d909d644342748247000a018c37d8037004e0a34380871303960bec2b981cf2016038c26980fd07560974a0f80f7070101d601b838d0052186c44440638c3600a692480290e660e2c33193ad006e1c4c44a87a1004e0a3438081cb0c660bec2b98e968053492446c8027051a01e401b8029010e001403a806303fa4ee405a4063806e009c0318b2127722222031c0270dce1c1443a88510ef6009c0319233166501d601480b1000a492446c8027051a01e438980a300ea0d8418b82fe805300dc01486eb2492179c013800504ee02ec38288e910f61d4c316810b051e1a5ca27410b8dd61c1443d8753289e49ec43486951a9612c465640bba49223642ef85db0c7a12aa014c0290176001417a40bba492009c1468079006e05240028b23164207f42bd8b32805349242f380370e0200a40a485bd0c5a256484381cb0ae500a692485e70cce009c1468079006e00a4906810b0176009c5d2826310d22eda085c0290dc249243898027051a1b5c36585df259216f45d28263206102ee230826b062e503c18d858b170a097c0c8911a816300dc1c68888810f4924013828d00f219b427280a300ea049201bc00504ee00dc95692490e261b841c5872f0ed100de01b888880c74c0c6a14037806e018a03ac40109e9) (q (ReplayFast.packedGroup 6 0x1340068063a76a3cfa026d00b003605840828015200e40141ed806f0126004c7bb800b200601345a284ff022616944f8898f0e8a18b47ea81ff13f1006e8028f9d0036018c282850b2016063407a8013006e390c79f80b10019018e8028015200e3e7403187891d7e469c00d82591faa025c2bf8fbe812f01bc00a90070126004c7bb810707b6012c39e80131eee012c8b891ed001606a40988f3f03f6029a031c015200e40147ce83db0926006c0098f77020e01bc049800b02aa075c0a993cb068e40347df900104b23f54025806308a2205c3a081df1ba63fe2031c037012e360c00a8dd319cd006e7ce9005002a401c0098f7700163bd401f80ad00c6006c1434063815a028c0098f771dea00fc7ce8107002a401c80283db092601bc049800b083a144c214900b093a403c031900d038a075c5f687890f22076c75f881108a2106c31c8ce70cee399407680e71ffa3cfc14f928480c7002c7218e450f5611e45e980631e7e039c79081ab1f7d02b60518ef51f3a401428285110a16403480585bb015a4c4c28940ad8b76004c7bb803f002a401c80283db0926002c056900901de01ec3ad876523021ff43f7938d234e114406284b6815b401400a900700164c3c2ba8479234e3cfc40b8e03247d028e0098f771dea00fc7ce8107002a401c80284930016400c71780a3015a4034282850b201616ec0729009261e15d48d388171c0601fa072c015200e124c005933b01de1d6c3b28da90ffa1fbc9f386a526ea0316337857525be403a056c04d1b1e006e406881121fe1d9400d92d480c71abc34e8062810b11e479f4015818a3cfc2379009200a002c0429003015a3bd499d87650fde1d6c8c08e0301de01a4072801512c2042c7ce809f1f7e023c08c81c1201a12947a84119891a0214801809b006e47a415780e3094e403c33981b88217123400a80e50176002c0429003015a3bd499d875b0f0e380c0778069006e075c80685bb0b4e45fc7df82af011e06f48f440bb80263ddc0828107017502b60628f3f002a00dc028818d015903960429003002a002c085875b26763bd40c680e482171414042900323024cf480240e5818a3cfc07a8014818b0054062800d031a127c2e28441067a4532062cef500263ddc0429003009a002c71780868163171487b818d0882007c07285708147075c28887911022363a042c473010a3cfa04fc1192801005600a8f3f013e403480580131eee4014283846f08e64024801933d279e4d6a04fc0151e7e11d47218e45111a1704013404583523cfa00ad00b00263ddc0228ef501ce00547df83cb013d00560228ef50016402c8028429247e1d843df875d0f7a1d6c8c08449002a40340098f770b060034235930f2006141427f83d52292105c2ab83f9093607da022c045013f400c042c46b00190116802900b013e015c7ce850b00263ddc1ea8421010a0114006900d22921eac24d869d201d015e80580131eee002c01b81810116015c9eb9002813f110c006404589fe01148b18808810b43bc8808e6c802b3bd4073801480933bd412d8ffc802b402c80380131eee3bd401f800b002a402421885b5091e012200ad00b00263ddc77a803f001611bc2358f3f0162400a006c08500263ddc00681071f3a005401b81810325021677a80131eee40240758045001634ba006d00900263ddc022800b010a402c051800d010e3bd2006d009200a123400a80852016027c05180eb00263ddc022800b01421dac3b887830fde04cc25a852d087a0034649409f810a402c80480eb00263ddc022800b01421dac3c18133013e028e2129004813f004c7bb80452012402c80380eb01421dc43f7848b096a14b46e29004810b402407580131eee011400580851a5e3bd2042c43b002b40240098f77008a002c801840d25fe3bd43b591e30f060054215900b010a14040994015a012400c97f876b0f06478c005840d1dea004c7bb8045013e402c00a84f9010a04c480292ff0ed649848f18767011a01bc1ea933d12c20fdc39c86ed03fe0c44723408580263ddc08381091f3a3efc0c29381010a401200ad2ff0ed61e0c075804507ea0054099409fa5fe1dac3c180eb09fe2d1400a83f4801b11cc79f80eb013e0f74802848d006e015c045843b03021414802809b001600dc7ce8521238612948bf82af001a3c840e18fbf200210b46f0409f895a401421285130876402a024cd7100f500a626280268027004c0d98f3e8027027c77a803d0092400c013800b034e074c7df80291f3a445428280130a26021a009c00b0b8a11ac805900700264012014c00b037a028c2df85c5201a402c7cd8789230e4e642c0802881473bd40738069011a402406280a3091a4012062cef5007a039c6dc40a3837a002c3c380c5102a1ecc73e82af073a0d1c1b283af2001027e0249003004e00dc0e6819280c7403c15b8ffc8093009c02480eb01ce402477a84c52205012601385b1006e012480580a32146027c8049005083a123403140a380163bd420685c5201101260518f9d0092014c77a40498092002c058c42f010d028e051850b2009028e0248e7f001643fc0a981a71f7d021e91f80e710a9014e088805302fa021a04fc18b2669015631890ec802710a428f923e801700dc0b480b11dea028c805853702e23ddc3af80130016076489489d88017) (ReplayFast.packedGroup 6 0x1c2405d8027125a16442a5918504522282092c969011e049442988770e0a1c244af86e712c6023c30c890d0a8e24b2092c12b024a258a095c0930122175432141258c36257a08fc8a51156255c2c888a9009222b208cc0371209044e1af82d306b9042e00288a482130014460408f92de009c36f872d011e4a0c86a8093011a024438a87130da202dc6de810b1b95023e0468091011e1b4490f8df8811f00dc00288c902121cb436f808f04ca39644af408f82121cb40e681190226023a084c1cd070a04241c2808e8213232408c812d021223d208cc08d0122224c447889112ae1fa42bc892305322264314889c822704b408488a91bf6044a047c08f012222ac4728f9f040618ac48c4113811a024409687c5021223b2085d1cb228504263f3895681fb038417640f78cc6489207ac0990136036406d8d9681cf156401340e59bba377c39440df80da4e3a064c6031d6d031e15f81c306960e949ae40c5800a2cda05dc0b1158902d60e9800e8163073401340ad83f20fba054cfb71665029e39f92fa80b31bdc38086350c56016438b870e814b0e440d840a3931239c436f872d1bde188c4f08a251376280c4f985cf061e168a050c30d0aaa18ac654409f8c6232c204ed20f047501d6396807480930a0c0244097823e0862043c65f033101462f6826c809f1a04a034017883a0d42008cb6f1952005c04b862b013a100c1fe83210c5200d4658804f002201442f1861b04be021c6574051870a3f6c7aa925e809f00d419094650bc609ec53e4017995218a46548b6f013a027c2ee862b19620d0c2de85ff0142005c12a8f0f20d63fcc076804f00fa1d743de83f707aa41d200bcca9002e028c0058ff305d64ea47af80950f8e014418c40a39de63c7c77c82eb009e1eb43de83f707aa3ca200bc0ed002e404c7ec804f00fa1d743de83f707aa405a00bc2b301463fdc021801726ad028e020850905d5028665485dd0d2e218443b822b1965027e65486670c52181430d825704a209641a185bd00163c3c823906b00864d5c15980178eb61d748c587bd046e005c1fb409d8c56025c013809d190e164413c8c98813b4dbc2ef83210e2a1b8404e8c930dfa44644219411054e4ff42018f8a813b0924314852f19621ba404e8704812f18ac0138cb30c5200d404b861b0c5232c4115809d90fe1fec618892f14f1025e01a835519622f6453c8caf0c36098c043c8691959021617b91fb074e507c0d48f9480eb1cbc31f4071930e28ec0968a8680c7245c6b3405d8bbe01d202ac05500ba01c4031407b8e521b1c1bb40718cc6118406f94572862194c04e867f1b1a4d94054406380c6198c02e871300e20b342c191690e4a1b1c882405d80c6116403d861f08b2118433180a500b901ee04c80c680e31b8c8a840638cc63a943628f9280bb1acc02bc4cb004d01563988026809b00144cc40498cce1c4c370803500f23354395800e808b2a2c345403783a6009a016c4cd2279006e1c880b700e224aa00ac6e7040a1832009c0ed1cae0104438400d9e823c3a005c013006e390c802801b001a002c00a844300ad00560c084410d5a03da005c00d003640140098f77006e390c7228ef5007e002c2148e2f2016060c2e291ff093a45641dc900f002a11e479f8477014203f40dd83c50ece403497190010fd60d1c1d1401581ce0212005c0131eee00fc0168015200e4014005854e801b00b48028015200e004c7bb800b2012013414388110eca003477a803f07e5003600a9007005a40140268049039a004c7bb800d1e7e06a47df81092012024c022800d1e7e013402481cd01e901360068f3f036e06a400d9005083a144c02b8cab1cc10126804804d01de03c4024404d802a401c0169005050e20443b2800d1e7e025400d80131eee002c72292911dea060487c81250036002c0098f77002a401c0169005050e20443b292911dea06040068f3f10123afc0d48fbf021240240499321201a146c022c0b5201500b6282801b002a401c0098f77001600b477a803f008a500405d809f023a3efc11e85bb0b8a4034804851303821604077929c808b00b477a85050036401480584290a0e4034022801f02c20734802808726263cfc804805d01ca400a022d0052016141c806802d1dea141400d804d008a07340b28a470a790116802900b0852011400d811d00263ddc01f8015200e40141ed806f0126002c0438f3f012a06a49898fbf2012042407780e500f6400c3ad83df0e72076c01c4045a01600dc0f380550b5200340228480809b40148058507201a00b4282801b1c8639140268063039605949c084530479018e282802d200a402c283900d009a006c00a80632712394c2c6900b0a0e403428285a880c7006c01b8505005a40148058507201a01340ec8ef50852004c7bb803f002a401c1ed806f0126002c0ac8063010e3cfc04a81a91f7e04249899009088e03bc1ef807b120600e2043d3130019018e802900b005a3bd421480131eee00fc0058063010e3cfa031c013200a402c283900d005a3bd42148f77007e141400a90070926002c0d48fbf0b1a0424987900901de01ec3ae876522e21fbc099852d096901367218e450b7e17040068063088d00b6282801b200a004c01b8e431c8a06040b281611ca200b400f808b019243e431a84452016141c80685c109b6)))) (q (q (ReplayFast.packedGroup 6 0xecc1b1834710461e2c2de82c11d3d01ee07781d50d7e0f1c0b4841d001e1b1c3628e8502063654129825706b6002c71581dd008201fc3ad918b26ba37d472984810b5201ec74d4103830211140c38df51d163a5c285813281df03fc00786df04b6040c12982571b2a002c71581d901de3a5c08c8ac5145d03be020841d087e10e42dd81791d163a4c7448e9b0a2203bc1ea8df5028a0414a0041198e4a1c74391816f02e237d488a80e48207003c36f81d305720d2204fc6c50c2901ee37086df0555003e35f86c700f6027c007835a8143096c6ca400f878e003a04fc07b048e028203dc25304b60284312801100f6036c08c80ce80f7003c36387251cf6055a007c0a10c3e047c37086c70e4a1b7c007807b02060a6c1b1809e80f70284312815b0021003e007811f05de0ed2007c0a1023e3a1414687250d821c7436f8723001e3f0c03d829d053e370412d82531b2a38ac303800b057e07740cd87ad23da20a2007c6e10d8e1b7c0078de5013d047e05082470c4a004408f815b84b6033a08fc6e10e4600c408cc6c30d7e389c30b40a1823e05ec129811902b60284013417d8b7a320474f415b8d861afc36387250dbe1c8c16482c526120b2c1ad83771f86320475540a18dbe1b8408f825702f602840ad863682331b7c370811f04ae05ec05082530c6e0464013815b82b643a208cc6c30d7e1b1c39182c9023105ee36f86e1023e18dc39286e305e6072c01387db0e9905e621f84391d163a4c1988e8882b70be417784c282b335943378d68826335641348d5a823f096c6ca86af0c66029e0538e9282334c241ad800e8217157401340a7814e0042067cd95015b3a4c053c4271d150286392872302ea0f8a04fc32b1d0901e613993091101004605680110c4632b2008c011185e027c0568713266e009a008c0a1013e02b40088bd9014e01e2008ca79000a004457c407994f2001457c8ca30b1e021403c8bd900230c3c1a38555002102865b78a79000a2be405080ac814f1c5408f409f82b2033c056809f0cd629e401b80a71861033e3338ca8815b00140568af8817702ec06740ad9966042c08c8ca90562006443a883f195e438c1f485d1000a20ac0568404823332cc08580270be2074c098800e8217009c0e9800515f232cc08c8ca92772056c53c871b195220ac0fc801910ea1f943ea817902162f020bcc82b03f20d0400c415b823232cc38d8321003221fc3fd80051952056c6218aed277220ac1f68a6e82b70c8400c887f0ff632a4002859105062bbc61493b910560fb4539411982320d1c2f8801082b3001457c41198c5205646588119196610445b7411994f232cc002815916de056c375811882b707e410f88e91465056601383551861054e112829082a3026404d8dbe82770c9c7bd41218c12002a049c91101263b1c7a540bf803202fa027c04f1bd101861c28418808b01e413c804480331c2400c853b0e0a1ba437386251a21006638286e70e1200640a8948480331c24090801902f2018200cc1210032054c0a740198c3200dc621812102761c1435a8ce30cd602dca1083e90bea211c3fd800500322c2a090c7090a5644fc090413b804e1c240a88153010a1644544817900c21864a4493b90275054e384822913fe01820a8c7050dce1c24a438ceb0452053e2c880848277001458540678276019a06fc6c30dc2386a02ac05501bd053602a8374829701549f9414980aa1d1a0a2c0550d61050e02a87448277015439e413980aa205209bc0550e9104d602a87408267001c74b4131868e0042095c5bd028a128c2358944824b080c7ff403d807a415a085c08f220d006e091801b0eb24792084c59d2175021604281331a7d02160858109193602143168d2a810b02149dc8aa2810b021401a8d2a810b049441581f90212326c1c680850c4a3004699830f0dce481c899887502461f9400d411f870a4692084c12b1a7e04c40958d3f0c4604ac69f8005163a34cc09a8b9f023e316c084832f061e300209acd33000a2c741868125021304ac69f81090ac633f483c8ccc825704ac69e813518b618a409b412b82561c2443f87fb026a316c4978aa3006a04de08f8d2a826b072c084c055026634fc0028a0b163a04ac666812d026a316c08485931a56408c2688629006a442438391351a7a2a8c43d86b90d760c4c10082df0c3620142e18ea9078234cc1f5841f0972183a09ac1d3248504ce099803718b504ce6668109026318ac695412b825634aca13862b1a7d04ae01b812598b6047e6668109800a042469f8b1d105607e49dc8aa3004e461408cc0730e0a0b6c9284109800a2c7431a81088217001458e410999360fc408481f904062a8c3358391125601cc12f85931a464a0c8d28d39034a38ca084c6df1d023004013872d1cb1024e4888d0f05263f82003c0071bb9023e091801a811b28ac57c4055811e015443a87050dce258c384892d0a8e18944864055925a164402a808d129d024632e845b08fe193a046c1250126023423080b71eb1015608f87c3011a02444af810912be1f0c0928119011a0244085802712460a6400288c5166e01542658633081d042e0858591115a1f940928957050622a208fc7e5011e001408f808d02321f0c04882990c5225aa084c8ab12460422092c125011e04641dc800f12d2376c42988770e0a) (q (ReplayFast.packedGroup 6 0x4e9a056c001070d029e0008b908143000466a409f8002396204cc0010cf102560008d00811f0004a2d408980024352040c001111901fe000811480fb000470b407b80023a92038c001079901be00090e080d30004394405f80021b7202ec021004617ba02bc61b1661014e02980b5004d014e029805d010a164402f887f0ff600d402b8cf51512009c1aa8063925e310a02fc3450e090176029861b00ae014c2ef93fd08c2009c33389d5017246cc095849700b9015e314805380b602c40018047976628748118ce280870a14008403da662009a00ed223220e07e4047401b870a0c849e6837704fe038a00bc4bd23cd004e00d80d2801f0fc40084007800237ba001c00516590006001800700a6000c0098089001e14ac00086bf0dbe1b1431282551d3e3a2c2928016800f000c0098089001e000436f80070a0a189412a8e9f1d16005e09089fa800f001c00740138026003c36f82390006003c2958505030e04ca009c00f0a56000c36f853d0a0a440c099400f8026000c22186e10dbe005c31b80010e3a003c07b8026802f181c001801304b2110c12a8017010643dc74b40178006003c3e38e2b1cde002c1518dc080270004007871d0e461acc00186bf0dbe3a5c222825501bd000601380010022004c74980031d16109420f80171d2d00060098e93001e39bc00187250e3a1b7c39186e3088a10f47458e970b963a2407d81030002396c00e8a2f06e637040d9825901ca38ac152828f00e100760018e970d7e1b145628b1f0c26014c0994013898a000c009800f1cde1b8436f801104b218dc7158e8b04aa181c00582a31b4e370403f87b50f8e11bc1ea842110223a3c74b84930b72061403d841a8027132c7458003002611140088e93083e005e21d8e8880273a4c74b80131d15005621580108027109400940038006015c0018633019e0042009c6330021000e01e800f002e3654668801d0022005400986e10d7e1b1c371825d0c4a02c4749800b0d260acc74f804700861d6c3ae878723da000c74d8d8506b6017c42b81b302fe24c46e0405f8e4a1c7439180e500be059443785050265000e247800280bf002c35f86c71bea0d7c083816b0e76219c7424043802e00746ca800f19a21c9438e87230085011e008800f0e4a1c7439183d11b0a3a6c24780030eb6010e91c807d1b8200fc0d980e4800701a4392871d0e46000c09c8e11038a069c6fa80e5270200fc2828179026500f636f86e3166e003c00b8d9519a20074008801500261b8412e81f90c4a002c159803d02d249f43ad8763231646bc173828d0086359c6ba80470b9e076c0929172808723a411b80bf2262320a01ec6e3166e1c9438e8723007a00c4072403d8dc21b8c02f814702fe06cc146803d1b8100c6516812d19e900a63128010803b365400b80ac802b003c7374013802e3a4c128800f002e3654668801d0dc21b7c31b841d002a1e647378e2b1cb600a40098e9f0c7216f200ac6e10dbe18dc20e8231001e09147378e2b07421d943f78031002a0a3c72d80270b62124474f89d3091212d200ac3a10eca1fbc3ae87a50eb64604020800f1cde01bc020800f1cde1b0c39186931d3e502c76e8e8f1d164b7400a81f70bb20832018c6e10dbe18dc20e8e2b07421d943f7875b0ffa4604020800f1cde090c12286c30e3a1c8c01886390a1a010c03786931d3e274c76e84a9013e3a3c7458e9b27ce0a1c744850504220c72021c6e10d861b7c39186e3051a0304124804305be018a021c6e10dbe1b8c0218c6e80df459406684b6808f1b8439186e326e637f424340318dbe05f200ecd95002e0072014c0410dc61a4c59b82b70dc245949ab82030eca337c3f785930921007631280a6802f009c2628029003a1b8436f8011008e18dc30380171b5600c46ce84211b3d00c66c3800f1b221b843918479006235f4013850f097e13343b591f901c6369c1698d8a802f00740238011012a005c74b40478dbe011a014c6df005210fc023c5c5008e060c2b940478dbe1eac2e280810ad100a60148625003a004404a8e970022007400780171b2236646cf82b500de10846ce846b08f2368c6be8493008e03a414a84e3038e1eac6d740178022003c39286df0e4610bc2148eaf1cea11e41568dc7052a1a3c0b48016812b361c71884291c7100a637086df005218da021c20315d10076128801d1d1236540058435008600447458429093a3a5a00ec01d1b2a09440058043801e39bc0768e9f0dc21b0c35f86df1e6e3a2c20e8836803b003c12886bf0d8e39bc6ca800b1d1603b4021842307aa00449ab8625087e1d6c3ae8e97230239b474d8d8506b63a1400e86891cb625340ca834b020a37d40b385050ebe04ca00ece971b2a003c73780ed0d8a3a3c6da85050a1637d4729858d261d003e0508e8b001e00442138e93001e00743578e27269901fe74484791b81007600786e10e4600c2007c7250e46003c00e825702e9007600780990e461b0c04d86550e4a1b1c7ed8095003a00bc16d86e10dbe1b8c1178e5b1b8238ac31986250b2e0a4c45a88af01f222ca03dce9b0a2237d2007c07b01de05a420e800f0d7e1b1c39286df0c660224312825304ae36540058e2b03ba010403f875b231603fc742835b26ba37d40c191151ca63a5c099837918a214c47e140ff81fe1b0c1648e0d1d1a) (ReplayFast.packedGroup 6 0x170401640298012005c03783850db6441492f827b1bd1005e05980be80131c541c2806900de00ac01480170172021406084a9001100a61c2935f220a0dec36c91ce802f1e7c39b80170122021200bc06f00561e7c59a80af070a04ec0718101016a38dc01c8e691b4200a4054864d002e16b205ac3851eea32ac3198573019102be05780b5018101be03780b100fb1644026406f804e074c0128715006a000c1c2866b016e001403781bb039a4704243848307d23dd484484491d6a01f4703825f008e474c6ea40bf817e0216058808481ff003c00140fda0d603a483a40f99eb6410c14a8fee802f1bf400b40f781760212008c407002103ce204801081df107c00840ed884a0042074c42300210396213801081bf10a400840d5885e0042069c4210021033e2188010819b102c00840cb8a820042062c57509e502162c580848183163404240bf88b2021205dc461010902e62328084816b119c04240b38b420212058c1a1010902be2778084815313c404240a78e26021204ac65d01f901f61c2807c812316b447b85aa811b00445fa815d18a224749f1407d86521472039c1cd00e501e6101861b0007000c6b54073800628ba038c0031ae9019e0018fc280c7000c90c406180062afa02dc00318f5015e0018d7a80a7000c611405180062efa026c00319ed01260018a62808f000c6bc404580060cd49408d6a8063000c59c402d8b120212014cb09010900660ac8130802f1c54190805e8007000c01a8018800702c400b8a1d016200640018017004e338ca44812d07221644023808520520cdc60a81f90d1602bc4958073075a01c200cc027009a00a400c85910092021200cc0030032014c0fc802d11d22d2a016c01900a607e400192230fba21fc014861b017d006601486290006006443a87d5005a308488381cd006100b60268029005a1cd42c880850e2603ca016c045003221cc418887510a21f5402680290c52000c5e88a6d220e04b42c8862d0c36274404284f709fa31d4114943f23e631dc2ca802c808b01440228a6480a3006443f87fb10ea1f54026802900060c3c883861b00a213dc4978ab701962ae2028c029003221d43ea80032446199c30d804d220e04bc43f87fb00fa0c3c3f28629002e18e42ef8057021a21942c88cf906de02141c9819118ca3822026c0290c522a2467a804d003221fc3fd81d300c50136001805304462e02022ceb3003100a600b8ce3004e00a40018017039a011a014c003004e00a40968017039a2872014c01910ea1f54001910706660c2c2c88085008a005c60a4003800a00a459b8003006a2c2c51e8027009a0d54575805700a218b404640578bbe00642c8887b010a1d4c8aa92ce80a3196c2ef8153000a00d451e88cb159a431443f87fb250e0e4c985806108da053a026c00500522cdc0018b0b00a2009c0028b0b0a9607340264051800a2ccc01a8a3d0e1221d42c88851010a012456e943f00ad00b65848fcf006a196c2ef83550172054c1a782132556186c029859f06ce04342ed86cd0fc20d6a001c017000500a600b8629000500762f2815101aa09cc1be40178052016c41581f9003a1c5400c887f0ff621d43ea883f002e19ac01683e90bea1ae4199812300ce382c028808480e32594335829f1c7a116408d406780e6005a016c017003a009c053802d0052016c41581f900ce006443d8753125601cc00b866b05b60a7c24384ad0d3235da00ec01d005b016c00c887510a2174400b8029105607e441f81e4803b00a402d882b003221d4033887f0ff61f943ea8017003a00b2033c029021e005c335806701ea00dc3808391016e0294043873707520502033c129002d01462c882db00e20f0c621402d83f201cc17b91e5179900a6002805b003221d441f8029015207e44288b33002e17440f24029802e1c44014802d018a0264013402d80b6006443d875310ea20fc34880170e22022405b83910cd61c0407a8737005a07e4039808705b61a6425690cd1bd100b605b83910cd617dc2fd85cd07d201e40488de88053001402d801910ea20fc00b866b0be20e2417b81e900e607e429c80a880371b4c0604017806e001401480170036016c00c93b910fe4be459b4029800a2bac9dc801794da001451e805b003221fc3fd801b157a444c00d800500b6006443a887f0ff6005c53280950faa441c0168347107e0144415820703fe22e455e807d00ce04d443d875302920ef405980b50d2a07dc2578029156d02d600d8005003221d43ea801714ca441c01688b91056081c0ff883f00a204dc8c1814323362af43f286711cae378c066819681671a5c0a58698812b0e641de407d85ba0e5a028c5d30bea140419d402d824e0cea00dc051002e299400d8051005a00143ea883f147a441c55c8a890a02438a028c005004e006c39f802d10a220fc00b8b3321c60fa495b8449257a2b72016c0270cb21c4403e84cb027d006e43a801900b5005e01383350176016c00c8875107e17c437e80510cba0e1471283210e2a00b400d84bf002e116c05a40518cba027c1908715070a38941f485fb0bea07e42e68051012a02cc0e8806f219a006a05dc0bb0506001404280cd8b220cea05cc1a1017236ec13f8de881933c6422380108147028c4c0409d84060272000c0010191029600080a48183000422940b58002))) (q (ReplayFast.packedGroup 6 0x4c8a68073003a00d401b8051009e0074009807b013e023c23b801920d641d40699086806f023c2de403580d6004c0288101229a03640b287ab003a013c031803104b2029c10d825b04aa021c01b901b017a388c54b403180c6013c00e80050062513401b8034810f03640318051009e007410d8037017a34449a9800a80d70144009914d00e60104364808880633b94059803080d301ac0344075810e01d406780ed1e25021e78a909301be426a03acf1701ca4252034c0c904b2013c12a8091071e018c03a8037007a021c0349066812303240008255002616f4048841501da4182048c5bd01de005401f90b2811b0364013408b806e01d603a9095213603bc847407580ea424c069908c80eb0054076908a80d7013c9ea406980ea032c0544009801201a479380ed1e5d01a606780e5216100ce08080fb009e4f54064402f809e4f5401080b700d201ac037802f00c600dc01a81cd03a2022a017c04f27aa00bc010803303a237a40e6808b011a0322019c0b700de01ac3678073006609ec9d78025002602442e540b780e60102048c06b0d961b3c02780b700e61334046802f01c602e41208091013e0e14753827b220a09640e681a71dca2872048c06b003a013c039809127aa00840318037006a073404540b7a29a023625f8026807b02a400780b6806f00dc0464003807a000a07ac037049d03ce01b8e8280b30164001407580ea000a074c037022d036e01b817681b3291c00140d5806e0f62061c03728d5030601b83e6817f00dc87440b9a8e2000a05bc03727c502d601b93e4816700dc55540af806e33ea054c03718a1029e9c18002814b4a0c00140a3806e4df2050c0371789027664880028137410400140999ce2000a048ce4f0005021e3f98002810300dc3f6407f8aca000a03ec567000501e62ad800280e71cb400140718e16000a037c6f7000501ae37a800280d31bcc0014067806e310a031c0370761018601b81d880b700dc57540418e1e000a01dc03718e100b601b8c74804b00dc1d883e7070a06b2003c65d0059000600186350006000401e803a8003010412c80030082009474a80050e1a1c2c315804300024f549299373000e4f22020c061004a3fbc784804100b6010a030c025031a00ea012c0030c46009201fc019001e18ba012d07f007641bc06f80d31e12419412d9043007e095412c847300163fbc83b802500c2416416b82cf210640ac18386091b6d009601b907f01be3c2401d8025068e06041da8514804b41fc06f8f0904b6410c005803b05d61ec487f80250302061c7d78f870a160552030c3db0302061c7d7814d1f0d00fe001907f01be3c24318825b1dc63d6c821803b04b23fbc07c825500160acc0ee82a327521e2c06180f3210616f431c803f05a20b5c815905903c60e6c43c403f806e0d1c34683e70302145201dc003007641fc00e906f01be034c78490650f8e086c12d8f5b0c62095412c863d2086002c7f7813d210500ee001862b0076010c12c8003007600948d1800513321f1c12d80f90146009a01dc03b1f0e10ec784803f00b7000c21d8f091d2a0094386805712823d6a02bc47d010100ee0028e950052440c0214029a1125134001870b0bfa01fa012c003000a0144012803b140200a474a8169036a1c3403480430c025132012c003004a39c4013402582d205840b2811d00061bdc74a832500be014401d80250bfa23f2029c11126fd00ee001803b068e05a431a913b0f8e095412d8fef1eb6002c42690428077000c07d816900a639c431a816522764cd43e3808b04363ebc7f78f8700764194035816d020e41fc2dd9081038a41bc1ea849904aa096c00590431dc60774159814880a700dc0b4937c80a318d4001404f8c56000a026c4851439011e835908301de41d2022c0b1269d00e66658a14806b00d401c8f1301aa425201cc0d301d23c5a01ad08f1e22037c84540319e02416c06f9054803b188c00140138c62000a004d0af216e037c7964003804e074c0028031008e000c009805100b6013403085910176381433688f28007004c001800904060182004c0130006013c18780470012011491191670fa601c490085e5009a164405d8dbf09ce097c1918cf90726482a009c0470072197407a8005009e00c401a80a5061e000c39b801303f2459c00e8070802702dc1c8865d0026021c62185910176046a023c005009e011c0298031006a0c3c001893303f2004c02d4053808e0014027805100c2098c018830f00a6016c03c810880a7011c038943f10a2217c40f805a809f0024029401d803a013a028c03900ad0116004804d0072011402b40498176197407b80c10dae0c6a022c04500a60124028806700b601843f18bfb0b22097c031800301761af2024c05b00ce014c1ab8045800a00c201cc027009a00140188039008a1f644018591014e0264314800323320182022c04500de441a022c009008a0124314800323fa01be0968072807300e402640458132164405340398c5218cc07f402d81762752015c0e50afa3e0a014cfaf20fe05bc8818f08804b419478480e920dd005e096809c8013005c03e8008802f1c7c037865d0089002605887150012026c06880d901b6009404280a1215100261c28009002e00a401586db06f244141678de8805702ec060402980121c541c280690052) (q (ReplayFast.packedGroup 5 0x145858021004e01cc00e80a50b7a18bc75080888043009c033804f003a0264001807f0a56330c67a8ce3151233ac06686ed05be173c39f85550fea20cc42586bb06220c3c1dd860f018e145a00dc00d0006006c28c8896803f03d44414011801a01bc089400d8026000c027800d003e042c07380790022057c47e80e90085007e001801f00fa009a00fc165001900460128003001a06140b2400d804e000c04c807f00e6001400e801101b6007c02793d501124dcc2e28057000224540118021001a094c3cc824b05aa024c01780ae801b0014039800300fe01f42e28001009e004404c801d003e036c01493d501124dcc48a80230042074412e8081005e02cc05a802b001900be0028073000601fc03e85c50002004c02780110132007400f80db0052027c0478a1d003200ac787402381823834a314021800601fc82a80e51e01007e00185c5002201fc0214011800601fc04c801d00e60014008801500621c541c285c51cc20004010801f004632ac01780b1012e0314038804f00be023c02e40158876000a008c0030876000c03f807d003a1f1c2e285bb227607448818001002203bc7d58f5720e6070c07592ff091e09543b380550015004603b8099000601f403f8fa91f023fa400a80331a22004412a814d001500c612d80030b8a00c2019c00300fa01fc7d490690a220052018c00100c6000c03e807f0f8e01cc8d187271cc244ec05680210512024c057802fa0a603bc82a4009a0ea00fc8304003811a009c00180c101ae0384028804f003a004c00280730132010436481cd02ca00bc12580090062419ca26821b011202fc17240318006035c02884bf000203b40678015a0c2086c7824009839a026402884dd0006038400e8051039a00bc125800b0132059403980410d9e0304027848920b63ec406e803d057e070c9a7800903523e247ae87971e16096c12c80aa8013069c9a74003801201440098003039a4532001c00902d2014400080310302061c12d825904aa000c8228f8901e23ec4000801d00261054838888313a6123482d80dd057640b2001c01d00a200040188255001601b412c8009030e06040418003009e0054076802700e602648308fab1f063fac47e81070096077403481631ee20f4c83681350b96122c40b8353089d000e0018008806300c478580e520e100c606780ed1e09002600480258132009a004c035004a16b40798051009e007400280610186028c06880330192002402c824b11fa51340b2825d1dca00c486380390109009601a801d00a2013c002807301b201040b286cf03a2172c1a98025008a022ca26821b00ea3b94059403580a2) (ReplayFast.packedGroup 4 0x9800d004e0074001807d000e095400a801b000a0d649a2809b003e00440004005800601fc03e87c7013200140299381037617143934001801a009c00e800300fa01fc04c804f0012095400d800b00ee0d649a2809b014217142dd8001008e03bc30480331a21001e01380230042000c039807f002e0fa40078019011e14fc01280070b220082012c027001a007404c801f0d1a09141ac809d017100661f48027009e0074001807f0b7a006407e8f0e802f008c0108027009e0074001807d000a00946b98a2d1ad22af400b8b36804b008c010802700e6013c00e8099000601f401285bd01aa023c0158029025a289450189891376135c187804c8053009c00e802b009e0264001852b00522adc54b83e1156900a6013804f003a0264001807f2156342c6af8029007500ae0138099000601fc002805b166228f458a802985be033481f402580460084013804f003a0264001807d00fe0014008802520d6513483a8f8d00ca04b402d88f314790046010802700e6023c2c880078046025432e8027003a0264001807d0176001c02481f50db24e040084025804600840138073009e00740028019013e0d3442387c9004a19bc55b802d1662306c1018926804b000c013807d000a2ccc55c8a29002e35ba011c02700e605cc22680888043)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38886 : (runProg 6 (evenMask 217) (s38886,get4 s38886 0) p38886).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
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
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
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
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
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
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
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
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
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
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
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
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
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
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h63 h64 h78 h79 h80 h84 h92 h99 h102 h106 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s38886 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3633,(R (R Z7588 u28 28) u92 92),(R u1 Z3 1)⟩,⟨Z881,Z4874,Z881,Z881⟩,⟨(R u102 Z1751 102),(R (R Z5565 u63 63) u127 127),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u116 Z2598 116),Z6216,(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨(R Z166 u20 20),Z3866,(R (R Z7760 u28 28) u92 92),(R Z166 u20 20)⟩,⟨Z1067,(R Z5271 u106 106),Z1067,Z1067⟩,⟨(R (R u102 Z1972 102) u110 110),(R Z5665 u106 106),(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨Z2863,Z6524,Z2863,Z2863⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4464,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1224,(R Z5376 u106 106),Z1224,Z1224⟩,⟨(R u46 Z2154 46),Z5800,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3071,(R (R Z6839 u28 28) u92 92),Z3071,Z3071⟩⟩,⟨⟨(R u80 Z577 80),Z4778,(R u80 Z577 80),(R u80 Z577 80)⟩,⟨(R u126 Z1533 126),(R (R (R Z5472 u63 63) u106 106) u127 127),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2310,Z5960,Z2310,Z2310⟩,⟨Z3413,(R (R Z7129 u28 28) u92 92),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3690,Z7639,(R u65 Z22 65)⟩,⟨(R u84 Z904 84),Z4895,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1820,(R (R Z5585 u63 63) u127 127),Z1820,Z1820⟩,⟨(R u116 Z2700 116),Z6284,(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),(R (R Z4047 u63 63) u127 127),(R Z7798 u99 99),(R (R Z269 u14 14) u38 38)⟩,⟨Z1108,Z5290,Z1108,Z1108⟩,⟨(R u71 Z2012 71),Z5691,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2912,(R (R Z6568 u28 28) u92 92),Z2912,Z2912⟩⟩,⟨⟨Z436,(R Z4576 u106 106),Z436,Z436⟩,⟨(R u121 Z1274 121),Z5398,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2237 u99 99),Z5821,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R u126 Z3203 126),(R Z6863 u99 99),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u78 Z635 78),Z4807,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1574,Z5488,Z1574,Z1574⟩,⟨Z2429,(R Z6004 u99 99),Z2429,Z2429⟩,⟨Z3449,Z7235,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3778,(R (R Z7691 u28 28) u92 92),(R u1 Z38 1)⟩,⟨(R u84 Z944 84),Z5210,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1862,(R Z5615 u106 106),Z1862,Z1862⟩,⟨(R (R Z2743 u54 54) u61 61),Z6408,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4275 u106 106),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1148 7),(R Z5317 u106 106),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u102 Z2059 102),(R Z5759 u106 106),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u121 Z2950 121),(R Z6642 u99 99),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u78 Z478 78),Z4622,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R Z1338 u92 92),Z5424,(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2253,Z5838,Z2253,Z2253⟩,⟨Z3321,Z6965,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z720 7),Z4829,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5509,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u80 Z2490 80),(R (R Z6062 u28 28) u92 92),(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3527,Z7326,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3828,(R (R (R Z7741 u28 28) u92 92) u99 99),(R u65 Z70 65)⟩,⟨Z1027,Z5232,Z1027,Z1027⟩,⟨(R u102 Z1905 102),Z5634,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u126 Z2809 126),Z6464,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z332 71),Z4364,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1202,Z5343,Z1202,Z1202⟩,⟨(R u57 Z2099 57),(R Z5777 u106 106),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6727,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4706 u63 63) u127 127),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R Z1392 u92 92),Z5445,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2277,Z5857,Z2277,Z2277⟩,⟨Z3355,Z7003,Z3355,Z3355⟩⟩,⟨⟨(R u1 Z819 1),(R (R Z4848 u63 63) u127 127),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u65 Z1695 65),(R Z5545 u106 106),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2541 121),Z6136,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3579,(R (R Z7512 u28 28) u92 92),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3644,(R (R Z7592 u28 28) u92 92),(R u1 Z7 1)⟩,⟨(R Z885 u20 20),Z4881,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1771,Z5570,Z1771,Z1771⟩,⟨Z2632,Z6240,Z2632,Z2632⟩⟩,⟨⟨(R u84 Z187 84),Z3915,(R (R Z7767 u28 28) u92 92),(R u84 Z187 84)⟩,⟨Z1074,(R (R (R Z5276 u63 63) u106 106) u127 127),Z1074,Z1074⟩,⟨Z1977,(R (R (R Z5671 u63 63) u106 106) u127 127),Z1977,Z1977⟩,⟨Z2874,(R (R Z6538 u28 28) u92 92),Z2874,Z2874⟩⟩,⟨⟨(R u1 Z392 1),Z4486,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1232,(R Z5380 u106 106),Z1232,Z1232⟩,⟨Z2196,Z5804,Z2196,Z2196⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R Z6843 u28 28) u92 92),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u80 Z585 80),(R (R Z4783 u63 63) u127 127),(R u80 Z585 80),(R u80 Z585 80)⟩,⟨(R u126 Z1541 126),Z5476,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2344 u110 110),Z5976,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3424,(R (R Z7133 u28 28) u92 92),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3699,(R (R Z7646 u28 28) u92 92),(R u65 Z26 65)⟩,⟨Z908,(R (R Z4900 u63 63) u127 127),Z908,Z908⟩,⟨Z1827,Z5590,Z1827,Z1827⟩,⟨(R u116 (R u84 Z2705 84) 116),Z6360,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R u102 Z286 102),Z4199,Z7809,(R u102 Z286 102)⟩,⟨Z1126,Z5295,Z1126,Z1126⟩,⟨(R u71 Z2023 71),(R (R Z5697 u63 63) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2920,Z6592,Z2920,Z2920⟩⟩,⟨⟨Z454,(R Z4584 u106 106),Z454,Z454⟩,⟨(R u121 Z1280 121),Z5403,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2241 u99 99),Z5826,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u126 (R Z3210 u110 110) 126),(R Z6868 u99 99),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R u80 (R u78 Z680 78) 80),(R (R Z4812 u63 63) u127 127),(R u80 (R u78 Z680 78) 80),(R u80 (R u78 Z680 78) 80)⟩,⟨Z1581,Z5492,Z1581,Z1581⟩,⟨(R (R Z2450 u79 79) u127 127),Z6012,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3495,(R (R Z7249 u28 28) u92 92),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3784,Z7699,(R u1 Z42 1)⟩,⟨Z958,Z5215,Z958,Z958⟩,⟨Z1871,Z5620,Z1871,Z1871⟩,⟨Z2758,Z6420,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4311 u63 63) u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1163 71),Z5321,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u102 Z2069 102),(R Z5765 u106 106),(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R u121 Z2954 121),Z6660,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z493,Z4632,Z493,Z493⟩,⟨Z1355,Z5428,Z1355,Z1355⟩,⟨Z2257,Z5843,Z2257,Z2257⟩,⟨Z3325,Z6978,Z3325,Z3325⟩⟩,⟨⟨(R u80 (R u78 Z795 78) 80),Z4833,(R u80 (R u78 Z795 78) 80),(R u80 (R u78 Z795 78) 80)⟩,⟨Z1641,Z5515,Z1641,Z1641⟩,⟨(R u80 Z2500 80),(R Z6076 u99 99),(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3534,(R (R Z7356 u28 28) u92 92),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3833,(R (R Z7745 u28 28) u92 92),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1046,Z5240,Z1046,Z1046⟩,⟨Z1923,Z5638,Z1923,Z1923⟩,⟨(R u126 Z2816 126),Z6480,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4390,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1206,Z5350,Z1206,Z1206⟩,⟨(R u121 Z2121 121),(R Z5781 u106 106),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3021 57),Z6758,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z546,(R (R Z4719 u63 63) u127 127),Z546,Z546⟩,⟨Z1464,Z5450,Z1464,Z1464⟩,⟨(R Z2289 u106 106),(R (R Z5861 u63 63) u127 127),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3373,Z7015,Z3373,Z3373⟩⟩,⟨⟨(R u1 Z828 1),(R Z4862 u106 106),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1712,(R Z5549 u106 106),Z1712,Z1712⟩,⟨(R u121 Z2548 121),Z6168,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3594,(R (R Z7523 u28 28) u92 92),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3651,Z7606,(R u1 Z14 1)⟩,⟨(R u84 Z892 84),Z4886,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1782,Z5574,Z1782,Z1782⟩,⟨(R u116 Z2640 116),(R (R Z6254 u28 28) u92 92),(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3995,(R Z7776 u99 99),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1079,Z5281,Z1079,Z1079⟩,⟨(R u7 Z1987 7),Z5678,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2878,(R (R Z6548 u28 28) u92 92),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z415 65),(R Z4556 u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1244 57),Z5387,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2207,(R (R Z5810 u63 63) u127 127),Z2207,Z2207⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6848,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z599,Z4790,Z599,Z599⟩,⟨(R u126 (R u78 Z1546 78) 126),(R (R Z5480 u63 63) u127 127),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z5986,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3430,Z7163,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3716,(R (R Z7651 u28 28) u92 92),(R u65 Z30 65)⟩,⟨Z917,Z5193,Z917,Z917⟩,⟨Z1836,(R (R Z5597 u63 63) u127 127),Z1836,Z1836⟩,⟨(R u116 (R u84 Z2710 84) 116),(R Z6374 u99 99),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R u78 Z290 78),Z4239,(R Z7827 u99 99),(R u78 Z290 78)⟩,⟨(R u7 Z1132 7),Z5300,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2047,(R (R Z5706 u63 63) u127 127),Z2047,Z2047⟩,⟨Z2924,(R Z6604 u99 99),Z2924,Z2924⟩⟩,⟨⟨(R Z461 u14 14),Z4594,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5411 u63 63) u127 127),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2245,Z5830,Z2245,Z2245⟩,⟨(R u126 Z3304 126),(R (R Z6891 u28 28) u92 92),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u78 Z686 78),Z4819,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R (R Z1602 u79 79) u127 127),Z5496,(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨Z2454,Z6020,Z2454,Z2454⟩,⟨Z3503,(R (R Z7253 u28 28) u92 92),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3803,Z7729,(R u65 Z62 65)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z5219,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R Z1894 u38 38),(R (R Z5624 u63 63) u127 127),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2767,Z6432,Z2767,Z2767⟩⟩,⟨⟨(R u71 Z318 71),(R Z4331 u106 106),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1171 71),(R Z5330 u106 106),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2074,(R Z5769 u106 106),Z2074,Z2074⟩,⟨(R u121 Z2958 121),Z6676,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z514,(R (R Z4648 u63 63) u127 127),Z514,Z514⟩,⟨(R Z1365 u28 28),Z5434,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2261,(R (R Z5849 u63 63) u127 127),Z2261,Z2261⟩,⟨Z3333,Z6987,Z3333,Z3333⟩⟩,⟨⟨(R u80 (R u78 Z799 78) 80),(R (R Z4837 u63 63) u127 127),(R u80 (R u78 Z799 78) 80),(R u80 (R u78 Z799 78) 80)⟩,⟨(R Z1654 u92 92),(R (R Z5520 u63 63) u127 127),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u57 Z2512 57),Z6092,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3550,Z7367,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3854,(R (R (R Z7750 u28 28) u92 92) u99 99),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1051,Z5249,Z1051,Z1051⟩,⟨(R u102 Z1956 102),(R (R Z5642 u63 63) u127 127),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2828,(R (R Z6496 u28 28) u92 92),Z2828,Z2828⟩⟩,⟨⟨(R u7 Z344 7),Z4416,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1210,Z5356,Z1210,Z1210⟩,⟨(R u121 Z2128 121),(R (R (R Z5785 u63 63) u106 106) u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3034 57),(R (R Z6796 u28 28) u92 92),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z561,(R (R Z4732 u63 63) u127 127),Z561,Z561⟩,⟨Z1485,(R Z5464 u106 106),Z1485,Z1485⟩,⟨Z2293,Z5866,Z2293,Z2293⟩,⟨Z3380,(R (R Z7043 u28 28) u92 92),Z3380,Z3380⟩⟩,⟨⟨(R u65 Z849 65),(R Z4866 u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1726,Z5555,Z1726,Z1726⟩,⟨Z2560,Z6188,Z2560,Z2560⟩,⟨Z3613,(R (R Z7527 u28 28) u92 92),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3666,Z7623,(R u1 Z18 1)⟩,⟨Z899,Z4890,Z899,Z899⟩,⟨Z1790,Z5578,Z1790,Z1790⟩,⟨(R u116 Z2695 116),(R Z6268 u99 99),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4027,Z7783,(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5285,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1995 7),Z5685,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z6556 u28 28) u92 92),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4567 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1265 121),Z5393,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2219,(R (R Z5816 u63 63) u127 127),Z2219,Z2219⟩,⟨(R u126 Z3197 126),(R Z6856 u99 99),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z623 u14 14),(R (R Z4798 u63 63) u127 127),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1556,Z5484,Z1556,Z1556⟩,⟨Z2408,Z5994,Z2408,Z2408⟩,⟨Z3443,Z7179,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3756,Z7682,(R u65 Z34 65)⟩,⟨(R Z940 u20 20),Z5205,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u116 Z1858 116),(R Z5611 u106 106),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2719,Z6386,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4249 u63 63) u127 127),Z7850,(R u7 Z302 7)⟩,⟨(R u7 Z1141 7),(R (R Z5309 u63 63) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2054 u38 38),(R Z5755 u106 106),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u57 Z2946 57),Z6628,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u78 Z467 78),Z4610,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1322,(R (R Z5417 u63 63) u127 127),Z1322,Z1322⟩,⟨Z2249,(R (R Z5834 u63 63) u127 127),Z2249,Z2249⟩,⟨Z3317,Z6950,Z3317,Z3317⟩⟩,⟨⟨(R u78 Z695 78),Z4823,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1606,Z5503,Z1606,Z1606⟩,⟨Z2485,Z6048,Z2485,Z2485⟩,⟨Z3519,Z7261,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3823,(R (R Z7736 u28 28) u92 92),(R u65 Z66 65)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z5226,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u102 Z1899 102),Z5630,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u126 Z2800 126),Z6452,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z325 71),Z4344,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1177,Z5335,Z1177,Z1177⟩,⟨(R u57 Z2089 57),(R (R (R Z5773 u63 63) u106 106) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2962 121),Z6700,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z522,(R (R Z4670 u63 63) u127 127),Z522,Z522⟩,⟨(R Z1388 u92 92),Z5439,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2273,Z5853,Z2273,Z2273⟩,⟨Z3341,(R (R Z6995 u28 28) u92 92),Z3341,Z3341⟩⟩,⟨⟨(R u80 (R Z809 u79 79) 80),Z4842,(R u80 (R Z809 u79 79) 80),(R u80 (R Z809 u79 79) 80)⟩,⟨(R u1 Z1668 1),(R (R Z5531 u63 63) u127 127),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u57 Z2522 57),Z6124,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3568,Z7500,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3861,(R (R Z7755 u28 28) u92 92),(R Z162 u20 20)⟩,⟨Z1058,(R (R Z5257 u63 63) u127 127),Z1058,Z1058⟩,⟨(R u102 Z1963 102),(R (R Z5651 u63 63) u127 127),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2848,Z6512,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z364 71),Z4433,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u84 Z1220 84),(R (R Z5362 u63 63) u127 127),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2145,Z5792,Z2145,Z2145⟩,⟨(R u121 Z3058 121),Z6817,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),Z4772,(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨Z1496,(R Z5468 u106 106),Z1496,Z1496⟩,⟨(R u46 Z2299 46),(R (R Z5871 u63 63) u127 127),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3386,Z7101,Z3386,Z3386⟩⟩,⟨⟨Z864,Z4870,Z864,Z864⟩,⟨Z1736,Z5560,Z1736,Z1736⟩,⟨(R (R Z2585 u54 54) u58 58),Z6200,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3617,(R (R Z7568 u28 28) u92 92),Z3617,Z3617⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3635,(R (R Z7589 u28 28) u92 92),(R u1 Z4 1)⟩,⟨Z882,(R (R Z4875 u63 63) u127 127),Z882,Z882⟩,⟨(R u102 Z1757 102),Z5566,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u116 Z2602 116),Z6220,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u84 Z181 84),Z3868,(R (R Z7762 u28 28) u92 92),(R u84 Z181 84)⟩,⟨Z1070,(R Z5273 u106 106),Z1070,Z1070⟩,⟨(R (R u102 Z1974 102) u110 110),(R Z5666 u106 106),(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨Z2864,Z6532,Z2864,Z2864⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4466 u63 63) u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u84 Z1225 84),(R Z5377 u106 106),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z2160 u58 58),(R (R Z5801 u63 63) u127 127),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z6840 u28 28) u92 92),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u80 Z579 80),Z4779,(R u80 Z579 80),(R u80 Z579 80)⟩,⟨(R u126 Z1535 126),Z5473,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2336,Z5964,Z2336,Z2336⟩,⟨Z3415,(R (R (R Z7130 u28 28) u92 92) u99 99),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3691,(R (R Z7643 u28 28) u92 92),(R u65 Z23 65)⟩,⟨(R u84 Z905 84),Z4896,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1822,(R (R Z5586 u63 63) u127 127),Z1822,Z1822⟩,⟨(R u116 (R u84 Z2701 84) 116),Z6292,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z4048 u63 63) u127 127),(R Z7799 u99 99),(R Z270 u38 38)⟩,⟨Z1123,(R (R Z5291 u63 63) u127 127),Z1123,Z1123⟩,⟨(R u71 Z2013 71),(R (R Z5692 u63 63) u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2914,(R Z6576 u99 99),Z2914,Z2914⟩⟩,⟨⟨Z440,(R Z4578 u106 106),Z440,Z440⟩,⟨(R u121 Z1276 121),Z5400,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2238,(R (R Z5822 u63 63) u127 127),Z2238,Z2238⟩,⟨(R u126 Z3204 126),(R Z6864 u99 99),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z644,Z4809,Z644,Z644⟩,⟨(R Z1578 u63 63),Z5489,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2432,Z6006,Z2432,Z2432⟩,⟨Z3488,(R (R Z7238 u28 28) u92 92),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3780,(R (R Z7692 u28 28) u92 92),(R u1 Z39 1)⟩,⟨(R u84 Z945 84),(R Z5212 u106 106),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u116 Z1863 116),(R (R (R Z5616 u63 63) u106 106) u127 127),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z6410 u28 28) u92 92),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z308 7),Z4278,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1149 7),Z5318,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2061,(R (R (R Z5760 u63 63) u106 106) u127 127),Z2061,Z2061⟩,⟨(R u121 Z2951 121),(R Z6644 u99 99),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z480,Z4624,Z480,Z480⟩,⟨Z1339,Z5425,Z1339,Z1339⟩,⟨Z2254,Z5839,Z2254,Z2254⟩,⟨Z3322,(R (R Z6972 u28 28) u92 92),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z722 7),Z4830,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5511 u106 106),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2497,(R (R Z6064 u28 28) u92 92),Z2497,Z2497⟩,⟨Z3528,Z7347,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3829,(R (R Z7742 u28 28) u92 92),(R u65 Z71 65)⟩,⟨Z1032,Z5233,Z1032,Z1032⟩,⟨Z1909,Z5635,Z1909,Z1909⟩,⟨(R u126 (R u102 Z2812 102) 126),(R Z6468 u99 99),(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R (R Z4366 u63 63) u127 127),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R Z1203 u20 20),Z5344,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u57 Z2100 57),(R (R (R Z5778 u63 63) u106 106) u127 127),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z6738 u28 28) u92 92),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z543,(R (R Z4707 u63 63) u127 127),Z543,Z543⟩,⟨Z1393,Z5447,Z1393,Z1393⟩,⟨Z2278,Z5858,Z2278,Z2278⟩,⟨Z3357,Z7004,Z3357,Z3357⟩⟩,⟨⟨(R u1 Z823 1),(R Z4859 u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1703 65),(R Z5546 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2542 121),(R Z6144 u99 99),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3589,Z7513,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3645,(R (R Z7593 u28 28) u92 92),(R u1 Z11 1)⟩,⟨(R Z886 u20 20),(R (R Z4882 u63 63) u127 127),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1773,(R (R Z5571 u63 63) u127 127),Z1773,Z1773⟩,⟨(R Z2634 u52 52),Z6244,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z189,(R Z3935 u106 106),(R Z7769 u99 99),Z189⟩,⟨Z1075,Z5277,Z1075,Z1075⟩,⟨(R u7 Z1981 7),Z5673,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2875 u127 127),(R (R (R Z6542 u28 28) u92 92) u99 99),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4510 u63 63) u127 127),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1235,(R (R (R Z5381 u63 63) u106 106) u127 127),Z1235,Z1235⟩,⟨Z2198,(R (R Z5806 u63 63) u127 127),Z2198,Z2198⟩,⟨(R u116 Z3105 116),(R (R Z6844 u28 28) u92 92),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z587,Z4784,Z587,Z587⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5477,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R Z2345 u110 110),Z5978,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3425,(R (R Z7134 u28 28) u92 92),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3703,(R (R Z7647 u28 28) u92 92),(R u65 Z27 65)⟩,⟨Z909,Z4901,Z909,Z909⟩,⟨Z1829,Z5591,Z1829,Z1829⟩,⟨(R u116 (R u84 Z2707 84) 116),(R (R Z6362 u28 28) u92 92),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u78 Z287 78),(R Z4215 u106 106),Z7812,(R u78 Z287 78)⟩,⟨Z1127,Z5296,Z1127,Z1127⟩,⟨(R Z2024 u99 99),Z5699,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u116 Z2921 116),Z6598,(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨Z455,(R (R (R Z4586 u63 63) u106 106) u127 127),Z455,Z455⟩,⟨Z1282,Z5405,Z1282,Z1282⟩,⟨Z2242,(R (R Z5827 u63 63) u127 127),Z2242,Z2242⟩,⟨(R u126 Z3301 126),Z6874,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u80 (R u78 Z681 78) 80),Z4814,(R u80 (R u78 Z681 78) 80),(R u80 (R u78 Z681 78) 80)⟩,⟨Z1584,(R (R Z5493 u63 63) u127 127),Z1584,Z1584⟩,⟨(R (R Z2451 u79 79) u127 127),Z6014,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3498,(R (R (R Z7250 u28 28) u92 92) u99 99),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3786,Z7700,(R u1 Z43 1)⟩,⟨Z969,Z5216,Z969,Z969⟩,⟨Z1885,Z5621,Z1885,Z1885⟩,⟨Z2761,(R Z6424 u99 99),Z2761,Z2761⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4312 u63 63) u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1165 71),Z5324,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u102 Z2070 102),(R Z5766 u106 106),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u121 Z2955 121),Z6664,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z497,Z4644,Z497,Z497⟩,⟨Z1358,(R (R Z5430 u63 63) u127 127),Z1358,Z1358⟩,⟨Z2258,(R (R Z5846 u63 63) u127 127),Z2258,Z2258⟩,⟨Z3326,(R (R Z6982 u28 28) u92 92),Z3326,Z3326⟩⟩,⟨⟨(R u80 (R u78 Z796 78) 80),Z4834,(R u80 (R u78 Z796 78) 80),(R u80 (R u78 Z796 78) 80)⟩,⟨(R u80 Z1642 80),Z5516,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R Z2501 u110 110),Z6080,(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3545,(R (R Z7357 u28 28) u92 92),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3835,(R (R Z7747 u28 28) u92 92),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1047,Z5243,Z1047,Z1047⟩,⟨(R u102 Z1951 102),Z5639,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u126 (R u102 Z2818 102) 126),Z6484,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u7 Z338 7),Z4396,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1207 u20 20),(R (R Z5351 u63 63) u127 127),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u121 Z2123 121),(R (R (R Z5782 u63 63) u106 106) u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3022 57),Z6760,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z548,(R (R Z4727 u63 63) u127 127),Z548,Z548⟩,⟨(R (R Z1469 u30 30) u61 61),Z5451,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2290 u106 106),(R (R Z5862 u63 63) u127 127),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3375,(R Z7016 u99 99),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z843 65),(R Z4863 u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1714,(R (R (R Z5550 u63 63) u106 106) u127 127),Z1714,Z1714⟩,⟨(R u121 Z2550 121),Z6172,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3606,(R (R (R Z7524 u28 28) u92 92) u99 99),Z3606,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3661,Z7611,(R u1 Z15 1)⟩,⟨(R u84 Z894 84),Z4887,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1787,Z5575,Z1787,Z1787⟩,⟨(R u116 Z2644 116),(R (R Z6256 u28 28) u92 92),(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3999,(R Z7777 u99 99),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1082,Z5282,Z1082,Z1082⟩,⟨(R u7 Z1990 7),(R (R Z5679 u63 63) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2888,(R (R Z6550 u28 28) u92 92),Z2888,Z2888⟩⟩,⟨⟨(R u65 Z418 65),(R Z4558 u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1245 57),Z5388,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2210,(R (R Z5813 u63 63) u127 127),Z2210,Z2210⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6849 u99 99),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z615,Z4792,Z615,Z615⟩,⟨Z1553,Z5481,Z1553,Z1553⟩,⟨(R u62 (R u46 Z2360 46) 62),Z5988,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3433,Z7164,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3718,Z7655,(R u65 Z31 65)⟩,⟨Z932,Z5196,Z932,Z932⟩,⟨Z1855,(R Z5608 u106 106),Z1855,Z1855⟩,⟨(R u116 (R u84 Z2711 84) 116),(R Z6376 u99 99),(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩⟩,⟨⟨(R u102 (R u78 Z291 78) 102),Z4240,(R Z7829 u99 99),(R u102 (R u78 Z291 78) 102)⟩,⟨(R u7 Z1135 7),Z5301,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2048,(R (R Z5707 u63 63) u127 127),Z2048,Z2048⟩,⟨Z2928,Z6612,Z2928,Z2928⟩⟩,⟨⟨(R Z462 u14 14),Z4596,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5414 u63 63) u127 127),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2246,(R (R Z5831 u63 63) u127 127),Z2246,Z2246⟩,⟨(R u126 Z3305 126),(R (R Z6907 u28 28) u92 92),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u80 (R u78 Z689 78) 80),Z4820,(R u80 (R u78 Z689 78) 80),(R u80 (R u78 Z689 78) 80)⟩,⟨(R (R Z1603 u79 79) u127 127),(R (R Z5498 u63 63) u127 127),(R (R Z1603 u79 79) u127 127),(R (R Z1603 u79 79) u127 127)⟩,⟨(R u46 Z2456 46),Z6028,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3505,(R (R Z7256 u28 28) u92 92),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3805,(R (R Z7733 u28 28) u92 92),(R u65 Z63 65)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R (R Z5221 u63 63) u127 127),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R Z1895 u38 38),Z5625,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨Z2769,Z6436,Z2769,Z2769⟩⟩,⟨⟨(R u71 Z319 71),(R Z4332 u106 106),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1172 71),Z5331,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2081,(R Z5770 u106 106),Z2081,Z2081⟩,⟨(R u121 Z2959 121),Z6680,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z515,Z4654,Z515,Z515⟩,⟨Z1379,Z5436,Z1379,Z1379⟩,⟨Z2262,Z5850,Z2262,Z2262⟩,⟨Z3335,Z6988,Z3335,Z3335⟩⟩,⟨⟨(R u80 (R u78 Z800 78) 80),(R Z4839 u106 106),(R u80 (R u78 Z800 78) 80),(R u80 (R u78 Z800 78) 80)⟩,⟨Z1659,Z5524,Z1659,Z1659⟩,⟨(R u57 Z2515 57),Z6100,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3563,Z7388,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3858,(R (R (R Z7751 u28 28) u92 92) u99 99),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1053,Z5250,Z1053,Z1053⟩,⟨(R u102 Z1957 102),Z5643,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2832,Z6500,Z2832,Z2832⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4418 u63 63) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1213 84),Z5358,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z2131 u106 106),(R Z5786 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z3046 121),Z6805,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),Z4768,(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨Z1487,(R Z5465 u106 106),Z1487,Z1487⟩,⟨(R Z2294 u106 106),(R (R Z5867 u63 63) u127 127),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3382,(R (R Z7058 u28 28) u92 92),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4867 u63 63) u106 106) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1732,Z5556,Z1732,Z1732⟩,⟨Z2570,Z6192,Z2570,Z2570⟩,⟨Z3614,(R (R Z7530 u28 28) u92 92),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3668,(R (R Z7633 u28 28) u92 92),(R u65 Z19 65)⟩,⟨(R u84 Z901 84),Z4891,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1791,(R (R Z5580 u63 63) u127 127),Z1791,Z1791⟩,⟨(R u116 (R u84 Z2696 84) 116),Z6272,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4028,Z7787,(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5286,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1996 7),(R (R Z5686 u63 63) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u116 Z2909 116),(R (R Z6558 u28 28) u92 92),(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4568 u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1268 121),Z5394,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2222,Z5817,Z2222,Z2222⟩,⟨(R u126 Z3199 126),Z6858,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z625,(R Z4803 u106 106),Z625,Z625⟩,⟨Z1559,Z5485,Z1559,Z1559⟩,⟨(R Z2425 u63 63),Z5996,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3445,Z7185,Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z35,Z3763,(R (R Z7688 u28 28) u92 92),Z35⟩,⟨(R Z941 u20 20),Z5206,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1859,(R Z5612 u106 106),Z1859,Z1859⟩,⟨Z2735,Z6392,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z303 7),(R (R Z4252 u63 63) u127 127),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u7 Z1143 7),Z5310,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2055,(R Z5756 u106 106),Z2055,Z2055⟩,⟨(R u57 Z2947 57),(R Z6632 u99 99),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z469,Z4614,Z469,Z469⟩,⟨Z1331,(R Z5421 u106 106),Z1331,Z1331⟩,⟨Z2250,Z5835,Z2250,Z2250⟩,⟨Z3318,Z6953,Z3318,Z3318⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R (R Z4825 u63 63) u127 127),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5505 u63 63) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u80 Z2487 80),Z6052,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3521,Z7262,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3824,(R (R Z7737 u28 28) u92 92),(R u65 Z67 65)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z5227,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u102 Z1900 102),(R (R Z5631 u63 63) u127 127),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u126 Z2803 126),(R (R Z6454 u28 28) u92 92),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z326 71),Z4357,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1182,Z5337,Z1182,Z1182⟩,⟨(R u57 Z2091 57),(R Z5774 u106 106),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2963 121),Z6708,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z529,(R (R Z4672 u63 63) u127 127),Z529,Z529⟩,⟨(R Z1389 u92 92),Z5440,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2274,Z5854,Z2274,Z2274⟩,⟨Z3351,(R (R Z6996 u28 28) u92 92),Z3351,Z3351⟩⟩,⟨⟨Z811,Z4844,Z811,Z811⟩,⟨(R u1 Z1672 1),(R Z5542 u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2524 57),Z6128,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3569,(R (R Z7502 u28 28) u92 92),Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z163,Z3862,(R (R Z7756 u28 28) u92 92),Z163⟩,⟨Z1060,(R Z5268 u106 106),Z1060,Z1060⟩,⟨(R u102 Z1966 102),(R (R Z5652 u63 63) u127 127),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R Z2849 u63 63),Z6514,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4435,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u84 Z1221 84),(R Z5373 u106 106),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u46 Z2147 46),Z5794,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u121 Z3059 121),(R (R Z6819 u28 28) u92 92),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u80 Z573 80),(R Z4774 u106 106),(R u80 Z573 80),(R u80 Z573 80)⟩,⟨Z1497,(R Z5469 u106 106),Z1497,Z1497⟩,⟨(R u46 Z2300 46),(R (R Z5872 u63 63) u127 127),(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3388,(R (R Z7108 u28 28) u92 92),Z3388,Z3388⟩⟩,⟨⟨Z869,Z4871,Z869,Z869⟩,⟨(R u102 Z1739 102),Z5561,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6204,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3619,Z7572,Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3641,(R (R (R Z7590 u28 28) u92 92) u99 99),(R u1 Z5 1)⟩,⟨Z883,Z4877,Z883,Z883⟩,⟨(R Z1762 u106 106),Z5568,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2611,Z6224,Z2611,Z2611⟩⟩,⟨⟨(R u84 Z183 84),Z3875,(R (R Z7763 u28 28) u92 92),(R u84 Z183 84)⟩,⟨Z1072,(R Z5274 u106 106),Z1072,Z1072⟩,⟨(R (R u102 Z1975 102) u110 110),(R Z5669 u106 106),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R Z2872 u127 127),(R (R Z6534 u28 28) u92 92),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨Z387,(R (R Z4467 u63 63) u127 127),Z387,Z387⟩,⟨(R u84 Z1226 84),(R Z5378 u106 106),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2189,Z5802,Z2189,Z2189⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R Z6841 u28 28) u92 92) u99 99),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z581,Z4780,Z581,Z581⟩,⟨(R u126 (R u78 Z1536 78) 126),Z5474,(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨Z2339,Z5968,Z2339,Z2339⟩,⟨Z3417,(R (R Z7131 u28 28) u92 92),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3694,(R (R Z7644 u28 28) u92 92),(R u65 Z24 65)⟩,⟨(R u84 Z906 84),(R (R Z4897 u63 63) u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1823,(R Z5588 u106 106),Z1823,Z1823⟩,⟨(R u116 (R u84 Z2702 84) 116),Z6352,(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩⟩,⟨⟨(R (R Z271 u14 14) u38 38),Z4191,(R Z7800 u99 99),(R (R Z271 u14 14) u38 38)⟩,⟨Z1124,Z5292,Z1124,Z1124⟩,⟨(R u71 Z2018 71),Z5694,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u116 Z2916 116),Z6580,(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨Z443,(R Z4580 u106 106),Z443,Z443⟩,⟨(R u121 Z1277 121),Z5401,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2239 u99 99),Z5824,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R u126 Z3206 126),(R Z6865 u99 99),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z651 u79 79),Z4810,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R Z1579 u63 63),Z5490,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2438,Z6008,Z2438,Z2438⟩,⟨Z3489,Z7242,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3782,(R (R Z7693 u28 28) u92 92),(R u1 Z40 1)⟩,⟨(R u84 Z948 84),Z5213,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u116 Z1864 116),Z5618,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z2746,(R (R Z6412 u28 28) u92 92),Z2746,Z2746⟩⟩,⟨⟨(R u7 Z309 7),Z4283,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1158 71),Z5319,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u102 Z2067 102),(R Z5762 u106 106),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u121 Z2952 121),(R Z6652 u99 99),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u78 Z483 78),Z4630,(R u78 Z483 78),(R u78 Z483 78)⟩,⟨(R Z1340 u92 92),Z5426,(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨Z2255,Z5840,Z2255,Z2255⟩,⟨Z3323,Z6973,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z723 7),Z4831,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u80 Z1635 80),Z5513,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u80 Z2498 80),Z6068,(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3530,(R (R Z7353 u28 28) u92 92),Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z87,Z3830,(R (R Z7743 u28 28) u92 92),Z87⟩,⟨Z1038,(R (R Z5234 u63 63) u127 127),Z1038,Z1038⟩,⟨Z1911,Z5636,Z1911,Z1911⟩,⟨(R u126 Z2813 126),Z6472,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z334,(R Z4383 u106 106),Z334,Z334⟩,⟨(R Z1204 u20 20),Z5345,(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R u57 Z2102 57),(R Z5779 u106 106),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3018,Z6742,Z3018,Z3018⟩⟩,⟨⟨(R Z544 u79 79),Z4712,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1447,Z5448,Z1447,Z1447⟩,⟨Z2285,(R (R Z5859 u63 63) u127 127),Z2285,Z2285⟩,⟨Z3359,Z7008,Z3359,Z3359⟩⟩,⟨⟨(R u1 Z825 1),(R Z4860 u106 106),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1704 65),(R Z5547 u106 106),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2544 121),Z6148,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3591,Z7518,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3647,(R (R Z7594 u28 28) u92 92),(R u1 Z12 1)⟩,⟨(R Z887 u20 20),Z4883,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1777,Z5572,Z1777,Z1777⟩,⟨(R Z2635 u52 52),Z6248,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3939,Z7771,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1076,Z5278,Z1076,Z1076⟩,⟨(R u7 Z1984 7),Z5675,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2876 u127 127),(R (R (R Z6544 u28 28) u92 92) u99 99),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4511 u63 63) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1239 57),Z5383,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2204,Z5807,Z2204,Z2204⟩,⟨(R u116 Z3114 116),(R (R Z6845 u28 28) u92 92),(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R u80 Z590 80),Z4787,(R u80 Z590 80),(R u80 Z590 80)⟩,⟨(R u126 Z1544 126),Z5478,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2346 u110 110),Z5980,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3427,(R (R Z7136 u28 28) u92 92),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3708,(R (R Z7648 u28 28) u92 92),(R u65 Z28 65)⟩,⟨Z910,(R (R Z4902 u63 63) u127 127),Z910,Z910⟩,⟨Z1831,Z5595,Z1831,Z1831⟩,⟨(R u116 (R u84 Z2708 84) 116),(R (R Z6364 u28 28) u92 92),(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨(R u102 (R u78 Z288 78) 102),Z4223,(R Z7823 u99 99),(R u102 (R u78 Z288 78) 102)⟩,⟨Z1128,(R (R Z5297 u63 63) u127 127),Z1128,Z1128⟩,⟨Z2030,(R (R Z5701 u63 63) u127 127),Z2030,Z2030⟩,⟨(R u116 Z2922 116),Z6600,(R u116 Z2922 116),(R u116 Z2922 116)⟩⟩,⟨⟨Z456,(R (R (R Z4587 u63 63) u106 106) u127 127),Z456,Z456⟩,⟨Z1288,(R (R Z5407 u63 63) u127 127),Z1288,Z1288⟩,⟨Z2243,Z5828,Z2243,Z2243⟩,⟨(R u126 Z3302 126),Z6875,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4816 u106 106),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1590,Z5494,Z1590,Z1590⟩,⟨(R (R Z2452 u79 79) u127 127),Z6016,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3500,(R (R Z7251 u28 28) u92 92),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3789,Z7723,(R u1 Z44 1)⟩,⟨(R u84 Z997 84),Z5217,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1888,Z5622,Z1888,Z1888⟩,⟨Z2764,Z6426,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z316 7),(R Z4329 u106 106),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1167 71),(R (R Z5326 u63 63) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u102 Z2071 102),(R (R (R Z5767 u63 63) u106 106) u127 127),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u121 Z2956 121),Z6672,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z500,(R (R Z4646 u63 63) u127 127),Z500,Z500⟩,⟨(R Z1363 u28 28),Z5431,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2259,Z5847,Z2259,Z2259⟩,⟨Z3327,Z6983,Z3327,Z3327⟩⟩,⟨⟨(R u80 (R u78 Z797 78) 80),Z4835,(R u80 (R u78 Z797 78) 80),(R u80 (R u78 Z797 78) 80)⟩,⟨(R u80 Z1646 80),Z5517,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2507,Z6084,Z2507,Z2507⟩,⟨Z3546,(R (R Z7358 u28 28) u92 92),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3837,(R (R (R Z7748 u28 28) u92 92) u99 99),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1049,(R (R Z5246 u63 63) u127 127),Z1049,Z1049⟩,⟨(R u102 Z1953 102),Z5640,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2825,Z6492,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z340 7),Z4399,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1208 u20 20),(R Z5353 u106 106),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u121 Z2125 121),(R Z5783 u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3032 57),(R (R Z6769 u28 28) u92 92),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z550,(R (R Z4730 u63 63) u127 127),Z550,Z550⟩,⟨(R (R Z1470 u30 30) u61 61),Z5452,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2291 u106 106),Z5863,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3376,(R Z7019 u99 99),Z3376,Z3376⟩⟩,⟨⟨(R u65 Z845 65),(R Z4864 u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1715,Z5551,Z1715,Z1715⟩,⟨(R u121 Z2551 121),Z6180,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3608,(R (R Z7525 u28 28) u92 92),Z3608,Z3608⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3663,(R Z7614 u99 99),(R u1 Z16 1)⟩,⟨Z895,(R (R Z4888 u63 63) u127 127),Z895,Z895⟩,⟨Z1788,(R (R Z5576 u63 63) u127 127),Z1788,Z1788⟩,⟨(R u116 Z2646 116),Z6260,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4010 u106 106),(R Z7778 u99 99),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1088,Z5283,Z1088,Z1088⟩,⟨(R u7 Z1992 7),Z5680,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z6552 u28 28) u92 92),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4560 u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1248 57),(R (R Z5389 u63 63) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2212,Z5814,Z2212,Z2212⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6851,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R Z620 u14 14),Z4794,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1554,Z5482,Z1554,Z1554⟩,⟨Z2401,(R (R Z5990 u28 28) u92 92),Z2401,Z2401⟩,⟨Z3437,Z7167,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3729,Z7656,(R u65 Z32 65)⟩,⟨Z935,(R Z5198 u106 106),Z935,Z935⟩,⟨(R u116 Z1856 116),(R Z5609 u106 106),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u116 (R u84 Z2712 84) 116),Z6380,(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩⟩,⟨⟨(R u102 Z292 102),Z4244,Z7837,(R u102 Z292 102)⟩,⟨(R u7 Z1137 7),(R (R Z5302 u63 63) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2052 u38 38),(R Z5753 u106 106),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u57 Z2939 57),Z6614,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z465 u14 14),Z4602,(R Z465 u14 14),(R Z465 u14 14)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5415,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2247,Z5832,Z2247,Z2247⟩,⟨(R u126 Z3306 126),(R Z6925 u99 99),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u80 (R u78 Z690 78) 80),Z4821,(R u80 (R u78 Z690 78) 80),(R u80 (R u78 Z690 78) 80)⟩,⟨(R (R Z1604 u79 79) u127 127),Z5500,(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨Z2459,Z6036,Z2459,Z2459⟩,⟨Z3506,(R Z7258 u99 99),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3806,(R (R (R Z7734 u28 28) u92 92) u99 99),(R u65 Z64 65)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z5223,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1897,Z5626,Z1897,Z1897⟩,⟨Z2770,Z6440,Z2770,Z2770⟩⟩,⟨⟨(R u71 Z321 71),Z4334,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1174 71),Z5332,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2083,(R Z5771 u106 106),Z2083,Z2083⟩,⟨(R u121 Z2960 121),Z6688,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z517,Z4664,Z517,Z517⟩,⟨Z1384,Z5437,Z1384,Z1384⟩,⟨Z2264,(R (R Z5851 u63 63) u127 127),Z2264,Z2264⟩,⟨Z3337,(R (R Z6992 u28 28) u92 92),Z3337,Z3337⟩⟩,⟨⟨(R u80 Z803 80),Z4840,(R u80 Z803 80),(R u80 Z803 80)⟩,⟨(R u1 Z1663 1),Z5527,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2518 57),Z6104,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3564,(R (R Z7491 u28 28) u92 92),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3859,(R (R (R Z7753 u28 28) u92 92) u99 99),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1054,Z5254,Z1054,Z1054⟩,⟨(R u102 Z1960 102),(R (R Z5646 u63 63) u127 127),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2837,(R Z6506 u99 99),Z2837,Z2837⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z4419 u63 63) u127 127),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u84 Z1215 84),Z5360,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u46 Z2141 46),(R (R (R Z5787 u63 63) u106 106) u127 127),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u121 Z3047 121),(R (R Z6808 u28 28) u92 92),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z570 u28 28),Z4769,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1490,(R Z5466 u106 106),Z1490,Z1490⟩,⟨Z2295,(R (R Z5868 u63 63) u127 127),Z2295,Z2295⟩,⟨Z3384,(R (R Z7085 u28 28) u92 92),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z856 65),Z4868,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1734 u38 38),(R (R Z5558 u63 63) u127 127),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z6194 u28 28) u92 92),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3615,Z7538,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3670,Z7634,(R u65 Z20 65)⟩,⟨(R u84 Z902 84),(R (R Z4893 u63 63) u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1818,Z5581,Z1818,Z1818⟩,⟨(R u116 Z2698 116),Z6276,(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨Z247,Z4039,Z7791,Z247⟩,⟨Z1103,Z5288,Z1103,Z1103⟩,⟨(R u7 Z1997 7),Z5689,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u116 Z2910 116),(R (R Z6560 u28 28) u92 92),(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4570 u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1270 121),(R (R Z5396 u63 63) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2225,Z5819,Z2225,Z2225⟩,⟨(R u126 Z3200 126),Z6859,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u78 Z631 78),Z4804,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1564,Z5486,Z1564,Z1564⟩,⟨(R Z2427 u63 63),Z5998,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3446,(R (R Z7217 u28 28) u92 92),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3775,(R (R Z7689 u28 28) u92 92),(R u1 Z36 1)⟩,⟨(R Z942 u20 20),(R (R Z5207 u63 63) u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u116 Z1860 116),(R Z5613 u106 106),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6400,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z304 7),Z4254,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1145 7),(R (R Z5311 u63 63) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u102 Z2057 102),(R Z5757 u106 106),(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6636 u99 99),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u78 Z472 78),(R (R Z4618 u63 63) u127 127),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R Z1336 u92 92),Z5422,(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨Z2251,(R (R Z5836 u63 63) u127 127),Z2251,Z2251⟩,⟨Z3319,Z6955,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z716 7),Z4826,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R Z5507 u63 63) u127 127),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2488,Z6056,Z2488,Z2488⟩,⟨Z3522,Z7283,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3826,(R (R Z7738 u28 28) u92 92),(R u65 Z68 65)⟩,⟨(R (R u84 Z1017 84) u92 92),Z5230,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u102 Z1902 102),Z5632,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u126 (R u102 Z2806 102) 126),(R (R Z6456 u28 28) u92 92),(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨(R u71 Z328 71),Z4358,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1191,(R (R Z5339 u63 63) u127 127),Z1191,Z1191⟩,⟨(R u57 Z2095 57),(R Z5775 u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2964 121),(R (R Z6721 u28 28) u92 92),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z535,Z4683,Z535,Z535⟩,⟨(R Z1390 u92 92),(R (R Z5442 u63 63) u127 127),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2275,Z5855,Z2275,Z2275⟩,⟨Z3352,(R (R Z6997 u28 28) u92 92),Z3352,Z3352⟩⟩,⟨⟨(R u1 Z814 1),Z4845,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1692 65),(R Z5543 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2535 121),(R (R Z6130 u28 28) u92 92),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3570,Z7503,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3863,(R (R Z7758 u28 28) u92 92),(R Z164 u20 20)⟩,⟨Z1062,(R Z5269 u106 106),Z1062,Z1062⟩,⟨(R u102 Z1969 102),(R Z5663 u106 106),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2854,Z6516,Z2854,Z2854⟩⟩,⟨⟨(R u71 Z367 71),Z4442,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1222,(R Z5374 u106 106),Z1222,Z1222⟩,⟨(R u46 Z2149 46),(R (R Z5795 u63 63) u127 127),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u121 Z3060 121),(R (R Z6829 u28 28) u92 92),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z574,Z4775,Z574,Z574⟩,⟨Z1498,(R Z5470 u106 106),Z1498,Z1498⟩,⟨(R u46 Z2302 46),Z5954,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3390,(R (R Z7118 u28 28) u92 92),Z3390,Z3390⟩⟩,⟨⟨Z871,Z4872,Z871,Z871⟩,⟨(R u102 Z1744 102),Z5563,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u116 Z2589 116),(R Z6208 u99 99),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3620,(R (R Z7578 u28 28) u92 92),Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3642,(R (R Z7591 u28 28) u92 92),(R u1 Z6 1)⟩,⟨Z884,Z4879,Z884,Z884⟩,⟨Z1768,Z5569,Z1768,Z1768⟩,⟨Z2613,Z6232,Z2613,Z2613⟩⟩,⟨⟨(R u84 Z186 84),Z3881,(R (R Z7765 u28 28) u92 92),(R u84 Z186 84)⟩,⟨Z1073,(R Z5275 u106 106),Z1073,Z1073⟩,⟨(R (R u102 Z1976 102) u110 110),(R Z5670 u106 106),(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R Z2873 u127 127),(R (R Z6536 u28 28) u92 92),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4474 u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1227 84),(R Z5379 u106 106),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2194,Z5803,Z2194,Z2194⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z6842 u28 28) u92 92),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u80 Z583 80),Z4782,(R u80 Z583 80),(R u80 Z583 80)⟩,⟨(R u126 Z1539 126),Z5475,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R Z2342 u110 110),Z5974,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3422,(R (R Z7132 u28 28) u92 92),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3696,(R (R (R Z7645 u28 28) u92 92) u99 99),(R u65 Z25 65)⟩,⟨Z907,Z4898,Z907,Z907⟩,⟨Z1825,Z5589,Z1825,Z1825⟩,⟨(R u116 Z2704 116),Z6356,(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨(R (R Z272 u14 14) u38 38),Z4194,Z7808,(R (R Z272 u14 14) u38 38)⟩,⟨Z1125,Z5294,Z1125,Z1125⟩,⟨(R u71 Z2019 71),Z5696,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u116 Z2917 116),Z6584,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨Z450,(R Z4582 u106 106),Z450,Z450⟩,⟨(R u121 Z1279 121),(R (R Z5402 u63 63) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2240 u99 99),Z5825,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R u126 Z3208 126),(R Z6866 u99 99),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u80 (R u78 Z679 78) 80),Z4811,(R u80 (R u78 Z679 78) 80),(R u80 (R u78 Z679 78) 80)⟩,⟨Z1580,Z5491,Z1580,Z1580⟩,⟨(R Z2449 u79 79),Z6010,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3491,(R (R Z7248 u28 28) u92 92),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3783,(R (R Z7696 u28 28) u92 92),(R u1 Z41 1)⟩,⟨(R u84 Z952 84),Z5214,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1866 u99 99),Z5619,(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨Z2749,Z6416,Z2749,Z2749⟩⟩,⟨⟨(R u7 Z311 7),Z4306,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R u71 Z1161 71),Z5320,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u102 Z2068 102),(R Z5764 u106 106),(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R u121 Z2953 121),Z6656,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z490 u106 106),Z4631,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1341,Z5427,Z1341,Z1341⟩,⟨Z2256,(R (R Z5842 u63 63) u127 127),Z2256,Z2256⟩,⟨Z3324,Z6974,Z3324,Z3324⟩⟩,⟨⟨(R u7 Z725 7),Z4832,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u80 Z1640 80),Z5514,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u80 Z2499 80),(R Z6074 u99 99),(R u80 Z2499 80),(R u80 Z2499 80)⟩,⟨Z3531,(R (R (R Z7355 u28 28) u92 92) u99 99),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z88,Z3832,(R (R Z7744 u28 28) u92 92),Z88⟩,⟨Z1044,(R Z5237 u106 106),Z1044,Z1044⟩,⟨Z1914,(R (R Z5637 u63 63) u127 127),Z1914,Z1914⟩,⟨(R u126 (R u102 Z2815 102) 126),Z6476,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4384 u106 106),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1205 u20 20),Z5349,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2105,(R Z5780 u106 106),Z2105,Z2105⟩,⟨(R u57 Z3020 57),(R (R Z6754 u28 28) u92 92),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z545 u79 79),Z4716,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1461,Z5449,Z1461,Z1461⟩,⟨Z2287,Z5860,Z2287,Z2287⟩,⟨Z3372,Z7010,Z3372,Z3372⟩⟩,⟨⟨(R u1 Z827 1),(R Z4861 u106 106),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1706 u99 99),(R Z5548 u106 106),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u121 Z2547 121),Z6152,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3593,(R (R Z7522 u28 28) u92 92),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3649,(R (R Z7596 u28 28) u92 92),(R u1 Z13 1)⟩,⟨(R u84 Z891 84),Z4884,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1779,Z5573,Z1779,Z1779⟩,⟨(R Z2637 u52 52),Z6252,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3983,Z7772,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1077,Z5279,Z1077,Z1077⟩,⟨(R u7 Z1986 7),Z5676,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2877 u127 127),(R (R Z6546 u28 28) u92 92),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4554 u106 106),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u57 Z1242 57),Z5384,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2206,Z5809,Z2206,Z2206⟩,⟨(R Z3120 u92 92),(R (R Z6847 u28 28) u92 92),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R Z596 u92 92),(R Z4789 u106 106),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u126 (R u78 Z1545 78) 126),Z5479,(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z5984,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3428,Z7139,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3713,(R (R Z7649 u28 28) u92 92),(R u65 Z29 65)⟩,⟨Z915,(R (R Z4903 u63 63) u127 127),Z915,Z915⟩,⟨Z1833,Z5596,Z1833,Z1833⟩,⟨(R u116 Z2709 116),Z6368,(R u116 Z2709 116),(R u116 Z2709 116)⟩⟩,⟨⟨(R u102 Z289 102),Z4236,(R Z7824 u99 99),(R u102 Z289 102)⟩,⟨Z1129,Z5299,Z1129,Z1129⟩,⟨Z2036,(R (R Z5704 u63 63) u127 127),Z2036,Z2036⟩,⟨(R u116 Z2923 116),(R Z6602 u99 99),(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨Z460,Z4590,Z460,Z460⟩,⟨Z1296,Z5410,Z1296,Z1296⟩,⟨Z2244,Z5829,Z2244,Z2244⟩,⟨(R u126 Z3303 126),Z6878,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u78 Z684 78),Z4817,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R Z1600 u79 79),Z5495,(R Z1600 u79 79),(R Z1600 u79 79)⟩,⟨(R (R Z2453 u79 79) u127 127),Z6018,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3501,(R (R Z7252 u28 28) u92 92),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3801,Z7727,(R u1 Z45 1)⟩,⟨(R u84 Z999 84),Z5218,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1893 u38 38),Z5623,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2766,Z6428,Z2766,Z2766⟩⟩,⟨⟨(R u7 Z317 7),(R Z4330 u106 106),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1169 71),Z5327,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u102 Z2072 102),(R Z5768 u106 106),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u121 Z2957 121),Z6674,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z503,(R (R Z4647 u63 63) u127 127),Z503,Z503⟩,⟨(R Z1364 u28 28),(R Z5433 u106 106),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2260,Z5848,Z2260,Z2260⟩,⟨Z3328,(R Z6985 u99 99),Z3328,Z3328⟩⟩,⟨⟨(R u80 (R u78 Z798 78) 80),Z4836,(R u80 (R u78 Z798 78) 80),(R u80 (R u78 Z798 78) 80)⟩,⟨(R u80 Z1652 80),Z5518,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u57 Z2509 57),Z6086,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3547,(R (R Z7359 u28 28) u92 92),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3841,(R (R (R Z7749 u28 28) u92 92) u99 99),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1050,(R Z5248 u106 106),Z1050,Z1050⟩,⟨(R u102 Z1954 102),Z5641,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2826,(R (R Z6494 u28 28) u92 92),Z2826,Z2826⟩⟩,⟨⟨(R u7 Z341 7),Z4412,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1209 84),Z5355,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u121 Z2126 121),(R Z5784 u106 106),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3033 57),Z6775,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z555,(R (R Z4731 u63 63) u127 127),Z555,Z555⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5453 u63 63) u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2292 u106 106),(R (R Z5865 u63 63) u127 127),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3378,Z7031,Z3378,Z3378⟩⟩,⟨⟨(R u65 Z847 65),(R Z4865 u106 106),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1720,Z5554,Z1720,Z1720⟩,⟨Z2556,Z6184,Z2556,Z2556⟩,⟨Z3609,(R (R Z7526 u28 28) u92 92),Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3665,(R Z7617 u99 99),(R u1 Z17 1)⟩,⟨Z897,Z4889,Z897,Z897⟩,⟨Z1789,Z5577,Z1789,Z1789⟩,⟨(R Z2665 u99 99),Z6264,(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4014,(R Z7779 u99 99),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5284 u63 63) u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1993 7),Z5681,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z6554 u28 28) u92 92),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4564 u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1254 57),Z5390,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2213,(R (R Z5815 u63 63) u127 127),Z2213,Z2213⟩,⟨(R u126 Z3195 126),Z6852,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z621 u14 14),Z4796,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1555,Z5483,Z1555,Z1555⟩,⟨Z2402,(R (R Z5992 u28 28) u92 92),Z2402,Z2402⟩,⟨Z3441,(R (R Z7178 u28 28) u92 92),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3754,Z7659,(R u65 Z33 65)⟩,⟨(R Z938 u20 20),Z5199,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1857,(R Z5610 u106 106),Z1857,Z1857⟩,⟨(R u116 Z2713 116),Z6384,(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨(R u102 (R u78 Z293 78) 102),Z4248,Z7843,(R u102 (R u78 Z293 78) 102)⟩,⟨(R u7 Z1139 7),(R (R Z5306 u63 63) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2053 u38 38),(R Z5754 u106 106),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u57 Z2941 57),Z6616,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z466 u14 14),Z4603,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5416 u63 63) u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2248,Z5833,Z2248,Z2248⟩,⟨(R Z3315 u127 127),(R (R Z6949 u28 28) u92 92),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u80 (R u78 Z692 78) 80),Z4822,(R u80 (R u78 Z692 78) 80),(R u80 (R u78 Z692 78) 80)⟩,⟨(R (R Z1605 u79 79) u127 127),(R (R Z5502 u63 63) u127 127),(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨(R u46 Z2465 46),Z6040,(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3517,Z7259,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3818,(R (R Z7735 u28 28) u92 92),(R u65 Z65 65)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z5225 u106 106),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u102 Z1898 102),Z5629,(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨Z2771,Z6448,Z2771,Z2771⟩⟩,⟨⟨(R u71 Z322 71),Z4342,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1175 71),Z5333,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2086 57),(R Z5772 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2961 121),Z6692,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z519,Z4666,Z519,Z519⟩,⟨Z1386,Z5438,Z1386,Z1386⟩,⟨Z2266,(R (R Z5852 u63 63) u127 127),Z2266,Z2266⟩,⟨Z3339,(R (R (R Z6994 u28 28) u92 92) u99 99),Z3339,Z3339⟩⟩,⟨⟨(R u80 Z804 80),Z4841,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u1 Z1666 1),Z5529,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2521 57),Z6120,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3566,Z7495,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z141,Z3860,(R (R Z7754 u28 28) u92 92),Z141⟩,⟨Z1056,Z5256,Z1056,Z1056⟩,⟨(R u102 Z1962 102),(R (R Z5649 u63 63) u127 127),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2838,(R Z6508 u99 99),Z2838,Z2838⟩⟩,⟨⟨(R u71 Z363 71),(R Z4432 u106 106),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1219 84),Z5361,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u46 Z2143 46),(R (R (R Z5788 u63 63) u106 106) u127 127),(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R u121 Z3048 121),Z6814,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),Z4770,(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨Z1495,(R Z5467 u106 106),Z1495,Z1495⟩,⟨(R u46 Z2297 46),(R (R Z5870 u63 63) u127 127),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3385,(R (R Z7097 u28 28) u92 92),Z3385,Z3385⟩⟩,⟨⟨Z859,Z4869,Z859,Z859⟩,⟨(R Z1735 u38 38),Z5559,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z6196 u28 28) u92 92),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3616,Z7545,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3689,Z7637,(R u65 Z21 65)⟩,⟨(R u84 Z903 84),Z4894,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1819,(R (R Z5583 u63 63) u127 127),Z1819,Z1819⟩,⟨(R u116 (R u84 Z2699 84) 116),Z6280,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R Z268 u14 14),(R (R Z4046 u63 63) u127 127),Z7793,(R Z268 u14 14)⟩,⟨Z1105,Z5289,Z1105,Z1105⟩,⟨(R u71 Z2007 71),Z5690,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u116 Z2911 116),(R (R Z6566 u28 28) u92 92),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4574 u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1271 121),Z5397,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2236 u99 99),Z5820,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R u126 Z3201 126),Z6862,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u78 Z632 78),Z4806,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1565,(R (R Z5487 u63 63) u127 127),Z1565,Z1565⟩,⟨Z2428,(R Z6002 u99 99),Z2428,Z2428⟩,⟨Z3447,(R (R Z7228 u28 28) u92 92),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3776,(R (R (R Z7690 u28 28) u92 92) u99 99),(R u1 Z37 1)⟩,⟨Z943,Z5208,Z943,Z943⟩,⟨(R u116 Z1861 116),(R Z5614 u106 106),(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6404,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4274 u106 106),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1146 7),(R (R Z5312 u63 63) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u102 Z2058 102),(R Z5758 u106 106),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u121 Z2949 121),(R Z6640 u99 99),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u78 Z477 78),(R (R Z4620 u63 63) u127 127),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R Z1337 u92 92),Z5423,(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2252,(R (R Z5837 u63 63) u127 127),Z2252,Z2252⟩,⟨Z3320,(R (R Z6961 u28 28) u92 92),Z3320,Z3320⟩⟩,⟨⟨(R u7 Z719 7),(R Z4828 u106 106),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R Z5508 u63 63) u127 127),(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨(R u80 Z2489 80),Z6060,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3524,(R (R Z7322 u28 28) u92 92),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3827,(R (R Z7740 u28 28) u92 92),(R u65 Z69 65)⟩,⟨Z1023,Z5231,Z1023,Z1023⟩,⟨(R u102 Z1903 102),Z5633,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u126 Z2807 126),Z6460,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z329 71),Z4359,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1197,(R Z5342 u106 106),Z1197,Z1197⟩,⟨(R u57 Z2097 57),(R Z5776 u106 106),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6725,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z540 u79 79),(R (R Z4691 u63 63) u127 127),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R Z1391 u92 92),(R Z5444 u106 106),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2276,(R (R Z5856 u63 63) u127 127),Z2276,Z2276⟩,⟨Z3353,(R (R Z7000 u28 28) u92 92),Z3353,Z3353⟩⟩,⟨⟨(R u1 Z817 1),Z4847,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1694 65),(R Z5544 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2538 121),(R (R Z6132 u28 28) u92 92),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3572,Z7508,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3864,(R (R Z7759 u28 28) u92 92),(R Z165 u20 20)⟩,⟨Z1064,(R Z5270 u106 106),Z1064,Z1064⟩,⟨(R (R u102 Z1971 102) u110 110),(R Z5664 u106 106),(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨Z2855,Z6520,Z2855,Z2855⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4444,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1223,(R Z5375 u106 106),Z1223,Z1223⟩,⟨Z2151,Z5799,Z2151,Z2151⟩,⟨(R Z3069 u127 127),Z6835,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z576,Z4777,Z576,Z576⟩,⟨(R u126 Z1530 126),(R Z5471 u106 106),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u46 Z2304 46),Z5956,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3412,(R (R Z7128 u28 28) u92 92),Z3412,Z3412⟩⟩,⟨⟨Z873,Z4873,Z873,Z873⟩,⟨(R u102 Z1750 102),Z5564,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u116 Z2590 116),Z6212,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3632,Z7582,Z3632,Z3632⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38886 ok38886)
