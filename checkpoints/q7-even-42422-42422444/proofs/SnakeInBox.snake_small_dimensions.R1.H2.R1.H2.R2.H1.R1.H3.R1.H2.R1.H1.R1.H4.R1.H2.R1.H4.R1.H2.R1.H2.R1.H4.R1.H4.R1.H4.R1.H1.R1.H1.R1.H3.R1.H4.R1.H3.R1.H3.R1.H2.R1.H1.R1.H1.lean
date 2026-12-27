import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s34269 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539315) (lf 111061009776666) (lf 90117)) (node (lf 123705863954589) (lf 1117015862219309152) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115557171377) (lf 1080958476085805100) (lf 106115557171377) (lf 106115557171377)) (node (lf 13208400242012121219110) (lf 8486511200076538052698) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 106507) (lf 819740897712504839) (lf 111061815083046) (lf 106507)) (node (lf 12416508069) (lf 100064014286872) (lf 12416508069) (lf 12416508069)) (node (lf 927851487757353094) (lf 1116991671688151092) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1859763) (lf 96766150443016) (lf 1859763) (lf 1859763))) (node (node (lf 1543675923) (lf 864790088797028363) (lf 114362497499206) (lf 1543675923)) (node (lf 1450033) (lf 774704906270769180) (lf 1450033) (lf 1450033)) (node (lf 62127843434569) (lf 9150620988537844842550) (lf 62127843434569) (lf 62127843434569)) (node (lf 3293453) (lf 909831587729326092) (lf 3293453) (lf 3293453))) (node (node (lf 120407060603027) (lf 8456192011) (lf 120407060603027) (lf 120407060603027)) (node (lf 65424633159703) (lf 8855446047466539712540) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332690034775) (lf 9150566950839874437184) (lf 53332690034775) (lf 53332690034775)) (node (lf 3391803) (lf 90170020102166) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1335435) (lf 3473791) (lf 882806692772347936) (lf 1335435)) (node (lf 11208532131) (lf 1117024658043895920) (lf 11208532131) (lf 11208532131)) (node (lf 5033746499) (lf 8855473077860397006892) (lf 5033746499) (lf 5033746499)) (node (lf 16040878283) (lf 1026943868799320160) (lf 16040878283) (lf 16040878283))) (node (node (lf 11611021453) (lf 1008892087498440732) (lf 999900284157935664) (lf 11611021453)) (node (lf 32438747504683) (lf 1035933474257109016) (lf 32438747504683) (lf 32438747504683)) (node (lf 13490512069) (lf 1026919679543509044) (lf 13490512069) (lf 13490512069)) (node (lf 16577781943) (lf 111059801817096) (lf 16577781943) (lf 16577781943))) (node (node (lf 1220629) (lf 1116991671687872519) (lf 1220629) (lf 1220629)) (node (lf 11879686289) (lf 8043600157037493141532) (lf 11879686289) (lf 11879686289)) (node (lf 132505178546321) (lf 1008916274136809530) (lf 132505178546321) (lf 132505178546321)) (node (lf 3490073) (lf 82473304375316) (lf 3490073) (lf 3490073))) (node (node (lf 1946329101) (lf 105561572507659) (lf 1946329101) (lf 1946329101)) (node (lf 9076653869361651925158) (lf 8043591158634331406380) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123160269373598) (lf 1008916274136924232) (lf 123160269373598) (lf 123160269373598)) (node (lf 3211591) (lf 999903580947988502) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4630814725) (lf 98965375057944) (lf 108862389141536) (lf 4630814725)) (node (lf 55528894275589) (lf 1116978477548142616) (lf 55528894275589) (lf 55528894275589)) (node (lf 1459205866317692932) (lf 864790088797077556) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 69826438291503) (lf 76974940848136) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1433739) (lf 810742500255236140) (lf 909835988728627270) (lf 1433739)) (node (lf 1351106279510409228) (lf 136347495612440) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 13893198019) (lf 8265006136212335362102) (lf 13893198019) (lf 13893198019)) (node (lf 210015244632158) (lf 7453160222693544607756) (lf 210015244632158) (lf 210015244632158))) (node (node (lf 30238650343447) (lf 1008906381149601846) (lf 30238650343447) (lf 30238650343447)) (node (lf 3691405331) (lf 85770363158556) (lf 3691405331) (lf 3691405331)) (node (lf 1613973) (lf 1026943867054456890) (lf 1613973) (lf 1613973)) (node (lf 3211559) (lf 7453223277486374420500) (lf 3211559) (lf 3211559))) (node (node (lf 846764701413179532) (lf 119852807929867) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 172627285393434) (lf 819749698637578284) (lf 172627285393434) (lf 172627285393434)) (node (lf 141302345375905) (lf 1008916276150272072) (lf 141302345375905) (lf 141302345375905)) (node (lf 3490135) (lf 6272613645666841002010) (lf 3490135) (lf 3490135)))) (node (node (node (lf 581639) (lf 123151744958475) (lf 12349374500) (lf 581639)) (node (lf 125905692565637) (lf 98961818288152) (lf 125905692565637) (lf 125905692565637)) (node (lf 15369543813) (lf 8855301945472603127860) (lf 15369543813) (lf 15369543813)) (node (lf 141303419117745) (lf 828747002958528520) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 5435957257) (lf 1008900883859898412) (lf 936859785918808138) (lf 5435957257)) (node (lf 3288719403) (lf 1117019159478976536) (lf 3288719403) (lf 3288719403)) (node (lf 5302214727) (lf 1035927976699150390) (lf 5302214727) (lf 5302214727)) (node (lf 3293443) (lf 828752500785184780) (lf 3293443) (lf 3293443))) (node (node (lf 18143619751945) (lf 5771837451) (lf 18143619751945) (lf 18143619751945)) (node (lf 101716973740197) (lf 9150485866255372320796) (lf 101716973740197) (lf 101716973740197)) (node (lf 6376087579) (lf 8412616123096857378880) (lf 6376087579) (lf 6376087579)) (node (lf 3211569) (lf 8191246162823429537812) (lf 3211569) (lf 3211569))) (node (node (lf 14966579351) (lf 1026940571136852058) (lf 14966579351) (lf 14966579351)) (node (lf 105565935485086) (lf 8486367059599694495788) (lf 105565935485086) (lf 105565935485086)) (node (lf 1876069) (lf 1026943867054456918) (lf 1876069) (lf 1876069)) (node (lf 3539301) (lf 93468823470106) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 286739) (lf 3424633) (lf 8781650062872800903194) (lf 286739)) (node (lf 123708011454621) (lf 1035953265466703883) (lf 123708011454621) (lf 123708011454621)) (node (lf 141300197695665) (lf 8486484153190006341676) (lf 141300197695665) (lf 141300197695665)) (node (lf 131407143526567) (lf 8486529214475047567450) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1155211) (lf 85770967138332) (lf 891813892698193962) (lf 1155211)) (node (lf 12416508041) (lf 119852807700504) (lf 12416508041) (lf 12416508041)) (node (lf 1035941177349128326) (lf 8486484157588052852788) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8523817079) (lf 909828288926007304) (lf 8523817079) (lf 8523817079))) (node (node (lf 5570224147) (lf 900818890849321012) (lf 130856782774366) (lf 5570224147)) (node (lf 35737416605713) (lf 7379508363183486566428) (lf 35737416605713) (lf 35737416605713)) (node (lf 12396644407632502259728) (lf 1116992771602710582) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3260687) (lf 107761535320076) (lf 3260687) (lf 3260687))) (node (node (lf 981870491076804746) (lf 105558888153099) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 101717107957927) (lf 8855464061865049227292) (lf 101717107957927) (lf 101717107957927)) (node (lf 69825498701911) (lf 1008911878103760960) (lf 69825498701911) (lf 69825498701911)) (node (lf 3522875) (lf 7305658333195195957270) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1597603) (lf 109960223064075) (lf 999900283084193824) (lf 1597603)) (node (lf 11476983971) (lf 136347898544139) (lf 11476983971) (lf 11476983971)) (node (lf 13624713411) (lf 1080958477025542188) (lf 13624713411) (lf 13624713411)) (node (lf 15973761226) (lf 1080987064327864416) (lf 15973761226) (lf 15973761226))) (node (node (lf 11611119757) (lf 1035913685262712860) (lf 108863462883376) (lf 11611119757)) (node (lf 11745468587) (lf 981894675969933336) (lf 11745468587) (lf 11745468587)) (node (lf 14027399365) (lf 1080962875072053300) (lf 14027399365) (lf 14027399365)) (node (lf 25233924214) (lf 130851011411976) (lf 25233924214) (lf 25233924214))) (node (node (lf 83417800140907063963435012) (lf 98965107228724) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 132503030833297) (lf 8855256896282189807644) (lf 132503030833297) (lf 132503030833297)) (node (lf 6107619411) (lf 1117002666804314170) (lf 6107619411) (lf 6107619411)) (node (lf 3277083) (lf 828747003763834900) (lf 3277083) (lf 3277083))) (node (node (lf 103914654638235) (lf 109960491614280) (lf 103914654638235) (lf 103914654638235)) (node (lf 9076653868811560468630) (lf 8855247897879028072492) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843297) (lf 1117002666804428872) (lf 1843297) (lf 1843297)) (node (lf 3424585) (lf 7674728322658879438870) (lf 3424585) (lf 3424585)))) (node (node (node (lf 13221568645) (lf 9328607256) (lf 8781559994178788212768) (lf 13221568645)) (node (lf 12148056227) (lf 900814488306286616) (lf 12148056227) (lf 12148056227)) (node (lf 125907571876035) (lf 1008905279020417076) (lf 125907571876035) (lf 125907571876035)) (node (lf 16175194287) (lf 7453151213295266594824) (lf 16175194287) (lf 16175194287))) (node (node (lf 1695879) (lf 94567328596012) (lf 936859785516154954) (lf 1695879)) (node (lf 103915460059301) (lf 1035947767908483096) (lf 103915460059301) (lf 103915460059301)) (node (lf 14027415693) (lf 9150449851752004452406) (lf 14027415693) (lf 14027415693)) (node (lf 17249018049) (lf 6272586616372495335436) (lf 17249018049) (lf 17249018049))) (node (node (lf 84022336846697872777953286) (lf 1080963973643681803) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12148170915) (lf 8265006121918684200988) (lf 12148170915) (lf 12148170915)) (node (lf 65426780905495) (lf 123153758814266) (lf 65426780905495) (lf 65426780905495)) (node (lf 3326247) (lf 96766955749396) (lf 3326247) (lf 3326247))) (node (node (lf 6375612447) (lf 123154631229526) (lf 6375612447) (lf 6375612447)) (node (lf 12953559221) (lf 981879282807029804) (lf 12953559221) (lf 12953559221)) (node (lf 6778806339) (lf 1026930674659786824) (lf 6778806339) (lf 6778806339)) (node (lf 3195229) (lf 7305631313796454940698) (lf 3195229) (lf 3195229)))) (node (node (node (lf 1630343) (lf 126452897726488) (lf 7453376408669798318116) (lf 1630343)) (node (lf 56628540203047) (lf 1035926877187244056) (lf 56628540203047) (lf 56628540203047)) (node (lf 47834058006599) (lf 8043681235024925491252) (lf 47834058006599) (lf 47834058006599)) (node (lf 1153054011731607728) (lf 828750301493461000) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 9731940489) (lf 1035922481624170540) (lf 13960200272) (lf 9731940489)) (node (lf 7449468971) (lf 136347898544152) (lf 7449468971) (lf 7449468971)) (node (lf 7449862223) (lf 8412697182392592056374) (lf 7449862223) (lf 7449862223)) (node (lf 3482023) (lf 828755799320117260) (lf 3482023) (lf 3482023))) (node (node (lf 1261025489527668744) (lf 123154362794042) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 99517816152213) (lf 1026906483659030556) (lf 99517816152213) (lf 99517816152213)) (node (lf 12765570287405265141786) (lf 900825487046672448) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3391797) (lf 111060607123476) (lf 3391797) (lf 3391797))) (node (node (lf 35736342749209) (lf 119855828156506) (lf 35736342749209) (lf 35736342749209)) (node (lf 21475369008) (lf 900814489246040108) (lf 21475369008) (lf 21475369008)) (node (lf 1603336999258325028) (lf 123153758814294) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3539303) (lf 909828290133966874) (lf 3539303) (lf 3539303))))) (node (node (node (node (lf 1106053) (lf 3539321) (lf 8191102054232423186464) (lf 1106053)) (node (lf 1008911880453079196) (lf 1117018059967332363) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 9445602264933595545776) (lf 8412724198492798189612) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 131407143297191) (lf 9150621008329054142554) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1155085) (lf 864776894657298443) (lf 936853187506864170) (lf 1155085)) (node (lf 12416589961) (lf 131948912001048) (lf 12416589961) (lf 12416589961)) (node (lf 44535120453641) (lf 8412724202890844700724) (lf 44535120453641) (lf 44535120453641)) (node (lf 8523800679) (lf 909831587460890632) (lf 8523800679) (lf 8523800679))) (node (node (lf 12013707411) (lf 1008905279020367879) (lf 12013707411) (lf 12013707411)) (node (lf 11215908654132681342992) (lf 8412526031313100505116) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16174948559) (lf 1008911876090232890) (lf 16174948559) (lf 16174948559)) (node (lf 3227925) (lf 8191264172823892541452) (lf 3227925) (lf 3227925))) (node (node (lf 18143888236557) (lf 981890281211904064) (lf 18143888236557) (lf 18143888236557)) (node (lf 101717107859607) (lf 1035913684658733084) (lf 101717107859607) (lf 101717107859607)) (node (lf 69825364451359) (lf 1026926276613275712) (lf 69825364451359) (lf 69825364451359)) (node (lf 3440961) (lf 104465953898518) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1409359877) (lf 9060728843) (lf 12751994912) (lf 1409359877)) (node (lf 15235113123) (lf 85765799510040) (lf 15235113123) (lf 15235113123)) (node (lf 14161600707) (lf 819754093999734836) (lf 14161600707) (lf 14161600707)) (node (lf 130857051963562) (lf 9150666049822886068324) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 647199) (lf 1080949679992307723) (lf 114361961480272) (lf 647199)) (node (lf 1417261) (lf 1080973869248479256) (lf 1417261) (lf 1417261)) (node (lf 936859236700815496) (lf 981884780365168694) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16712130745) (lf 828743704692031500) (lf 16712130745) (lf 16712130745))) (node (node (lf 12147925139) (lf 100064886734902) (lf 12147925139) (lf 12147925139)) (node (lf 8855301943827497320592) (lf 900805692213379100) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 12470404365078690807826) (lf 126450683002938) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 3178785) (lf 6051252713483388846100) (lf 3178785) (lf 3178785))) (node (node (lf 88521223348365) (lf 1026930675263766600) (lf 88521223348365) (lf 88521223348365)) (node (lf 136902151184567) (lf 7084369473998944649260) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510223393) (lf 8486484168583169130568) (lf 6510223393) (lf 6510223393)) (node (lf 3195211) (lf 7674737329858134196246) (lf 3195211) (lf 3195211)))) (node (node (node (lf 11074183301) (lf 109960223064088) (lf 7305658340891777351716) (lf 11074183301)) (node (lf 12148121765) (lf 1026915279751708696) (lf 12148121765) (lf 12148121765)) (node (lf 1646789) (lf 1116991671687921716) (lf 1646789) (lf 1646789)) (node (lf 1974385) (lf 6124994647185017716744) (lf 1974385) (lf 1974385))) (node (node (lf 7600842271574581133446) (lf 94567060389932) (lf 14899675230) (lf 7600842271574581133446)) (node (lf 97318390243469) (lf 1026943867054456856) (lf 97318390243469) (lf 97318390243469)) (node (lf 114362766885004) (lf 8265042165009354391606) (lf 114362766885004) (lf 114362766885004)) (node (lf 1157561459784024256) (lf 7453178237092054122508) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 819742003734659206) (lf 1116992772475125814) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 819754100241744018) (lf 9150449837458353291292) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 12618104422856248573974) (lf 125352782102586) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3260715) (lf 936849887495585812) (lf 3260715) (lf 3260715))) (node (node (lf 10805829787) (lf 126453166162006) (lf 10805829787) (lf 10805829787)) (node (lf 12685058205) (lf 1080958476085575724) (lf 12685058205) (lf 12685058205)) (node (lf 1876195) (lf 1080973870188331080) (lf 1876195) (lf 1876195)) (node (lf 3277151) (lf 6493992588950267789338) (lf 3277151) (lf 3277151)))) (node (node (node (lf 9740205138888510980100) (lf 136348502523928) (lf 7305676356389798494246) (lf 9740205138888510980100)) (node (lf 88859811120685952352403462) (lf 864791188308672536) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 56630151012419) (lf 8855337974269622157364) (lf 56630151012419) (lf 56630151012419)) (node (lf 811091) (lf 7674566185375712411656) (lf 811091) (lf 811091))) (node (node (lf 10805715081) (lf 1116987273641295883) (lf 8191246189211708604484) (lf 10805715081)) (node (lf 12819243183) (lf 7084324429206577840156) (lf 12819243183) (lf 12819243183)) (node (lf 16040730831) (lf 8412724203990356328502) (lf 16040730831) (lf 16040730831)) (node (lf 3178761) (lf 93467883945996) (lf 3178761) (lf 3178761))) (node (node (lf 50031738724379) (lf 125351036928011) (lf 50031738724379) (lf 50031738724379)) (node (lf 103915996881045) (lf 85770363387932) (lf 103915996881045) (lf 103915996881045)) (node (lf 122060489244826) (lf 1035933474257289280) (lf 122060489244826) (lf 122060489244826)) (node (lf 3522869) (lf 7305604289999667413014) (lf 3522869) (lf 3522869))) (node (node (lf 53330676293661) (lf 1026943867054456843) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115691421873) (lf 8486403088396713525292) (lf 106115691421873) (lf 106115691421873)) (node (lf 15369781444) (lf 125352782102614) (lf 15369781444) (lf 15369781444)) (node (lf 3408241) (lf 909831588668850202) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 1597573) (lf 3359103) (lf 8781415878990712094752) (lf 1597573)) (node (lf 2885984291) (lf 1117019159478976523) (lf 2885984291) (lf 2885984291)) (node (lf 1597507) (lf 1008900882987483180) (lf 1597507) (lf 1597507)) (node (lf 1071983720075411622) (lf 1117012562812010586) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 9887652997286160605194) (lf 85771235803164) (lf 8781541985277836836906) (lf 9887652997286160605194)) (node (lf 101166211170440) (lf 105558888153112) (lf 101166211170440) (lf 101166211170440)) (node (lf 1477220814650114056) (lf 1008905281033994292) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 7986798647) (lf 8191246156226359771144) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161207443) (lf 1026919677798285323) (lf 14161207443) (lf 14161207443)) (node (lf 132503030849709) (lf 810733703289798684) (lf 132503030849709) (lf 132503030849709)) (node (lf 14027399313) (lf 1116998268757737530) (lf 14027399313) (lf 14027399313)) (node (lf 3227927) (lf 828744804740546580) (lf 3227927) (lf 3227927))) (node (node (lf 1946378253) (lf 1116998269764829248) (lf 1946378253) (lf 1946378253)) (node (lf 105015642742935) (lf 6715425585324827770924) (lf 105015642742935) (lf 105015642742935)) (node (lf 123710025195727) (lf 9150666030031676768320) (lf 123710025195727) (lf 123710025195727)) (node (lf 3178821) (lf 936849887629803542) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2483134469) (lf 94567060045848) (lf 107762877497376) (lf 2483134469)) (node (lf 55528894275619) (lf 981870486713761816) (lf 55528894275619) (lf 55528894275619)) (node (lf 8338874188302428700867) (lf 8486322028001467220020) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 62129856897071) (lf 1080990362862747750) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1302673) (lf 1116978478823964700) (lf 909834889216999492) (lf 1302673)) (node (lf 26941055082509) (lf 123151745466392) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695947) (lf 1116992771199549494) (lf 1695947) (lf 1695947)) (node (lf 2097340) (lf 5682272791614206427148) (lf 2097340) (lf 2097340))) (node (node (lf 12147925125) (lf 100064618528822) (lf 12147925125) (lf 12147925125)) (node (lf 3557187619) (lf 1026906483658801180) (lf 3557187619) (lf 3557187619)) (node (lf 14698569923) (lf 1026940568519524410) (lf 14698569923) (lf 14698569923)) (node (lf 3195173) (lf 7453205263087864905748) (lf 3195173) (lf 3195173))) (node (node (lf 720662262378037388) (lf 1117002667811340360) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 16711688377) (lf 8412535047308448284716) (lf 16711688377) (lf 16711688377)) (node (lf 141302345490641) (lf 8412724213885960978504) (lf 141302345490641) (lf 141302345490641)) (node (lf 3227987) (lf 111060741341206) (lf 3227987) (lf 3227987)))) (node (node (node (lf 1105927) (lf 9328836632) (lf 828759099465662500) (lf 1105927)) (node (lf 15369412773) (lf 94566456066072) (lf 15369412773) (lf 15369412773)) (node (lf 13490495621) (lf 8043645206227906461748) (lf 13490495621) (lf 13490495621)) (node (lf 1657386792661942320) (lf 7453160220494521352200) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 3288473613) (lf 981879286095626284) (lf 13154893892) (lf 3288473613)) (node (lf 792728653582860428) (lf 1035953265466703896) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1695823) (lf 9150485880549023481910) (lf 1695823) (lf 1695823)) (node (lf 3219847) (lf 828750301761896460) (lf 3219847) (lf 3219847))) (node (node (lf 819742003734659206) (lf 109960223064122) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 169328347856916) (lf 8265042150715703230492) (lf 169328347856916) (lf 169328347856916)) (node (lf 16711950537) (lf 136347898544186) (lf 16711950537) (lf 16711950537)) (node (lf 3440941) (lf 909831588266197012) (lf 3440941) (lf 3440941))) (node (node (lf 10671579287) (lf 9060728918) (lf 10671579287) (lf 10671579287)) (node (lf 106115691372703) (lf 864785692227010604) (lf 106115691372703) (lf 106115691372703)) (node (lf 15504007363) (lf 1035947767908483158) (lf 15504007363) (lf 15504007363)) (node (lf 3391845) (lf 7305658335394219212826) (lf 3391845) (lf 3391845)))) (node (node (node (lf 13490004101) (lf 774704900767711243) (lf 12752044070) (lf 13490004101)) (node (lf 15503581351) (lf 1008906378532012056) (lf 15503581351) (lf 15503581351)) (node (lf 98531217785703672605851654) (lf 1008905279020646452) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2023651) (lf 90169080578056) (lf 2023651) (lf 2023651))) (node (node (lf 14027071633) (lf 94567329153068) (lf 122058944790596) (lf 14027071633)) (node (lf 16040452267) (lf 8412490002516081475612) (lf 16040452267) (lf 16040452267)) (node (lf 14966972615) (lf 8855464076158700388406) (lf 14966972615) (lf 14966972615)) (node (lf 3293449) (lf 909828289194442764) (lf 3293449) (lf 3293449))) (node (node (lf 85232590831888008332066826) (lf 136348502523962) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 846776247694688404) (lf 9150566931048665137180) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 745501) (lf 8265123235300205346880) (lf 745501) (lf 745501)) (node (lf 3473719) (lf 7453205264187376533526) (lf 3473719) (lf 3473719))) (node (node (lf 87045020344130017658339344) (lf 1080987063388209163) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 141300197744825) (lf 981879282807259180) (lf 141300197744825) (lf 141300197744825)) (node (lf 1892455) (lf 1117024657037197398) (lf 1892455) (lf 1892455)) (node (lf 3539313) (lf 7453376403172240179226) (lf 3539313) (lf 3539313)))))) (node (node (node (node (node (lf 155653) (lf 3252619) (lf 8781559990880253329434) (lf 155653)) (node (lf 123708011454623) (lf 123154363039840) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115557171361) (lf 1116987273641639980) (lf 106115557171361) (lf 106115557171361)) (node (lf 13208400238163494748198) (lf 8855446081551400173658) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 221195) (lf 819740903148535836) (lf 122056931524646) (lf 221195)) (node (lf 11208532105) (lf 105557411708952) (lf 11208532105) (lf 11208532105)) (node (lf 8486430125394151096454) (lf 98964502921268) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1728691) (lf 104465953783816) (lf 1728691) (lf 1728691))) (node (node (lf 1812111379) (lf 864790093830291508) (lf 122059079008326) (lf 1812111379)) (node (lf 35737416622125) (lf 6715425576528734748700) (lf 35737416622125) (lf 35737416622125)) (node (lf 62128917192783) (lf 1035927978309894198) (lf 62128917192783) (lf 62128917192783)) (node (lf 3162383) (lf 999903580276899852) (lf 3162383) (lf 3162383))) (node (node (lf 120407194820755) (lf 900825487650652224) (lf 120407194820755) (lf 120407194820755)) (node (lf 1396180759362289702) (lf 9150593952646429409308) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 53332690034767) (lf 981890280339488832) (lf 53332690034767) (lf 53332690034767)) (node (lf 3440955) (lf 828753600967917590) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1597579) (lf 3506559) (lf 891813892027105312) (lf 1597579)) (node (lf 11476967587) (lf 131949851967499) (lf 11476967587) (lf 11476967587)) (node (lf 5570617411) (lf 9150620983040286703660) (lf 5570617411) (lf 5570617411)) (node (lf 16040878251) (lf 9150621011627589025888) (lf 16040878251) (lf 16040878251))) (node (node (lf 95118293049477) (lf 1008892084880637963) (lf 12349472816) (lf 95118293049477)) (node (lf 32438613270563) (lf 1080969471201902616) (lf 32438613270563) (lf 32438613270563)) (node (lf 14027399367) (lf 9150620987438333214772) (lf 14027399367) (lf 14027399367)) (node (lf 136356019617974) (lf 8781559980984648679432) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 29138736029715) (lf 1116991672695062580) (lf 29138736029715) (lf 29138736029715)) (node (lf 16174686381) (lf 8264961085922410414108) (lf 16174686381) (lf 16174686381)) (node (lf 132506252353681) (lf 1026930672914726970) (lf 132506252353681) (lf 132506252353681)) (node (lf 3162395) (lf 6051225691885624573972) (lf 3162395) (lf 3162395))) (node (node (lf 10477894764999764770828) (lf 109956934729735) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 9076653869361651925142) (lf 8264952087519248678956) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1008928926708908190) (lf 1026930672914841672) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3227975) (lf 12751912982) (lf 3227975) (lf 3227975)))) (node (node (node (lf 9463472261) (lf 100064618266648) (lf 7674755349754201849888) (lf 9463472261)) (node (lf 10773132750418740527108) (lf 85770362912792) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1459221259681832964) (lf 900818886352912436) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 13503521126143398363182) (lf 828743704423596040) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1695883) (lf 819749693805658123) (lf 936857586492899398) (lf 1695883)) (node (lf 97318390292645) (lf 8456421400) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698537163) (lf 8412580088802280210486) (lf 14698537163) (lf 14698537163)) (node (lf 1720444884563640414) (lf 82472767504396) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 47830836387863) (lf 1008906378532012043) (lf 47830836387863) (lf 47830836387863)) (node (lf 3959840803) (lf 7379562406379015110684) (lf 3959840803) (lf 3959840803)) (node (lf 14094467220) (lf 1035951066443415610) (lf 14094467220) (lf 14094467220)) (node (lf 3227943) (lf 8191102047635353419796) (lf 3227943) (lf 3227943))) (node (node (lf 1302559) (lf 119856096297046) (lf 1302559) (lf 1302559)) (node (lf 172627285327898) (lf 864785690750566444) (lf 172627285327898) (lf 172627285327898)) (node (lf 1153045214564843680) (lf 8486529204579442917448) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3391835) (lf 6493974574551758274586) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1122439) (lf 123154631229464) (lf 909831589339938852) (lf 1122439)) (node (lf 8412526040113556504708) (lf 981883680853491736) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15369543813) (lf 9150449850652492824628) (lf 15369543813) (lf 15369543813)) (node (lf 140753663541456) (lf 7453178234893030866952) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 3288604689) (lf 1026915279751708679) (lf 999910180702109770) (lf 3288604689)) (node (lf 3288719399) (lf 126452293746712) (lf 3288719399) (lf 3288719399)) (node (lf 7449731147) (lf 1116992771199778870) (lf 7449731147) (lf 7449731147)) (node (lf 3318163) (lf 7453223273088327909388) (lf 3318163) (lf 3318163))) (node (node (lf 1261025489527685140) (lf 119852807700491) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 101716973740181) (lf 900805695837372444) (lf 101716973740181) (lf 101716973740181)) (node (lf 6107586587) (lf 8486403099391829803072) (lf 6107586587) (lf 6107586587)) (node (lf 3244337) (lf 108861583835156) (lf 3244337) (lf 3244337))) (node (node (lf 14966841503) (lf 1035947770391609434) (lf 14966841503) (lf 14966841503)) (node (lf 864796144030826654) (lf 8855301941074556616748) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 55531981545509) (lf 1035951066443415638) (lf 55531981545509) (lf 55531981545509)) (node (lf 3359079) (lf 8191147086930162090010) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 548883) (lf 3449251) (lf 7453223284083444187168) (lf 548883)) (node (lf 123708011454609) (lf 1035953267949748324) (lf 123708011454609) (lf 123708011454609)) (node (lf 141300197695649) (lf 8855419034664868462636) (lf 141300197695649) (lf 141300197695649)) (node (lf 127008828350631) (lf 8855464095949909688410) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1269899) (lf 85765799510027) (lf 999900283755282474) (lf 1269899)) (node (lf 12416589989) (lf 123151745237016) (lf 12416589989) (lf 12416589989)) (node (lf 1646665) (lf 8855419039062914973748) (lf 1646665) (lf 1646665)) (node (lf 8121147495) (lf 936849886690279432) (lf 8121147495) (lf 8121147495))) (node (node (lf 5570256915) (lf 98965106901044) (lf 5570256915) (lf 5570256915)) (node (lf 62126769446957) (lf 810733700605444124) (lf 62126769446957) (lf 62126769446957)) (node (lf 12396716473473078771728) (lf 900825483422728250) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 3293455) (lf 7453376395475658784780) (lf 3293455) (lf 3293455))) (node (node (lf 981871590588432522) (lf 105562445103168) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 105015777091751) (lf 9150611967044938924060) (lf 105015777091751) (lf 105015777091751)) (node (lf 69825498701903) (lf 8486529200181396406336) (lf 69825498701903) (lf 69825498701903)) (node (lf 3350935) (lf 7453250300183650320406) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7158066364012550996100) (lf 9060401163) (lf 12349341728) (lf 7158066364012550996100)) (node (lf 12013854883) (lf 774704900767711256) (lf 12013854883) (lf 12013854883)) (node (lf 14161584323) (lf 1116987274044571692) (lf 14161584323) (lf 14161584323)) (node (lf 15973761194) (lf 1117015861346893920) (lf 15973761194) (lf 15973761194))) (node (node (lf 6346382602072256233604) (lf 1035913683047514123) (lf 111062486171696) (lf 6346382602072256233604)) (node (lf 11611234467) (lf 1008916274136809496) (lf 11611234467) (lf 11611234467)) (node (lf 114912455598217) (lf 1116991672091082804) (lf 114912455598217) (lf 114912455598217)) (node (lf 25233924214) (lf 5682263784414951669772) (lf 25233924214) (lf 25233924214))) (node (node (lf 10182728842672787832836) (lf 98964502642699) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12953460881) (lf 9150404801462079504412) (lf 12953460881) (lf 12953460881)) (node (lf 5839151171) (lf 109959619084346) (lf 5839151171) (lf 5839151171)) (node (lf 3293467) (lf 855768601528057876) (lf 3293467) (lf 3293467))) (node (node (lf 86322065875085) (lf 1008916274136809479) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115288719541) (lf 9150395803058917769260) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510338129) (lf 109959619199048) (lf 6510338129) (lf 6510338129)) (node (lf 3457353) (lf 8191237156723686408214) (lf 3457353) (lf 3457353)))) (node (node (node (lf 10000375941) (lf 105562176487448) (lf 114359947362336) (lf 10000375941)) (node (lf 15369281699) (lf 94563771711512) (lf 15369281699) (lf 15369281699)) (node (lf 1614019) (lf 1026919677798334516) (lf 1614019) (lf 1614019)) (node (lf 16040911055) (lf 7674512142180183867400) (lf 16040911055) (lf 16040911055))) (node (node (lf 1433759) (lf 864785690750451723) (lf 13557497930) (lf 1433759)) (node (lf 95119232770189) (lf 1080983764853276696) (lf 95119232770189) (lf 95119232770189)) (node (lf 13624713357) (lf 864791192469504054) (lf 13624713357) (lf 13624713357)) (node (lf 17248952545) (lf 828747003226963980) (lf 17248952545) (lf 17248952545))) (node (node (lf 84023517438318590189256710) (lf 1116992771199516679) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12148170899) (lf 8412580074508629049372) (lf 12148170899) (lf 12148170899)) (node (lf 12618104422856248672326) (lf 1035953265466703930) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3162411) (lf 104465953882132) (lf 3162411) (lf 3162411))) (node (node (lf 2080595991) (lf 125353386082390) (lf 2080595991) (lf 2080595991)) (node (lf 12953559213) (lf 1008900880973905964) (lf 12953559213) (lf 12953559213)) (node (lf 6778806307) (lf 9150620998433449492552) (lf 6778806307) (lf 6778806307)) (node (lf 3293533) (lf 7453205266386399789082) (lf 3293533) (lf 3293533)))) (node (node (node (lf 1122313) (lf 131950455947288) (lf 108862657576996) (lf 1122313)) (node (lf 10846928735012479320070) (lf 1080962874132037656) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 56630151028807) (lf 8265042163909842763828) (lf 56630151028807) (lf 56630151028807)) (node (lf 140753663295664) (lf 7231844327605877866504) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 10805715085) (lf 1080958476085460999) (lf 14899724382) (lf 10805715085)) (node (lf 7449468967) (lf 6641602571436743295004) (lf 7449468967) (lf 7449468967)) (node (lf 14027448523) (lf 8855419040162426601526) (lf 14027448523) (lf 14027448523)) (node (lf 3514795) (lf 855777397084340236) (lf 3514795) (lf 3514795))) (node (node (lf 1269787) (lf 123151745237003) (lf 1269787) (lf 1269787)) (node (lf 103916265447589) (lf 1035913683047989276) (lf 103916265447589) (lf 103916265447589)) (node (lf 122610245001371) (lf 981890277923536960) (lf 122610245001371) (lf 122610245001371)) (node (lf 3424565) (lf 114359142055956) (lf 3424565) (lf 3424565))) (node (node (lf 18143888220177) (lf 119855223881739) (lf 18143888220177) (lf 18143888220177)) (node (lf 21475368992) (lf 8043681230626878980140) (lf 21475368992) (lf 21475368992)) (node (lf 1603336999258325028) (lf 1035953265466703958) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3285391) (lf 936849887898239002) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1138821) (lf 3187075) (lf 91270202834976) (lf 1138821)) (node (lf 1008911880453079184) (lf 1117018061242564708) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 9445602264933595545760) (lf 8486511174787770613804) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 135805189808295) (lf 1035947769519194202) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 80999653353768227677749252) (lf 900805696441352220) (lf 999903582290165802) (lf 80999653353768227677749252)) (node (lf 828759099600830600) (lf 136347495383064) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 44535120437257) (lf 8486511179185817124916) (lf 44535120437257) (lf 44535120437257)) (node (lf 8523800663) (lf 999903580008464392) (lf 8523800663) (lf 8523800663))) (node (node (lf 14161191059) (lf 1008905281637974068) (lf 14161191059) (lf 14161191059)) (node (lf 11216124826914795126800) (lf 8486313007608072929308) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 132506252353743) (lf 1026926274868150330) (lf 132506252353743) (lf 132506252353743)) (node (lf 3277077) (lf 111060070252556) (lf 3277077) (lf 3277077))) (node (node (lf 2214830107) (lf 1008911878707740736) (lf 2214830107) (lf 2214830107)) (node (lf 135802102669479) (lf 9150666010240467468316) (lf 135802102669479) (lf 135802102669479)) (node (lf 69825364418639) (lf 8855473088855513284672) (lf 69825364418639) (lf 69825364418639)) (node (lf 3473729) (lf 882806692101259286) (lf 3473729) (lf 3473729)))) (node (node (node (lf 2483101701) (lf 85770966892568) (lf 7305793446681575456800) (lf 2483101701)) (node (lf 8338730055520019054755) (lf 864776894657298456) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15235342531) (lf 8043600170231632674868) (lf 15235342531) (lf 15235342531)) (node (lf 1957999) (lf 1080989263351119972) (lf 1957999) (lf 1957999))) (node (node (lf 81605370723245044590002182) (lf 1116978477548142599) (lf 122058542874718) (lf 81605370723245044590002182)) (node (lf 26941055131685) (lf 1117002666804314136) (lf 26941055131685) (lf 26941055131685)) (node (lf 1663051) (lf 1008906378532044854) (lf 1663051) (lf 1663051)) (node (lf 17249018041) (lf 855765302456254476) (lf 17249018041) (lf 17249018041))) (node (node (lf 99516339626117) (lf 864791188308672523) (lf 99516339626117) (lf 99516339626117)) (node (lf 1466419) (lf 85767678803996) (lf 1466419) (lf 1466419)) (node (lf 1794259) (lf 136347495612474) (lf 1794259) (lf 1794259)) (node (lf 3211553) (lf 6272613642368306118676) (lf 3211553) (lf 3211553))) (node (node (lf 103914654638229) (lf 1026930675532202056) (lf 103914654638229) (lf 103914654638229)) (node (lf 16711622839) (lf 7379517379178834346028) (lf 16711622839) (lf 16711622839)) (node (lf 15101321425) (lf 8855419050058031251528) (lf 15101321425) (lf 15101321425)) (node (lf 3178833) (lf 8191246163922941165590) (lf 3178833) (lf 3178833)))) (node (node (node (lf 13221666949) (lf 109955994812427) (lf 91270471270436) (lf 13221666949)) (node (lf 11611185285) (lf 1035922479140667416) (lf 11611185285) (lf 11611185285)) (node (lf 15369576645) (lf 98964502691892) (lf 15369576645) (lf 15369576645)) (node (lf 62129856716849) (lf 828744803935240200) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1187857) (lf 94567328825388) (lf 1071978769453793374) (lf 1187857)) (node (lf 103915728511117) (lf 1080987063388209176) (lf 103915728511117) (lf 103915728511117)) (node (lf 13960298636) (lf 8412616117599299239990) (lf 13960298636) (lf 13960298636)) (node (lf 3162371) (lf 8191048000041778364428) (lf 3162371) (lf 3162371))) (node (node (lf 86871553228934) (lf 100064618856502) (lf 86871553228934) (lf 86871553228934)) (node (lf 1482805) (lf 864776898818342940) (lf 1482805) (lf 1482805)) (node (lf 1843401) (lf 1080990361923141690) (lf 1843401) (lf 1843401)) (node (lf 3309867) (lf 999900282278887444) (lf 3309867) (lf 3309867))) (node (node (lf 10805829783) (lf 131948912230411) (lf 10805829783) (lf 10805829783)) (node (lf 12684992669) (lf 1116987273641410604) (lf 12684992669) (lf 12684992669)) (node (lf 15369789635) (lf 1117002667207360584) (lf 15369789635) (lf 15369789635)) (node (lf 3318163) (lf 828752501724708890) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9740205143286557491204) (lf 136348770959384) (lf 93469628776486) (lf 9740205143286557491204)) (node (lf 12282290339) (lf 900819985864507416) (lf 12282290339) (lf 12282290339)) (node (lf 56630687883331) (lf 9150485879449511854132) (lf 56630687883331) (lf 56630687883331)) (node (lf 811059) (lf 8191075019440519381000) (lf 811059) (lf 811059))) (node (node (lf 11879456905) (lf 1116987274916986924) (lf 108864805060676) (lf 11879456905)) (node (lf 16040468655) (lf 7379472334386467536924) (lf 16040468655) (lf 16040468655)) (node (lf 13893198023) (lf 8855446061760190873654) (lf 13893198023) (lf 13893198023)) (node (lf 3211529) (lf 828759097855049740) (lf 3211529) (lf 3211529))) (node (node (lf 50031738740763) (lf 125353654517818) (lf 50031738740763) (lf 50031738740763)) (node (lf 846777897163571364) (lf 8265123215508996046876) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 122060489179290) (lf 1080969471202082880) (lf 122060489179290) (lf 122060489179290)) (node (lf 3359031) (lf 7453178242589612261398) (lf 3359031) (lf 3359031))) (node (node (lf 35736342700049) (lf 1035951068658057312) (lf 35736342700049) (lf 35736342700049)) (node (lf 106115691421857) (lf 8855337969871575646252) (lf 106115691421857) (lf 106115691421857)) (node (lf 15369781412) (lf 1080990361923141718) (lf 15369781412) (lf 15369781412)) (node (lf 3441009) (lf 12751945754) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 1204359) (lf 3383707) (lf 828759099197227040) (lf 1204359)) (node (lf 3422855203) (lf 1117019160754192486) (lf 3422855203) (lf 3422855203)) (node (lf 4765294659) (lf 8855464070661142249516) (lf 4765294659) (lf 4765294659)) (node (lf 1108012517094375590) (lf 8486529217773582450784) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 9731940485) (lf 981870486713761799) (lf 111062083518506) (lf 9731940485)) (node (lf 101166882275464) (lf 981890277923356696) (lf 101166882275464) (lf 101166882275464)) (node (lf 1477224663142154248) (lf 8486529193584326639668) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 7986667575) (lf 108860778528776) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013756563) (lf 1035926877187244043) (lf 12013756563) (lf 12013756563)) (node (lf 12953460911) (lf 819740897981153308) (lf 12953460911) (lf 12953460911)) (node (lf 16175079633) (lf 105561572507706) (lf 16175079633) (lf 16175079633)) (node (lf 3277079) (lf 855766402504769556) (lf 3277079) (lf 3277079))) (node (node (lf 18143888187405) (lf 1116998268757737483) (lf 18143888187405) (lf 18143888187405)) (node (lf 135802505322663) (lf 810742494819418156) (lf 135802505322663) (lf 135802505322663)) (node (lf 123710025195679) (lf 1080969472141819968) (lf 123710025195679) (lf 123710025195679)) (node (lf 3195205) (lf 999900282413105174) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630618117) (lf 94560952975371) (lf 7453376406470775062560) (lf 4630618117)) (node (lf 29140078338053) (lf 1008892084880637976) (lf 29140078338053) (lf 29140078338053)) (node (lf 1613893) (lf 8855256909476329340980) (lf 1613893) (lf 1613893)) (node (lf 69826572574799) (lf 1117019159881777254) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1433745) (lf 85770362912779) (lf 936856486981271620) (lf 1433745)) (node (lf 1351106279510458404) (lf 125351037157400) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14698504387) (lf 100064014319670) (lf 14698504387) (lf 14698504387)) (node (lf 1720444884563640414) (lf 6272568601973985820684) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 810733704834072708) (lf 100061329932299) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3557187603) (lf 1035913683047759900) (lf 3557187603) (lf 3557187603)) (node (lf 14698569875) (lf 1080983764853276730) (lf 14698569875) (lf 14698569875)) (node (lf 3227941) (lf 8191075026037589147668) (lf 3227941) (lf 3227941))) (node (node (lf 846764701413228692) (lf 1117002668079775816) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1116998273120780468) (lf 8486322023603420708908) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 17248821457) (lf 8486511190180933402696) (lf 17248821457) (lf 17248821457)) (node (lf 3359063) (lf 114359276273686) (lf 3359063) (lf 3359063)))) (node (node (node (lf 73735) (lf 119855827861528) (lf 96768029491236) (lf 73735)) (node (lf 15369281669) (lf 98959939239960) (lf 15369281669) (lf 15369281669)) (node (lf 125907571875973) (lf 8265006135112823734324) (lf 125907571875973) (lf 125907571875973)) (node (lf 202317723467824) (lf 7674521149379438624776) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 5435957261) (lf 1008900880973791239) (lf 909835989131280454) (lf 5435957261)) (node (lf 846773498580123788) (lf 1080989262411497496) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 5436465223) (lf 900819989488533558) (lf 5436465223) (lf 5436465223)) (node (lf 3227907) (lf 855771899526119436) (lf 3227907) (lf 3227907))) (node (node (lf 18143619768341) (lf 109955995090955) (lf 18143619768341) (lf 18143619768341)) (node (lf 1387137825643986964) (lf 8412616103305648078876) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 16644833480) (lf 900825484362317888) (lf 16644833480) (lf 16644833480)) (node (lf 3457325) (lf 12751896596) (lf 3457325) (lf 3457325))) (node (node (lf 12819095707) (lf 8456421387) (lf 12819095707) (lf 12819095707)) (node (lf 864796144030826654) (lf 8043645201829859950636) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15504007331) (lf 1080983764853276758) (lf 15504007331) (lf 15504007331)) (node (lf 3424613) (lf 828755800259641370) (lf 3424613) (lf 3424613)))) (node (node (node (lf 13490069641) (lf 774704907143184412) (lf 7453376409769309945894) (lf 13490069641)) (node (lf 15503646887) (lf 1026920777309929496) (lf 15503646887) (lf 15503646887)) (node (lf 98531217821735768159698950) (lf 1026919677798563892) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2023635) (lf 828753600028393480) (lf 2023635) (lf 2023635))) (node (node (lf 14027202705) (lf 819754091852234763) (lf 7674755370644922777670) (lf 14027202705)) (node (lf 12819226791) (lf 8486276978811053899804) (lf 12819226791) (lf 12819226791)) (node (lf 16040714439) (lf 9150611981338590085174) (lf 16040714439) (lf 16040714439)) (node (lf 3178765) (lf 999900281742016524) (lf 3178765) (lf 3178765))) (node (node (lf 85232590957989897410068490) (lf 136347495383051) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 846777897163456660) (lf 981870489130188828) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 794653) (lf 8412697187890150195264) (lf 794653) (lf 794653)) (node (lf 3506487) (lf 8191075027137100775446) (lf 3506487) (lf 3506487))) (node (node (lf 87046200935750735069642768) (lf 1117015860944044039) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 106115691323553) (lf 1008900880974135340) (lf 106115691323553) (lf 106115691323553)) (node (lf 61029808365607) (lf 131949851967574) (lf 61029808365607) (lf 61029808365607)) (node (lf 3359091) (lf 108861986488346) (lf 3359091) (lf 3359091)))))) (node (node (node (node (node (lf 286725) (lf 3375481) (lf 8191291202118238208026) (lf 286725)) (node (lf 106113677893777) (lf 123153758814219) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115557105825) (lf 94566456410156) (lf 106115557105825) (lf 106115557105825)) (node (lf 108203214782563297027211302) (lf 9150593986731289870426) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 352267) (lf 819740903416971292) (lf 828759099868315690) (lf 352267)) (node (lf 12416589991) (lf 109955995090968) (lf 12416589991) (lf 12416589991)) (node (lf 1035937878814244998) (lf 8265123228703135580212) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 135255098540210) (lf 882806691161735176) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 5570207763) (lf 900818886352863239) (lf 130855172161606) (lf 5570207763)) (node (lf 62125695688749) (lf 810733698726395932) (lf 62125695688749) (lf 62125695688749)) (node (lf 62128917192777) (lf 9150666024534118629430) (lf 62128917192777) (lf 62128917192777)) (node (lf 3211535) (lf 12751831052) (lf 3211535) (lf 3211535))) (node (node (lf 711654513434574986) (lf 900825487919087680) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1396180759362289686) (lf 1008892086894460956) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 69825498701915) (lf 8412724209487914467392) (lf 69825498701915) (lf 69825498701915)) (node (lf 3473723) (lf 855775198732140566) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1335443) (lf 3539327) (lf 909828290536620064) (lf 1335443)) (node (lf 12013838499) (lf 136347898544135) (lf 12013838499) (lf 12013838499)) (node (lf 6644359235) (lf 1035922480751755308) (lf 6644359235) (lf 6644359235)) (node (lf 16040681643) (lf 1035951068054077536) (lf 16040681643) (lf 16040681643))) (node (node (lf 10537246853) (lf 1008892087766876188) (lf 909831590145245232) (lf 10537246853)) (node (lf 10994466657705893576714) (lf 1116998268757737496) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 114912455614601) (lf 1035926878798266420) (lf 114912455614601) (lf 114912455614601)) (node (lf 2039929) (lf 114358336749576) (lf 2039929) (lf 2039929))) (node (node (lf 29139004465171) (lf 1116991671687872523) (lf 29139004465171) (lf 29139004465171)) (node (lf 106114751766673) (lf 8412535038512355262492) (lf 106114751766673) (lf 106114751766673)) (node (lf 8855446076609906933904) (lf 1035937872303685690) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3195163) (lf 6272586620770541846548) (lf 3195163) (lf 3195163))) (node (node (lf 88521223397525) (lf 109960223178824) (lf 88521223397525) (lf 88521223397525)) (node (lf 9076626847213796245654) (lf 8412526040109193527340) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123160269275294) (lf 1035937872303800392) (lf 123160269275294) (lf 123160269275294)) (node (lf 3260743) (lf 7305793441184017317910) (lf 3260743) (lf 3260743)))) (node (node (node (lf 10000343173) (lf 9060171800) (lf 8191264183819008819232) (lf 10000343173)) (node (lf 10773348923200854310916) (lf 94561892663320) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13490495683) (lf 98961818337332) (lf 13490495683) (lf 13490495683)) (node (lf 16175194343) (lf 7231790284410349322248) (lf 16175194343) (lf 16175194343))) (node (node (lf 1302663) (lf 819749699509993516) (lf 999907981276201030) (lf 1302663)) (node (lf 103915728511147) (lf 1008926169741606936) (lf 103915728511147) (lf 103915728511147)) (node (lf 14698504387) (lf 8486367065097252634678) (lf 14698504387) (lf 14698504387)) (node (lf 17249018097) (lf 5903651734897633214476) (lf 17249018097) (lf 17249018097))) (node (node (lf 47832447000599) (lf 1008906381418037302) (lf 47832447000599) (lf 47832447000599)) (node (lf 3959840787) (lf 864776896133988380) (lf 3959840787) (lf 3959840787)) (node (lf 52232641470487) (lf 1080987063388209210) (lf 52232641470487) (lf 52232641470487)) (node (lf 3260711) (lf 91269397528596) (lf 3260711) (lf 3260711))) (node (node (lf 2214846491) (lf 123154362794070) (lf 2214846491) (lf 2214846491)) (node (lf 1414162721943142426) (lf 900814488306401324) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1859683) (lf 8855464086054305038408) (lf 1859683) (lf 1859683)) (node (lf 3490139) (lf 828750302701420570) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1237127) (lf 125353386082328) (lf 12752027684) (lf 1237127)) (node (lf 1368103) (lf 1008905279020367896) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 864790092957876276) (lf 1630279) (lf 1630279)) (node (lf 140753663541424) (lf 8191047997842755108872) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 5436088337) (lf 1026915282369413164) (lf 13557547082) (lf 5436088337)) (node (lf 7449485359) (lf 1117024657037197336) (lf 7449485359) (lf 7449485359)) (node (lf 6375989319) (lf 100064014549046) (lf 6375989319) (lf 6375989319)) (node (lf 3350935) (lf 90169349013516) (lf 3350935) (lf 3350935))) (node (node (lf 1261021641035644936) (lf 119856096297018) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 103915996995749) (lf 981870486714236956) (lf 103915996995749) (lf 103915996995749)) (node (lf 52232909905947) (lf 8855337980866691924032) (lf 52232909905947) (lf 52232909905947)) (node (lf 3309873) (lf 7674755343157132083220) (lf 3309873) (lf 3309873))) (node (node (lf 8191210140627843104918) (lf 1117012562409111563) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 105015575691422) (lf 9150449846254446313516) (lf 105015575691422) (lf 105015575691422)) (node (lf 195719848542276) (lf 1080987063388209238) (lf 195719848542276) (lf 195719848542276)) (node (lf 3424615) (lf 104465953931290) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 548899) (lf 3473785) (lf 90170691190816) (lf 548899)) (node (lf 864779649745649808) (lf 1080989262411497479) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 141300197630113) (lf 9150566939844758159404) (lf 141300197630113) (lf 141300197630113)) (node (lf 135805726941383) (lf 9150612001129799385178) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1400971) (lf 85771235573788) (lf 12349423658) (lf 1400971)) (node (lf 11879620745) (lf 125351036928024) (lf 11879620745) (lf 11879620745)) (node (lf 44535120453701) (lf 9150566944242804670516) (lf 44535120453701) (lf 44535120453701)) (node (lf 8121147479) (lf 999900281473581064) (lf 8121147479) (lf 8121147479))) (node (node (lf 10134659219) (lf 98961818288139) (lf 10134659219) (lf 10134659219)) (node (lf 62125695672337) (lf 8043591149838238384156) (lf 62125695672337) (lf 62125695672337)) (node (lf 14027448521) (lf 105558888153146) (lf 14027448521) (lf 14027448521)) (node (lf 3326223) (lf 108861046964236) (lf 3326223) (lf 3326223))) (node (node (lf 1286173) (lf 981890280943468608) (lf 1286173) (lf 1286173)) (node (lf 105015777091735) (lf 1026906485403975708) (lf 105015777091735) (lf 105015777091735)) (node (lf 69825364451415) (lf 8855464081656258527296) (lf 69825364451415) (lf 69825364451415)) (node (lf 3375425) (lf 93468555034646) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1089541) (lf 123154362793995) (lf 909831589071503392) (lf 1089541)) (node (lf 15235080355) (lf 810733698323546136) (lf 15235080355) (lf 15235080355)) (node (lf 15235326147) (lf 7084369478396991160372) (lf 15235326147) (lf 15235326147)) (node (lf 15973564586) (lf 9150621013826612281444) (lf 15973564586) (lf 15973564586))) (node (node (lf 139275) (lf 1035913685531148316) (lf 108864403341382) (lf 139275)) (node (lf 11745452195) (lf 1026930672914726936) (lf 11745452195) (lf 11745452195)) (node (lf 13490495625) (lf 864791188308705334) (lf 13490495625) (lf 13490495625)) (node (lf 3080313) (lf 6051198665889813790732) (lf 3080313) (lf 3080313))) (node (node (lf 99516339626131) (lf 98965375664180) (lf 99516339626131) (lf 99516339626131)) (node (lf 16174817457) (lf 819740902544556060) (lf 16174817457) (lf 16174817457)) (node (lf 5839151123) (lf 123151745466426) (lf 5839151123) (lf 5839151123)) (node (lf 3391773) (lf 7453178241490100633620) (lf 3391773) (lf 3391773))) (node (node (lf 103914386186389) (lf 1008916276754251848) (lf 103914386186389) (lf 103914386186389)) (node (lf 12416639157) (lf 810742499382820908) (lf 12416639157) (lf 12416639157)) (node (lf 6510338081) (lf 8265123239698251857992) (lf 6510338081) (lf 6510338081)) (node (lf 3490121) (lf 107762206408726) (lf 3490121) (lf 3490121)))) (node (node (node (lf 11074117765) (lf 105557411430411) (lf 122056528871456) (lf 11074117765)) (node (lf 99517413499043) (lf 981879282806915096) (lf 99517413499043) (lf 99517413499043)) (node (lf 15369543875) (lf 1035926877187293236) (lf 15369543875) (lf 15369543875)) (node (lf 16040911023) (lf 8191020976244990836744) (lf 16040911023) (lf 16040911023))) (node (node (lf 1695903) (lf 864785695783780396) (lf 999913478834339920) (lf 1695903)) (node (lf 103915460059277) (lf 1117012562409111576) (lf 103915460059277) (lf 103915460059277)) (node (lf 14027366541) (lf 900819986804178998) (lf 14027366541) (lf 14027366541)) (node (lf 17248952513) (lf 855768600991186956) (lf 17248952513) (lf 17248952513))) (node (node (lf 84023517546408279781031942) (lf 1116992772206690358) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12282388643) (lf 8486367050803601473564) (lf 12282388643) (lf 12282388643)) (node (lf 12618104422856248672278) (lf 1080989262411497530) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3195179) (lf 891813891221798932) (lf 3195179) (lf 3195179))) (node (node (lf 6375596059) (lf 125353654517846) (lf 6375596059) (lf 6375596059)) (node (lf 12953559197) (lf 1026915279751823404) (lf 12953559197) (lf 12953559197)) (node (lf 6913024067) (lf 1035937873914544200) (lf 6913024067) (lf 6913024067)) (node (lf 3211615) (lf 87971265249306) (lf 3211615) (lf 3211615)))) (node (node (node (lf 9739988966106397196292) (lf 131948911722507) (lf 8191264186018032074788) (lf 9739988966106397196292)) (node (lf 10847144907794593103878) (lf 1116991671687872536) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 56630687899719) (lf 8412616116499787612212) (lf 56630687899719) (lf 56630687899719)) (node (lf 974947) (lf 7305631303900850290696) (lf 974947) (lf 974947))) (node (node (lf 11879456909) (lf 1116987273641295879) (lf 15973466222) (lf 11879456909)) (node (lf 11879702699) (lf 6715389547731715719196) (lf 11879702699) (lf 11879702699)) (node (lf 14027448519) (lf 9150566945342316298294) (lf 14027448519) (lf 14027448519)) (node (lf 3547567) (lf 7305676342096147333132) (lf 3547567) (lf 3547567))) (node (node (lf 32437673631771) (lf 123154631229498) (lf 32437673631771) (lf 32437673631771)) (node (lf 103916265447573) (lf 1080949679992782876) (lf 103916265447573) (lf 103916265447573)) (node (lf 120410684874907) (lf 1008911876090413120) (lf 120410684874907) (lf 120410684874907)) (node (lf 3473717) (lf 122055723565076) (lf 3473717) (lf 3473717))) (node (node (lf 35736342732825) (lf 119856096591962) (lf 35736342732825) (lf 35736342732825)) (node (lf 175926222913568) (lf 8265042159511796252716) (lf 175926222913568) (lf 175926222913568)) (node (lf 195719848296484) (lf 1080989262411497558) (lf 195719848296484) (lf 195719848296484)) (node (lf 3309935) (lf 999900282681540634) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 1204357) (lf 3219847) (lf 855777398426517536) (lf 1204357)) (node (lf 1008911880453062800) (lf 125353654730852) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 9445602264933327044768) (lf 8855446056262632734764) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1108016365720846534) (lf 9150666044325327929434) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 9887580933094851559428) (lf 85770967367708) (lf 12752076842) (lf 9887580933094851559428)) (node (lf 101166882275492) (lf 8456192024) (lf 101166882275492) (lf 101166882275492)) (node (lf 1477224663142154308) (lf 8855446060660679245876) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 8523800631) (lf 12751798280) (lf 8523800631) (lf 8523800631))) (node (node (lf 10403111059) (lf 1008905279020367883) (lf 10403111059) (lf 10403111059)) (node (lf 11879702701) (lf 8855247889082935050268) (lf 11879702701) (lf 11879702701)) (node (lf 15101206729) (lf 1035933474257109050) (lf 15101206729) (lf 15101206729)) (node (lf 3162391) (lf 6051207677487115059220) (lf 3162391) (lf 3162391))) (node (node (lf 15944730714125) (lf 1008911876090232843) (lf 15944730714125) (lf 15944730714125)) (node (lf 135802102669463) (lf 1080949680932519964) (lf 135802102669463) (lf 135802102669463)) (node (lf 69825364418591) (lf 9150620994035402981440) (lf 69825364418591) (lf 69825364418591)) (node (lf 3522881) (lf 891813891356016662) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630585349) (lf 85763786211339) (lf 7674728328156437577760) (lf 4630585349)) (node (lf 1351717) (lf 900805692213133336) (lf 1351717) (lf 1351717)) (node (lf 14161633475) (lf 8264961099116549947444) (lf 14161633475) (lf 14161633475)) (node (lf 69826572574823) (lf 1117018060370149476) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1187979) (lf 1116978478555529244) (lf 1556664) (lf 1187979)) (node (lf 26941055131661) (lf 109959619084312) (lf 26941055131661) (lf 26941055131661)) (node (lf 1486230763019452426) (lf 1026920777309962294) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 140754200477880) (lf 7453151215494289850380) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 10537312389) (lf 900819990092513334) (lf 10537312389) (lf 10537312389)) (node (lf 3691421747) (lf 981870486714007580) (lf 3691421747) (lf 3691421747)) (node (lf 1728707) (lf 8456421434) (lf 1728707) (lf 1728707)) (node (lf 3244321) (lf 828750302298767380) (lf 3244321) (lf 3244321))) (node (node (lf 103914654638221) (lf 1035937874518523976) (lf 103914654638221) (lf 103914654638221)) (node (lf 12953526453) (lf 8043600165833586163756) (lf 12953526453) (lf 12953526453)) (node (lf 17248821471) (lf 9150566955237920948296) (lf 17248821471) (lf 17248821471)) (node (lf 3342673) (lf 108861718052886) (lf 3342673) (lf 3342673)))) (node (node (node (lf 13221798021) (lf 109960491499544) (lf 828755800930730020) (lf 13221798021)) (node (lf 15369347237) (lf 1080958476085461016) (lf 15369347237) (lf 15369347237)) (node (lf 13490495621) (lf 7379562419573154644020) (lf 13490495621) (lf 13490495621)) (node (lf 202317723713616) (lf 855766401699463176) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 1140957193) (lf 981879282806915079) (lf 15973417070) (lf 1140957193)) (node (lf 103915460010125) (lf 1117015860944044056) (lf 103915460010125) (lf 103915460010125)) (node (lf 13557596300) (lf 8486403093894271664182) (lf 13557596300) (lf 13557596300)) (node (lf 3187075) (lf 84671790792716) (lf 3187075) (lf 3187075))) (node (node (lf 100065692762246) (lf 100064014286859) (lf 100065692762246) (lf 100065692762246)) (node (lf 29140480991253) (lf 900805693153017884) (lf 29140480991253) (lf 29140480991253)) (node (lf 2040033) (lf 1117019159478976570) (lf 2040033) (lf 2040033)) (node (lf 3375405) (lf 12349243412) (lf 3375405) (lf 3375405))) (node (node (lf 12819112095) (lf 136348502523990) (lf 12819112095) (lf 12819112095)) (node (lf 864795044384964764) (lf 94566456180780) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 15369789603) (lf 1008926169741606998) (lf 15369789603) (lf 15369789603)) (node (lf 3514795) (lf 7305649328194964455450) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9740205143287027277830) (lf 9060728856) (lf 999900283486847014) (lf 9740205143287027277830)) (node (lf 15503515811) (lf 100061329932312) (lf 15503515811) (lf 15503515811)) (node (lf 56630687948871) (lf 900818889976905780) (lf 56630687948871) (lf 56630687948871)) (node (lf 679987) (lf 87970057289736) (lf 679987) (lf 679987))) (node (node (lf 14026940553) (lf 94566456066055) (lf 8191291225207982391364) (lf 14026940553)) (node (lf 11745452199) (lf 8043555121041219354652) (lf 11745452199) (lf 11745452199)) (node (lf 14966972619) (lf 9150593966940080570422) (lf 14966972619) (lf 14966972619)) (node (lf 3227913) (lf 96766418878476) (lf 3227913) (lf 3227913))) (node (node (lf 50031738707987) (lf 126450682773515) (lf 50031738707987) (lf 50031738707987)) (node (lf 846777897163571348) (lf 8412697168098940895260) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 120410617757850) (lf 1116998268757917760) (lf 120410617757850) (lf 120410617757850)) (node (lf 3408183) (lf 6125039690877872898070) (lf 3408183) (lf 3408183))) (node (node (lf 53328528744465) (lf 1035951066443415563) (lf 53328528744465) (lf 53328528744465)) (node (lf 106115691389105) (lf 9150485875051465343020) (lf 106115691389105) (lf 106115691389105)) (node (lf 125909249589412) (lf 1117019159478976598) (lf 125909249589412) (lf 125909249589412)) (node (lf 3457393) (lf 7305793443383040573466) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1335431) (lf 3408255) (lf 96767761055776) (lf 1335431)) (node (lf 2886000675) (lf 126452897923174) (lf 2886000675) (lf 2886000675)) (node (lf 5033730115) (lf 9150611975841031946284) (lf 5033730115) (lf 5033730115)) (node (lf 1108016365720617126) (lf 8855464099248444571744) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 95118293082253) (lf 981870486713761803) (lf 891813893100847152) (lf 95118293082253)) (node (lf 101166882259080) (lf 1008911876090232856) (lf 101166882259080) (lf 101166882259080)) (node (lf 1477224663142137864) (lf 8855464075059188760628) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 16712130791) (lf 7674755336560062316552) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161240211) (lf 1080962874132037643) (lf 14161240211) (lf 14161240211)) (node (lf 16174686383) (lf 7084369465202851627036) (lf 16174686383) (lf 16174686383)) (node (lf 15101206673) (lf 109956934729786) (lf 15101206673) (lf 15101206673)) (node (lf 3293463) (lf 7453160227091591118868) (lf 3293463) (lf 3293463))) (node (node (lf 2214830101) (lf 1116998270033264704) (lf 2214830101) (lf 2214830101)) (node (lf 135801968320663) (lf 7084360466799689891884) (lf 135801968320663) (lf 135801968320663)) (node (lf 123160269373646) (lf 1116998269160849472) (lf 123160269373646) (lf 123160269373646)) (node (lf 3293509) (lf 12349259798) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2483200005) (lf 94567328481304) (lf 7674737335355692335136) (lf 2483200005)) (node (lf 55528894341157) (lf 1026906483658555416) (lf 55528894341157) (lf 55528894341157)) (node (lf 55530236715075) (lf 9150404814656219037748) (lf 55530236715075) (lf 55530236715075)) (node (lf 69826572574767) (lf 1117024657439916144) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1695889) (lf 85771236130844) (lf 999906881764573252) (lf 1695889)) (node (lf 1351106279510458380) (lf 126450683002904) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1663171) (lf 7379562420672666271798) (lf 1663171) (lf 1663171)) (node (lf 210015244697710) (lf 828744804203675660) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 1237015) (lf 981884783653765174) (lf 1237015) (lf 1237015)) (node (lf 3959873587) (lf 1080949679992553500) (lf 3959873587) (lf 3959873587)) (node (lf 1728709) (lf 1117012562409111610) (lf 1728709) (lf 1728709)) (node (lf 3309861) (lf 87970862596116) (lf 3309861) (lf 3309861))) (node (node (lf 846764701413228684) (lf 109960223506504) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 32439015923739) (lf 8855256905078282829868) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101206689) (lf 8855446071655795523656) (lf 15101206689) (lf 15101206689)) (node (lf 3408215) (lf 122055857782806) (lf 3408215) (lf 3408215)))) (node (node (node (lf 188423) (lf 119856096296984) (lf 909828290805055524) (lf 188423)) (node (lf 99517413499013) (lf 864790088797028376) (lf 99517413499013) (lf 99517413499013)) (node (lf 1876165) (lf 8412580087702768582708) (lf 1876165) (lf 1876165)) (node (lf 141303419363537) (lf 8191029983444245594120) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 2214731785) (lf 1008900883591462956) (lf 999907981678854214) (lf 2214731785)) (node (lf 846771849111306380) (lf 1117018059967332376) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 6376005711) (lf 981884780365398070) (lf 6376005711) (lf 6376005711)) (node (lf 3252619) (lf 7305631306099873546252) (lf 3252619) (lf 3252619))) (node (node (lf 13745439023113) (lf 109960491499578) (lf 13745439023113) (lf 13745439023113)) (node (lf 169328347742228) (lf 8486403079600620503068) (lf 169328347742228) (lf 169328347742228)) (node (lf 1794139) (lf 8043681241621995257920) (lf 1794139) (lf 1794139)) (node (lf 3522861) (lf 7305793440084505690132) (lf 3522861) (lf 3522861))) (node (node (lf 14966579355) (lf 1008926169741606923) (lf 14966579355) (lf 14966579355)) (node (lf 105565935550638) (lf 8265006130714777223212) (lf 105565935550638) (lf 105565935550638)) (node (lf 1859779) (lf 1117012562409111638) (lf 1859779) (lf 1859779)) (node (lf 3457381) (lf 7305676349792728727578) (lf 3457381) (lf 3457381)))) (node (node (node (lf 900799099506311300) (lf 810733698323546123) (lf 108862791794726) (lf 900799099506311300)) (node (lf 8486322024707295297670) (lf 1080963973643681816) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 127007083520195) (lf 1035926877187522612) (lf 127007083520195) (lf 127007083520195)) (node (lf 2023603) (lf 91268592222216) (lf 2023603) (lf 2023603))) (node (node (lf 7674638256168252833928) (lf 98959939239947) (lf 111063962566726) (lf 7674638256168252833928)) (node (lf 16040452263) (lf 8855211860285916020764) (lf 16040452263) (lf 16040452263)) (node (lf 16040845519) (lf 1026920779055136822) (lf 16040845519) (lf 16040845519)) (node (lf 3195149) (lf 12349177868) (lf 3195149) (lf 3195149))) (node (node (lf 87421711769747) (lf 136348770959418) (lf 87421711769747) (lf 87421711769747)) (node (lf 1499191) (lf 8412724189696705167388) (lf 1499191) (lf 1499191)) (node (lf 191321466421276) (lf 8486484164185122619456) (lf 191321466421276) (lf 191321466421276)) (node (lf 3522871) (lf 87970996813846) (lf 3522871) (lf 3522871))) (node (node (lf 87046201075363972919787536) (lf 1117015861950873696) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 141300197744817) (lf 1026915279752052780) (lf 141300197744817) (lf 141300197744817)) (node (lf 61029808136231) (lf 136347898544214) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391859) (lf 7674755346455666966554) (lf 3391859) (lf 3391859)))))) (node (node (node (node (node (lf 548869) (lf 3408249) (lf 114359544709146) (lf 548869)) (node (lf 123705863938193) (lf 123154631475296) (lf 123705863938193) (lf 123705863938193)) (node (lf 106115288670369) (lf 8265123224305089069100) (lf 106115288670369) (lf 106115288670369)) (node (lf 131407143526599) (lf 1008926171754922074) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 614411) (lf 85765799510023) (lf 96768432144426) (lf 614411)) (node (lf 11879637129) (lf 5771837464) (lf 11879637129) (lf 11879637129)) (node (lf 1035941177416278150) (lf 8412697181293080428596) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 2023543) (lf 891813890416492552) (lf 2023543) (lf 2023543))) (node (node (lf 1812127763) (lf 900818890580885556) (lf 114362765934666) (lf 1812127763)) (node (lf 62126769446959) (lf 7084360458003596869660) (lf 62126769446959) (lf 62126769446959)) (node (lf 62127843385361) (lf 1080963974583681078) (lf 62127843385361) (lf 62127843385361)) (node (lf 3244303) (lf 7453367388276404027404) (lf 3244303) (lf 3244303))) (node (node (lf 981871590655615114) (lf 105562176667712) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 11437512780695877238806) (lf 8486529180390187106332) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 53332690001999) (lf 9150593972437638709312) (lf 53332690001999) (lf 53332690001999)) (node (lf 3506491) (lf 7231871356900223533078) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1597587) (lf 9059893259) (lf 936849888300892192) (lf 1597587)) (node (lf 15235063971) (lf 136348502573176) (lf 15235063971) (lf 15235063971)) (node (lf 13356277955) (lf 9150666019036560490540) (lf 13356277955) (lf 13356277955)) (node (lf 15235375275) (lf 9150666047623862812768) (lf 15235375275) (lf 15235375275))) (node (node (lf 11610988677) (lf 1026906486276390940) (lf 12752126000) (lf 11610988677)) (node (lf 10994520702000933650442) (lf 105561572507672) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 13490512009) (lf 9150666023434607001652) (lf 13490512009) (lf 13490512009)) (node (lf 25233924214) (lf 122054918258696) (lf 25233924214) (lf 25233924214))) (node (node (lf 29139004497941) (lf 1116991672963498036) (lf 29139004497941) (lf 29139004497941)) (node (lf 132504104607917) (lf 8486322014807327686684) (lf 132504104607917) (lf 132504104607917)) (node (lf 1728595) (lf 1080973869248479290) (lf 1728595) (lf 1728595)) (node (lf 3244315) (lf 6493947549655459119124) (lf 3244315) (lf 3244315))) (node (node (lf 88521223397517) (lf 109956934729739) (lf 88521223397517) (lf 88521223397517)) (node (lf 9076653869361651826838) (lf 8486313016404165951532) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610177917086) (lf 1080973869248593992) (lf 122610177917086) (lf 122610177917086)) (node (lf 3293511) (lf 7453367393773962166294) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11074084997) (lf 3892510731) (lf 111061412429856) (lf 11074084997)) (node (lf 11611185315) (lf 864785690750451736) (lf 11611185315) (lf 11611185315)) (node (lf 13490495683) (lf 981883680853540916) (lf 13490495683) (lf 13490495683)) (node (lf 16175194319) (lf 7305577260705321746440) (lf 16175194319) (lf 16175194319))) (node (node (lf 1433735) (lf 94561892663307) (lf 13289062470) (lf 1433735)) (node (lf 97318390292621) (lf 1026940568519524376) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027415749) (lf 8855301946572114755638) (lf 14027415749) (lf 14027415749)) (node (lf 17249018081) (lf 6051225687487578062860) (lf 17249018081) (lf 17249018081))) (node (node (lf 47832447049751) (lf 1026920777309929483) (lf 47832447049751) (lf 47832447049751)) (node (lf 12282405043) (lf 8043645193033766928412) (lf 12282405043) (lf 12282405043)) (node (lf 52232641372183) (lf 1117015860944044090) (lf 52232641372183) (lf 52232641372183)) (node (lf 3309863) (lf 7453250299084138692628) (lf 3309863) (lf 3309863))) (node (node (lf 2214846487) (lf 123151745466379) (lf 2214846487) (lf 2214846487)) (node (lf 1414162721943142426) (lf 94563771826220) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6913040483) (lf 9150611991234194735176) (lf 6913040483) (lf 6913040483)) (node (lf 3178845) (lf 855771900465643546) (lf 3178845) (lf 3178845)))) (node (node (node (lf 1368199) (lf 125353654517784) (lf 7453367401470543560740) (lf 1368199)) (node (lf 56628540137507) (lf 1026919677798285336) (lf 56628540137507) (lf 56628540137507)) (node (lf 47833655337027) (lf 900818887292551220) (lf 47833655337027) (lf 47833655337027)) (node (lf 132507124760752) (lf 84671522357256) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 5436219409) (lf 1035922479140667403) (lf 999913479236993104) (lf 5436219409)) (node (lf 3154468903) (lf 131949851967512) (lf 3154468903) (lf 3154468903)) (node (lf 7449731143) (lf 8265123229802647207990) (lf 7449731143) (lf 7449731143)) (node (lf 3449251) (lf 6272640659568023879692) (lf 3449251) (lf 3449251))) (node (node (lf 1261025489527685128) (lf 123151745236999) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 103915996995733) (lf 1008892084881113116) (lf 103915996995733) (lf 103915996995733)) (node (lf 52232909840411) (lf 9150485886046581620800) (lf 52232909840411) (lf 52232909840411)) (node (lf 3375413) (lf 8191264177221939052564) (lf 3375413) (lf 3375413))) (node (node (lf 1318945) (lf 1117012563684425818) (lf 1318945) (lf 1318945)) (node (lf 1581121) (lf 864785694911365164) (lf 1581121) (lf 1581121)) (node (lf 195719848542244) (lf 1117015860944044118) (lf 195719848542244) (lf 195719848542244)) (node (lf 3457383) (lf 891813891624452122) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506553) (lf 828753601639006240) (lf 77978150488493595035746308)) (node (lf 1008894837821505680) (lf 1117018060974129252) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 7121298999747529801888) (lf 981879285223211052) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 135805726941351) (lf 1026940570264436826) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1663115) (lf 864776899422322716) (lf 909831589742592042) (lf 1663115)) (node (lf 12416491657) (lf 126450682773528) (lf 12416491657) (lf 12416491657)) (node (lf 40136939708425) (lf 981883683269722164) (lf 40136939708425) (lf 40136939708425)) (node (lf 8121147447) (lf 12349145096) (lf 8121147447) (lf 8121147447))) (node (node (lf 10403094675) (lf 981883684142137396) (lf 10403094675) (lf 10403094675)) (node (lf 62126769446929) (lf 8264952078723155656732) (lf 62126769446929) (lf 62126769446929)) (node (lf 15101206735) (lf 981890277923356730) (lf 15101206735) (lf 15101206735)) (node (lf 3195157) (lf 7674755338759085572108) (lf 3195157) (lf 3195157))) (node (node (lf 18143888236565) (lf 981890277923356683) (lf 18143888236565) (lf 18143888236565)) (node (lf 135802505339063) (lf 9150620974244193681436) (lf 135802505339063) (lf 135802505339063)) (node (lf 69825364451407) (lf 9150611986836148224064) (lf 69825364451407) (lf 69825364451407)) (node (lf 3408193) (lf 96767089967126) (lf 3408193) (lf 3408193)))) (node (node (node (lf 872488965) (lf 126452897726475) (lf 999903581619077152) (lf 872488965)) (node (lf 12013887651) (lf 819740897712504856) (lf 12013887651) (lf 12013887651)) (node (lf 13624729795) (lf 7379517383576880857140) (lf 13624729795) (lf 13624729795)) (node (lf 15168258218) (lf 1035953267077333092) (lf 15168258218) (lf 15168258218))) (node (node (lf 385041) (lf 1080949681536499740) (lf 111063426596938) (lf 385041)) (node (lf 783720904639398026) (lf 1035937872303685656) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14027399305) (lf 900819985864540214) (lf 14027399305) (lf 14027399305)) (node (lf 17249018103) (lf 6272559594774731063308) (lf 17249018103) (lf 17249018103))) (node (node (lf 10537312403) (lf 100059450884107) (lf 10537312403) (lf 10537312403)) (node (lf 16174686353) (lf 864776894657544220) (lf 16174686353) (lf 16174686353)) (node (lf 6107586627) (lf 125351037157434) (lf 6107586627) (lf 6107586627)) (node (lf 3440925) (lf 84672327663636) (lf 3440925) (lf 3440925))) (node (node (lf 103914386186381) (lf 1008916277022687304) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953526455) (lf 819749694074175532) (lf 12953526455) (lf 12953526455)) (node (lf 53332689952801) (lf 8412697192288196706376) (lf 53332689952801) (lf 53332689952801)) (node (lf 3162443) (lf 7453376400973216923670) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13221601413) (lf 109955994812423) (lf 130852622024736) (lf 13221601413)) (node (lf 125905692565667) (lf 1008900880973791256) (lf 125905692565667) (lf 125905692565667)) (node (lf 15369543875) (lf 1080962874132086836) (lf 15369543875) (lf 15369543875)) (node (lf 1080995317645164718) (lf 81372987424776) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1695919) (lf 900814488306286599) (lf 13960151120) (lf 1695919)) (node (lf 103915728511141) (lf 119855223881752) (lf 103915728511141) (lf 103915728511141)) (node (lf 13960298692) (lf 8043681236124437119030) (lf 13960298692) (lf 13960298692)) (node (lf 17248821441) (lf 7305604284502109274124) (lf 17248821441) (lf 17248821441))) (node (node (lf 100615985488019) (lf 1116992771199516683) (lf 100615985488019) (lf 100615985488019)) (node (lf 12282388627) (lf 8855301932278463594524) (lf 12282388627) (lf 12282388627)) (node (lf 12618104419007622332438) (lf 1117018059967332410) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3244331) (lf 909828289731313684) (lf 3244331) (lf 3244331))) (node (node (lf 6375596055) (lf 126450683002891) (lf 6375596055) (lf 6375596055)) (node (lf 12685058221) (lf 1035922479140782124) (lf 12685058221) (lf 12685058221)) (node (lf 15504023779) (lf 9150666034429723279432) (lf 15504023779) (lf 15504023779)) (node (lf 3244383) (lf 6272631660065350516762) (lf 3244383) (lf 3244383)))) (node (node (node (lf 79791760533807327459983364) (lf 136347495104519) (lf 111061680865316) (lf 79791760533807327459983364)) (node (lf 10847144912193109417990) (lf 98964502642712) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 47834057990211) (lf 8486403092794760036404) (lf 47834057990211) (lf 47834057990211)) (node (lf 974899) (lf 7453205256490795139080) (lf 974899) (lf 974899))) (node (node (lf 14026940557) (lf 1116987274648551468) (lf 7453376426261984362564) (lf 14026940557)) (node (lf 11879702695) (lf 774704901707366428) (lf 11879702695) (lf 11879702695)) (node (lf 14966989007) (lf 981884782781349942) (lf 14966989007) (lf 14966989007)) (node (lf 3383707) (lf 7453250294686092181516) (lf 3383707) (lf 3383707))) (node (node (lf 32437539397651) (lf 125351036928007) (lf 32437539397651) (lf 32437539397651)) (node (lf 101716973625493) (lf 1116978477548617756) (lf 101716973625493) (lf 101716973625493)) (node (lf 122060489244874) (lf 1026926274868330560) (lf 122060489244874) (lf 122060489244874)) (node (lf 3506485) (lf 130851816718356) (lf 3506485) (lf 3506485))) (node (node (lf 53328528777241) (lf 1026943869403299936) (lf 53328528777241) (lf 53328528777241)) (node (lf 106115691421881) (lf 8412616112101741101100) (lf 106115691421881) (lf 106115691421881)) (node (lf 125909316706469) (lf 1117018059967332438) (lf 125909316706469) (lf 125909316706469)) (node (lf 3375473) (lf 12349292570) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1335429) (lf 3416479) (lf 93469226123296) (lf 1335429)) (node (lf 2617548835) (lf 1117019160485757030) (lf 2617548835) (lf 2617548835)) (node (lf 9445602263833815416992) (lf 9150593961442522431532) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1108016365720846502) (lf 1080983765792981082) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 9887652990688889487364) (lf 85767678558219) (lf 108863060230186) (lf 9887652990688889487364)) (node (lf 96768164659336) (lf 900825483422728216) (lf 96768164659336) (lf 96768164659336)) (node (lf 12101424440460528091144) (lf 9150593965840568942644) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 7986798679) (lf 107761266884616) (lf 7986798679) (lf 7986798679))) (node (node (lf 12013723795) (lf 1008905281906409524) (lf 12013723795) (lf 12013723795)) (node (lf 106114751783085) (lf 9150395794262824747036) (lf 106114751783085) (lf 106114751783085)) (node (lf 16174948553) (lf 1080969471201902650) (lf 16174948553) (lf 16174948553)) (node (lf 3211543) (lf 6124994653782087483412) (lf 3211543) (lf 3211543))) (node (node (lf 1946378261) (lf 1026926274868150283) (lf 1946378261) (lf 1946378261)) (node (lf 105015642841255) (lf 1116978477951549468) (lf 105015642841255) (lf 105015642841255)) (node (lf 105784551419033653416149022) (lf 1035933475868033088) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3547567) (lf 909828289865531414) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409392645) (lf 85771235328024) (lf 8191237162221244547104) (lf 1409392645)) (node (lf 55528357404707) (lf 85767678558232) (lf 55528357404707) (lf 55528357404707)) (node (lf 15235375299) (lf 8412535051706494795828) (lf 15235375299) (lf 15235375299)) (node (lf 62129856897103) (lf 9150666050922397696102) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1187975) (lf 1116978477548142603) (lf 891820490707484740) (lf 1187975)) (node (lf 24741897609229) (lf 119852807929880) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698537163) (lf 1080963973643714614) (lf 14698537163) (lf 14698537163)) (node (lf 2105533) (lf 81373255860236) (lf 2105533) (lf 2105533))) (node (node (lf 12147990677) (lf 900819990360948790) (lf 12147990677) (lf 12147990677)) (node (lf 3959857203) (lf 1008892084880883740) (lf 3959857203) (lf 3959857203)) (node (lf 1728659) (lf 1008926169741606970) (lf 1728659) (lf 1728659)) (node (lf 3277089) (lf 855771900062990356) (lf 3277089) (lf 3277089))) (node (node (lf 103914386137229) (lf 1080973870792310856) (lf 103914386137229) (lf 103914386137229)) (node (lf 16711622837) (lf 8264961094718503436332) (lf 16711622837) (lf 16711622837)) (node (lf 15101321377) (lf 981894678385999944) (lf 15101321377) (lf 15101321377)) (node (lf 3162451) (lf 7674755344256643710998) (lf 3162451) (lf 3162451)))) (node (node (node (lf 7231862348606289805445) (lf 9060401176) (lf 93469494558756) (lf 7231862348606289805445)) (node (lf 12148056197) (lf 1116987273641295896) (lf 12148056197) (lf 12148056197)) (node (lf 15369576645) (lf 864790090273521716) (lf 15369576645) (lf 15369576645)) (node (lf 202317723713584) (lf 7231799291609604079624) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 2214731789) (lf 981879282806915083) (lf 909834889619652676) (lf 2214731789)) (node (lf 846773498580123812) (lf 123153758814232) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 13960249484) (lf 8855337975369133785142) (lf 13960249484) (lf 13960249484)) (node (lf 3195139) (lf 6272613637970259607564) (lf 3195139) (lf 3195139))) (node (node (lf 100066162565254) (lf 105557411708939) (lf 100066162565254) (lf 100066162565254)) (node (lf 169328347856932) (lf 8043681221830785957916) (lf 169328347856932) (lf 169328347856932)) (node (lf 2040009) (lf 1117024657037197370) (lf 2040009) (lf 2040009)) (node (lf 3391789) (lf 891817189756682260) (lf 3391789) (lf 3391789))) (node (node (lf 14966595743) (lf 136347495612427) (lf 14966595743) (lf 14966595743)) (node (lf 106115691372719) (lf 7379562415175108132908) (lf 106115691372719) (lf 106115691372719)) (node (lf 1892579) (lf 1026940568519524438) (lf 1892579) (lf 1892579)) (node (lf 3375461) (lf 7453223280784909303834) (lf 3375461) (lf 3375461)))) (node (node (node (lf 9731907717) (lf 8455913483) (lf 12349390886) (lf 9731907717)) (node (lf 12282355879) (lf 981884780365135896) (lf 12282355879) (lf 12282355879)) (node (lf 98530627489893313900199942) (lf 981883680853770292) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1666396739890462770) (lf 7453223270889304653832) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 11879587985) (lf 94566456066059) (lf 114362363281476) (lf 11879587985)) (node (lf 12819226795) (lf 8264916049926136627228) (lf 12819226795) (lf 12819226795)) (node (lf 16040714443) (lf 1008906380545622070) (lf 16040714443) (lf 16040714443)) (node (lf 3260681) (lf 891813890684928012) (lf 3260681) (lf 3260681))) (node (node (lf 85231410240267290920763402) (lf 131948912001035) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 828761849185206420) (lf 8486484144393913319452) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 794715) (lf 105561572687936) (lf 794715) (lf 794715)) (node (lf 3424567) (lf 828750302432985110) (lf 3424567) (lf 3424567))) (node (node (lf 53330676293657) (lf 1080987064931844192) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115691389089) (lf 900814491930394668) (lf 106115691389089) (lf 106115691389089)) (node (lf 15369535652) (lf 126452293746774) (lf 15369535652) (lf 15369535652)) (node (lf 3482023) (lf 7453367395972985421850) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1204363) (lf 3441023) (lf 104465953980448) (lf 1204363)) (node (lf 3422871587) (lf 126452293746699) (lf 3422871587) (lf 3422871587)) (node (lf 5570601027) (lf 1026915281496997932) (lf 5570601027) (lf 5570601027)) (node (lf 9076870067985174806694) (lf 9150612004428334268512) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10537279629) (lf 981870490002604060) (lf 936849889374634032) (lf 10537279629)) (node (lf 1400875) (lf 1026926274868150296) (lf 1400875) (lf 1400875)) (node (lf 114912455614661) (lf 9150611980239078457396) (lf 114912455614661) (lf 114912455614661)) (node (lf 16712130743) (lf 8191264170624869285896) (lf 16712130743) (lf 16712130743))) (node (node (lf 7748434236364146507923) (lf 1080962875944468532) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953460909) (lf 7379517370382741323804) (lf 12953460909) (lf 12953460909)) (node (lf 16174948497) (lf 981894675969933370) (lf 16174948497) (lf 16174948497)) (node (lf 3408153) (lf 8191029990041315360788) (lf 3408153) (lf 3408153))) (node (node (lf 2214830093) (lf 105562176995392) (lf 2214830093) (lf 2214830093)) (node (lf 7010591510958326464662) (lf 7379508371979579588652) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1008928926708908190) (lf 981894675970048072) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3162439) (lf 909831588400414742) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4630683653) (lf 98965106622488) (lf 8191246169420499304480) (lf 4630683653)) (node (lf 55528357404677) (lf 1035913683047514136) (lf 55528357404677) (lf 55528357404677)) (node (lf 55530236715013) (lf 819754096684089396) (lf 55530236715013) (lf 55530236715013)) (node (lf 69826438291535) (lf 7453115184498247565320) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1302667) (lf 810742494416699403) (lf 13154844740) (lf 1302667)) (node (lf 1351104630041640972) (lf 131948912230424) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1794251) (lf 8043645207327418089526) (lf 1794251) (lf 1794251)) (node (lf 210015244697694) (lf 855766401967898636) (lf 210015244697694) (lf 210015244697694))) (node (node (lf 47830433718291) (lf 1008906378532012039) (lf 47830433718291) (lf 47830433718291)) (node (lf 3691405347) (lf 1116978477548388380) (lf 3691405347) (lf 3691405347)) (node (lf 1728661) (lf 119855223881786) (lf 1728661) (lf 1728661)) (node (lf 3162407) (lf 855774099086278676) (lf 3162407) (lf 3162407))) (node (node (lf 846763051944411276) (lf 119855827861590) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 172627285393450) (lf 9150404810258172526636) (lf 172627285393450) (lf 172627285393450)) (node (lf 17248821409) (lf 9150593976835685220424) (lf 17248821409) (lf 17248821409)) (node (lf 3424599) (lf 6051252716781923729434) (lf 3424599) (lf 3424599)))) (node (node (node (lf 319495) (lf 123154362794008) (lf 999900283352629284) (lf 319495)) (node (lf 125906229502117) (lf 900818886352863256) (lf 125906229502117) (lf 125906229502117)) (node (lf 1613957) (lf 8486367063997741006900) (lf 1613957) (lf 1613957)) (node (lf 132507191877809) (lf 82472499068936) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 3288473609) (lf 1008900880973791243) (lf 13289111622) (lf 3288473609)) (node (lf 846773498580074636) (lf 125352782102552) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 7449747535) (lf 1008906378532274230) (lf 7449747535) (lf 7449747535)) (node (lf 3260675) (lf 7453205258689818394636) (lf 3260675) (lf 3260675))) (node (node (lf 18143619768329) (lf 9060401210) (lf 18143619768329) (lf 18143619768329)) (node (lf 103916265447603) (lf 8855337961075482624028) (lf 103916265447603) (lf 103916265447603)) (node (lf 6376087635) (lf 8265042170506912530496) (lf 6376087635) (lf 6376087635)) (node (lf 3178801) (lf 107762072190996) (lf 3178801) (lf 3178801))) (node (node (lf 12819095703) (lf 1008926172627337306) (lf 12819095703) (lf 12819095703)) (node (lf 105565935550622) (lf 8412580083304722071596) (lf 105565935550622) (lf 105565935550622)) (node (lf 1859747) (lf 119855223881814) (lf 1859747) (lf 1859747)) (node (lf 3506533) (lf 7453250302382673575962) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1138699) (lf 810733704162213916) (lf 8781541983078813581350) (lf 1138699)) (node (lf 11879637157) (lf 1116992771199516696) (lf 11879637157) (lf 11879637157)) (node (lf 127007486173379) (lf 1080962874132316212) (lf 127007486173379) (lf 127007486173379)) (node (lf 1859795) (lf 93467615510536) (lf 1859795) (lf 1859795))) (node (node (lf 1204243) (lf 98965375107124) (lf 8191291226307494019142) (lf 1204243)) (node (lf 16040583343) (lf 9150359765465805717532) (lf 16040583343) (lf 16040583343)) (node (lf 1712209) (lf 8855473083357955145782) (lf 1712209) (lf 1712209)) (node (lf 3244301) (lf 891817189219811340) (lf 3244301) (lf 3244301))) (node (node (lf 120407194837147) (lf 9060728890) (lf 120407194837147) (lf 120407194837147)) (node (lf 30239992635415) (lf 8486511165991677591580) (lf 30239992635415) (lf 30239992635415)) (node (lf 1826911) (lf 8855419045659984740416) (lf 1826911) (lf 1826911)) (node (lf 3359035) (lf 7453223278585886048278) (lf 3359035) (lf 3359035))) (node (node (lf 106113677910173) (lf 1117015860944044043) (lf 106113677910173) (lf 106113677910173)) (node (lf 141300197744801) (lf 1035922479141011500) (lf 141300197744801) (lf 141300197744801)) (node (lf 13208400242012121219142) (lf 8412724223781565628506) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3424627) (lf 8191264180520473935898) (lf 3424627) (lf 3424627)))))))
set_option maxRecDepth 524288 in
private def p34269 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x435e367913e891315dc0fd407580be01d424486f10bf2204c8f14481a2aa098a03ac06d00ea00d4245848121ad49862de8210a4bf01a4244525d8b6e48960eb85a48e5302f42d24415a44a1ca2207c4150d6e103a92dc58917f1496628b84ce8e47204c39152578ab20eea0a4c10102b6052292ac08b03ba4932929c1d301a112ae02484aaa33f0ae406c919e84db017c1364709a3de150a059c7090165494625684ce8e7f035c39f524f81f613b4068524d81f613bc068524b86360342924c31d01a11c4e3f587128f3f1e7c37847f98ff21e5c3ca83eca48f063410652458112023c269426f84de02ca8d0c2e723411ec640a87b0a48703dc10751cf8166473c0a5439987320f92920c37d07c948fe0178096a3af1bd43a751cd80b6057c0a547038e0602ca8d3d1a704d946ce09b85428ffb205c3fe86768e3b016c38e4481884e12023a3c05b00e91c76019806c8013057c06e82e300b61c743e9874704d6002400291b28e3b016c37c871d23ad09be8e6826ea47b1c6439351bd801e02cc8de86d6a4771f4c3a95239871a487291bc06503c2054a91ac22305b548ce08681508e0b1c14059523185e6198a917d21f07d948b68fe81f8a4571bd437f522985e20f82913c81d0f03205c3c052258fd61d42911c1db05f60f82910c7530fa61c028f4c08901da0b448f4521f90121e42371c6e30f6948761fa83dca2e320743e1c8170f851dfe8b8877e9013202c404470b8e1602ca411c7c10faa208a90dc15b06b1450619b83588e971d2c8a08310a4330fa48bbd1770efd485e27784f509a548568c28356a427146c33452118d26162435f520f866e0d5a906c1db07c9482e3b8879710224462904c68923e1481e19e83c0a33303ac8cc5205866e0f04377c6ef0efd480e27880d08e1b03a4386415180ca077c1c68150a3f30fdc078820c8e8b0cdc8fc427180be1c243a280b30c7e09c2900c2a5016646f43a651ff90261d2a3a1c8030e8547f639a86f590061bd28f6c05f23d947ee02e80b3239e05328fcc357045a0f028fbc81b0efd47d604082b9012d47ce06683e4a3e3461435451d58e9a475418951ef808a44e28f6c03100d91bf640a86fca33b467418951eba23a1f5a8d6c677235a1f5a8f4c04d01554776042805f043a477415291e78e82479640a874ca39b47343a151cb8412105a3d3c05f23b91cfe0e281910166025438188130df51c36044804301551b9657d8b13047a2e1a371c0b30dca1c3236ac73f0e8e1b5437186f10f4e472a383c7070165472e8e580708f47200c3d151e38e7e47728f0c7470fa61e9a8efc4f50b4d477610e826ca3b703e48ecc5bd0425475e03680030291475640a8760a3a7023c8e8c4eb01a11c664018718a39f1c648e6c8030e0d1d963718764a397001c23c51c9889a17c28ccc0890362466238ac8130e291b6602e86d8a38f017401980dd02be466e03680b323361bc28e2c7eb0e51470e1be83dca383072c0a451bf90261cfa392c8150e491e7e409879ea37b205438251bb83aa46e617883fb07c146de39881fa830f022c0c346dd83aa0fdc1f046d9820e02cc38187050e0e1b5436c86dd0e621c9438c81fb02f216040a551b5821a054238dc71b0fd61d128d9c14900da46c638a88130de146be40a870ea35b206c3fd51ab8dc61d1a8d4c2090b85469e3a380b30dc61c2a8d2c38d23470fdc1ee418b8116062a8d0c21d04d5062e08a818aa33f0c448cec0b30ebe466e4098702a333012c0555197817202ec1f2519587661ad23fac8210cae1ba637487f4a2cf09648a3511f8116062a3bec689223d0f7e28a866287bb0f7c06583dc8ddb1bb43be422da2ce1dfa115c22b045a1a128adc3cd22b5464e40c9174a3231a248c588198dde20628c7c09f09ad463634586a6a3171a2435f5163a2c61dfa8c4c337230f1aac1ac9185900e1da640b87688dcf2024373879107d11eee3dd86ef8dde2014355518387a21ae28c0c69708da152a8bfc34706e945ae0f1916b07c145f60908358a2f71b1435a51798d121aaa8bbc6ef0f1945d634a86bea2e707dc1f551718dde1e341f5516f87d60e148b6c78d0ee7206c3b9516b819e16923b5c76b07d61b9c3c851699032459e40d8766a2cb0cd41ac47ff828a0e12390c7ff0ced1bae3758720a2c7206c40251618dce1ddc1c2515f90361eea8aec80b0ed5456e102809f037945660a2854ca2af0bdc157515588ba133a3ccc441001e1e6440986d2a2a712fc26751518d7619548a7c81910361fba8a6c6950705452e11182c9055d45261b481110275451e1da914587920dca8a1c10d02754506409875ea27f0f2c35c513d817a0334107513b80d2120289cc06301e201f289bc7eb0e35089e06180c90055089611282270d0944d603484f3090144ce27e80d0a26303c410ac063095a01f2108c21501720842897c0f706611ece284879f10261eca896c2f30c9d17062e086b88b7316e435c512b8d9e1ae22d0c4ed00d2127c21384828b3b1684066859c8957018c07a84ab00f944a61e986b8a24f0f3435c422984520aba892c6a90bce448e40387d9902e1f62890c6830cf607640ed83a2a23f1aa435e8805223b206c40c511b8d1a1aaa88cc68f0d55445e29a853700554456355866f06ad444e185865aa2230cf41df510f84520bd413e510d86160aea885c46d0929) (ReplayFast.packedGroup 6 0x17c04282b3238e07b47b4810302b605dc01e8179077a091436d83850b8e14bc39144a583ce087402f82e1010a1b7415282b10566494494c804300fa12ac386828f094a419c0c68f4120d200fc081841b02561c4c36f52518562079c92892999cee013405581bb07a24a0631785d10bbe098a928c04324a201f236ec21d05c21d3c3a1826b06fa038c0e287510e6e1b74724818f03f307e437cc3e707b91b7610e82e10e9e1d0c135837d01c6079c94083dc8c6f06c410645cda1020874170863701be173436e92991dbd1b762e686372102439437c80bb01be087417086dd1df24a6615a82a524761c043ee528d83aa0f828e1c06d005e3be2788c21d237e1d36135837d07b51be62e686372102439437c81d501be0874170874d1df2075410e805f010a0fdc91982131d82072c2de85b71e1e470c78851a38bf2497c78546f9a1ca07542e68637210208743a68eb523460df48d091ab0df249bc77c815d071a3b028d1d081043a18dc87281d50e9a17348d18ef88e9b037c1708085056a00bc3a6527f836e1ae409b83f90d660eea92bc38d247f077c0ab45cd8b9a411a8f0c36f09020b543a5d1e10d71173631b80df2102087404290e503aa03ac946874b01d6075406f8f4f0206173482e927f247e49fc92b5297844a098a94ac20d036a204a949c42709054a4606f82e10566475a946c1d507ee03ac1069279836a48fe10988138b7e1ae231bd08105c2439491f86371dbe39bc15a80d9102518de31b80d91e2518de10e805f05c202149468e3f056a1f6c15291d50bf21d3c8f2923b0ca21d0c380826b24f20df48da8e5903961c1426c86371d464a3e17f864ea51b432c14791f9031a4a2291fd047247e3a82945c38d07b9173610e805f05c2021415991c7007a1f6c152874f0e761d0c36d8245048609ac2e683350d320fac3c787d90ffa107c2f2523fa1ca4204945923ea4af0ffc35c523f852a03ac021807d03aa087417083f723f248fc10981b1054a3da43a7906f007a1cec3a1824304d60d4c1be9256a50f106c23c5283841a084c0da85c0a4db1454936481390264a0a93cce3f24f24a1c724528b851e432a944d1e305c241bc8ee8f12a50f00dc049474ba33206c4158874b07ce0832942c5170cd5475617091d505494a0e805828f20494a0604283e70e960ac438683cd037549fe02680eb05aa49f60da80aaa38713743838743238609aa932c025022e0dd4131524fa3421c6c8e0523f85660a3c83752218dea01b2902c1c5031e00c491647238dda19da240c04b027602ac01280ef0901122603686f10dee1c8c39b848902f147861fc83dca3af086401982a523ae01b2387c0310e1e01b28eec03904324736049922105491c46388812aa38f021415982190e9546c61c68156a34f46c4036481380720864152923b0e02204a216c79507d510ae216842b0d09467e0e6870290370e0c40bc7730ecd205639d874e90270664049480b8de61bf404a4803854a1d3c3a191a09003012c0d89264874f49ac109439f873e19f41d347fba3c211e236cc1cd0db11d2e170874a8fef02048cf47ed80be469a137c05f04dd1fae347920484e30bac13846d580c21b523f3c1c7238d05260e381488fcb01a492747e3838e4732004c1c700111f76040923e8fb70b9c8ee407180b601c2036c05b00d901ce02d807280df016c037426b80be09aa04bc081012d0a9604282a482f3020c0bc417b810605ea23cc06108f1024e0408092896b021c25a447780c211da23dc06108f5053602e814c829701740a540958102025204cc08101310a9e04282a68e43202c39047d590161f923dfc80b0f7d1ea640587a88eef202c3bb47af90161f6a3abc8170ead1cb640b872c8a63200c29846db90061b6a39dc8030e751c4640187108dc3204c370470390261c0a369c8130da51e5e40987ae8f2b1e5c3ca47898f2e1e223b8c7970ee11d763cb875c8f8b1f543e247c18faa1f023d6c7d50f591f4e3fb87e68f571fdc3d547d18fee1f723e3c81b0f8d1ed640d87e28f171e2c3da47cb8fa61fb239ec7d30e791f263f587d08e6f1fac39b47b7902a1eda36bc8150dad1e6e40a879a8e73205439c4677900219da3e3c7fb0ced15f63e3857c8f731f2c2be47b78f9215f2298c7b90a611b863db8530801f1b8400746df8dbe003a36dc6db001d1b5e36b800e8da71b4c007522d81ba016c91651a180be46828e0c10700ba470293dc36f00a204ea0bbc1c502ed47e60ea91f8a2af02348ab514980a245228a5c08d229509f6033827c855f02341574229811a08a2241c06909050566032815880fb018c03e40ab811202aa0a9c06502a5061604581848313022c0c4448580d21212243c069090d44d62179134a2630124898510f80ce443a3a5c74b054947b6071810302c2063c01891eca45b48b403652799c92065471f51b583a601948da41778106040c0c78176a4ef17740155275821a05560328154a4e71b4435c51eda3da1c3e37988150e1e04aa938c76d0eb71fdc3ad526f81be47b2936c6cb0cd549ae20586b8a4cb03ac04480ab041a4994934c3cb05ad499e0e9815780ca055a932c0eb011202ac107820d05aa44aa931c3cf05ad491e9238191031e3ad2923cedf032a3ce23a9c28f1dc51d36152874d0ea620543e987610e020c4404983e7248d478e15a82b31dc5)) (q (ReplayFast.packedGroup 6 0x644173809920c60a2c85744719dc60644805446f83a6101c106407582524204173821d001201d42378f01005e01b437886f323fe1bf4153816d012911be8db82e7043a398c8cc8f59020600c403686f10de647fc8d782a702da04aa03ac009210204a423780751e0200bc03686f10de646fc37e91a106fa3a8c7ac91b5205a11ae0c88094877b0b9c042805f0e9e479437a87430e0a01b43a387a709b200d4017848b08d617e478392931e1501d60049081025211bc85782e71cc601d4816813d060210647ac804b015606342388e9f05ce087438e86f1237e47fc8d087a7054e1a641de8385091345b41f44471a45a0a2c01990628833040c018818f091101d603282e7043a021402f91991eb2040c018806d0de246fc38186d30f4e136420c847100ea436a751c195012911be7cf91c1215e041c2378e9f8516418a237c2e7043a021402f80330e3a1bc438a91bf0e061b4c0a587a709b2106423785f924be436a731c2b105a2475c8314129a10200248e381291cc5396627484dd2006197c7fe4129825202e407982f107c20fd47444129a3ba04a4252ce5924723a22094ce8907ea0bc4173821d010a478c737923302520a941588331094a0f6c0f18e9f0db213a426e8ea30cbe3a72919d1e3032639ba8fec5d10be147e61c683daa3db07140e58f788e9b0b9c10e808500be1c1c3a1874ca3c707541fd82f107b60df49274e639cc60a447f451e18012477614890caa38f471c74851cd80ca494a8e3c009052242ba8e0c1cb1f3d46de0e2902c901700bc40551b18cc21ae28d5c0d5005e01b28d1c2f103c6493240ac1e31fbd091610c82a5102a0912899c64f220f175c31750ef883611da855c64701a11cce0fd80950dfa1cca834c02f032248b27efc2ff22653e2e2e8862e9e8f175c30d4f4183be3ad608681528e0347f40fd45cd89f244ea004d0cb001242aa04cc2b723b9002600490e52102173480080990e023bbc75a816102be3d1c9198f8a9d6b00bc0c880e31017202c0364753866e0efa380c2e3043a1c040178fde8e0347b475a923305c6038c04181c51d82041c23a80351e0e47b42a08eb488eb057c10e805f00da1bc438a91bf0e061b4c3f187a709b2106423a91a28133426c7a0821d01c60b8c38080991c7d1c0610e80e305c61d4c04cc2b503220a9491d870101311d4e3a980e3046a471c0f692889e83038c0f390ef20d2441c7a092331d8206441479288a20f38fc72c803724663922877c21d05c6441c8d54f4185c6491c8778753006e0a3c7a051ab81c638fc15a819102520a92883c0e305c60a3c8f18f130322477483750ef8566477401e8eb4a0d308741718f131fbf038c0c882b52399173684082e3001243942e68fdf1da23f2c10e82b501b20a9491d870120d21f747315069851e47e47eb818d23b917362e6909a801300248554f7389da44ea73bc35710031da43a5c78f07d10026004909a8e4715d42d346dd817602e41f044818de249ba0bbc2d50d7104a63a786dd0e320df48e04009890203bc8408e7721ca200407180091cc604a4796804b24663dcc0af81c70e460ac405581b7099a3fdc01a874b00d9002624080ef10024204872817720d248cc87d80088e47038c10e805f05c2021415287db0e9e47942fc86f50e0a01b43a384d9006a122c23584cd090e43ba004d23301de3ee4919872300960ac4055800906fa49fa391c1c501c6087402f82e1010a0a943ed874f23ca3ee42fc86f50e321c1408387e30e8e136423a848b090e43f21fcc3f90d711206800872301d6441c84090e502ee41a4919848121f7057c7dc4481a0d24a4487d809f056248cc05c80bb09023dfc920800889030dbc24051078b9a3f2a87dc1c501c6087402f82e1010a0a943ed91070e9e47942fc86f50e0a1d1c26c846b0916121c87d47238e464002094c21d05c20584018926f25221bc43798fd7237e47fc8d7804d04d61e9c15282a70d320ac43a2833d01560f040c6878302521ddc08083848e47200484090e50e4605da883c2e1010a0a948ea874f23ca1bd438285010e8d1c8e170906924663ee40af800925220df4837927f0e451d2e10e82e10de246fc135837d0e9541a68f68f689003420410e82e11cee43942e68e631f9607541fb820d10020634796928b00623dcc0ae8101252249bc37886f323fe46bc1538745025139de8558e772135419e38191b69cef400403581769007114426746f9804a098a0bbc5cd210243940bb86f9017602e405e80e901de3a7407181c5043a017c170808510061c2c8d5924104d5200e26e8e9f0b4e14fc2ba46f9a1ca42042e681770df23a82391c04b043a02ac8f082b106fa200a37cc04b038a01f414784af01c6087402f82e1010a1c8c37c8e768e470b843a091e50e451be6071821d05c209ac1be910709b61be425390688df31be48e34e778e1648ec391c2a5056641ba389c1fb0e221cd22c3c5870b061b7e0a5923d02f11b760e287510e6e07e20bbc177017203a472486dd02b646c472c46dd817202ec1f284a586fa0e349278e5882ef079c10e82e1094a05dc15282b105661b747248e7702b6013472c80ab071a06ec1e683dc8dbb0a3c7a0815b24ae3dfa0bbc21d05c21d3c3a1826b06fa05dc724815b247e39620bbc28f20de0b843a787430f4e087413586990ea2471439d80e3038a) (ReplayFast.packedGroup 6 0x1ae27f4c77106ad3f7e34085f49faf19cc2f24f118b1a15a2783cf07100e1e047884fcb8876454a7dcc5330a853c4678889749f2f1a242e884bf0ade3e5c3144fb788ba150a7d7c6cd065a19927d3c3c904b20dea7cfc6cb0d713e5e3198f7f8afe1aea7bcc33507093d9e1e486b89ecb0d1c1bb4f4f87920dd27a0c4bf0ae93ce622e85f49e5b043c0c24f1d8f0645748a04f138ba218a2788c083010a0f0a787c4bf0add3c2e35b86629e0f45e450f4ef98d9a0cb420b4ee385ee0f8276fc6cd0d713a7e74f83589da310ec2f24ec1826a150a751c5d50ba600aa74fc66f0d553a7625f8e918a6615ba737ce3f0b85398e3558e49a43e0faa71fc207040203423cfc13706f10af618582bc8e9b1d6c3c247478ba217ca38ac33707891c1618f84108df72024355466185ee48322c3c08709c61c0a252c08901d6034223cd15b079a034404481bc88eb109c250913a88e31bf43d0446f88f21e7c0384149806e017406b846f02921c5437d446f8336024a20cc5d70c5110363cf806e87eb076408a818487b7046c0c243bd821e07440d28184812f036c01d8096815f06140c3811d0add0266159821923a90026004909a80e71bc4038400980e6002404c80d3015e037407080d5208e0ef41ed83f50b0e3be21fac3db0e9a3be485781d307f64a0a1edc40707b60fd42de821303aa3c021fad19903620b4c38243db881a16f410981d51c910ef678790c9080e0ef47db815d1eca46640d882d3102608421ded1a521c102be1de809900e6002405783db2196034c1488e6f01ae07cc0f581f51c7e012c1488e9105e20fd43308b49015616ec3d343db894a0a4425780d300fa010c23a43bd877a02640698009015e16f485783fb03aa084a1dec009080e47842388e90815f026400480af01ca1d1a057c009015e00241ed841903aa0ef220cc40724520ef2057d025052239ba04cc099083201cc00480af21ca3d042374e5983be054a3f2c1e30b491c2e05481bc8c0f177c93b44dd89de1692237d0fb208d07e6303860d0d09070e2998574815f137423780af03f2070a26ec46f07ea070a237cf4f02c240920e1cf5902c240b2057c0af1ef2058478e40af82ba057c79c4099a00200242378471001201cc8408419015e11bc0e190af05ce16f404c821088df0fec23741c3801201cc8408419015e46ec23790af05ce087402f80850fca070c0eb90e121c61374385923b054a0ac48cc8f0105160adc83147e581ee0b9c1068099831a06c404c446f880e42ba057c0af0e9a074c8dc90af015f11bc07b8407015e101c3f281d31c933d640ae8f9e8fcb03dc8ec446fa37611ba3a6c74d1f2d11be23790ae8e9b05747a7446f81ee101c23781d504260bc48d28fb903aa072c0ae8f650b6e1d3426e8f6688df0b9c2378f591e02065404cc28b013111be20380f71eb205747cf81d324f211ba3d3c2d30d7112967378e4902b6129474840999e02026483147479d3a0a4486445c1886610c4342440d83a64762057c1d523b101d61e8837280e7426c03a80af2102002420c80dd01c203542068fcb1ffa3b440398f2d0b0f46640d882d30b8210141084073811200c47f882f107f607543f28f111ff21bc4039848f099a3fda206c075083203547898075083203740698009081a1d1c2c390468cc306dc330458787f6161a3a3c40d00ea106407080dd0012411c8cc81b105a643848578705880e1704108440d80ea1064840800921ca037482380e1015e10347a790c905e2075404487e5015e0fec78886f1006201cc860848f099a42e2206c3fb05e2075478886f1234a103401880730e0a0bc40ea80890fca478c7d7848f099a3e9a382d1a523c63eda206d1e31e39101620684050d71198635c866101520cc237ac4ed090518de25184868b0f075431b44759df2035c812447183aa48a220cc00923ba3a821edd1dd1d110ef61488e9083f30bc40ef91f880eb01d484d4129868e0dca058c4a700f901d68408009025201d405881f91da200bc173821d00da1bc48ff86f483f302c47f480ed05e20b9c1fa828b1fae1c740fc86f103863c420fcc2f105ce021402f91d70e3a0ac437883310e063c4472c81e31ffd02c60fc81c503860bc405883bd1dbe00bc03686f1237e49048d043bd81620ef40fc81c305e20b9c1fd83da816307e48dd80ed011207340e280b103860bc417391ed208a019474f8fdf234613e48249043207617f424886d50f4d0ef60fc81c305e20b9c1fa8f110de21c7438241f983f210641de446b8de2137438143bd877a470c37986fd1df24094017846a883307e41de82f105ce0fec0ea83db9e221bc48e143bd85e20fd491c83db0516087417383bd054a11d4042805f08321bc437b87031e221cdc0f1900b08e23dfc2c3906c88eb0b9c0428033056e3b0476f810708e9106638e806d005e3b8a1edd23907ea0bc417381d51e220f6c14586f106fa1c749278f7e83f346ec17387470de208748ff82a505621bdc39b91bf23420df4731902503f210647a741f981da012c055818d03f13a7e03281df01a1398e3a386f1237e46841be921c8b0f07ec08385868e8f1c7403680310e0a0bc482e91e91ed206dc35c83fd07c20f740ef837d249e3ee2382c28b20dd01d603a90008deb0a9415b8fd705163fa2200c4010d7101d6840800900ea03b407b8f01205a))) (q (q (ReplayFast.packedGroup 6 0x215a37bc25f1fbe0dca23bc06700ca0d1c1d2406f8b9e186a003c6f70f4a124423b800700dd483617187ec8dab1b54136516f839645ba905d16d07d547fe33f8683046547e60ec8152a3db0bac1364043808603a403e51e5844e120a8f1c4fb0905478632585d70c290e6617d8398a3bb1b6c3a782a4a3b3072c083814ca3af10dc34246df8396041c0c7815b0dbd471e0fb91079c921ab2850c1ad1e5941a62a084d69fd301940a9801f01a13f6e40387d90bc93f5e339835a9fa70ee44624fcf897e13527e0c5cf0be13ba67eb83589d7312e42694a018b76135a4e4c34b02620de222dc3d301520b6a224c44908b600aa4e1c08f011a441a4a2c3010cad23863d787f291a71a74462c6c90d6922e67f487e0913302240468fc0910b2214004488d8112023412f82dc910b0224046831f04a20b6242cc25106f50026004888512da3abc446857910b122162bb88598386259241ed08d1dfa0ad485140098012155400488851f9e3abc2bc88b8801322140048a01038615dc4f3459f85723ba2004c83d128a002442c83cd018602fc044808d0116070c0de88d30b3e3bec84582b521660fec85048598012251441e81c31132030c05f808b1386167c4704009811e022c2bf8573128a20f47df89c30d923ae4047808b011a00242b380bf016a022c4e48899118a21627dfc3cd11cd25167df857f128a3f46047808b0ae53f0e0e290689f7f20f406180c1017e3ca61f285a521653ae6060802104fa3ab634e86b4928b25144ef858913d925162c0858d140d24f60a28f9a91c305c47f64885907a23847568eb91e5222144a286cf038624f40b8808f0112004c046808b1fb63b2c15b8fd31ece4a02794c8e11d5a3ae434781c31e5215e44ef86cf0d720f240e1890f011e022426a843b08ba3efc4f04f299e521a3c04780890d720f2443f84d5087611744538fbf847a41ba79bd11d0d793ae675789450d1e3abc1e68089011606fc09081372312245a756c57b1d72070c7568577113d3ab60e1808901160f340df8121026e15dc756890e9e53030c060808f011a1b34762d1330c593ac6196866a926318cc35e48ff8c8a1992479cf351e52064475848e1838623642bc857710f63abc47048c5841e07bc7e248c1900e1da48a0483d877223cc49888ff1e5623140e188d9107a3abc2bb88e0907b0ed4460883d067a3b1443d4f318bce3c9e3e8876c91ff0ee447f88f29e470f2c044808d064e0b6a763c335024e0d62755c089011606fa498c3b911e63aac47fc8ff12613abe1e680890116471a47fc3b5109223fc19a8eaf111a3b16093920b06b13abe47f83350112022c1e69119100e1da47e883589d573abc7554eb9838615dc49e4eaf879a49ac8d24eab9d56100c9354eab876a0ee4479808f011a3aac442887f1f16229c11e920b241d3ab690591409d57007c00983b502760ac40ac808f01120234010808b1d5e3ab47558f231d723b140ad88411f16098c433823d1d8d3ab61da81710386243c0b8801f002604ec158808f01120234010885d1f16049c13189e1047a3cc40c88eac9e470ad415b819b1f860a2c7df4eab8112022c75582b5056e3c9c1458f229e67201c3b4920e9daf023c044851b09a53abe0468f371d5e06440ca8f329d5f3cdc044808d1d5e063c76b51c7841206f27e8c121037d3c9634d87fe91e725f44798f25117205c47e7c9e70387023c04581c29e4b0f34047808b234a0824500857723b123ce044808b1e4a22e41e683b5124e47748eb88f3238e023c0468fcf047a3e2c5094fcf811202340458ec71f9e0ad47e851dd876a023c009808d00423cac7c58262a3b3070c4f351d7879a0224046808b05b2471e20381bc9e4b471c8eb818d0112007c009808d01160ed4439813b124e049c7558f23056e3c928ebc18d0112007c009808d01160a2c1da88730276249c0938eab1e4e0ad479251c791e602240468fc111e60f2c044808d05160b6a7e0c31f05b13cae1e58089011a3caa79bc089011a022c7648fc103363c92795c31f05b53ace7598f2a9db71a3c8e34eb39d663cdc0ca8edaa39f1e043ba5161a2c2207a795cf2b1f8d47068e08384a38f0e148e1c6ab23831bb440851b98af246e28dfc52509a546e62bb88a4a36f205c1c251b58d1e0cf48b751a58112022c0de4159803e02fc0ac51a38e42207a4bac3cb12e93cae795819b1d993ace0c781911d6508be11782310d09466602f82170da5448e27184210bfa11ea88ac6910d7943ee0ea80d0a1c713ec24350e185da0b0c86dc223055d42e677e80371ea9426e4049114808f011c03e50818c6a373a837c5ed22461aa2836c65720c71ba4406505d9c924462206c40d08ed1c4638886fea093488437f504781c21c72822c08d05ee034208dc11b223d410e36b86f2a07701748e7502580aa00aa805c5d90d421a12801c3250796028416d500185c2086415982a49fff076408a815889f313e42434ffd89e63ff2783c34707a20dd250fd15d0f21286605481c094130bc41f249f58b8e179a4e7c7b50fad25d618f8416923709441b948e78d921ae2455c8e711563c1c50c857b0aaa27d2473cf071432239c35c86c713ea25d450f8083010a0f0c3c488252422273a473c083010202141e983d111ce246c4ba8337078a1e143ad82bf046a08f43a38a089ffb10bc2414ff78d8a) (ReplayFast.packedGroup 6 0xdfe0c880631d1e0644034806306fe3a6a3e0c4d70dc716ec35c43a7a06e3b721bfc4250702064437186b90b760e9c2a3837e874f01940318e57091a396a1bfc381032210941d386e30d721b3c35984e5039227641bf89d48f43018c7ae8e4a86ff261c415805910ae07cc1bf877c8dc701940318e5f0a8e031c031801d0dc61e847278e41051640dc74082af11a20ad473f47a180c60b5476e8e4e8dc7151c0318e4f1cf217dc1b6903711a2242c11e89ca874f064403380631cf906463718035074e1094062806900ca1e843e085a90b7a16ec40580dd0392216c7a68f950d72204c75b83cf21423b743808fe703223bda75bc01b002204ea409c06500d23e5406e881290b703742dd85a900d2019400d80111ec63ed435c836d0276204e0c68700901701a482047c18f420e9c24580c9016e01a4292880b09160e9c1c0842500d24a6c0348f630afe01a4032801b00223ed40af885f0ab61acc29f86b910ae0db42c0813b10b61ec60d685708f431b8c24983a700d24402380c15f0e0201b23b0c76110251b8e1c083a700d243ca30ec80d0d590e9e248848f070243dc1d385bd0c3a123c1c0840102be40e21d3c61d0922123c1c0848b00ca1b8c7af83a702be3eb21d3c0c5016e1e8481a8761074d1e8606480b71eda1492371c069253518762128381091e1004211c54710ad10060328fac87031504212861d09ca43c42bf80c7018a02dc03380592466108c37181cf0a8e1f047b58f45098e133428d85bd1ed23adc79e808702be0e0481e8f2f1e9210041988a19015d1b8e0328f208847187421280650846151c7904423a466109430e848b08451006204840088471f0427280c9016e019c0328f6b1e8a3c8426384cd0a4a3da475b8087084200bc06a86e32246108a371c7a10f6212d2285c6e30a1548ce30e84910f8118762a0861ca3f7085c13551f18c6a17fa87fc63522290e060af8380a1eb16044ec50f18a823d5285dce431e9a12447a8438181ba0e0281ec0df05c61c0c81d86f1000601b281bc01b00220f3c1e9813a8fdb08743f65033847a0d747d4cf270bd91d8600d801106da06cc09d47398e721d8276ec0b700223b727b7c68f107f47c48b24425a4ae018c41f84250b663a9a212c425107e3dbc7d4848d00c6150474b4fa9907e018c7524f6fa55620fe92b842500d201947b78493091e155441f90ff1f6216dc81e815f10e2215c34686a7100a447435f8874907f01a403285b30b7a16ec8628fb3207e057c43888570d1a1a9c40388050ed2457c94c86b906da0d6441f4f6fa4ae10947d485b300d23dbc2a090b721753dbe21292571f5216d47b7855510ae21c434686b906da20fc8c488449f57409c24890229f53150487c4f6f8a8201a40328f6f092243c47d285b720653dbe7b790f51f5216dc0af90349edf16cc2de8fab02be40da7b6d2a12071202e9509040884b18743e084911ed63db42d9924c884748cc7b743818322202a1bfc5fd05d61c1c3d1847b0016109421191fb07020dfc957c6a70f8e2012956c77d13b14aae03480631d354aa62e785f2a54f1eb440752a58af622d2951c8710efa21d2950d29d22123b7a919c65f0cba3d2435c82e32466442479e523380b248cc0e3919aa53f1da41ae461d80d23d8a30cc61d0cf2186294ec0c5016e084a810cf9302be408294dd0bf091e431a7e4c48f21753b760db80aa8e23066c3884ecf9d9e3f240ca8edc9d9f066c0c78ecea53319d4337854aa067057c8194a0f818a02dc50752938d121aea948c4bf0c514a2e2b585a2a51302a426b520d842e4832507d109074d23be4778923047a283a941c76906ad49fe2e385e4918323043565279847a17b292bc48b08de156a920c0c5016e084c79a47118e220252794d0b71d0d39763b591409097018c74747c180c6393a237c84b1cba11bc3e081450aae24d41d992408f83397492b446f9cba031479480b704261f0406480c500ca16947bd4005801a001423752578aae26923e0c5570f8139760628e5d0192169492b524f80c639d2794c3b9249e155c7948850a4ef0f2c19384169ebb01a493b849109263d7293bc06900c6391c2468e449e6b01940318f34a16f124424990b6a49f49ac2ab924ea4d71a7c1d888c4a49f493c1dc8f28a4af01a4031925322053ca672e8063249a3ca4929c4911d4d494624890c4a49f24d49278065077249347cd524f828a269273bc3351ced22e645c89f4a49b032406285a4a48f1a44826c63522a1397606480c50b4a397279acf191e6a390c03280631f7b056c7294f3580ca3c640318e689e333cd40af81611e313cd679a815d1eed3e660ae8f989cbb212c7de8e5d0d661ae272ec06322123a9c72e815f20993ef62ab884b019202dc03290cd0a4a1b1435c91091f7a3e6c0af9028a213031405b8213079a083a7dec0631d1939760328fbc9c9b01940318e5d1ce6056c7265083a106440c2fe91089e5301a4862484b8192031c062884b1e52490606380c500ce01941cf869f118a0f82425c8750d62212a91fd175247b0fa491cc7951049212e0338063076e3f4c1d9883f1096210c19a86950d7e207441287690f2a0d5c91c83e894330f4c50c5239846a0c0414b523380ca48760af81611e411f064d6885103ee260a3bdc7c10ef53f7e034806500c63e54743815f20451e96434885108da)) (q (ReplayFast.packedGroup 6 0x1a3c61f4e5b8d2a464a72bc10d24c9038634891f0800f0384003440789fe101a01cc03923e9109602f84249c9714a47884e4782c248122a4c1dd0a910e9e01b83a69c8b1b3493b4e4183a6054a1ccc1df0731045608a91f8941f0ed47d347dd81aa1f72446c2f722950bd61e7888c84530bd411449cb809a098a4b8c85b12e123461488666800b17f4002485b8106021438a484b89fa0be4068482f847a0afa413c6930d752066075927c90171a0430d47a58cb6418c35646d58d060e92002c0050da91e8e34b868d0d2638ea3d0c6a10909101e24884068f2f14cc2b8476183ba3cb2398c5db00550536344814c8e23427484f870f884e3dca37bc6cd0cd1161e08e856d223d152627a928a89c30f3c37b44b58bba12f4314446b87a63e7a211c1df07c51086110827c880318d435e881f0eee1f541c186730c010b5602780aa81cb1a2c2e38fdb0d5100ee2fe91ec803b039400e806500c600ec2478e5e8077039400e803b084201942488fbb00ca122c38884011efa0194266803101ba058416a8ec2884301940318e5f01cb0074210848f0922039487b848b0e2200ec210815d003a122c211803b0842057400e848f0062039408085a90b6640e406e879709c1108601d801d01ca10840ad848b00c61d8427f84b48843007424584210847108c2ad442181ca0074031876110ae16cc3d040e581ca122c01d846b0842057425ac0631d4a1c4473a4421803a10842aa8423884611ba235c48b08d616a42ad846b0b5216b4237446b8076056c42f85550076056c210c871003a122c034806710ae1e942a385490c3218cc3538805223a1aec43a414d90321aea072c03b029a056c387882701ca071c00e8491096a019c03183811c8239f42658ea108d63a04210803d051639e2235c15b05c61e8a210c01d0842018c24880671cfa00ec0ad81c701ca1c3c4138101096a3a041458e7923321cc44054381806e0e020a6c01d092212d40a68a0f249d05360a6801d0922018c4178e4108d608242c3482f8922493a415c74104d5204e3a0826c829b007425a8491029a204c884924e9027124435c924f08164a720a6c03b003a12d406d8037092204040318555249e16dc9298547018a02dc03185bf0b6e1ae4201820d031a06a48c1809507761bfc1be871923b205340e78e648f4703940e3810100b21e8c405c19d03f51f9e37386ac8f77071c071903a8f471cd439887190e0611a40a547a18a8e3a9a270c1c70202138438c873503f6066c784479781ba13348d384e18f4243e225ac03b024212d479a8063003a122c03284e11ca612443888f9889c312d401d815d109512d60318e8f003a01a424884b501aa4a6c86784cd1df912d601d803100da007424880690de21e5c94d90cf098e432c270842109691e860e7854702950076034801d218d1cfe90f86ac825715840bc401d891600ec955812b0e220072235c0c5016e0044106820f21ae02aa00ec01d083a0574413873f07ee4a742db815d00d2019c02c907d220242a488182e301c249bc0e7846a8e7f01a486f471d86160fb2388c0c9016e16f49508524880f43cc2499100803b1c4420380c7018a02dc00e929d041a16fc35c83d3055e0a2c03480651f6a41ac84b8f0d02ba0adc41c4711880e161e06280b7252a4a72271c1b50d7104ae405812b0e1e4aac2c3803b01ba00c4271841c8e1f16a43884701838e48b2095c58702564aac01d806500d23ec4080816101ba1c3a2c3c01b031a031401d8185031e01a47fd44e3838e1c02240c68d0f76152a23dc1c701ba1c02095c12b038e107603280691f6904ae955803b0916032405b871d0a4a04ac20e847b00d246c40b080311e1a42a41d3922b24dd11ee06480b70916149426480690d7246c432e910505d6058406e806900b243f4854858709011076034806720f904ae09592ab0076058406e803100d23c3416ad049074d04ae06480b709161c7429292ab0076058406e803100d2031c032801d099a132420e806d0de21bcc8d784e305aa0abc23d8fa5020204aa23dc03100d2019c032805920fa3ed487e9097020211ea271c0dd00d2031c02c801d0e7e0c8c32f82af09c61e84882858721f91e8617582e721311cfe0338063052d138e034806700ca3e2483d907120a241fc04382e909c61f9a38ed2ab0076058406e80310e3a1cce91087348e3b16a4955803b02c203740628069003607ec0c6871d030a3b3a38ec4cd09921b8c20ec0b7031a0044055818f02c2037401880c500d2019c032805900360b3416a81851ff23f547ee8ff51fb23dc420e871d0202109437947118b5e495a23dc41d08490e9e0cd83a6884b021410e86d6874f035c04a438183361cca1bfc03701ae1c420fac45d0be2064633f8542807710941c0819106fe1e8440992ab00c63a5c24584e5019202dc292806700ca018c02c801b0022106c7278e5f0a8e4a840e78e751cfa07d432f865d1d020b8c35c836d074e04ec72081ad010200ec39f8e6683eb01a403380630c323aa402c82eb0bfa27cc434882f08f61e8c0fa87069027064442547a18702064403480631d361d8674b848d1d490dfe0c8838100d2018c1bf88130f4239b43b08e468f43018c3d08e450ec239aa3d0c0630f4216f473a47a1891a018c3d087611ce1204e1bf8191070201a40318e871d0a39a424685bd1d15) (q (ReplayFast.packedGroup 6 0x4f160bf8574a7870efc91386c0a7831ddc40f53bd8d3e4ef2088c11102261a129ccc68927314efe05e80cd04254ef61a783a0845b08b490753bb866e0cd4659496992d216244af53b99e6645e29dbc065018a0f841cf53b58a7615c29d9c68b1bed4d1e3549179268d3ea67d48356a50708f494153b1817602e41f153af984608f465153ad80fa0a4a9d5c42709094ea614d804705294e2e349938aa74716349d14ef9876a3be29d3d0350ce618729d2d38306e54e8e29491588cef08f434a92a126d20cd43b8855f0ced4e8640f86bea73f1a4c41186baa73b1d74160539b861648f29ccc6930d2a338a9cbd2390d794e56927907ea72702f42d352958afe4a529c8c51d0a1e03429c7c68d1be11cc629a93208bb31764398525988a249629c6c53527094e2e88e858d0d7d4e26349814522ea208e411854c8c3b18742f352d58a2e4b5237dd2110df6207a1f6c30b222616c41f645eb8f5e45741ae8357024219cc2f58542a70f445c9c2c44b0a854e0e124825700554e06350827b0bb211f430d537fa24a4df611a9146a6f70cd434a8720a6f31d5c3c7461d8fa21872073c0e70ca60b948ce52af8d1e4aba290c32f0a42199a9bbc3eb243e446a9bac6950d3637a279bcf370fdd4dce05987c90b2d4dc605281c0a6c708f49b1536f82d606ea9b6c3b911a54dae2e387fc8bd710ec2f54ddb8b0a16246ed47f98a0a1fe292dc58524b54da68ba916923ad4d9e2c28589156d3f6e11e8fdb057d1d763ae87e08ff31fe432d53658616444c9b0d36107d1287e8b98a1f06b11c7e3b4871ea13f143484f5363866a22e29b0c6e90f254d7e0fb8a4ca6bb04640aa535b8b123fd29acc6911b494d5e1858656a6ab0c2418180b2a6a7072496f5063a646418c8c65351901a1f4c300534f83ee0fb29a6c25b0bed4d2e18586e688031a542005349866a1a3c1c153478d1632929a2c4ef096e133a9a1c4f50b4946fe044808f016a030c8df4851803a21429a0c51f09a54cfe2bb8acca67b1a24347868b1a054cee0a9839ea673175412585f4a66f04bc2a15335a666323c2c08c82a66716242c28c76a66307540dd51a5816a02fc10991a4a65f06ec0df80eb04254cb618583e8a65710e40155329a2d20d62993c689230d4c96350827b0b9e185a8bec5270cea45f291ed23d0d79209e2c68826a5271634949506da0da45e2991c6350ca94c8630d861709f644ea98fc2b30cad4c762bb8c0ea63716240a6517da2fa150a98cc45d1f813f6e7ed8758a62f1c3425853158a0a4c4e34886350b124542988c23d0d124a0a987c30b047a39da8c2d18506b94a0e8bc9125100e19cc941530d809602aa8b8d1710d7d4c2e3198664a3e316148f853098af62c62983c57b17d93fee09381ed1ff54c1635085db0d094c0e70685771c3d4c0602580ed01554bfe2c685851bcd4bf697e8e050af22e0a97ec5770af62de297dcc8f0aee326297cc0a525ef117c26b52f5990e15dc64852f3a5e62c3c2bc8c84a5e715dc2bd8b0ca5e333c42bb8ce8a5df2edc2bb8bb4968f2d1c2bb8b48a5db16b41f552eb8b1a3782974d15d0f5e0d6c97085eaa5cf1f542ff52e58baa092c2f952e383ee2902970c43b0242150a96fc0e324194b760f883eaa5b714cc02a92d980a2150a96bc3b9065a0a5296ac6cd1d611b9e37386a8a5a718cc1808668a56f0c0495b52af866a4aba967c46d259e1aaa968c7b510094b3e40687d30bfd4b362e3868b22494b2e19a86990f8d4b26197866aa58f1a2c61c5231a46219aa962c6a1074949be350926ea587032c10652c1847a485690a9118a57f0cbc06852bd8d8a465295dc32d0ded4ae628d85c2a56f079c1f652b58a36198a924c32f24914ace0f881ed14c94ac628b8662a32b1a7c8ca52ab89fe18cc33452a1847a475e19a8356886b10d48eb529b8d8a198a94cc6b5050a199294ac1e71ed9495e19a9256a51709ec30f527d89d2467293bc30105ad49be13d861aa4cb1a346bb5257846a0d5a929c4eb09ee19a2927c42d1049493612a82d6a46700744d65215866a4852917c2ff0cd148b62758524a44345041ac8335196948262bb8ac69ebb0f2c7ae520582e22d6a8fcc5170ab53f567ea86aaa3eb04bc0155185a30a1ab28f8c5891bad47b60f6905ca3b3117c76051af8f061bee34486faa34f0ebc1cf51938796239a891c10f0275441600e89b8930700744c150fd83e24172878c2f72197076c1f050a982d61c52850d2270d7d427e28c80d0a13b1b1c35c5099a45e1aaa84bc43b09fe4a2283fc6950d7941f6090816b037d41ee28d86cb1fb108b61168752a0e345e48b18752a0a348248a05049a2d21af281ec4531f8140de07c8524a06b48543564ffb8ed645927fcc5cf1fb93b3e18f8ece9feb1a4431a86ba85870a6c16182989fbb1a7430a4fdba2ba0d727ecc3230cd11cfe39f83ec9fab4a7c4034fb18b1a378a7d3c58d23213e962c291909f33287c1f64f71a43e1aa27b6c6cb0b853dae19282de9ed3032c1094f5f8e2a08b49074f5d863e0b7a7a2c51908ab115426b446188c209842fa4f2f8a2e114c2584f2183a20342788c3270ded3c3631a814c9e131e048884907803a241a76ec2550be53b3e12a82de9d8700744494eb783ee28b2750c4a30c313a1e01281849ce30c8416f4e6da40e39ae91386bc9ccf18d43be4e658d12) (ReplayFast.packedGroup 6 0x45043b389f3a23a48424e2c06900ce1a044bc91410ece447435d86330bfa187c50b496992460cd449ec14510af1a4c8b0921090630194418893d129920c64918a2700ce01941d2833326524842239c21b10e2215c237438f8af6086a039c96900e620c406480c50b4a11bc239821b016e21c410981f720520eec1c7902e906301cc10d883113aa261e00e89f2906301cc10d899312d201cc239869f043616244a980c5016e0194109885703ee05143588f7688e7086c4cc89c508dd01ce4b48473130e25a423980731062086a4e2c987106316244cf4473843601cc2d686871cc501ce8c889d912d202dc062821304361a1c064806900ce019403189c50d4228744cf85a5125220c443a81f7003a3dec808903f1ce6426409f847302ba037c0399184938b25a405b80c504261a9410d80c90776267c2d2887503ee40a2206c4e7042e10324b4ce51138a19ec4b489d9223600744038f2f137925a64b48a20a53b1e048e1c337078125a6728821b138a1a1c33d91c313b200744f7896920870cdc8219186a387086c2c489c51ca219ec00e911b238627ba919d11b2387201c797c7691e5e410e0908f8988a2150a797d14112fd3c5e2bd88829ca3086c48589290b1228868c889c584362714491890b140711bc2c4892893fb123c87b49e9843627a42c48585137d215e43a858910ad271610d801d138a27de23789f38aae27be4d28589137927164e283af129a21c419a89d5129a051410d868700d2019c51389930d46186431991610d7527164ea821b0192031c0628065138a28842d28a2713263e6c4388145129a1a8450b864f0c6a434a4e2c06700c60cb414d49ad88ae17c24c9ca270b122752489c9390b12254a46ec57f2321086e10d89c490bf1e54416c15b07d5086e033821b13e601a430c86331ca1086e10d882d13263c5c91989fd10be0ebc1d68913003a26b405b80c50426086c03380631f0e461411a829706462374797823d13dd264e78b923313fa217c1d78993075a244c05b80c5042617e410d868d0192031c033806313ee3e1c8c28235052e0c04501864f213218d40af8ea89f0f05740ad8e749e2f48cc4fe868d00ce018c14d83011e2e1b9c4c94f858d023dd633c83a49e2f019c031829b246627f41968a031cce27da4a0c3370f8d22863b4833722fa1f1a416c85f028a250220ec0352085086e91989fd043622844f9882d083901ce019919900e5228691989fd00d2019c30c86331141394691989fd11431df4501482d940617f43be421b80ca019c7c1806500ce48cc4fe885f0ab6122c0318e510d1a086c0b08f75253a0fdc7c2421b80ce019442f80691f12018c72880c5016e3c5c2a08f87083600d410d8913076a04dc4c98213114207b47ba421b90be019403180671ca248cc4fe882d018a02dc02c91c312820ebc4c982131eea3f548c381f304360cec821d04300e1470e19a91c3070d48ce2ab92328007151c001544f867a0e0a8d4c6cd064e19928b7c6850a7e0de2797c06900c63cba23bc6a108ed44de0c885f49d9f0f2c767400782b6001a7ccc0a909a93be61e48ef89c831b3c8d4403981b200e23fdc10d1c811f8e0e2916e8db3020c36c440d8bfa1fec01d4007838e4fca001c15f000e124489b87e30016000c20643259f32450218bc325062e0342a26c1272281512e022807c92370f3c48d54498be24b9422454478c661952a22c3cf0d71480e07c9202a8870cdca20c127230d3dae2c29174813b02747b5543f8c5608a430f5417a82e0f4412c85f30d021e7aa14c45d23f9505ea1492e5285611742e985f70be208d433f86810cf2150c097943d0056019406280c707c250dca0b543d8112023c26a543b8116023c2ba54398d6e19aaa1bc3a305020ea2a1ac5771b7d50ce1c78684a86302fc2d28fd0a85f0cdc3b5542d863a1924333542b8d9a449a8e4c6a104f64c822e9c5d3239150a6231934ca84f0a141d454258d0219e41d1542384e608caa10c7250de5507e3078684a83b0f3410481c0a837078c1f054198d42186aa0bc907220a007490a8934a82b14cc29b911ea8273b8c0ea81db03793da605d8f68a823074488f53d5869e447a97fd2ff27aa3812a07c08b223e031401553b38f464eca9fdc3d1038206f409693faa81b41249074fbd872a1a1278cd0611dfa0adc8464e699e3239a47de8e42a81711b46fe540989fe442aa03c2b307d1501622785350a85500e322862aa8030acc3a953fb811600aa842c22927f5415635b81c08b3f42142cf90548853023c21453ff8d6e19929fec29f07854fee89a8618a76b06049da53f985da0bcc31553f785da0aba9fac0550be110a6214802aa7e704040a553f18a8619ec3418537222e088472cc3a51cb20e823b5c76b06ad4e4e05c9392a7df1e043fe856507814d0e9a18574a7db05f40dd81d3023d4fae34a8f789f573eac73453e98dea478c3334817a3ae205c7bc53e782fe15c28e0c689238245e29f2c6a127b21a129f1c3a527c3046434253df8c5e192415753dd825a00aa9edc349069600aa9ecc34d27b14ede03380c7276d4f661a7802aa7af0bf413e53d58b1237729e9c6bf244e0f0a87ac9c906f20d2401549e9940643d44f453d18a5216348c053cf8afe05329e6c0a909a54f2e34183a09cd739ac1e15367a6ce2b142c68ab8a7932b3c9e3c5811585))))) (q (q (q (ReplayFast.packedGroup 6 0x51662bd8b34a8af15e42bb8b36a8ab2dec2bd8e06968f2d1c2bd85791af1514e22584bb09a9514625b85990add3e2e046808f1f15500e2ea824f1e714e5e1e7825105ad0cee9cb83ea824b0cec09283588df71bec1f553f38972133a915d22b0fb94f2e0788046a79315fc787537f9e46002210fc217043e0d5a9b3c67306ad4a161919284a35b46b42f2532985ee2e1237ec2e304d90e9e37e83a68a13136c28452e78b8e4b2a96bca6d047a2b72941c0ed038149de9b393c915ad498e2eb862a9e133c243c75257a2220fa414f9276a483044401552338ed210ec8be520387420e940ef93e302a51d862ba87610add474611e93a6a2c303c4107473986720d62188cbe717c243fc5f1421981be0b8410c803305660c4439c8242904714cc7a043818d26208c35f40d78b52035c8b081c9070145868c8819b0aaa2902389c101038e1c4a765c5d7280506568b081951d9500e63a086fd0071044e08781130ae104a61d68128a347146c26751678c8a10628b0c19b1d95451e25d8438a28719ec9e54fe1810a020c7f0400589ce0012884c0d500e13f1627684869e8f486488847bf875e09ec14a454f8eee1efc1c286750a9d3b667a3864e9d973b640c78eca832b06547e24fcd833606547e65099804a04ea844c64d055a18aa821c3cd0379404611782ae8e6708bc8ab41fd8e6607f224fc49f0e1d3e6e19983c09ef707740c24f6183c2055a7a1cf3510653b2604280831d9110961738424842b012410a4f3b87a64272797ca6514c216245374f1f96c62d642c28b569def4cbc0e981ba9dbb01148a14e7381e2084a728c15702aa02e400a807c9c9b13cc217925e970316245c081f703e228da5c0ca9903de2d12591cb231b122a9c0f78b5296472c8c5c281ed15ad2c8e0fb81f11485204e02e805f070d10962128812944f010c1494a218e321b6c29593f2943b01541314a17826e3c1a3e6d1a30d7d1c962cb81790e4a1f32470c65511c217924f9c5f1098e4f7a4cfc27b0d4223162eb8616914b0a7c3a946c387b2103a302c7d31041125e1e4899e85ef2d2424b8807101a20143b487d3223a0bdc9b68b7f0d2222945be85c7118a181487f8b808c0b4db45bf86c9065a4b5c335866504ca1b0c319860516b211b45b348c5892e201c3b488a516fa4db45bf87d9046a27d2452c3b924d62314591867d0cf2459c2f99257161d0bde59b82f716fa2d2424b88070ed21d1c11a8259144d0bde5a48b830d12125c402911d114a0bdc35e49d9898a15ba17bcb830d120bdc5c08af725062c3c4ec8497100e1e04319863516fe175c3158b3713d30a7c1df49d98ce60ccc9bf48a596920bdc5c08b830d12125c4028773223a201c3c08769114a086c1e5831f13b23d7416b829f05562cdc3be90ff0ea618cc5bf8b0f0bae10641da891b02520dec199867d06962c8c025838300560994217861e93b308d41288e4c85ef125c403876913b22bdc17b8b0f13d208d44f949e9892e201c4ec8af705ee2c3c1e5832d0f020b5c14f8753166d0bde1e5832d0d9a0ed41288ef924c6104409481d505ee0f924eccb830d9a1a249418f67161d125e4f48af7092e27641dc88c50cfa19e48a385f3161e2df411e90608e23447487f46c3877212bc14e449793d2288450e8b8113b20cb43668b7f046a2bdc1dc92bd118a19ac3328b230cf213fc3198b670d862df412c85f1161e10ec25484cd0b420cd45ac835708da1db43888ef70f560ad424b908900d6443c14d46c38d22171c50b83c9166e2c3c19b920f0ece44743b987c70d8615141c24a1d94422dfc11a8a1d14062df2726cb37144f483c5874a1d846a09645878a1d103a43fa510d36d13b128763b489f3a41e2cda4f4c3cb063e27cc5be89e9046a276450bc8a504364db41dc86c916fe104420b81d514062e04335866505fe480a501d0ff23d627d24f4c31f079627a24fbd2e7103d27ce18f83cb04aa27a616b89c513b345e45c149c5a6da0ee4935910f052926fe1d5917e933f0eac094499980aa10a240bc695102d264e2fe90c6930f1a548b0917492ff074404580f923a125a6667857719a1257e08181c502f108c615782310c510ffe1ff83f30d7124a62e88edc9217174431546fba53a1e3a1d8c68d231101ce10d83b11216446c402911d00e6484449440738762242c039895f12d2086c37d911b10221e544a98875075e45cc4cf496992d20ec410d86fb121525e603480670c3125a61d8890b10ea00744de911b100a457c34681452466149c29989e90a99257e10d911b100a447400e80c9018a1694032895f242226f443a81451f3627a4299923292bf086c00e868d00ce019437d8953137a0e944bf86832085244e4f9880492170ec4485891302422764344918912bd244e00e89a5043615dc4df88318a663e221d8c3b113aa11ce237898704350ec610d83b11406248a1d8c21b003a27dc23983b1043625a451343b192f211cc06480c50b4a01cc10d80650762264c4a68913106226641d78f9a9333018c0ae83af1d1920c64cc8a270d2601a403380651ec23d0c41883f7138a0ea24ccc0651c9a266479d815f1e3d26660ae81611ef5244e10d80c5016e019410989991c9a07dc79d815d1ef50ec610d846f12260ec41d9924087630ec479a910911cd25e610d8979130e264a4bcc121043611bc513892312f2) (ReplayFast.packedGroup 6 0x2cfaa9dd0790fb642528b1d16322314c269848c98aa73447488a55379e7a3e1c7be546da8da1d12a9ac1ed1cb954ce25f84d2aa63029c09d552f9e96407c0ad8f90aa5b189c342552b946a2d0c0fb8b58aa5308d43a254f1a3860fa41f581c529e1549e0c783ea8a9714a42c6854aa7c71a3c3448ce4a0b74bfc70c40f981f2416a7bdc4bb1ef504ae0e6812a813b0f3404e53e181f64f82877c6cd227d422626d90ee8cbf03ec32f45db8bb64222193c32724d14426017910892bf063c4af53b38d4a4eca764c0811d91137e1a793e281cf137c07352cf8d1a4b3a9d1c6932745395e00a8e56a7671a249d95305869a4c127a2c6c52561026e04d8f448863109c218548d9b3e36dc2c48dac8e1f44d438784d2a187523414d43fd87e20ff435c46d58cf61b52794cf292185549609a812f0bb1487e90f91788c730c1c31c8656a3eb0c0427f865a8bab11742e985f10cfe17542a191d923e9548e3bb8382aa43051442b54b783ae52da42bc33d10ad547e1e98ff6aa3b0cf479252398d260fa491c86beaa3717142f2551982424dbaa8bc1ed07d5545631a86911e6d04fe0a1813f2379544e0ed8186aa23481c0c7905ca0b713c482d550f85fa0a6a9bbc1ed26ed543629a8ef127094ae636592b8aa17171c2ff524d87960c7c92654b387961b34a5955098d16039421d918d100e22844025507847a22e2a82c5e71e4e0d6aa34d4691d054f8627893e0aa0712fc0c355018ba226b4a0b54ff8b8e3fd430280e0a9fb18bc31482f90c9d53ee3678f669e6f3cdc32a48e18c6a2382900c085240103de07b8212a01f51742e04f83828a1c7a1adc33706b539ee8078f8302be39ea17dc2fb04f9109610e8424a9f305147c85307a60e2bcaa7bc57f0f2d4c1e2aa9306a9eb05c4903516da2da0e0aa79c33d0ff953c61aa83c102061d4c1e0841520013f5e11e8fd6a6cf08f43ec876926ce179a498c5c50cda24c431554efa93e53b633f8f4082cf017402d8166a9d745e48c888110b5a10b2a74d0870c2d183ea0a81b886a3181c317422b84f6183c304822b06a14cae09a85412655539e0e381fa8e03057c380546f8d8a51ba7d4c3371f51539629984bf0ec2150a077c5d1293e17d47e7804d059603ba229c4530bed538e04882b50b3d53862e0913aa58702ec96150f59a4207dc685425f879e097c87a471f824e058c38f9164a9bf4af467b54dda7b61a12a6dc577191d536697f8e2aa7cf166c9f354d780520abc17c84b4a893177ca4f539da73a179a7ebc7d90ed23f5c2f3534d8a6a4722224d44925ca3a8c224934ca2d3475c8b4907ea9ab1b34193866aa157192485554d388be150aa68c1ed220d533e1e981baa99b3c9c2f454cb8646532628d866aa98f1a243468ddea0af4d8432b4ef5879e09440944ef1804e006409d4ee5a0ae3bd477282b31de152d6a5a8f889bf716046fd54c59bb2162470054c39c06376c70b516183a24582a60c4510ab52ade55b8577157152fe7c4855a95572aa42bb8aaaa97b0f340e054bb88a2135aa5cc45900ad52de89e85a4a96b19ec34183a283b304542ad869f0745062e0ec818aa9670c9c2084beb97da15dc5f548e18b8e2382110c06704411fb617387eca8830cd4a205271a4e20d5aa58c63312151e7e1e8879ea95f0a7c11654ad81c64672a55d111240e0a9420ac41502f152a62bf8986a94f0cf4a52c1452381251693182d70c662512254c4a90a85528e403876928f20d5aa50c0a91eb9527e25f862ea54b4a9410d40ef815603bc8a95387a70e00aaa4ec4cf09aa526e07780aaa83f029422f84d4a1f74bfc35d50878d0219e41d0505b85fe43ea058c0450161415e82b9087056e416a82bc2b9056a415a32fc2f30cbe0cc24dfc3c9137d4a1e32784f70c5d000e06e80029f7b12e420c4221844210aa309c4db091a4a1a2fac5d10be9182e30586130d091826304941e82330d3c08c8fbca933006403e50ef891a43ba9f0c65f0a4940962eb86250c2d1c8e27d925e8e3703dc8e6426d822e4f82006c1e30c4a1c8a005c00b001a052c38d826c885710ac81247ed810a1fb2a4bc2b30fb5525678e91c2a9270cbc33580f5053952465c685791c1d521e6c1857916a54b46191939691e746349689486832b0654479548f809a135aa46c4210539522e88c8cfca90f171c3015021a0423a12218c4310a8551960718098a6b3076c08f52bf8d3a231632288c4904703d4a25446f88de13bc2aa94870b3a0774411446f8aaa11bc8a9859ca46331ac8a08d2093df1a4c9ac446f8d8a198c32392310cd611bca3289ef03ba4afa4f7c55513de1672a44c491091a3a5aa43c5550b49521631284d293df12fc29e857488df1554237821b003a27baa41c79507d1520613d829aa8ff09643a3547da232458c888547b8112022c8215479846a1d1aa3bc3d1026e3aaa453c9e10af2229aa3ad24f22e950c60619430a8e71adc8d254718112023435b82dca8df0c8c332546d83261daaa35c089011a0b6aa34d01f02be3e42a33c5292595519606180bf0386169a405c67d10153c560a28f14a8c7030405f83e0a8c3023c046862ea8bf1a84a2f470587961c12a2fc27b0c361a041d0545d8052009c1a8545b84f60c8c14b804305be1adc47f513788ba44da7bdc0270a722d3e2ba8f7b0add2d365a78b5321fe2d32a2bd4571a6e)) (q (ReplayFast.packedGroup 6 0x21d418f80ab00d20194031801d00b221c44ea894d220a05147ca8e531d7a00bc88486f30f3611447c9821b8836110202cc939003a1aac4068805101e1ba43b986eb00b224d41c7888280b30164419838f10a107ae20d840c80b3007409083e3076a086c0f58059067f154c44941eb803a079c0b181450aa6269202cc01d024201647ef85530a8220a44d290211e4a051420d8341067e058c0b281eb0839086e1f183b5016e0314033806500c6086c1078e7b1fbe15ec43a83e3065a0c0445786570c6617f44bc88a890eb21d444a958e90eb225443a910492b31b34335489587c6019c03183b50535222605584d690eb0f8c0338063003a214448389a510ea24d41d78293137a256411a93b890eb446c4028773066a3c92435c6cf079a472a422c87110d621d47338868908756541bc483182be404a1f1d3b7112a0f8c41888690d161aac4038781111226c4062898307a20eb44218553026e21149974983ab1e26c2418c9b10aa6086c41881f7111226d44c180c5016e084c0318f871e7926d609b8072930726c441889b503ee260a4dac9b1018a02dc032855304263df244ac9b1276e20c406280b700ca225443885532b1e086c10989d5075a07dc4a681451ef922564d892ad276d22264d885530aae4a944d8958f276e0eb42a9821b1e2e26d441889b10aa6086c44a8833028a07dc8da8888936b0e3c4d8d3b7003a20c442889b1075a0edc49a89b9136a47b476149b5a76e26c41db9591003a0f8c4da89b1276e00741d68935076e26e488c8805223a26dc87f89bcab2b1a0c2a1559187a24a8e7cf855a93630f8c00e89b5120e56549518121003a26e434586ab100a201c3b487d912b2483c19b8235226e1a2c00e89b10b8e1f1c768917ca54700741f189b52b2a26e434586ab100e1da4483914112b10f8e9db83e3254644141db9594a55b0edcac852a393060f8c9db85a900e615ecacf83b7116a04dc7c4495384a21e7a1f1c3e300ce01a430c863325590f8e00e83e32b4e26f21f1c06700d2186431986a5276e4a8c3be83e3075a563a1f1c0c7018a01941f18fa3028a254aad3c06700d21864ad2c6330ef9501ea039110ab470f4c16b55a1824244daacfc67f0cf601a4033861aab3b0c04acdc3d301520b7a422c16b240e2112accc6cb2889565e09b83d12b27150c3418374a04301940319020a76f4edcac955958aaa01caac9c0c7018a0f8c85a55918ab201ca9a8c5c726a1263622b91fc9307154c10d488fa52219fc7874831ab22223c10d898300e604dc2bb8831131956462a98982911f223c4c1838f8aa60e3aac7c55300e524e6346868f127127f6896862a880f101c75289fd22015226314862f05f24042203c40729123a6aac6c33d066e30d2ac5d1351e2513960a288168007434486384e5218e40ac8678f9d00063a3aabdcb7316ce16345c24f2181163c8299ad3352af63212ac4cefd033640aa770c2b31dc1561e5a181711ab956165cb8b790b1a2dba9f1c68d27c5413e88b85428a7314ec29c802aa027413c82085fd2025560eaa694fcab03148c33454219b9e374463890711a4d257e10e82e7054901b64af942100d955fe2ef82ab0c554226887862a90b30f3c42c44718a76047a04bd08908e2025a425c08d1095467e041919ea337076c1ed405b81be016c17284e72335035606a8004aafb02e40668524aaf732642c68c78a5d74bac71055798b0a16046d555779e661a9a920c063008a4902ab0d0d5132641daa19d3d9286501b601880dd02c201b2a78c0fb0a493bb604280811dd9508e365851b0cd6134c07688b29e0f0eb478352e38d0614d429b93830f3d477692790fe970719f434086169167134c16a84ce90bf0aac2ef9422885b10b435b94cb07a624a45c588b3116e2cfc1e58b51079e2c5c5b782b117262e0c11c8241172e1a4c97195612282217c21d9577103a20943ec87810f2a17948e1875307d253c42e4817505c24772abbc6930d7a1afc319858d16f255c625f8418aac31d9c3b4911d23ee1e3c35e86bf0ea60fac1f4863d0c760724ab0485f8d2645048be81210a8614cc5208b790b1a1afc1c0885f10494b8e19b8b8f0b8e43fc40e87d90ed21ff4ab8917c97070f4c1e78b17167e2dbc5cb920f0ece447434987450d7e05ac2b0857f0f2e2de2216c3d316de2e0c216882524222e5a955c16b0df510b61e992e3079610b45a847b588da1a5c35b87d70fbe1ed43d6950b2556442aabac273053155ce2ef8232a5c70f4c1e592e316a155c65c7843b08ba49fc5c5516da2da0faaab7c579191555b62bc8c86aad715ec532556998b22c1c0b88c40aacf07740c355658efe481aab1cb7d0af237fa5bfcb7f0af23802ab0c0e32401557e2bb8a388dbf2cdc0938a8a8b072cc40938a84831f0cf488c905d1db6201c408815b0392040400387810f2a1c64888920707d21cd404282e1031e1b7c07187bb0b0607eaaaec5791961556e61985791605556604482d8a45f0f84178922ea43f487c1f55557959a55562bc8a409d3f3a7c58c5553803e04eaaa8cd3f0af22d02aa7cb2f0af2343aaa6c64d0831552e123825300553a7e2bc8c8e90130fac3c787910ed2202474f4e4983da3922aa4cc41240e30b2aa3c127118155160c983eaaa87049ca9a5541a38e28b2971d2e3170554fe053805691e71a2c479553d8af6) (q (ReplayFast.packedGroup 6 0x10745e2441b831a254c20d932b100e20143c0877312d2335c347833d240e0efc1c2838302d60b9c0e58107043a347c8c8857f1b631e5c6d846d981c61b626d8d191240e158463493112955347e3478c751ad2461c8e8905d02422fdc0f394ce99af4cac403878119b630bc971931120a2470c0f38bb302422d5e0b594ce92d34cac4028773223a349c4ad8caf188634ac685877d0d1e4e9c9a4919121fe4174373863b26a5254e4b489531a3e335c6d8868f0d4e4644403857f0f02481c0b585610f2e2d5c2bd94fb1b5936c655a932b100a1dcc7204cd792d21a3c4a98d1f0d4e201c3c0920702d6335c8c8857f0f2e36c47cdcb5f02e236ca6d8ce670fda413a66bc781240e2d8c6b4819320b925a64a98cd719b64e0c88b495392a6347c4b48db11ba22ac4a538da69b631a3c09b83d10d4e201c40287810ee63e6c733877d2322481c88886330afe05ac14f81bb0f2e08249318db09f372ad4720d51d1b5525a64a98d1f026e0f4434786a7100e1e04903816b0376079c82e8d69232215fc3cb85611ab9254e68f8cd712a6335c66d91910afe39049c189689c8304dca0e8e411fbe333a4a9ccdb22f220443ca88070f0232f409b83d125c60fa40f3830b03762ecc0b58f9b12a5347e6938d2b274a4cc468f53b7863e289c7ae53a5a322163468e539d853e24c29c1ce670efa18cc9c153918bae527a3f6c33d0d121df488c905d100e20144088e5b03921e043b9879509d244441c183e901c61fb29c3c6332ae14e0eab88cd4a69b0c2ca4153318efa399c31995711a4948162b08e5a9b5f48146d7532b8d5245e43478cdaa5c7336c66c921f19794786325864d01a111ee019847a9f4f192c8f084f30831333e66d8cd9199e3e9c66648299052106238fc1ed0e3d4b061e48f9ea56f15ec63552ad87aa1ae2952c5c72a113cce6178bb3195e4a9411e8f329f0707bc7c152a599b2446c666525594e65134617524b8af62d7a924c6832405482e0f6871ca3eb006c1cf51d38af636fa8e5cb5b0af636e22a6c5290ac215325a1cb430af6357a8dacb310af634828d3c11f29a600aa88bcb1f0af2333a884cb310af2347a882c31521570c84068509f96c215e46da504f968615e46ae504581760bf403e8296929b1a0c340938529a62532810cb5b0af236ba031d0c71dfa43448678f9d00c642fa809c0bd019a0832032c065037d3f7e2648e909f9b15dc6ae4f95846a3c5a7c9d1f525113df68eb9165046a048478b4f4f902208d409087951e2d3d0e11e8fa89e7b07dc905951c9e6b32bc5e292c118853c8643883a49e2f286495b959a9b6336ec2bb8db0941f283c639431987a60c6220dcd231b8e37146b08cd3083631b278ac2991dee0a52783c299052a012477bc0f300f93b0e08a8ef69d7b04dc7834ea384ea20cc1154e7ba8ba5382737c2f32a1d394e9668c6e9c7f19fc9a64a0f847a2fd24ecd131008607024eac1db266126f66dc85771b5d22be19588ae937315ec5b040118022413a425c011109526de0088f208a73004429c49b580224b8a4d8c0112a952696008943293330044a9240f9802203e22eac0110ba9260e008924886a300441a8497f80224caa12fc01104bd25e60088e6e8bb300442ec494d8022537249cc011215524d600891d288570044215492380222662483c011270d23be00893e4916b004475148af8022492a18bc011062d22a6008897e889300442244429802210a244ac01127e1224e00893fa910700449ed487580224e42438c01127b121a6008909e90cb00449c1485180224112252c011094921160088e3e88f3004423c48158022205241cc01124a9034600880d08057004401548338022445a414d1350c3d206611e95048c0f02bc2b94477802202a450c92891f3225fc0df447387d20a7c220c30108b5107611a94a088371a3c19b91870fd61b9c82e812102d60c2c0f394cf17dd10361e68ff687c74af45d943dfa57a32ba1c7c5d7287d0d0614f862a867f013c40c43298eb61f4488685e7053e1714315431981520b72136c0a9037d05d60b981752379067e025854281ab4fe4064c0ed0661031e3f89356818b004429c89d9005502de34280978022181a039c011274901a614f94b080cf0f4c5e24065a8220702031c547012d0166008813327b900be00880a92b360c641948a19037e3c8428884b92799007636583de803709b40a940118022155423940118036004400e802f2b2e563a017c01b07c60ed4ac7401d88a2006e1f18011079a44ac2ad4011805e00741f188750022006c09d8059005e018c039401d805e01cc00e80638aa6214200ec06307c60ebc49c801d005e01cc03285531269019600e833f2882563c48340638022006c017813b10ea0f8c18f806510e222d44ea8923024e018c03383af220a114c4a688ef1e29019e438887507c6019c0328f3503ce0fec1cf8f831299018e43a83e3051601662028f34805f21d41f183b5079200bc1bd806700d23d3c40580c507b608d4507805907f642d202cc87507c60c7c1808f351e8620e443288690b8e4e747e6819f1e7900be1f183b510ea0cb406480c7005e11dc32790d5005e0f8c0338065234e0ed443a83fb08ee004405b887507c60c7c055832d108a018c06a801d1fbe3bf402c8e8e81ab019c03280631cf5016617580d4805f00441f183b5016e) (ReplayFast.packedGroup 6 0x53142c28fb0a7e355a4aa453178a2e114498b925888430cb414e829b08420bf49f855a7a336076c7968374ab3f1164223888292f315fc4bc559d8266095c124959088ab029422a413387a201d41bd8133110556461e8805911060dd2ac7c44508fa12c2ac3c7810f2a501a36cc6a50db155ee34486bcaa971d9c3b9914caa4b14e40c18574aa13446440887950efa13a482e950587d20724a5645a18bde1682a7cd087003553de05e8330a9d3013402881c0a9bb173c03784272641535614e838b052d11260fa812f0891533e3679126a9970c7c43554c984b6092c01554b187ae0e7a8d4c869235212c21fcc3ef07f14fa61e88f9ea68b033427e820d0b8546a672684d08b4314f434240f9a352535407c94b28a3f4d142d2432f9ffa16849f4832f064622ca288c51f0a220342a54c6cb299550068bc88110f2a201c3c093b928020fa28ffd1ff0021520e28b925908a24a1498bce4d262e135aa2ec729116550fe2bd8b10a867393425854118af62daa975d2eb1bfd4fee3fd839e882707fc20953f18d9a1992118c2310c594f962998760a7434e841d2472981721ca29eec6450cc54f6e2998684a7b320cc47753a5824e55ea9d0c347071a054c0868374a1fb04e487e53838b4a07742ba536f8a46144c068535386021992998c05903814ad636592b4a6571b2ca6452e38b4e170a969c57b16c53cce2998f32a58315ec5a2529d821e062292ac58d23150eae1d58a169d831a0c43884591d81474e914829aa36f111426750fd826200aa850c20b075e0cac207504f99422b7ca218d509fbf2d2c2bc8d7a85e31a8417882f329d12006400920e9ecf05ac94e4471830211c279ac4ad0a853cce96d92969df304bc0084cd790d212c2507c10d0749276683f92d307d11dee25e949c8e27056c3894583846a5672136c26d0db23364272858316c2474c694833d1ba61a546e390ef15662fd46d48145258231cc8db92a08b073f7c272c6d909ca36fc4dc86d909ca36fc6e98d671a5233646e3858318e615dc6da89bd0b5a48fc9b48301046a566c50745838db22762272c6d91ba613945b0877b1a51139613686d91ba6371c66c858318e61b2c5599129141e13946d445838db2374c694858316c21dee2bc8cd71b69160e36c8d671a520f743bd85829b5b19147d746d98db209b46d68f331df245e440388050f023d9c79a92071c8205c455494a71b3d3cd669191b521de4b0479a4f67966228d4a538b549df33ccc1368dad0db22d8c9958d2b16c60cf455a8dab1e4a1dd43b487811d8e481c63a816b02e236dc3cb85b71df13cce13686d91b5a336c8bc88070ed22c7c65786cd1ece49526d6c6d904da43f49718f3322f246448508807100a20443c08e410f2a481c78f81711aba4b746d64f33a1fa45e440388050f02413c72092071e66561a971d2e31a554cae2bd8dc0a5c735a45b191192463417440387810326481a87ecb1f197a441c0f68a72a143342c59890fd1a41413e6858b3123da2a1236cc6d91fbf50ac1364937879a3e7a36cc9371fbe413c85086d91abe45e472d88050b0a39046ae4da1a91a16142c68da0a22f51dc4da46d9867a063488c91070db23b6c40381e702b6471c3b4878124620f041e8813726dd428649b904f04da3f7c7998a97294e356a827c26d126e3f7c685904f150a43d482e504f9e66342a7efcd2b156a0cf476d81451b551b6619e91191cb61df48838edb100e204427487810f2a44441e083e905c21b627cdc1e725713cce82e8f1ba322079c20e4ccf87a61c2a49bc26d19a632f449b8cd1238e29ca49bc93708d63cca49bccbd126e336c09b89b50a8646448838ccf0afe079c74884c71ed910762bf92b884db09b46e98cd91a5210745b085791cab36d45598da91b5f051419e8e551e49335e66c8d67137a07b4559441d84da371c66c8dd319ae36bc6398d29083a36d47208767241e08d4a508a0e9c8344748fb8e4122e939563ba89870f0239062bf8953240d107620e8d289b6315fc9d04daf84da374c66c8d291ace335c6d78db5137a14cc1ee83bb156607dc6df93e702ae53e46d44daf84da34a466c833d1ba636bc5594cd784da34a466c8cd715660cf46e98daf1b6a156c09b85330a862acc6e9941d1b52132c0a294a91d2136be6d48d1f828a16344c34cd784da27666b3813707a234a466c8dd30d2a160c2998543137a079c0e081bb099605ac74892070afe42824ded4752aca25a62bf895382d61e5a3bdcab3026e14cc2a183d119b24f9c4ec8da902ae54740a287771e3639543c8816107d5160e6948dd31b6a336420ecab31b52106e9d1877b2a3909b61368953083610742c1833d12d24cac8c888070afe1e04903816b0f2e3e6c8c8857f2656201c3c0920702d61e5c3b4833d1a3e15e40cb835918d125a63478b6318ea461c0938ab48b07106c66d8c2f163e41440938a72883b37246698c6d0fd646440b594f71b5d106e6578c430d1e0cd42c1918684db06344a9841b079a25a44de8cd7083a347c63887eb20a24c440b5812104da2fca68fc33d0d1e4cac3be9191100e201431e857f0f021dcc8889207070a0e0c0b581cd020e08746d8441d98ea47449d3841d17ed335e66d8c2f26224e9c20e8bb2937b0f346e48cd318da1fac828919102d604842bf81bb0f2e08244de49699a46310c6959311274e)))) (q (q (ReplayFast.packedGroup 6 0x150448d834921fa0d2c341807307ba0ed40c486b90dc616d474281e5053a11fc855436986d25764ac9436982622174432836904fa15542a0853f0272025c34286a32c021a14217860d0c1618c4870829a90bb4d0c1b9427d80e609f405a94631d1605660e18159042251a4431857710b920de0ac8089011639a475988369f7701ccae64f1f948215ec56a432184223c7a13ed3a112360d2c341834910b204e485b83b50312094403981550b3a3c54975827d2b760a7213ec349062a0c847dd827c8f5f220ca6b87aea3c7120c8f18ffd019e08c278fcf1f2a5640ba842cecb22ce191484253a1a742095c12490b70ef7112c3bd53dfa7be18a21dac02707694fee06580b906614e861b9837b26870d2487e86810cfa1a0cafd4fbba3c257d45c149bf9f763c523d7c6812482220a279c7af0ce6179a262c5dd24810f261579286876b13145a740b189e618c2039d4fb076a01cc058825111ce0f241ba89bf00124bfe341959f0a8501ce47392d5026e01ca4dad3fb081d136e2ee9579044e193a039c131076a01cc9d080b104ae094412488e70aae14fc26d86791369490625e862e936b26d41eb9157250d26d64da839f23e308a413b9286936b1fec0a9840f0196221687095f289b70ed403993a101620da41e4888507b2569c21b859d016209641da868509b6097486844dba7661a9c40387d909b65154ab191f123212216aff87fb074501ce4da8072886f4d0c2b84073a482239c2ab86a302620f2444280b104920ed4ad5844700e60da412882570d0a10dca4e524182620f2444280b104920ed4ad588e708fa01cc22382570bb258028a2ce1f0af62e2a222c44519ad416e747902b02be3e727d8cfb11c2616046fb44979f62389212ed2ff29b2416c2c08dfc8163239c1da914504ba0f241bd867d0d020d2424b88852482567c341807b0162580212ec3b5053a0ed424b831b2abe45141a4834b0d021a0c44288e7079256acacf847d2c0109367fe84d0826704cc126825d2b21580e8df8096ac0312f421c55ff874209fc207555fa28a0a641a4827caa6f07748f054c38a82184c1bc521da43a54da72fc483080d0f961f28e5e8def205437b4a3baabe28ea73fce791d020acc73f5477899e3ff42034f23a7963c8a8d8d477026e530a7ddd5c705393eb68d8829c9f0f3e1c72f4e459a9a38cc56d8cf9294e37b21f2cfbb09263eb20eac1d507c9239e47394fb0ab5239e1e488e681f303e472255fd9c1a16346f753a184f64e8285bc883216d57ee25e9488abf31b6455955f7a26a3a12afad1e104f2106426080d0a50f4a1c31542f985f20abaaf9d579225a4a1c2ee8226aaf318ac316808f012d3c8e8f7837a81f33c8c07c548da1c610e2107c0bb0196083a9d0c3c9068e1a841d083d9068e1a849d04da19b425234abc8dc09f93433c7478493217d3ca66f78e0d0b1a38d2745c04700fa04e41bd4e859e523a147e48e8aabb31504a61c44b2bb11bf610b80390df937ee74790cf0922431a6edcddb1bf52c9e2bd8b26a3e71a0421c50b7a1fa0dd26fdcde51c521634a614ddb9bb637eca614e85a16e123474247e5819e47ca0f1c1e30fca033c1f25251a4a24332270d13d206d097e12f84e0abe314fc34255ef8d3a0edc35a48a78386229aaf6cf7b10e1402e80585d911dd57aea608fb8aa4f470ca939140abd308d415f55e7a41e32c2af2c235274d500e89b845d2806098400855e3833a0faaaf0c08d01120b72ab7d56f1629051e0a38384abbf2c142bc8c46abbb260c33452b7a56e2c22aedc6a7100e1da4ae155d98f660dd2aebc29f222157567ff8e68aba744dc79c88b5826a04bc45a55d1a26e3ce409a812f1f1622d2214d28908524f327c9cf932b353ba621d81211dd1573e90d93eaab9b1b44a2255cb904657262478e8e894b4b0c25248d18c662342ae3c2ef04f946ce88b91b2ab8b2d142bd8d6cab87475c2279164944f08d416b82df221e289a08bc15502ae045c9f655c18ba61212231d2151ede113e11a95a084bf113c231854104bd56fe23690c68f671a0c3d942f185de0bc2017c3d3005d560636595808a971a4c2a54a218a36135a09fc05d027d25fe29f897e8e4b0424510400d89fa00322a7c69b0a9d0bd60e6872484bf0bd412f54418d1e5102a71c30129c5001617580048bab3e2c2ea556da4ea0554959c5370a85172621e85c90bc93ade9598eb7161d54c6ab68b108227044ca984a7b94f6049c5925103a17e431c24690ce936b04dca3b83b5136943e613c8315052539c60508e709d4f43e4881848f1d4d56f686f8e95091e4362309c6830c251cc633d8730ab77010c16f55b98d0614dc29a886506ed56de052805695a72b2c2bb8ad299d733ac2bb8cf2ab6b2b7c6c894d1171956ce2bc8ceea8ab51542bb8579170956762bb857b16e926d64da959cab630ddc9c2c683270a1ecaad7cb250af233a2ad6caef0af22f22ad5d0fd10ca0deaaced3852b394df6576857b176d1ece1a490fd29a6220a309c34906960d8ca6993850055136e2e2868126fa179a06dc4db0c26036c3d9558fa8ee563a039c3b507921a0c29b853500e52b46568857b147956a635b82d6ab1f04dc4da8f88aad3065451e52eb87ba08440f250af8af62b5a80fd1f125d53f967f290af1d0642cc80f8f4b0ace01b2a62c5172b1d4b1e34792c69f63) (ReplayFast.packedGroup 6 0x19f41b38eab1f4e566c50c8201220907e60ac80d706ce445c1e8834b1d5609e42eb834904920a041b081f90c32193432588450382132c1da434981ae0f441a5827906920de21a5c13701ad0d261a583490d020f4475583b5097e0dea06bc36701ae0d7c1e786e286bf035c1b381590c120d7c371460984f2035c1b38159093e14f42dd860906d61ae2304c0730c123a8206bc2790bae035c0ac83b700e626fc1ee8fb104f2056403983b701ae175c4df853d108518262eb82290c1218aa4dfd5f916c2359c6e98cd903da4e542bc8633252236d213cc36702b20edc03984e504f20d8c1b689be81af01cc0ac83b706ce393c9f1826d0d5220343d582791f0e133427f843b07ba16f424e8f5b20623c140b0819b01ae290a7c3c07307ba3e1c7d8c67d10b2109c7d3913a9f0f14f4039884387ba07e442c42798bae150c33d8535264209d4140827910860f3c4e18fa70452004489d862b2266015c26484069c9f15047274ea1852e197c30c41f9a26a07e420c4e4f82b20d8c1b683b704da0d9c4dfc6e30bae101c29f913503f218a248dc5b30b7a079443a4883972e15e470c48638092150a3d7d21d1f0e393a1bdc3d10f5e013c03243779d2a40c40b08f5a86cf05641db855a86cb438c197cfc50cc50c8649c95dc80533ff48f180291235097e5b4846d170d09660c1811e82b3218c228825906ce218c1b2807304be0f741e886b7271a220c2aa837b065e26fc0ac837723d2219419083dd0aaa084407f8f5b1e0a0dfc8184321842254bc7ff8f611f5a3acc1908dfb098e3f92441c86304b20d9c22f938d06ca097c1e783d10d6e156c76b851b0d4656e444186850cc61884a11437786ee0d2430549bf8cca543c86144db808e0a3426d4863856a0d9e2a0836686e3512c305436786ca0dc412f855504b204e409883670d463b5c04b95f086e3097c1e88139079e1adc12c8371292602ac0988365262e3c5403e910f053a55e49f084d686cb097c35b83cf04b20d943228ecb27ba08a4750470d809201f226dc5230cd50dee02484ab259201f21b2c25f079e421412c42ef92460da44df425985de114412c42ef84b2155c17782b586ca0ad2177c25f05de0d9c09c81310a7e1a8c34283698bbe136a177c9c305de0da4124825700210da615a82ef80e6097c1e7825906e20f441bd829d05320bbc85b42fda7f20cc2157ce6f21f9096617e855506d201cc15784e504b23ec21b4c25f10c60dc41b2c24904ae46c2157c2fd04be218c1b882af00e60f3c124825723624eac1b283d10d6e0dcc2aa86a32112136c1b4870d008e394425580b9023e540c269436986d2055c08f81871e1e16cc6fd5089a9120f2426384b9097e47ca7ddce6f0055218e4318fb1855e3ec42a083769f63097c1e780730d020d241e480bb27f23eec844829490c7097c15a813102720abc1e780731e2a443cabc894d00fa218a7d6cfff1ec21e5a15ad59506ed0abea3f82fd04be270c2eb80731f620f741e783d10d6e139415795b90a863eb41b290f9226a132c25c84bf098e47cc86d862b0c120ad28f9c0cb25864b8a15ac5f910b20ad4a9d50f98bae553486d862e9f5b0abc4e195b0855f097c1e883cf06ce0dc409c82af0bb609d40398541216e43e414942af8bae270c4198fad0c5608a415793f701764eb27d6c6091e290bf612f83cf05fa09248f991bf04ae0dc403983dd07a24e341b988652482167412c823528aa3eb48595241897e3c3ca92922d89ba51728f9c249079e1adcaf785d7076a12fc2ce807304b246fc1b2825704920dc411a83dd07a20044419843b0d0a1a1c875825d28aa41bc80f51b186e6150a17ec2fd06ee46fc9c250dda45a135217ed0dd027204c417e8f14a1f31c34873c82309ad0bf688796032af20bf494350dd84be1adcaf7855aa16f4c0419880fb09ad136e04b84db011a55e215ac28d056942ae7e885390ae13eee44493d705293ec636395ee9f5b376c24b8a03203d273e2e385ff139e179a791c68323e53a2e2ee8e6fa9ae490212fc25f2362565c12f49bfa9fa033c1e4494d817602f432744db812e188c06084da923717749ef488985e60cc2431ce6f0c9e53dc861485d8d2a1af4a91881e82cb1a9c40786eb02c9125e7d8849690b33a54874849121bd20de74990dd0922439a318d0850c8a0072306ce311c6a43fc716460b853a571c14c447f845218621dac62f05f218a21baca5314aa29445018a5884fb49d494e859d25d5097e12f855304f90dce33f946110650ad684a90a7056a3c1213ec25f04fa095c124807306e60dd41da84ad2b250ed60ac959f00210dce13e825104be15041b9837b8e1a12bc26b437384be09f41b98251049201cc0ac90fd298a4c5a1b9c25f00e6155c939415987ba056213ec37306920dec12f85530aae09f47dd832328d643f425e925884fb097c1da84af1f5a0a7407d827c876b0dec1b98139076a02d43d743b586f6150409c888884fb01cc14c829d05de0cc212fc25f1d1609f407a8043016a3c8c23f837306ea09241da90fc88ff097c745867d016a253412f8e8b01ea010c05a8077110609f479183b5817202f42a08f7b14024b8a1b4c0cb27f6430a12fc25f00e60f7405f80b5041a20dc2a0943c84bf0da442c813912360d24039827d04a2155412f84e5137e0ed42df9444876b094487c885924ea)) (q (ReplayFast.packedGroup 6 0x223c69e4349828200e49f48159076e0ae410d814100e60f7401c8f9f06da2a4c53f8a410af22b343188ae11ef6154c4de8ac1090a13940ce846d1ead0ae601c81410d96511401c814127d2086c318834905722a046818b2d1c92463215cc34b05720d7c8f68b011722463496688072b0e20421afd1ed17190ae652182b915c50d2e54a91ed16810d2601c814104360bd678d921e857348c48c6425186024c2a10dc14100724fa410d807302b20edc5a88d191b3a332455285791b0236bc6ba421b828200e403993e904363644acc86311b2e039421d8362843700e40a086cb288a00e40a0807327d218c410d8b1d19863314072843b0af2539465f421b80e6056401c814127d218c410d8251294e2d14039815900720504318821b27d209448d7920702d6444414f94a702e253bc6b54251946629c45508579231a2a6c720880484374fa46898d1501ca10ec7cf954f06da3ee20a0c03904364b4414f82b102b20edc039865104a20ae47158d4719ea27ec6c38ad513fe1a54888833d1e8e1e0c3c487810eee20943c7944f070a45d483f83eb05d6050427494ac8573094401c821b25a20a7c15c8d4928fa33da15cc0730072086c968829f04a20ae4158865123221df48bc84e9100e20443c0879507d60fa407182e506261d7c17a947d078624fc8cf42f59966259c4b59508857336246888cc10d121bbc888425182b20edc15c803904364b4414f832304a20d2403982f5069635645748d0903ee1dfc888434b815254f41a581f707d61e3c3c68781223a44449088ce28697290453f8f0925b90bd66648d9d1a321a548888789104a3dac35f86bd049a360215cc21b00724b441918251069201cc14f80a905720bd4591905d0af62cb217ad1910efa45e42bf86331022223c3ca83eb03ee07c451d42b985720d7c68d8ccb22c60efa15cd1910efa45e42bf85850c66201c44787811a1e444465f4243820e0bd210dc21b2b1e090a151c29f04fb05aca774243807201cc10d8243230651cc014807302b20edc27283d107ba04dc8d991170c264e34a618249051e219442c93ed23b6133499842439d96191484282290a2e2e0ca1690db0f3d086e01c821b262e0d9a10dc03900e63b2c8b38645138642149588229097212fc28b85210d6e2e0ca1690db01a209f41bc42178a2e52ea01cd47f0071024e2bd855319e900e6049803900e605641db82b90696122c1a9821715ca36646828d570aa6389c79e8df8842f085c6ac8e3b145238d46158a251b3a34242e3830b0d323d1c1f482a30f1e1f643c094f313ea49fc903841f047e042c3cc4217879e0dec2ee86090d2218d487f85c71406207440f88210fb21f54374927f0c0217fc9ab8041042e086c121873d0f3918266808c23067a0c2c1f4923f0f1e1e343c08e410782158470845dd9aaa2f4c31a90ff229e4d5a1bdc60d06f630721e7cd951b1e33245f28d190c6a43fc501833d103a20843c086e9263e0efa1bdd34d10490ae601c8159076e01cc15c834ba88a154c36842b981264cf403982b906960dec5738e331b36341c07291ed087646cc5ca437b80e6024c99e82b906960dec722918d259a039490f8807102210ec3c0879523660fa40718099079e44441e1819316510f3e54881ed16790dee6638d171546529c6b9434b80e61aa4403880510221f6488e879521fe0d2c2e385e5087646cc1b183e907d60c2c52c81ed16010d8ea72948685734cf415c83631aa633fc3f68d9285734cf47b882b886c70d8c35488110f2a0fa41858bbb0fda2f3a1b1cd1515423314a538d7086c318fc8ce435f9a360cf4665434b9b224cb460f42b99b2e30949968e3884f322cc05d894d046109362bf8633111d024e049958f0071024e0498039049a09441e789c325fe0de2126c0930072175c0398451271a154c7dc854313861ecc108859d0cf614dc0aa886507ba06240f281f90c9a4784434807b013612c426780110c22035a0fcc5d70c5608a430b419181f60bf206cc2fd052d035e312823281270564039836d00720edc2a99272807f3a5401dc15f1f4500e61b3803907a2056401d8043051e04dc0e081bf06f20804103811b00fa01247e7403b86ce00e40ac83b701ae01cc01d803f04da0f441ee93ab10b213342de81c0807f46cc01c403b826e00e60ac80d700e60d4c0fc819100860a44147828907ba00fc02493ab00fa437c8328f05214e41e44a68217007200ec876403f87ba41947ad8f05214e41e486c803f0572036410b82430e761bfc0d08092832301cc0ac83b701ae07e4136819106ce10ec13683dd1d2a3d6c9d58859099a16f478290310336058451f8a4101ca28f20c8c24d03f2035c1b394770992143c0c894fc849b05641db826d01ae0d9c039824d079e1f02126c24d07ba56f437a84331cdd0936126840683f305641db80d706de0d8c1b681f9008a01f405a89c9012e1a8c8b741f982b20db41db80d706ce09e4142910f03f2012c9cb826d0156526c4a69477099618b213cc15906de035c14b827901124c041638315250e17742ef90fc84f305641b681f906cd035e0ac80d705120a3c1488367008609e41a4c3cf05bd09e613c83490cfa175c73793208693010c1bc86b706920124255807d01e2170ca9993928693175c398854284f3010c1b681f98a821f0206bc1f904a2035c1e8834b06f2) (q (ReplayFast.packedGroup 6 0x2bbc9888b04868345e440387810efa444431983408dcb45e440394fb0f021da4372857915c6278c8b291d11d8e065c57fd2071489278e8bc880515fe278c6448e411899278e2f089e30aa61b6257fcc4f1c8255ba571d179100a447457191d117764a945d74ae3987630cc61c8ff50a664f22372d4fb15ce178457f921523a21b947338ae295ff2c4c7338b1495cf2bb49888b02883b3b5c20e4ae395fa21ec20ec51b257618cc105841d02992a8e0f8921e8417080c1054aa193ea54e43eb46f980a21be409d4a81865a49b2527c7130709290e40388110ed21e043ca952694570a7c5154a3b904a41fa519c68916e128ae3199262944b175c4774a17a73a41c24fdd215066a1df49f583e922ea453431d81cf25be41724f1d179101a1ba43e985c701ca4c8c24680e09393171ca3349bf948a4a9452949bda3a230624bfcc7f18764564535493f80fa08540228fb890870054421447787a611da462c0391d4505d60418174916b4e348d348ad825e25fa115c03904551c9602e8724910702f49a242f385e64112432c039252d210e05f9524818b3f4406248378a86015c8ff4829a6ce201a3f6c7810ea5090e27482428f9f3c9c93c47c1838614cc47747b3a66a462a261c59909863a423cfcd1b18ca2a9ca268b528e6314a44a043bd8a663ee41de84368e4719fc45a85428deb0ebca5943db8a660f6c9ed4687802a04d40324647a566054a308c6cf2726170a306c1e10f2d18260ff86c289fb314c87f8c4c89cb10eca04420b841624e21edc3db086d137625f929129fa13f4066860689a348ac8d543b7a15a42c42488e82875b0b9c12243a1897e4a44a7e894d06f713c4459437386e61a121bcd43d012d0dce1198832868f46848f3895e80c720f403142ef8bae20a215ace4d0e4618b212bc4d1096e0342124c52926d504e609c8ce30d2e340209cc6990d3637d2098d00d1f02057c73c4073ab3a558a01cc039075a0d1c1bc80730aae092403980390d3e4af41a383b7237e095c09881390de9095e03980390d3e0edc8bf86b70d6909262aa807282b321d426940758a7212ec2ba856f278a06ac26e84d280e701cc75e803880e700e477a8159262e0eb40398075026204e430882490c1101d60ac8039068e0eb477a8f650492095c1b98075097e57ac7a093df06f60fd47ba407580720eb47b2824904ae0ad421d823522fe1adc77a8159262e00a4a3f8073068e01d4308855b0a36136c33186330c8e0dec306814f245e169c1d0868709ca0bba32ed40b1ba513962f687d7223a1af444142ef85de38d21bdc27f26550bbe6e395fd106d0abe2a992fc82b3056401c83ad1dea01cc098813909ca0da4308824906f5056601c83ad1eca095c1248ef506e60ad422882ef1e820abc1fa867902b10bbe01c83ad1eca092412b8ef5056a0bbc00f845127560dcc1a3807500e6156c15786790cba1cc413b87b310ea1e7a3d9c14f26b250da3cfcdfb213d1e7686390bf2b96440a32ec2830cba01f23bfd0cb251a06f23bdc2ff0a611cf605a807c8c3b15c40f0843682b305647b2825704920d1c03983a5074609dc30e47318cf20e940a787308e7711b44e746f5812e1bd2398d1d3210d1bd6901868504e60dca157d1f1079202ec9fc93a8825304a4015421b853e3d1a03ac0751dea00e203ad47f04360abc03a81590ddf1a8413d88c48cbb1b741d046318b8a3b4230ed4630a7214c2309c65d09a501d603a825704920abc01c834704361a940398a17262e184400f81310ab64ad4a11932b0c8e12fc13f8983029e1832308c4e50bb9183636a811f2a260e7a094c539228d01d601c81290d6e0d1c10d80751eca0abc03981390262520c27285dd0c1309cc78a45dd812e3eea298d0cb283615c2272c0bf28c651840a99424879f12fc5a742af80720d1c10d82af06f31a8413d85d724050abe039803904360f3c12482570a6208d450b860902624ecc35388070fb20abc7ef877b09ca00aa157d3b30d4e201488e88070fb20abc2ee9490855f18744fa85c506f20aba304c235142e46c421d93b30d4e201c40287d9223a17b4a488fdf0bbb177487f8b8929a22b6a2eecb8715b24ddc6f545318a660f3c12480390436285c1a38073097e3d0478783b507ea19e41d283a304ee506a290d0b7053913961bc943d087649fa1e7c03904363d94098813906d251841bdcf650272285c1a380731cde43f413982331e2a0ab422890b705290de6456857913c50db6346868b1bd50dae8f0862a86cf17141da43638b8e18021afc4fd29f90d2e31a9356869315e459e42b9a40e0a8c888421b875a00e20a0ca4f0af628aa01cd47f028200e4acc82b9043600e40a08159076e0d2471a93e902b20edc5748b971a12356401c86311c761a642e381ed07d655943c7816b02e253cc70c85271e810d260a0803927d20d2410d8159076e0ae41a58b2b03da0fac2bc878d19da44749cc833b049a1afa1a5c3490436056415c8039028201cc1ee83b706960d7c57f8f9f06d60db419e836303ce4ae42bf9175130e2074412815b0f021e54a038f3e86c71a54ab29475067615842bf8633111e2de21afc33d0d2a16a40f683eb2aca51d419d878f0f221e343f1816f02e213a43ec87810eee4474888951d053e165c49887cf1bde1794a79841f0a610d2e59f81ed28ea4e542bf86330af2) (ReplayFast.packedGroup 6 0x20343748edf02fe1a942ad841d0b3a0d9c23c81e50356135c27f84a308fe18cc0a686551bb511fe23f862a88f3447c43493f308f1078e745816d28f604d4097802b012e048429f86a50d461ab44028807291208bc25f957906ce18cc0a6933526ce1faa0bfc66102da51ec1e686a50fca465c0f187330242266476f817f0d5a201c3b4878106ce464499a93670a3e496c5e5436786ce0f6c7b794da8e672754a6089448cc31a94351816d28f60f343f28edf251e259c33087330a7e06ea4b3c62b0cfe1a048ec80b7025e52fa4a2c945037503f603d80fc928b50542a14881863e116a41fc0f5231d03f604f832b0a3203f23f5d25b13911e7e5d68ba71cce2ea22b9cbd117aa399c5e7417f897e4a440bf91e129f905fe25f817f0ae51d7e264862f076a18a415684f123c2193a28fd1412a32470a1edc9bd19310d9e4a28c3e82db00e40b64311a1be17f483c42f78aa61072124d111239e513a0c9c2b925221e243198a3a82db092417b83110562064c1ed868f1ede1aa4408879506ce578c34786a9100e1da476388050ee63dbc90a823904822a0c3cf878110b61da476383350d1e0d04888920726920e142e2895f02da1ff4392874e86cf0bdc34786a910221e544028773223a201c3c08f6f066a0ac49a4851f0ebe0ae488892070fb6171c965856306cd1d7e5a08b3d11161d7a28fc68f0d52201488e8b53165e1c0c5a643db83260c44158824907b6105640386ac87b70f6c20a851f2aba56cc3f1ca4322f1147e20a878116362cb459091910ac2470a20ac6ad07b620443ca841514861f6457f8cba89fb18c457144158f021da41ed8b2916362cb444083eb07d246443be8753241e038c18381c90c7608e490043db85ee332c6568b1d20a2049c538419386220ac417b82491cca1aa4403880510221e0488e87730f2a0f6c20a84fd2bbe4444903944f067a1f8c1f583e900be087417380e32402064c58c8b150c7641fa27ec4bf0572313c629877d0a3e13f220acc65188255249f8834102d653b21edce650d52201488e8c3f23161df42bf8633111e556a188c2f704922e1c3548807100a20443b48781223a1dcc3ca83db23a210547b7831107d60674580887915fa1d7e87f89fa86232f9c5e183110e07175c1a0441595da2ec4a938bae87b7092417b8b870d5220443ca88070f0220141ed841527e21d7c3819545240d1d7e58a934b15d510563c0841505721c0e627932d173510566328e4118810f6e6168c3b265a2e621b3cb3516ca4444903944f028e257c081841484930bdc1b3824907b620fc328945505621c0c3af857b2322471c2c28a388ebf0bdc5a34703a2f220443ca88070ed20bdc9dd91910efa0d5c27487eb07d20fac07182e50392026418990710ebe25ac4b387028fd734446608b491af205c43f5483f9cca1aa4402911d100e1e049f88af5107e323c6298b1929ea30fa41fcaa3107d2bd66428c35161e53d4624483f96063dac58643db8d4a092425f9167267a1aa440387d90a6653947488f4108760774351951b07b5093683f824d22e909262a9836705ee1b2c5bf933d009e146c354824916fe4cf435488070f02013c2f086d9107e41ec319877d15ea2dc429492af0b8e15e45c84b719a6a53d45b84af599ca340c4ecc5c7259d20fe99e86a910221e54402911d100e1e043b4851b0d960bdc41f8f6f15ea27645bd95111a7d2bd66be92a51a1d20fe57a8cbe849320443ca8805223a201c3c0933d107e4fc41248b9513b253d46294b95987e49546184b7f8a361b2c3228fd895eb32c4a938b20907f20443ca8805223a323c61989d918b1013e76b851b0d9612fc35c915309a6013c05082d3059a19a4a778351030624e21b3cb8716fe2e5457a86a9100e1f641b3883e972b2e1c5bf86a9100e2e5437288dd8a6623747874b958fb24c441b392f2970f1a2434789451cc92dfe17b88bd8d964ab241fd1d11d3d0bde01c82f7107e435c1e593090d7222f49d3823528e251542bd8533097e3d047878d4903ba4a947388e2523c2106245ec8bd16822cb490a8235254a39c45c894550bae14cc7a08f0f2a6e4a425a7c3cb1f3d20fe5a782f723a22f04580868f107e049c52c4b4f85ee2d3a124cb0516062c345898b0b067a09225a7ce650d52201c74f8b278fb20d9e29984bf29ca2d3c21d802506ce17924e4cc13176e2fec4e48c0695eb30642bd8b00928b47445e0451f8c66106217bc03905ed107625f853308a23a447a081dd0a3d0bde20e9179100e1e045c382f725e6474490a82350dca0f2c18f82d72bae515a372c6e50aee15e457b46e5980e15ec57a42f7970e1b9420e9179101a1ba440387810ed20f9c5ca83cb19d64bcc9d382351cce2c9c4a2829f28ae450438a819705ee15dc5904b27964e2dfa5cad37d26224bca5c3d179100e1f6457f49e38bae2b9a372c0391b5a1b3489f841d22f2201c5c391d126fa1da4372857b0af23b1c603853313c52e1e8bc88070fb24bcc57fc53315c618c4a7249e3a2f2201c3c08f4102d62bfa372c41d22f22014403878115ee2bec5768aeb0b8e4b2c2bb852715ea3d040b5920715dd107686b841d22f2201ca7d87690dca175c4f18579170e0d045ca91d11d8e29125cacae7188d2e1e5c391d115ce2ed25c3cc3315cf14cc57149e395ce0d044f14ae3a5223c3c31993ce93c7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdd41f3827f20563a3c7ce905b20c2037401981c703f90dd61d786cf12ea08a41cc839b072e09cc1ec83d710d60dd428985232b024f6c319862127ca104c4e584b727661df43538adf105229ba25bc3af096e2b724e5ca570efa29621bac29d20b608d44e5883d06e90fce58d8b2d07e644aa273c4d9090e193c86384e721a92d261cf82991683395c0a94b2d875e42d258dd26b0ab510d62ce8e6924ee3a348148fed1c8e3d4a10ec21d05ce480203ac3d301523e6403a81bd27aa10d207bc1d101ed1bde4d882d88c231a84945451381a2144c37b8f6c8a47148c3084b038d3e1b1c35a4aff9c9a3f149d584ce912b1b1c8ca43a18ba20e821e4c83f08ba4ce42e885f5079227cc12d80cb1d6a2252540d3230b563fd24f9d1f129620f2249cd2e5065a1b347d7866b115b17444f948858d1a1a2c6f1485f90e2168241fc6a104f653748fe45cf8ba24a42213cc5d03ee299a037c69f1f824aa42e7827b00de137c21394c890331a7c2b98af50fd7098c50e92d88e671a7c799857304c6272c34346c3a03e5242303d3f9110911e635088ac88234484a0a422f907e4d5a102c22f079a105c208820507ae11e2058c5d723c20344058861e88633bc421845999d6a3b0a25bc32d04064af436780391b5a2a0425b8f9f07ae0ffc23c85230c223ee421d841315c2295c5608ab30f6a49e453644b7865a080c36790a11272484a1bdc0bd09720dec118447981a224e4929823088eb0f5c1ec83ff079a156c3998451025e11e221bc34d10bd0ef69de933a84af166425b8606844f4e34a69822681fb1144299847504e60e7c1eb83d910d210dc1de81ab01fa095a287c0bd0972143c459436986d2212a209c6cf299e435c196851b0cd2082c20792b90826205429984bf1e821d849a0811501d239a2209c6cf081e1b0c1eb88750b8618443f5422f879a0f642094225869a09cc112822f2ae51cee2e3881886d33d040c083688c9b08f439d45ff8c6617fa30ec27b0c9a045430e8af58d3e1dfe33f92488c1b04543068a708c9b09ec962839f0daa1dec5c144759f7214cc8ec812f00ea00aa094cfb9026a04bc04b8128858714cc4258f0f1e821a0408a916b0745011e34f92bd04f646542eb94190d6e480c30b84fb08ea011c9c084a7094621c4a478298808f09ec2eb86170c9a480c341941909f611d401c91c9226a150c00c8ef1291244cc78a82c30596011c3bf80b923e92bb625e8f9888b309ec350801500f2116472c82990d064b62575cbf7047a31d2387d1350e1e1352571d1eb24fd2a8e25f948890bf091c42f484b9e1e4a44a4f8f410e5207744254a838cba38ea538c533086d2196a698864947718cc36049fb88be56da4e4cf0f097e0c5a4dec9170aee243a4ccc1151e8125fe567857715ad25ae13d92c4888f3ee42ad8459088e12b4aba802a92cf12fc8a98fcf076a005ca4d494580a2098a456d2c5021a3962440c7d91fae4b8493c48518ac2462a41fc63306511fae8ef88b28fcb1a24932479f85320a7413b8331225e4a0a2edc2ab018902762ed83cb05be028c0218833095a150c253812f013a00aa3afc0a30d0d080e10186c2825b04b42144661889612d425e948c898b131422584bd05961352260d43b28a2034204ec31f07a6025c7ae809d05ae10e40d884c10d86214420745db811a55622b9c025069a09cc72c4321897a46da100c201040e0c822b4c44b097a133a27bc7690f02147a190c6b7036a134c04784b906411346155831888170024352840a883b57dc267440b80720eec1ee90b4881315040e043db84c6088c940436789a618a4317809f10950d7e7b085c2868319fc04b81811e810c5e1af8628855b22b40fcc4bd0055079612382531df226c20bfce8f09a23bf2099d43d1f3212f4099400980720022062d3b50189019625c84f1099d00260b680092856435c0b6800901521ab440387d900ca07fc102817f087611448df840508b6566c154823501a217a475c84b90b8a13c4314417f82da019410281ff00123e64944943d09d624d418b82a908b501960b6800901520f34a3d8a19083a410c0978fff00ca1144225802b2252025c155957f08b6400c31784f727c2102403e85492276000a032c16d0012286409783cd083a51ec7cc84bd00560aac440400982da0f3476f816d02fe08240fc800902da05fc10486a50d5a201410281ff079a0d042a195eb0cfe14dc2ce8065014a004435c875f099e0ffc20584b901a20ab42ed95790c660d9c0a681e526224cd21b3c3db216216ac8594341801205b40bf82090d5a201c10281ff024204bc09a81b1012e177426a8fcf09ae24d41b382ad2af218cc1a0417f82fe1b3c893816c88ff20fc03e441d826a4dc20bfc17f03f311440f1c6a50ab505fe0f185d702fe1ab440385431f7219ec20e83410c6607e21a0c14d266a4d9c977925b06822f2a20ec3db25f64d9c98e41e382da0f340bf81bb03821ab440387d91dbe1a9435181e30876132ca8d948929fa0334a0a41e382da0f340bf81bb02d64dc4356880522be201c3e187811dbe46c44a285431f72177c06580cd0a4e4a1ca7e829f0966078c20e936713921c542bb8bc8883b4f8c99a897f1e1a15a464441e58f3e4bbc3f58e5a83c71e0497d93670e2a15ca0bfc5411d1605b4a3d8135025e00ac0f185db012e49d409083cd0d5a) (ReplayFast.packedGroup 6 0xd4001855b15ea1a7c02e80051de201d414c89b12292283a03ac69f0ae64af44a2806385264fec91483bc80bb1a7c306839f074a466c8b58570800b00d410880030ab62bd402e869f0ae64af42ce950d29a600ac43893bd074a077c36e83e1019e0bfc292800480bb121c06780cd07c20ef2002c0b11b420012001c003257a156a001c05d0ab61a7c13b8273006a1ad435b806300060a1c14195ba80c7156c34f8063026a04bc2a0802b085255f48ed807480c702a435b9055037e03740e893d500c5000e13d855b0d3e1ad435b8277006a02742a080032afa3ad40689149016d0346abe8277053a39c49f0893521ba0b1c3164003aa1a1214108855b0d3e135c025813b021a0444a12941b0005027613d855b2a1a121401a82110d3e1ad435b827301ba167481580d11bf655f407d827f04a626c400880ff099a027416d40fb84f612146fd957d042209cc2ad80dd20561a7c35a86b7053a53c407d88330a7a54fa07dc4851bf616741088543044e133407f82dd013b02747718f4b02c23a3a068c21101a103762ad869f058503462ce902b1b423a347a98161155502de1f083a2816316741088fab21762c8c058933524ee2e049d240b1a4a23a3203bc6b720aa06fc0e88e7280bb01740218077104641a203bc05d008609cc058801109ae01dc86e40b1806a017413b804900fa02e4058409da4ee0272058c3e1216901762ad827704e600d402e80b1128a150414e833101f6463a058c69f0d6a1adc399879e80bb09dc139803500ba25142a0852080bb1a7c13d950d006a084402e88650cfe47c202ec69f04f6121413b8273053a0cc407680fb0e5201746fd845f005603fc1618da11d1a3d4c8148161013b3d4c77d837f205101ee09a89fa80e313c43274063a196076201ac00d131a003458d86cf006a018c26d874680c70ebc031800c806b0ebc00680351636435c04e829a806b003401a82830e8d00d6006807b075e122c2f084570e8e3a3c85f827f006a428c06f80710de61e6c221407b875e003458d90d700f6027619683c880f7003458d8277075e080c03d8f9f26de50e203dc3af00c72c6c86b83c880bb015c008400d8036154c006401b801a006c03c83af00c64e0413d887108f20172031c00d003649ac1d7805d00c60cb4143807b07fa0e7a03dc28d024201ac245813d1d6a18340869237019a44b422884a700f6097493b93b302c901ee83a905f21a643140f590bc80c701ec03183af001a006c935805d136a0f6475a80fd08e901ee03183af001a006c9358295046a01744da83d91e5a29c42ce92fd01624342031c3af001a006c02e807904e609dc141883300c60e5c1cd868500f604bc05b407b80f60f64068837b0796052416b4063850609cc1d7840f0ff6037430484ad013a06940d884af094e29c4114859d00c503761d7840f0ff601e4139883304ee52dc89e91610ae20374a59864f095e434486a90a3219e194c6ed40dd84e64b541d7942513e5017603c803304e6061c79a4033895a004200dc00d075e006c350827b290215cc18f829908b2098a00dc01b001a01741d7818700660ff41d7832d073e421c75a80cd225a0a64870862a800b3a34814907521a6431406e800480670c7c1d78033079a08841fd81ff169100ce18f83af07ce09641ec83f107f60a645a0803314e2061401287ea84b30c7c1d7839f0c1a09640e982b484b3054c2a18025143a0a6202ec05d003609cc18d800d04b204d4097802b165a0f641cb839b0b82111212cc31b06560c7c9868b2d07b211448d441fda5ae295a02ec01b001a49ac1d783e703fa0f641f883fb0732088402e41fd803600341d781fd079a1014110c1bb08223e220fec01b04fe003493583af03fa088415a860d088e14cc1a78258856b0ebc2ce902b1d1e43447aa816124ed0886006801b03fa49acaf58273075e0f9c0198153002a11448d841fd86360ebc89e871b2969006e1d7801b0535061e33d877e8163125c96686c280372cb41cd839704e602c400d8135025e20cc05b401b875e006c0588b2d001a0e6413983d907ae0f9c7788f2d053a25140c382cb20563a3c7f7905b1f863bf20c3c2b50a82335a0a4c62710d2200a058cb2d001a0ebc00d839907360e5c1ec926b01620f340dd84110952150c14e84a1044211c42ce800281630ebc1f3805dabd600ce0c3843480370ffc596400d875e2cb41ec800d04f600cc00d832b00fa005400c81531f0a472200dc033165a0ebc0068b1b04f60f6400d92c5075e21ac9d4834f00ee21c409d938c80371a842eb801a806700340198b2d07b2003413d83af16361b3c1f9897507ae1a842b99157065602c2019c3af2901003659683d916361b3c93583af06fa0fcc4ba805d00860034195828d00fa40ac77e8017002a01148ab81531eaa3c640a48f9c801b017401983af0d9e25d41ec83d7082e21ac0fe85132b0203d47b693930a660b9c1ba91571d0e00321bac3af1f0a527a173c533133107f602193a920ee0a5405e894d111a121c86a908d107a264c3ed405d80660f641d7837d053622bc26c907705323a3c815805f21c20374846808523420b9c3a18707038e07147ce81151fdd00ce1d786cf12ea0f641eb83e7073208a40198043050e0a0c02e94930a25017677e902b211a139c8518f9d20c20b8402e81c70fed00ce1d783990b52)) (q (ReplayFast.packedGroup 6 0x9869078d2684b308846e7917910221e541278b5f046a50841f4829f05660c645f9424f8442373c6e89179100a44748c5857f0af23a746d9422184422ac2113c69507064f048ba4223866a287a110c5551b7a492c6e885551b7a08847df8d64844307dc101c10103d7493c90841879b8a3744638931117e6061c11a93b91a4d061e3528319053e5082089d0811b950406080800b83d6356c0c38da300161b34101832d1f5e19ac97288ac801707ac6ad81131f7e369c6d58da90016399c6d241139b4e36ac0f58d5b030e368c1a9800b1b4a088c926831f04aa3b3c11089c50d9e36a478691370afe044c6d0422396aa002c0c38da30af20e846cf422183d644fc6ad4203830e24a46d141eb83d636aa0ffcf132536131c8fe41eb9a3a002c4f7833703d6503435e8235103a20943c0879502860efc1f48b55053e0c0415995a317d107ae0c38da30c661744485829f045a08d42f94187801636944d389a31b5627bc68e818703b236a40ff8da70d8a07ac11e940d04a220020f5c00b1b4a36ac4f78d1d030e07fc6d381eb17d107fe19b85c721fe4774a8a881d104a16c43ec87690f021ff40a185e52282470c082841f0ac61b842be41eb9346269c0058da51b5627bc68e818703b236a495e946f199a18cc8b4907f046a207441287810f2a050c92b83d316a90766883907123a21df48c886e701c60724174863524f9061e68e8337001636ac4f78da51ab6061c6d486a927724c44403823517d21e047338da713d20c9a0c3cd1d066e002c6d288b9047a464c5f440f9877203e2063d367018d002e0f5800b26da356a005c1eb263226a40058ccd007206da005c1d91b4e4c646d58da3030e18cc2fc89a71346002c080c03918cd002e83f88250f2a207c3bb881d0ed245a419a916527d60fa41f582390482453490d81c7000e0404183871700161b5a0f5cdab030e18cc3be8da883b319140c341b7876606c65818002834b538430d4187830e36a401c8c67034a2fa40d891d11b4506c6992803918ce333419a94a3030e36a48bc8daa834b24a40c38da90db21a8413d82ee830f175c7ee913508310616ac58ff882cb30bc11e8bb28293004c39e41438f2a1dc43c4952681fb1aa48bc80fc827b36d46398b611a5205c43a240fd8d16373207dc261049e00aa07bc589247103ce33c8681284e5092076c2e323f503766dc81f71ac1034e377840a816f4764512409d9d123a342b38e6080ef088c01c826280eb02dc65c818d097e01d468291671a023424a80869119f6171c04e8bbf0072027c61e83370a663a449748db080eb01dc03a8b2a816f01dc595409395c63fd203bc18d0af601dc0498cf519da336425f853328a23c3c671857f016e340423680d31a0a3e7c28d804f2346455426988b3177e10ec67d80ed013e1ed42f640d39a02342432894ff29fa174467d40b78af633d403b8ced0a663c3c2cd84bf12a21064aa691e102b202dc05090f8816f06342eb895100ee33b479c84bf0a664a447878cfb2a9a3424319859b016e13040ac881d01422c9a068c67313d224c204ecb2b00720c8c61e959b08b608d4a578cb880eb342465c809d00ea33d42c48ce2813b027401c8c3d066e4f0c360829f103a1e0413e91c2819f079c1f5409f847a027a05bc57f27321aea03bc57700ee33d2058ce7b2275027631986352ae2340203bc579165601d603a8209007230f466481e7013a29fc2d492f900ee397465c407580ea027453f85a9031a02c421683cd07a2135c97c8bbf187a10ec22e8077206633ea058c075013a135c03a8408813b01d453f809d095616f42dd8541299e06e48c183bb2ba902762dd809d22522efa04ec07514fe02742de80b1026e30f465c81210a36341427f8951016e33ec3918f39046a0d6c3b686e92226533c66440b7813a146c6828a7f09fe01d42de85bb016204dc29f8c3d11021fc48899127199102c6a0e854300720eec9ae8e68813b146c682851509fe01d4411941d199216f450c9365177d01d603a85150086027203ac07514fd027e01c8c3c80eb01d42a9804280eb01d401c94cf077501d605494cf199200e461e855300e9027653f94cf00720eec05881b70dc501de01c8c3d077633d46648121013a01dc04f855300fa01d4058c4cd0a864d742de8e6880eb33640488bbf083a10ec22e8cfb047a01d47cf8d0506160b043ae927880eb1adc19f835f00e901de01c8c3d199233d4090809d177e01dc0dc8cb90b7a135c21d845d1e8633ea03bccc919ea00e41dd8c3d024201dc7ff81a91cd202c40ad855300fa4ec47c840b1824239a467a8ce3129e252c7bb81430aa6336403e870f01a603cc28e90232036409c234830b0606142a03bc07703810276090818d085a02a450c8077837e079c0b586fb197101d60db81b51cd1018e15482dc80bb070407b81be80934efc81b4047948e297454f9311154d01162438485017a5262002c4310909000e01a855b008e000c2ad8035000a0124031804500b9018e021855b0d3e01dc35a4049800a156c34f8003006a012476e80451de23c82024c55b15ea150c024805d80fa02e436e83bc800b00d4001855b0d3e15cc95e800500ba04d40978e590d020a6c303829880bb1a7c2b98af50a8601741e98ec3073e3e141d289d509be4cbc8b5922927aa3a44491829280bb4af440c8062800b) (q (ReplayFast.packedGroup 6 0xbd62068a6b14de0bd452f842b077a2994282842914d21a745308f2f0d26454431985d71f4e3f7425a913a885329bc34882f514be103453583bd14ca1414797904c85eb155c53682f5131a299a206c4290856155c2068a5e885729b417a942914cd10a651683bd2ad51036245840d14da505c17a8a66881b122c206951f210a297c5308a6908da2bfc95e83dd21bd107600282111d6e41021ded42914ce0ef417ac6a505ea29ba1dacfcf0a663ee40258f4085eb178453682f514ba0024420800c85eb29b41f382f514d2175c8bc8805223a201c3c083b50c6618acab88a5b053e298c8c584178ac20f0a17aca6d22f220443ca8805223a29741da863514d6462c1f582f50b5a2992209c57916c1102601c8c72880b4fd42f94403ab123d521ffc03907a90ff61ee885902010fee348923c87ef1a4434b8dfc813f027c67d4117a4ea4d7408b43f3807230ea1f8c32d26550f161e28ca887cb043ca0743c5923e0f141f78c8b22f2201488e83e487df14cc1658ae723b2025a1f2d25518fd0f262998f96878b32a48bc88052ade447429983c51f2e32721e2ca6b18fe2c5448f85e102da4ddc0068c608097012c08781ab02750ef62aa8a6c876b1df453643a7a84a00fc1d443a596de11b45b0436f8cfe17bc2a141338b1a35ea02ccf99097a04cc1b784d100b10c6e1e980a906360c621d1c301073718cc91e4399846a4aa201dce95007640c21cbd2a10ed21e3c34a83350ece1f1c3b9867722d239dc40b9369229a0fac1758309039e151427485ad26e5047e345811e870f02fc0ee804500550dfe9c1859c86f71b147564007800e0e9c38b4375866a552c8b24369aa1a44ea1b1c039006a055a15cc4bf057218cc447862d0afe0a7c8ba92272221094673b825122d10d7e34c833f8c6a48f2198c6810cf2177c311842b06310a4e0548fcf059612fc948957f0c5a19fc340867905523d04149842b05bd0c962e7863305710c6e0df829f21510bfe1e99179220e201c40881e70f021e5438583e9060205ac9fe845a85f70cdc35688c11e9e40d2173c7a50b621cfa171d1410ece47dc19b83d30632566c14f8301078a0c940b581e70e150b2e0c0853b1e81028e1e982df05ae028c2ed42b98d2a1af440e878105710b1e11a82c3861639da15ac4cb0ae90a4e9e688390add03ee146812f052617442308f8b01f613440154293889a2bb2146cf8b28050a0e04b89c882ab05546aa427f84fe04848a087670ed247dc3c784730ea509fe05483d3143206fc0f392aa82ab055471d4263a282113c907415584c6055213ec533079d098e10c8d9506a609fc180827d241e08b43b68767053e1f4488e826308b6308c1858e37126254042f38e2c84fb09fc18083530432365414687530f021e3c13e8e2305060a4c61193af061638b471b926d282d0a4e2c1827e851b08d413f829f0566308c18c828386a6098a13fc353043236541f488010f1e1da43c091410ea6048414f823504c60c649d791371c5909f610c8d9522e62b82131c2191b2a328c5c7954315c1098605482610f1e1da43c0914120fa470a130c3eb07d2079c180870b2b3605aca9442598a223c42118c449282d08666aa8039194608c410c8d011bea2b845c78ec70ece1dcca8e4231a99e388c2bb8e11285614cc8ec8368843300e450d803482ab00e4651411f8d321a4468440458cfe1a0408f40278916086402293ab090a3f14013815507c908667da926724ea39448208f6302c23a6a0a8c51724b21144a19413198b632541858ba282531a2c9a8918c807f00e401f8ca50d4a054434582810d5220443ca8c6505120eec537838b072204c401c83eb18c900fe34480390d4a0544142828905020994354880d0fa608641c5839104e600fc3a3812918ba0d8c319863518c2199433386cb23f104a601c86890d5220343e987470462299c42088f306c61194319863514d619943658a6501ca15ec21d8577145a04a453142318262487a01fc03918be00fc534413183ce07dc0f681311f4611ec74a403f807e441a10cc7470d121aa4402877304ca102c61b944f1895054614083af02a200243a38258802f005c84c415180720ee41188bab02a20ebc88783e7050a0a241408e7f20ca429c10c909484630ebc8878285050249a20a8c3b900720ebc887828505020fbc0a882d7175505461d782fb004a05441fb83b9007229b488783e7050a0a2414081311cfe0984118815f1cfd09661dc80391936327c12c8c9d1cce3282130cf8d04323e3a12cc289075e002488783b907ce0a1414086510d9a096411884030d7109668878265007209849638747193a299c61b8327174a39fc0af86a7100a1dcc12c4261994e327c4ac83270bee13347728baa84b30e1c19e8c4a846339d4806901d0432405a0cac55d0b39054e01c8f8b0069008601c803502a600e4009801f1d5e3e2c09d802104623b5c0ca4231879651aa0cac15307ae030c047808d226608c2010c08900260234010808b075e00e418f91bb04c6065478c887a82a71b3c1d78705075e00e401a8021003e023c05f8153284a0ed2127c135106508865138a02830f37441278b5f0442373c12c8d6511ce061c12c8d6511ce31c41108dcf22f2201c3b4827d046a098213ec2591aca239c63882211b9e349cad0905084b308846e79179100e1da401c8c7104b2) (ReplayFast.packedGroup 6 0x24a4239426f8262464c0134193863e493412a89c4804f32641378c3506662c3c0f280271926175c2bc819319090cce0138c930bae087464a826f186a32640988333053e079488881930f12209499a91748667498c22d863306021fd483f426f9932009c649841d192e09bc64283b30c3909be64c81e5083a325c229863304de009c1998c9302620ac43ed838c8667009c64985d718b604c41e183bf066605c433782ab161e110491e426f86fa316c10e8c95004e324c48a87890f0220943c786c107d60fa42c7859101c60c1c137838d87660e32229c027133e324a199c02719261a84098891707860efc0b5817106662c3c34283d30152093c0df441d804e324c2eb91910efa45e42bf8633100e223c3158781190a079420bc29f082d08760138c930296325c2eb864525223214765829f0262079462d8c9905fe45e4587880702e21e041e1414ba2ce19142eb8fdd1e8a44d2083d07f103a1e0490381cd2222207c3bb923d289e0cec1c280e312be041c10e874f0ea2164c2c78719238a05e40f6814a804f04c420e85f9004e325c9a388110f2a201488e8c9918b60ac448889150efa462c31f86412a0a0faa20ec5f9004e325c9a38805223a114a013c5f918b604c40138c910aae31ac07d8c7908da1072013c557004e325464c8c6b21fe11d62e38635103a207c41087d90faa1ba493f80e1091a1952013d2bd0aae31ac63c846d186a17e4013433f8d3218d49cd413182a2325423a8c9308f2316c0988c990d220cfa23cc91708f200d461a8475192631ac63c846d004f009c532415182a2325c17a92bd186a31e464c847b190a347cac681e488f7054464b8c99257a31e461a82f51b5e079223ac151192e11ec23a869d0d8a4a6495f447588ea316c64c847b0bae267c61a8131247e4a4499a447b88ea316c5d186330c8a3254098936126ad11e60a88557192d11d60a8936d192d01be1d9806e87431aa4403880d0eae1ba4034d10d00d24d5a0a8c47519261a2c64c8151192a0e84354880d0dd211349918c9109fe117448b87231e72096c1258011025e15a4a6443a188f232440a8847507424bca23cc47508f2324a0a8c47519260544a148c9108f3039421d845725e5054664c847519261a2c48b86a9100a457c0a88c6b07de32149e88c7882a331e4649868b0d52201488e8c99122e0fbc0a88517190a167499a929311a2434223ad31908e711346484453a1fe3262102c6cd040911363528c970bc2114c2268c930bae2b9c64c444d9922114c22684618876115e2998fb91f9e53940d58f4088a7325c6428c9922f220149c58c78889b039464b438d84f641da102c3af065a08121bbc7af071a0dda024c5bd009111267c78e8102ba3d22222c211202616f472f41e5889207944c68d41088a1132224c1e503ea25b42298d4108ae112481e931688af114c4948d4088a7114c688926b1a8e00e46248473274d114e01c8c4903ca155c6a3845708a635042308807253e11ce23981e503ea155c6a38039189247445e58323046a566c191851724b2520c33386252b5111ce37781f488c345e46a4445383ca155c6a38039189240f42298d43046a1a2c7ea4457807231240f2896d08ae350422486de88af04840f285571a8e00e462493a7046a115a0fac1f51a8e11162ab81e483eb351401c8c4903ca07d4688844508a234b434686a9100e20343b486e906ba08d42298d4123a22f2c7c994e528ad115e696868d0d5220443ca86a52bd644dc22b9456888b11140908d2d0d1a1aa440887950baa115e6a08039189247449d38f951795111601c86df189107d601c896d006907960179319005e350c0f28d470d161a9c40387690e8e08d401c8c4906ba04840fa41e5805e34844b681e5076601bcae08d432b7e34b20f2c02f2632115a017ca8b007235042228d471892118468891d10d5a2f2c403880d10221f643b486e90f2a00bc6a293a7046a0794238cf931dd23c5a017cd41007231242228d4708c234448e88bcb064600bc11a959b03cb534459b402f8d5a201c3ec91d1179625b481a91850ce6048409385e9271a2cdc21d81e5005d11862228d47007235042058c4923a22f2c1d7831f274e08d47ae80430539111601c8c49088a25b422cc3b30005111622b936d0889115e54585571a5a350c6598d2108da009a227d27f0e221f5a226c40b1a8d11169dd8a8b196634b40a28445088f0f747d144458c1a352468f8d36804f051401344438c6a41b2005cc731ba6002c8a08693209110d60d384a4885334cc5498145197110368209039091e39d21d8cc8d16f23b1c676409f813e2efa1b7c5570aa6114401c836f15aa0ed499f436f86de0ec42a982f715a50dbe2068453046a26b401c82f5230a04841b7440d88522aec20686ad100a44749088ade885310342a98557088600e417a84352bd6048446084288887145c22886ad100e034c944843126ce26fa21ac57708550ec61d8840d8aa62b5c55c911b100a447492a88dd15890ec601c8435081a154c2ab82f5152a0ec44bf81212bd510d62068ac2886300e417a44298af628c2206c98d0aa6103417b8ab6881b0bdc34486a7100a447498d863326b6162420685530b3a15dc56485d708161a842148616885715ec51c44298d42434430a838908ca1a142938480881b0bdc90443bd8a6615c47dc92db2245)))) (q (q (ReplayFast.packedGroup 6 0x44a4a22901306d21444005c6b722520f2c96190130422002c01f8ed72346146c22f854109a60b341cb80eb0c5e0d448e68044807f002c1e586b722524b0c80985131d8a0b34269400b92520f2c35b912904220a1c291800b071a09b42de8dfa80170a1c29184bf0456023c35b912907964b0c809803f027a002a01fc3cb251a1c6c079827480170f2c35b912904224cac21b808f01e25114a8684bf053a0a5c1c483910d0a189c16c8397099622d4222812102021e8c01f8d291ba6044c005413d8d6e44a41e592c301e25114a86928d042208d49e5825310e250dc0e987fb10ea150c21d88590202037409e87a320dd0a566a88731194103c635b912907964b0c80982110cf21a8c13a8437265603c4164928681e319f414a8393072a03c414b42958cfa0a5414e839d01e347bc07889b711690a1e115808f0cfe0f2c35b91292586404c108827526564a1c15582cd1066117c2de84d6807f00fc8c4910884eb0b1419189fc8457023c1e586b722524b0c10885d7251a149413a82cf045619ec29b8e3f0c362314143826d08be56f2115c22b28320e3414c8f070e1109d6292862507961adc89492c3251a175c0478211053609d411585350a6e20cc05386f6853750641c6829527960a6a115c27b04560e3413680150b7a44e41db45258bae0f2c315861505920b1433d86a1071a0a74291d1ef01e2218c03e45218d420bba289c6b722520f2c930451187961adc894850b8aaa084221ac03909a110c68a081e487db00e419942b58a660ad47dc43c9a41e07921ddc335103645921cbc435034e404a1a0c35f03ca21242bb857b151228c429991d906810d869b3878f0fe20fb21afc555064f2a1c54a8327151216341b0432786be2a4454a83270c6a4e1c547436195262a541b0835f15220c9c31a8a8f0bae18cc54385290d421204232928a86c32a4c1b0840b15190e3601c83ba864f2a4c1af8a91064e201c3ec8361151a2a54402911d150e4a4c544880d0dd2195427f838d0b8a2b9a1c6cfcb0bc90d861b08327100a44741af8a91150e2a5481e8a8f26b6154c0f24361820e2a4c1938805223a2a541b083c915110d865438327100a457c54a93d126322a3a1afd42906be079454a8a8712260c9a1afca8d064e201488e8a87152a2a4c1af8a45009e2a24949863320f50d7e8e88430864f2a548bc8a92858f4af453b4221876600e42ab80028327041ca5486c71496064c529836508da431c7fb83b914b2291c52586970719064ea548a4b0d3a2964349932b256a0c043198fd3247a291a083c205058e08845248107152e239c17a823d0326061c7fb83cd150a28d47d485790876115c55442c7844229240838a9711ce0bd455a9311156508860838a9711ce0bd455a8193030e08845599179064e2a12110c107152e064c07c8186820f00e4083822115662ad40c9818710a6213c17a82c71492052c55785c7072e0d7a163c107156a0ac41638a8486bf4af453942c785ea064c0c38853109e0cdc400920f045a1d143b58767053e0b840e280e3223a3b2c55783612229041e1108ab3156a064c0c3884f00720bd411e8239149251bc95e8a850c6629cc19b86950676041c91e80e323aa4f0a110c193044210c455a917910221e54542910707d25194838422180724e9c17a41938862064c55981b701ba2ad48bc88110f2a201c3c0876926222924afc93a7046a2a14828812104422a5c73383af276e09ec557422187d6549c8e181e716ae28d20dbc5e10409064e0db86c9032646545394193956a0df40db83b926da2abc1638a4903260f2c18f822101b90b1e0db936d155e239c17a83352a0e03743a3823523ae1c443b341b7952e06dc55a803905ea0b1c06e835f155e43fc2e3881d103e4dec919844e86bf17e454b803905ea06dc55a82c701ba4c3c1af8695066a0df44278a850a1645a408393c3292e089a285c69d1f4e175c31980b11fb90d7e34a835f247a0fa455786330f1e175c31587812bae2a12163c92914920b1c3a341b794e600e442a9429036d13c60fb81ea89cf1a3c7bc443583a210d226fd03d107d136e1e9875e87ef1a2c1fb4139a67a04e226cc025108513461e28ca6896f192c7de44ad89161e72253c48b28ed051e34d8146894b13c444144a1927a19d49c44117822e3e4224bcd6706162fd223dc83306ba04847db44738d3e174c2e88f8b0e8e47f4202885e8747483c4a082350b8a3ce20f8cdbf1ba62d846b381f103d50816a1480dd9a4611cc6e482051ac203746e386890d524ee483886e7148608d414f830105662d6cad18bee81bb37241028d6101ba4af466986950746114e3628ff7071b146c1c643a381ba4af466984531b710e3678583a30cd5081606e820501f2081406e8dc91b8e1a243548327a772201c11a8781114a0c9a102c38d04da03744d98021040a472a1c6c38d19a6372415c8fbf20410e3695e80dd871a334c06e8d6111ce26cc00643418682212a1c6c37d0db2371c23d80dd1ac2239c1c6445380720e3663683351b92040449e8aac81bb061c6e480dd071a371c3be863508a6370a1c6c38d01bb125c6dc83e71b922ab406e8202892f1554136447b8aaa36e2239c03918d9114e6e4838d1b8e11063be841d8c66267a1c6c895007236e46368dc9030e348c2bd8b5b04fe2fbc18580f702010cce1378c970262) (ReplayFast.packedGroup 6 0xb642aa8137023603dc0418087010202141ee81810002231c7f8908f1e0206bc7fb89770616429417680c8800303dc08d818107ba020c0438081010a000447b8955240e3fc47808785035e1d6c15e8ff71445000607b811b03020f740418087010202141e187850f123fc4780875b104a06ac0d38f59205a00048ba86bf02a21a4415e88ab02962522000c083010a0f0c3c488250002250c908893a8003020c04283c30f061ddc0c68695067a02b400085ad149d060604189571342265449992070f12209490889888237020c08d857f031604dc0c089571266481c9139174830300e409b818b023615fc0418085030223f41a888fa830303dc08d857f031604dc0a881d303ca24bc0c0947483a7020c04293d31ebe1a4434a8235047a22ac954894682a3020c0428389118d04de07b80830072074c0a888c7117e04dc37d41d381ee232c4ab8901010602141c78f5f047a048411a9137132d054607b81d3257a05420e9c0f703ae1e3c95e81d312ee0c2c9a7884683af020c04080850eae1e0415e83c3257a25da0c5c0f70236152450289a111ee26040c58083010202141e187850eb60af495e8a228317260447b89a10106020404283dd12aa481c76687850eb60af451186c509c60c947e3418183ee211a08dc11b010a06040c583b32115062e04283dd212504de46f88cb03ee20ea08dc137023607942c489608237046c455818101ee062c7658150831704dc041808507861e043c7818a83a7020c04283c30f021e3c1f583e903ee075a0c5c5850b5a0fac25f898e826f020c0428a05134226041e187810f1e4bb208dc5f90302074c07b8081010a393409b811b03fe276c2c089eb0ada0e5c0c58eec872f16044f589a1010a069c1cb877b0b5a40621cbc085202a0c960fb887683ff020c04285890d2239ac4b041378bf239340c081d303fe069c1928633010a405426490910b5e04da192c18103a617e472681ff0356076c26585870a8507fe04080851dda17f477392231dd5062e2a381151d75060607b81d303fe189c312822903021a7430b41818c4e43c43129291031639340c041ff81ee074c0d786b90c4a08a435986af204a22ac726956083af20ec426830b10d9074e7f086251fc203dc0418081010a189c0e98ed320121324802929b01aa3f8c3298a2312ee4f4c34989d283a7074c264808301023b520e9c08303a6401a09bc0f702a21b1409b41d39fc2189c07b832503a6054409bc1ff026d074e0e9866303ad0c96362815103a6075e511858913a5074e2d781d703a626842c29291131d075e47b92910b0a235a0e9c081010a0c920a8c083010202144ca81e511be27e41e1874d057904de0418081010a26540f288df13e20f0c3c2875b057a20bc4fc918302a1046e0418081010a265450281e511be39ac1e186910f0a22ac3ad814b057a27e207bc08701ee020405480851dde0f4ca098f0081ef12e405480f71d9201fc18c845b220a05f425e89b081ef04dc07b80a902361a7c34e83dd1c9a075c0c58180823703dc0e98ee303ae046c2c3952c83af02a404180811d99074e31280a907a6020c04094131d9a12d4abf80f700fe05f426d802a830302047818eff1d7e151c4e389db0b0a270209bc0a907a604dc0ee81d7037904de07b80a9242e168a07bd51f01520f4c03f855728a614cc1cb91d9030200ac0e9830100ba048409b839d01ee07944ab89770682256c0fb87f881ef0e3c199890101ee24321cec981071e24aa1cbc1bd0f2e075c538438991860d4634a93d2864b0af49bc871c85b30c942aa82d8866315e44f242d987120cc44788081010a25ec42d87850eb620bc50882d92bd217d2198d0d7064b0cc419283510aee27921a8c57706a10e3e78e885a86a315ec7df889c86630c944ff803913ba271c041808704de079442d87870f8a392c5024325864a464c2998fbf097e09f47878f41030648b2192c325142200e44928351116e0f34040808512f6216c3c2875b105e23c403f853308ae0b2c149833110950c965148153129e0c944bd4389807224921a8c57b13fd0b660408085105e117450840c58072315a051d57f07a6028ca7480c485370b64205829b07120eac8e8844d06a2102c8e882b101ca32942bb8c8f0a66476435688070fb217942e28e8b0f810e268e882d900720ccc17a8c6503ee1ab440887950e3a32a40698ca501ca0d4621d8577076a323a14dc2d90536474401c8b1885b300e48bc88070fb20b6429984fd08ad0b6698892f306a20b64004931105620eac22683cd22f2201488e880d0dd215dc4de8e8b1dbe0f145408c890d4202dc293933318ee0534240863308ca0e3a1a8d43107dd0b6616c8351262200e401389030aee0fbc62c435180724c44a75833285b30a6c9888039160e550419942cf899e135c052813c859b00e48e88332853747442bd83ec84170cb414d80210a364dfc36686690416103c2e1919710290a6e14d92d50ab50a6e6d6832d0d9a4af48bd829b0cf619ac21088230956150a164c0132aa50a6e46992bd08420cb436684af0cd50a1e2bd887c84eb0bd48a08340845710c4199408f811a023c06080c31d8907e605490dd251103a6898807d01d207020e9d23505bd04f604781f8822710ec7d440f38f9e4a82038c0710c5103c62bc8b6881d705140834045807231f201fc3cb0d6e)) (q (ReplayFast.packedGroup 6 0x55ec6cb42a7846a0a343ac87f300d2054c1be890b0c66195c182830d0fca1aa4403876906ae0d7419c82a7057e068401b80950dfe1d0c135908d050241ca153c235051a1d643f98069121618cc32b830502a608d4146881f06fa1f943548807101a1da43e9920f06ae19cc19c82a70e9e1d0c8d086012af6137c6cb428da2ba426a0ecc28d1055000600081d886a300043cc43318002419a02dc00100b50c9600092de827f000409f42fb80024dca176c0010e490b9e00091bc81cf000407342d980024d5215ec00124190ade00087ba854700048cc42a1800240ea146c0010dad0a1e00086d281670004059427180021c1a007c001001d098600086da83ff000413840fd80024672033cb63024e4504695400b84c207fc365803900162bac8948d2b2a8e2d8a005cf9f03fe098411e86ef01fa201488e80210d961a9401c868900ce0014143907b001618cc7bf92b8850f2f5ca688af280cf0004344912900ce233c5f881d917ad098637780fd100a447401c8c6f01ca10ec0808261076a31a2130d25518e907fe9d380391f3e098406981fe84c300e45cf83d321ae2c24a688c5483ff474472941fda17e57248634133826636420ebd26302a9074e5ed935f180d06be34b864c835708f479891d6834f15ec5b241939916302c8e88e0a8317475caf34173863645dc78b4151a4e2443209bc1371c3205442ab8db6826f04dc0b981511b6e154ca2a417382e6383cae88235031505ce0b991d1181d05ce0c98e0f02a236dc2a98e0701f605ca0c9c1511b6e154c70393a70326360c11a94552b360c0419182e71c2d064e9d3823502a236dc004831f0f7e34fc70983370d1646348c3880702421e042a9831b28a905ce2bd8b7a82a300e46478acf02a238640b98b7b024e1ab44038769228234fa0b9c1731b06054470c8039191e064c11a95d11c1e4744a508c0e8327054470c8039191e062e35688070ed2062a0b9c1511c322b3ca6386ab10221e540b9951716f505ce0a88e190072531c35588070ed2323c0b98e0f2ba208d40c5d20f1a7d05ce0a88e19298e1aac4038039191e4d9c60782fb1a7d05460a885551c0e377c01c8acf191e27b401a8cef1f063efc5bd415182a20ecc2aa8ddf091627b411085d300de384c24295be82a315547038d83159e377c6778f3d1a7d04de01c8c8e823f167ca7182b720b100ce2ad80790065046e01c800c822719d41c040ef9cfa3a6c2fe8ea8810b1a54736407f810a01fc56e845d01de2b34042955480ff01fc0428a4100720bd42bc8acd076a044c1a0407f810a178403f8aa5007207f486b8f1e810b021403f8aa5299e2b542bb8acd019312fc17b82cb0a66507cb01884a810b01fc55286cd010a449c78f408580fe2a9428d942915ba00e417a92d51b5a008495d810702aa2d3c08f863314ae1934560408384c20d0203fc34100fe2b9401c82f5010a09fc041407fa8522ba403f8acd2aaa00041a0803905ea0cdc03f8acd10de063413f8a5703fa1d14907822d0ed620042b081730ece0a7c15080e30aee447476590670d8218fc0aa4085aaae01fe03f8ae88103048418d404b940216d4025879680ff0c9c01c82f500fe02040418ae5010a07f4043c745054608b2042c8730461020e52b803905ea0c2c40082350e8e07f2040ca4100fe00e417a8337285207f4a36407f80720bd4299807f1482050c4128ac10d264f2435f407f807209fc17a40018002105403f87810106021401c83c311f901fe3c08757010202141a9885b00fe231c41780c90ba2046c79c407f86a61e0409b823500fe1d1c064407f80021f6403f840b086e021c21d845f089620cc512927f1155021e3c0885b12c21f0c041808708ae258c7258980826f1e0400083530ed20d741ab81210ce619bc14691250191019625c80650c51046e463875701020214af440f780420a6a064c971123102b614984bf0c25000600082d901ee02b42bd81368003000406480f702a215ec46f400182a203dc08d80010af62182000c151007200040c582870665062e07b81ed02a202b40418081024e068c397915d1d8e15ec4fc92bd1285046e0a880f70102021415e875b0f2615ec905886081ef00040c9800105b222440648879015a020404280f70d8a22c415e875523ee046a07bc00105b20d4c95680c98192000407b89eb0af222ea07bc0f70192062c0a8857913b9062e0d387c50315069e0648001113a020c0438e4b112d062e3c3811a81ef0324000857b0aee2272064c001019222ec06480ad0af6155450240c980020b6407b80c901ee15ec0c54193807221f20c5c00101ee046c3c0878f22e620d207bc0ad05b203dc09bc555132903de05680f70aaa079207bc00101ee04dc0a888a32a8621820a8c555015904de041808507861e2441290ff115602b409b86c7288a243434993871cd504de056803904dd03de05682d901ee04dc0a8804f030300e410e4151a88a247209bc0ad026e15544fc4137800204dc02788a2826f550c43082b1015a15640c9411b8002020c04283c3111503de36286c713f103262bd8890815b02b451489d70d2614cc04180851e1e25ec2bf93d2815b000419888b6800300044bd82d90002266c01c8925015a23c4041808510b60e3c7af8781024208d43c78f16815b00040418085007224944bd8f5f046a08f43a38a108003) (q (ReplayFast.packedGroup 6 0x1bb44c387690f0253cc412859523ae3b1c3a9852d222a08e417494aa812705945e280910016024c2aa91b48127024c0c380ed01f203ec06e40f987a60cd445c844f046a10ec73881f881db3cec0054093801603e4a3781071a1618cc9ca94a921e902460058091030e0f7c0b28091030e024c0058691257a03e4a378107197a18cc19d91152a86079c40e8b1f07a613da049c3e3001502460b2800b0122024c5eb93071f7e002a049c0e1040902460499129012215540054091820246d400591930121024e00586c70d92024c08091b501232d0c31a869101220cec5ac85b12625024e00586c701f603b406e8da1248e425c04940ed8ca20322070c5c70c6a44548ee90572a2a207c41080e301da16c43ea874901c21e2c2844165835605940c38205047a280a0d5c03902ca061c31a81ab0d2230bc9cd8c55121200d21cbc00b112a175495b41658356002c01c92bd185e059419b8cae82cb002c95e8039056250a406e8165185e0d5c3b3911d0aaa04049088cd0835706aca1480dd0b8e00e43488397030e18d49b1890518864454501833d010a040440e823f046e1ff4085852b0fb20d4493f43978072002c153936318a906ae005833f030e1b141f3837d056206ac31986650bf20f7401490b5050a0c420d5d42901ba171c0d580390d2241fc91e8aa1103a0acc3c091111885024687f81431049021e40e87692435019e9b6800a805f15546e0400b810e06dc06e800b0072019c04893a7046a0e5c36881870072024406e829b0d5a20443ca880d0dd2201c3b487d9237e1ae41d5802f07de0f4c5f5402f900a447401743ab81ba35a45fb8dc108e24b4a1cbc6d9237e046a048c90918ea0ccc95b857707de31a2033c087036e1b64010808700161ab44088795030e00e4033809118ea3154621932d05fe2e7a048c067010e06dc00586ad10221e5440686e901ba061c40387690fb247449d38235012235a42388bf68123021c0db80dd0016474403383ab01220e5c8388a2b0ef90eae06e93a7046a1ab440387810ed20eac68583ad810245021d5c187274e08d4356880710221e5440686e90ed21f64238439da20e079c28f4067810e002c01c818700ce2d8c5848b311cce41c43be8a2b16b9019e01c857900ce31d446e8c6880cf1ab42bc881100ce44240a18d5c80cf1ab4403876900ce399c1ce89e31ac5019e0338106873b1ab47338a4313c634920d2c27b0d42175c0d2400b836e0374043800b081500be080802f24222d62017c57b005e290c6af400b810e06dc005855a872f00e406e8087119e2e7c5fb8bf101222f5c344800080170374005810684db3ce411a83a0810f10240438d2884b73ce422e825b04963be4a644087872e2d84043826d1ace061c13f8bf5092e200411a823d0e8e03721cbcd2904da359caa1807e84db06dc1cb8b610af236d429988e718e634a419b839d17ea0374136950702aa1a842eb8aa2873b0e7486b8dbe873b26e41cbcd2911ce31cca678397073a36fc0a98cd91ba615dc72a439d97ea0cdc6df89bb01ba09b4a8381550aee36d429991d9260a0b2c2ee4397a99e239c4dd80fb003609b2043c0871b6a50d4694803918e60e5c5fa80871b6a0e746b3827f08250e761cb90d717e90e5e1cb80871b6a15dc2bc8dbf126e2d821cbc03918e634a40438db51ace06dc06e8dd3047a1d14400920f06021d9c2bb8561223a36fc36086cb03e318cc9094087881207c45fa839701ba08f40438d28872f505ca148b6106a607c41cb857b117a36fa1cbc26d06a626ec00641f1a1de359c0278d29020200e40f8827f18e50e3e3a981e487132f346a6830b1a250e06a3e9407075a513a19cc0e305cd0c1670f81e50e760cca16fcd4f047a314208fc59f023e3b8477942d78af60cca15fce692ad10af665a8ec716710aee907921519690a3618890ec84a33a647d9815f207d06c605f80c30b4904e61e48332808b04e46f58929008904e655e81b102aa1ab44038769027235c401c8c7d008a34c49079141046a0484093817316d506c612880390bc227441d985570361094667081391ae200e463e80451a6209fc5b58ffb157905c683f917509d20cd43ca87710dda0fa41f591d7229a038c0e482bc808b0114a148deb17fe08f409c8d7102e237cc18588011a6105c6a148deb02e200e463e8bff047a4af467086c5027235c41288df682e350a46f58bff02aa00e48e88c7c827305c46f194111f7e04e20b8c555027301140aa81711bd6002435688070272378c9b38bff075e4ecca658d31157a510c5b5417182aa00e41468c7c827305540b88deb0576338409c95db00890aee0b88deb02aa0a3463e857b07562daa0b8c155008a16a414d8bff07960c7c6fb8d310b521ab4403878105362ffc82893b9024208d416b959b053e0b7c5b5871502d605c415a8dd8854f0ee4105428d8d5a201c3b49479241e34c2076c6910c6a171c3e887d313ea03b430041a1a80e475a04ace2105363062048cbc5007234a406e8d2b2622310a01bc235051a1d643f98069054e0a7c15d82bf060a0c3404a8153046a0a3440f87e50d52201c3b4835706ba19cc19c81a1006e024204ac153046a0a343f986550c664c9414687f30fca1aa44038769241e34549918d1a8123054c3f286a9101a1f4c048837d09fe194c04a86ff0e8609ac3009485264a) (ReplayFast.packedGroup 6 0x4940bd907f26ae195c2658ced1b020c041d7811e82f720743f88137024a18bc83f865526ae175c6768d81043200847fa85ab1c0905be01c8c8c82d310ec09b84ff098e1954470863308320552092c6330c6a075a075c0eb05c50016092800502de155403f40058d5a20440b78005024a05a454d8a3902860d7a0b9c8110f2a201c3c083eb07d251941df416980720bd4092c16f024a051a0b3d42919d104960b98197000a04946c081ed030e049c72e8d3c824b05cc0c38127024a059c0f6880882cf531c0028d7b28f23f52092d4c702e6061c09380050d5a4624403880f0fb21cb43b49367253e1bac09287390482059c0f68d0e82cf059c0b4816302f61724130417b8dfe1c9c3ee81a3039605ea0c3c03902e6001462c8197191a531c72486aa82e705bc0c385a9032e2de4a6380390d56201c3ec889b161a05cc26f8b75274e172411c8241166a46242be8123050d061e0cb8b6516f22ddc0b9837d08da05bc2d494c70d56201c3b48039161a50a45ba89d911e60bac10f826b0f6e1d020b9c039161a061c0b941978aaa05ba0c0c0e301f905be0028b4702de15ec09b8b6503d607dc51c416f80720ccc00281e51af22dccaa18ac4800b00140cb81810d5a04dc40388050d121da40cc81ab036e05bc60393111bfe080c22e917d074607d2101c19902de065c0c081370356301c0db9311127237fa0dbc199000a00e401083328357435c0cc8197030200e419981ab1c061ab4402911d100e1e0409b957b21fe18cc7009263053e0e3a0d5c19913be00140cb81810d5a201488e81370dea0f641eb957b0c6609620ccc1ab079606642d481b71dbe376a0dbc1970302464409b41ab836e16a40cb81810072080c37285a9032e06040d5813684072e8414d8c86836f054c00241aba62201ca0ccc1990b5200140cb81810d5a201488e880d0dd204dca2c90512772048411a857b1502227c5b29137271a2ddc98d8b750bae18cc8e892630dca0aac7ae81a7814e4f620ccc5a9034d065e935800483034bf40b7c0210009051e2a9800a800b00140c08147055e002a0a3c147000a060486b92fc828f00140a38181035638346068039191a08f467681370d2a0cd45bc8d3d14064d9c7d487450eea10fc21e8199032e05bc1c184251fb506ae0a38181000a00e403f83b10ece447498c815521fe04da0d3c03925e506060b9803903022c340c3c4631641060609b8689007206046198cb1288629da0c0c1730072118c09b8c77188e529c17a417382da00e40c08c86828f0014a1481471c2a05b47054147828e05cca14816d030333a45ba8f6f024e2b1a0b9c3f1000a4bf20a3c039000a32340b69429190d00162aa8147000a04da0a3c1a71ba9001601c8173000a30cc17a814510ae311a002c1730b3a051c00281271642548459a40058aae1624005803926da0ee4564846d000a43120a3c42b0b121a4c2ab800b0af62c840a291650ece457c2a8846d028d05ce01c826f16e6339c56283351d8e1d9c3b9802e82cb50a46eb4147a6da2dda085c03906fa042c0b68b4b18ba510454f410b828e0df47b7868f02da1aa4403878102162e34a888d50828f0df4085803902da3282085c37d02da1a3c08580390d522014408911d02e22c442bc824d190d042e1be810b0072399c34791911cc615fc0f392b906fa05b43528b89028e1342085c16d0d1e1aa48c88805102244743ca810b25ba16141268b7482171a3c35488110f2a399c5be83eb0216051e0ce8f6e8217060470e41078d121df482893b90dce18f401e82b304890406a008d4c81f3038c0e480fc81bb386c14d8c1281231ab4953849a80cf0aa49fc82da805f1a4c3ff400b8016155408080dd012200e40178c5518ea13c4083402f807200bc048806718dd03b601c8034812303b40db8091001649ac4c2822081db03b40058091036e257411040ed8122002c0768235076608142f080f904f63c54009822081f303b4102823d01ba00bc5f8857b04fe2d72076d20f0ed21e3c07680dd805e36ec07c931901b903e64d780910016178411040eb824205ca070c12108ed0246005809126da038465e8d5f1ad2342c7e681071b5e0402070c03901c231d466d8dc101d6475c3b4878f01db45cc08340eb81c2370463a857b16c603ac06e8aeb04fe34aa075d3190121038600580e101da03ac5ac803904de3fec08340eb81c2002c076803904de0cd4075818d13560244080810b0ed203e48eb839901b9042e3ba878f103a4534792814707d245d483f82eb01c6164c19840f981c2002c076803904de03ac0f387690f024a845f683d30a3e0792075c0ed01c2002c1f587910eee00e413793eb01d60402076c0e1020e07dca3a858902010386668810703ee080c668409383ee51d2048c02f1b7633546e68101020e548469240418a8a0ada017c0410016024404981370aee00ba049c00b0aaa002c6e0857b16c6547c0644091808234ac0208bf7007231d419b950704090106020809102ca002c01c8b9f185e4af41cb818701ba464c0708c5480830104048803918850106a14833d01220594348800b01ba01040808039173e041ca3781450c660e149e091148083171c34881870c6a43fc5018401010a207402f826729e6113c20f810b00820d42048c1650122024ca1480dd020e04042e383350d22547468f81450eea))))) (q (q (q (ReplayFast.packedGroup 6 0xe6c0178051191604dc02e8ba1067e32241858c470436498a02ec051000204dc34a802f000a00e46458c4700ba18cc31a8c890d3a498c20c9025053e0994124405da0fe0214412816b0f2a033c6674059826e00bc63b93350941014602881370d2a114c0004051805e0f9c01c821d0b5204dc017803905ea4cd40494037a32a0ecc2ab9473000500be02e8059006e00bc0fb823d285e01440888d3b00024af46584051805e01741b0803780b200bc09b8037066a24f40b2403780a2059a017c02f006e50a46ff402f806e017411e802f1c060b0c1858ce7100207d2017c05d00b204dc11e8353000200140c681e502720cdc3b3911d0ee647dc95e802f19cd017601b83e7000a02641e991a501060004110805c820f155c000405d80b2041c0fb813700ba08d408881eb19b9044619a876a80bb001401b810701320f4c02c83e702223374111812100b90446083805903ee07ac09b4107813200dc02c80051baa041c67383351e4a1dd43bb87690f223df2083c001006e0f9c002809907a64694041822080bb02a402e959a813300dc09b83e7180e074c0f58bf8810700dc02c85e100a204dc0838bb5180e0cd449e8bf880b304dc02c8a4d0002020c84e8341013208f4400830106162b2c28d943881072b140418099a8522b1a041c059149a000411e8341066e20043b5830b0b5a2b2c9b482c680b300141e9808280a300dc02889e104420002028c5d5000900de2aa8001826e00dc0288005000254040b7400180a2102c0bc811f006e0164028800500022f6c988829b27d23162000c03700a200140bc80d3023e1a2402c809911aa2f24604910700022e849f481d2813300dc028800502f2034c35688110f2a201488e880d0fa6201c3c0837d0d1219440c6931105364fa46238c8905ea441c1f4877d231618fc96681f301320724181811082f305e4028816f82de1ab20bcc0372a0200120b7c8070ed200dc32880591af600e469c8c87241e0cdc0b9411f800a00dc08ec0a9042e0f4c9514111877e0f0c3398345068605e439591c50f9607fc059864300c2180a083c0fb000902063c0876900d3483c8a08235010100de0288039006e01a40c9803900d2322c02c8d7f00a2001435688071a761da419b8357046a03aa034c00500b20144083811123a204745ed813722f2201c3c080691a1e0204828411d80a2041c08891d1026e047411c811f11aa2f24096d17910221e54402911d100e1e048e19071220e462c1f4877d039a0ba407184e92401047e0838051026e04448bc88110f2a203437488070ed21f6403484710009044609b811f0072016462c80510222001208fc05900723164028917910221e549968ba0820f04dc01b8039190e01646bd80511a72041c8384069846a01a408ec051006e4e9c35688070ed2483c69c4069846a014401b803900b2321c62c890f259a32242eb80690d5a203408e824704a613149ec411d8dd2321c1178ba082230bfc623406980a2102c6749215190d00de01c805900a2001407d80691afe31645ed8111046a00dc90a8cbe80d30014ae8805100d21ab440387690072322c2e884051f160472034c111046a014403481370d120e84028800501f64ee45e44111aba20012034c00501f600e45d086ad100e20343ab86e9022201a202cc1370072016408f8c871a7204b4028800522f241449dc8807024208d43c0831a825b04b4745811f00b200141e68edf1c1637fc01c8c871a722784028813722f24144406880502421ba488e8a811c121c0c67483af02d312dc1e6827b016e104436a914322b606ec1eb91cc825b533c002411f823e014400480590235047e0288039026e0014757890f12ca0a6c9dc88d9046a226202cc11f00a20014a808058823f054c09b8051000a45e440387690222062a08ec235049611ea088c2352ba1016601c8c8b026e399c98c8c88805f1a548ba802f240e1af4121838480a3279c00280511c2a01641188e0c80b3014470a8005285634f40288e15026e360402c86cb0222303401c8c8d066e08f43b58801241e079c18087672572484c88e857f1475044669e81110009016669e8d81000a0164606811184fe05ba02cce0502de34f46c08337047a1dac0fb807e80a30144706805923f90386a7e84bd04b50166028845d1c1901460288d3c80ab14349f9405180a21e043b487d900aa303401c93671919015602a816f046a0cdc02c4055800a02a41e989e700aa179c2f68c8d0b8a10ec1ad806701c1016600289e90631015605483d30bce17b42e2843b00ce016423b40518fe204dc002805502223e647c9928909fe195431981252afe0aa423b8051025e04f2088cd3d103a1fc409b8005181a00e4646823d0222483c3b687d1024a179c32a93570cda360435d85ab299e3812088cc8d181a0a7c69e823d0459015669e843b00aa30347a1816e80ab047c14f87f102d234f409b8005279a189c155817b0c6a055402a959b0072323418f80eb1b01015600293cd097a02a41e9843b13ce08d402a89230bda1f5c8fb811119da0cf43a983c7191a05ac09681be82231a845128111023a06fa0bdc11f000a04dc15482ab0fe205a49e684bd097202a421d8d3d103a279c32b83012b3608d402a8fa9191a37744498693108a43ea08fc43b023e08d469e80391f52323208fc81d0fe204dc0028319181a) (ReplayFast.packedGroup 6 0x2a6402a8d6f0d4a01ca03bc02f0015015635688070ed201544c5803918ae574c11a835d08ba0484391940504b501ce0628d7500aa47443568bd9100e1f9468695770072315c11a87810ed20eb202acb45007235dc62b812720a23432026d49503c900be2ab898d005e154c026840b00aa0bdc039404d80aa154c02640558aa617541b7802f05ee000402a857703ca33d46f3841b1c55015620580cf100a457c2bb8de119e24e8c710404d85ee4bf2019cfa1205e057c749402f805e1ab4403876908a250f42ab8039009a14541da8055000210dc2bb803908a208ac09c8121046a004401980a72971015601c8451076a0004a1e8035005e013428a85170a32263435688070ed203840908543095e128c33f853724de0bf42bb8333027203740f28235254a0a5c039827300f6241a026c55300721144a1e8077006a4a2426794bb097a0154026898d005e1ab44038769100a01e4199888501ba07948be89410b8e30446c29401012901e6228915300b901de03c8451287a454c000802f0d5a201c3b480390aa601dc21b801101370484070407788a2154c8a9898d00ee00ba03cc4512976263401780a50aa6029c8a98077800215dc03982cd0dc90156341819f10e1013601c8451287a00d4350827b099e40942a9805504221bbc2eb84bd29761a149018537009a0dcc03c809b014e0362026c451051e26c493d804d01560dbc05c810b0f5d015601c8451287a1a8413d84cf204a154c2eb9153000212f401786ad100e1da422a8ec106e608d42bb8138805f154c01c8451287a047c01a83b500aa155c01784cf251211541908ec100ee055492f84b10b3a097406b867f266e0de206bc0d70a8604bc167827321061894119828f21a1035e33d883304e615cc841828f01ad01de0008557007226342eb86a10dde09ec30b8633026500be251802f0bae49ba017c4a3095e145c01c8451287a047c01a83b50aae263409b85430cfe00bc0088273086e064414b83db00ee13240b29286805f11442a1867f095e145c01c83b500f60294343802f02cb032c7b4860e826f04840978135012e0ab40aa8001086e00e42bb8305182d04ce2bb93030666361c60b80c71c4d047e01c84510aa60ed42ab92fc82173ad432340e18aee08aa051c6a505ea55dc193409980163f240fe84ed06d1024e22e8f8b0e4601940704037a852102c01b80931986344c6b78d91223646444028e410265024e01c80a30126328434780cf242a3dbc4038805102200f43c087730f2a0e046a84093814600dc01c809902160cd4067905d1ede3b6c402881102b644743b980928217009c213905c8133028c01b810b031a00e404c8137023e312c17a94a718f5047e2d49119280225bc08f4137974a2f345288335294e4c9c0c79190823f0cd4403880510221da488e87730f2a05c483f917509ce0fa41f5863f0c82486c0e783090661028e01c809919fa2ee461b94011969026601b80390132042c5928c3719fa1f8c65a409980720f4c06788070ed21e0404c8c37073a32d204cd3e307a600e43548807100a204488e87951cc6079c1f483010132028c65084f71aa1028e8ba877d0afe163431980a30001026663d84f71a5d024e7b79215007a0cd434788130f2a41743be9191238205c41f4914d09d20b940e485fb04ce038c13882ed255d00de04c811f006e0024a6780928133047c04c800922f204dc402915f000215e40b28b69274628f20b2c0370132047c0049179100e04dc7b78121000220148af87810d4a0f3410481bb02d6481c69793a3064d04de3678009224e56ba08fc00901324bc400480990002033c40385770f0238840f29205240d02660048037019e201c3b4809922823dbc65a40998012033c04c8806819f45e4a454099806e002404c8769019e041ea1580c8819f024c067880522f1033e352810714f639040494099801200dc09b88070ed2488409094cf026e201c00480370d4a026408f816b019d04de9f186a6823f1da43c091c3020f0af419340cf8a6651442b882b50afe4974a5e91911d662e3204cc53329a6514401b80091f5a465c03e80990ae20ad492e94bd07f20afa04cd3e30d4a05ac35588070ed21e0415d91c306aa35441938cb5294a34ba049ccfd171a510456f40378012239c61b868f001600dc64e86a7101a1ba46508093066614148318655193618ccab892f481271b3c89388e7001230dc34786a7100a328458885790002390462540838af2000201bc8e700120cb43668ca1006e0ccca15943e80bb15dc0004037ab4a484a017d14b250d00162cd81832155000609b8037005e001465f8a9b1ad600e462c83350002155401b802f000a32fc49e8d7880b33a140054005800a0002028c4751fe900de0008037000b3efc0024037805e35ac00083b30d3e45ec6bf80371afa041c00585551af24c5409b4037805e2644000803700de35ea01bc02f000200dc44a8d78806f00042f08039000a16a401b402f8072000401780510aaa0cca028c02f00a230cc17a85a900b10146028802f0072321c2e885f1007200bc02e8051190e0d3c1a686830ba2000434f85f312460954a44405d807200bc0288c870ba217c401c802f00a2321c2e880010be61a7c2d04051807200bc0288c33000217841f38005232a1b1c01b4051807200bc0288c8b026e01745d0830b0d2a)) (q (ReplayFast.packedGroup 6 0x14c03386cb0aee009a033c00f0072000420580530dde002419186ad100a457c88e92850016019c6528c830b8e15dc96781f1004d019e000812d2316441c2bf8f9b266901963568805223a022c0468ed7125a53bc3d94053805200e4029808b011a21fca77808280a700e41e280290816002421b86ad100e1f64a868053002a047c25f85390ec2289406780638cf21372029c6ad2a1a201488e880d0dd200ac053810b097e0f3c269867f09fe511c9484005802a12fc29c800502b2028426040298012003c352801b023a10d200dc009081610dc356880d0dd2201c3ec8651001244a405483d30d4a023c368801b046a566c7c980630602195c32d863309fe0a4c25a8eb9108a07040de805307c9006e05483d30bce17b42e2843b00ce4a247c984d500ca211443a8253027a05f40de400f881600242f083cb063e51ac08d40098036003c00483af0415006e014800f003630a4352803909a200241d786ad100e1e040108c1517a201ec132822904f6308409486330c5a12fc7d2800080f70df407b40778ade000200dc07b001e002401486ad100e008406b80c5003601dc0f2401b875e1e041be85e10036304c13d80f7a0ee0d1c3a9401b807215dc00094310035035e0148e67254a2f52062c00f00121ab440686e90caa18cc01480210bc203dc06e8c2511d215ec06280d681ef003c4cf800880f7003c004803900521ab440686e9175a399c5d3807b083a195203dc039004211e403bc50500ed00a600780f70011003e01c807b001e00a435691d110224d341e240e1a386462c0b5857f0ac202963cb800080f700e403d8001014a00a41e28c651cce278c62f407b814a1ab4402802900720f14632938b00f502968e8800f801e1ab4014880517c60294000807b27162f9a052c00f00722e745e1840b0d5a201c3b49141024200a43ec8be317ce399c5f086a1019d003e01c80290d5a201c4028781223a003c5cd8bad078a1df48c58e670c662e9cab885d70002105c315400f80521ab4403878110221e540708bd5014a1da48a081030fb2041c9d38241047230a409588f5066e003c91d82a5077d04ae18383e8820f17240a3410382462962070c029014a16a4070840b0d5a201c3c08805223a20443ca93a701ca2f447338441179d03960c6905120e2470c8c583e9020604ac395923b2001034e3468730819f14cc0e18fb9271a534c21d8871019e1792052c0a5119207945ea857b0aee2bbc1f78000814b102c35688070ed21f6401c80a5183223e45d685770af645049528001160204846128533271a3ee48ec863111dd029635688070ed200e4a75802711b6029409c4029805203842d4829b01a62bc4a758b0081a700a42bd80e0805300a414d80d317aa1784014829b01a602542bb8001097e459c612803905364a945d640d380520a6c06981e511920312069c03900520a6c069802729d62e72069c02905361ab420a87690ca20cdc907817317ba2334062c3ef00b900a63568805223a1b2c7cf851b00521a2410092b90afe1aec31986628053102c0148107005e002c9f486ad101a1f4c402837d082a1da447a8bad241e450412082390dde309434585c71282041460289d908da14ac30182eb03b100a628d802f00164fa420a936701a64be401480c5194a039421d847f080d031628d8ed727d21ab4402915f07de0004062812d98be4f4402a4107805e002c20a810726ce4fa476b8c530d5a20148af80d307de313400093d11889041e76b800b0d5a20148af8bd501a60fbc5e7800127a22f1a070c0e100720f540b686ad100a447440387d9020e04cc11e815f1f3e12fc096850f087617942e2813682bf1e0400095ad0af20cdc5808851078104ce01c83d502da1ab440387d9026617942e2850f1f3e047c25f8137a93e1374ac186a10a664042099c03908760f5408f812d92ce454c33f85b91e1d047e3568805223a042e00085791d3e4954585410780721ab4402911d100e1e043b487d90bce17b42e2867308760d5c4b380010af22c140688b1881c31ab4403876905362bdc5ee81e510221e543c080392a4e0cca06bcb0115f6399c57e40c5a43e4a548c840ab805e00da052c2390259003605580c501ae02941a98d4f171601fc09391410ece03146c78e35142615e40008e41001a33ea062c0a5018a38d46a783371bde3ca434992390d7e0c0440e88250ed21e040a1920f077e2e2c11a829f0566568c60e40d989123c92055d30301564512062cd4f01562e2c052954315b902ae71a8def1a9e1a4c06c8d8f0072327c19b80c50d7e207441287810f2a0f041f581e70155031601c8c9f066e15fc062878112a60f02062c57f01b2363c01c8c9f0f1e0fac0f38969292a04847dc87971d22132c06240d9a99e041a06bd4cf1b1d033e2e293da818b353c0b594bd0382363c1e883d3193e30740628e310616032690c91c2818b0704a5e83d120aa38d464f8d8f1a9e05ac8e187890f0220943c783e9060223fc0aa91150c664ffa055cd4f0ed24504090816b056a06e2052c039193d01e60058dfb0dc6156a039c02f0ab50156062807b1ae601cc6b7805500f20004052823d17b2547ca5495c480f301542bb8078814b01cc6b78d0d08c23ea203dc07b1ada19442bd8577168a0324000407b8aaa0152039c05500e601e62aa8d6c80e7175496040559aea) (q (ReplayFast.packedGroup 6 0x6422f80a729a61c3c26a84d70242187c27f80950c66189432c83010ded03160558929005e032c062845f014e135426b84eb0349032e004802d114d03160558039005a543449480c50bb21f040c48052818b02ac01c802d2a1a14dc51240a1a09e2e32029c6ad100a00b404991910afe1e5c000938b00a5024e0168035001256d2046c001011300b402980798d5a201401c80090d1a4e2c14a40479fe643ac2b390e4801f02aca38804708be112c007853d1449003e01780ab15fe51c4023845f089621c435b8e7112521ab4402915f0016002435285410a7a08542ad85bf00f216d404484cb05ba10dc0078f0f0c4e000408c87af00e10226356880522be00242b7800100f70ddc038cad915764f4456f40478d6e011c017800b009e1b8c26b804328ed011e055843728e21adc01a86a50dde175c36880ab005a00e437184d72a1a069a01bd3b5000100b601786a50ab600bc01b802d089602243d0867908be024c00580350072011c35c8f9f0b7e150437180e9143207046fd84cb01aa0e4c0464047811219ec0178037005a112c3d086a10cf2024c35688070ed2002c01a800907a601c40d482070a4606cc0238f41000216f4050820123e20bf46fd8297072a08d4224920f071101c61e9867b005e00dc350867900e201ec95c91f107a61adc22f8093006a00e495c85c30322131c255808d87b60a5a03dc6790b660d9c25f91de80e31adc06580710b8615040ee86b7019601c42e1857f27ce00040498009005e002c356880522be06e42658317011a01ec3388df1230238ba038c4c70a3601c2044c02d0a7a022204dc51b04010226016802f0d4a02242ad808fa25215042df8a18811300bc01b8225005a112c22f80930d5a201401c8009143a0224047887105961a1400085c5013603145d28bcd01a62ff2062c093006a002435688050072033c0628c5d1a26034c02a40cf81261ab4402803900120f146a680d31bd9026e0178037005a117c22580390126089450e808910e21a142e2808f05960004027808d81261ab440280091f3e01ec0508d5101a637c2044c093006a0024046801f0112239492295790cbe3b92047c2250bb900b6027809b005e002c016851b1442468c0219135080d00b60498009011e033c0498009006a2f7c01c802d1749033e04980090d5a201401a8039018a317402a8d911a2623040908fb927160002062c6ad269a204205bc533000100b65e6802d183d023e60d8093011d028604986ad100a447401c800918f64954650409b87a6025e371928881271a947c593190462024a03dc02f006e1bbc00583d30d6e1ab4402915f101a1eac050807b016e11b49e880010a66070c9f384c30136260c21d809709fe125204dc6b70a66070c9f384c31306026c04b40b7806a00e40048d8b005a326a03dc0350072002463d807b17f9028601780370dde002c00486b70d5a20148af880d0f5625cc6978d4b27a2000429993e70986260c04b84ff221610ec04dcfb90b661ec204bc6ad100a447433486330c9225e43604095801200e46a688c10789023e01a803900120f146c681011c6500d601c8009011e02ac35683af100e1da43c080350136025c1e680a11dbe031409c813103ea08ac70e8c11012a048474583ef02d2000406e8f0d0886158405b40c58156025c1e68edf011e026c2bb80ad000102de1598714815b14cc74582cb23b202dc14140a182a602aa04dc035038600048dc81c3000200d401c86ad100e1da41e6809b1d5500d60558039006a3abc04bc039015600d40048f8b114d023e05580391e5600d2041c6cb242500b635688070ed220443ca8805223a1e0401640478072079c883804680f700246b794011a5d01a6054912907a602b2033c5d728c202ec06582a906d501961e282631679014e00480f0805b039490740278ba209b200dcfb90001002601395e50011003e01580971066402c3304009801e009c1a9801b005e002405a80bf0182030c4e1946103860524164820d1fd219fc00087af00ca0d02004c02706a6006ca86800f0816014c017800b0d5a203437488070fb20df4352802d002a03fc29b8a2500120c9c031800106924e9c2e48579048208e45998b2f110e2cec31c846d03b223ca031c3b5097e3a442ba85410ab616cc2db83f509a6010c3d740098d4a00bc029802706a6006ca86840b005a005429b8a25069e002421b855b00ca000425f84c30aea1364031800507ea441405d8277127e53541d440658d5a201c3b48027228204842a1843b0036201488e87d90af24a942f28a17172100b60138353003654342058009086e1ab4403876904fa00ac000802d014e117c97b84d509fe12cc03291410242015c03585790d5a201c3b48027241e00bc005880d0f56201424e85e31142034c519406589fe000400780270036014c017800b0d5a20148af880d0dd2201c3e187d90d4a0c9c1a493a70caa17242bc865b04720b945998b2f061e1a34aa88e4b0c7604fc2a6401b8012014c007802f004e1ab44088795100e1e043b483d3015201a418c95e10e1e0aac00d8d171e2e04bc09a824f0a820de409e84390055014e00483232656013e01781e280530aaca244027801e00e42058009086e00a402986ef00ca009c0278067002a09f2033c4bf2bda14e47a0856f10960fd48b58679074d009e00780390002) (ReplayFast.packedGroup 6 0x3e04a833301ba00142bb8001009602b40314005807200ac039807f000a0004010800e800b54344e183b504fa12fcab8939108be0094aa6800505f1003e01c8579002200540078035066e347c016402180fe00e4a86802f005601cc01086a104f601d417780010c6615e40088015006a00fc01680f70a520cdc34986bd273e021c19d40758bae0ed422f87c080e308f4063863324c60a7c886815109e61d62028c6cb0a364f72015c02f001600ac078807307ee50a400480510a3601d40868f9f01c2022403880a10c6606bc07fc0390095038676b86cb01e23a742bf859b01c218cc4c1921281c31aec40e87d908c249fa03ac07300a2146c01780f1285200241fb802b000215e401680f701fe3e7c03a863301434aec1ff4075aa16181435d4051805e002c07894290012028403a80010af201440164075805601d403940a1805601cc0508579000201d62998f0f097e16cc13c402b80e600ac000857901c201d47cf80a080eb00042bc802d005e002c07894290012014607b805080c70ae403a402b805e00e4299806300fd00a620c80f0800b00a4002802a821b033412b40a7814e162402a410b881a002a026d44b0a850036026833280130024006410780120492081c00905bd01fe004807e813f002404f4101801210a207fc009074903de004958481e300240aa40e980122a0a03ac00900e90396004865c81c3002421640dd8012249a06bc0091241035600488ec81a700244ce40cf801237e2065c0091a6503160048c808157002468c40a78012361a051c0091b3102860048b9281330024631409580123142049c009199102460048c26811b00245f24089801230aa03ec0091b3901ee0048e3c80f300246ac4071801237f2035c00917a501960048d5680a7002465c404f801225f2025c009195500fe0048b50806b002459f402d80122e5a013c009180500660048baa802b002458b401180122dba007cb2b0013013c01c800f001200b401a88bc801300b401a800f00720f54352800908ba004435c86d11f7200e402540118002002498c802f00161ab4402915f223a201c3b4802d007215e403293b300223a7c58993d11615004600085790ed2003c016803504c6057c0138b2e80131ab4402911d100e1e0401680390012004400085792a622ce40709490802300d400486ad10221e540078039002a004462e8ba5265a0f1200ac03500121ab440686e9001e2f346898d4d1aa24d5c1a586332ae2352a008c00900221a249c74011900a4474403878101c20252007c02f005a02ac007825503c600542da8253007254340089245048e20cc00c8aff226a47242b785c501190066017802d0156003c12a81e3002a16fc2da86b704a600e4a868011248a091c419801905160a3c00584070a8200fc029856f000201ac8e485c5011101ae14780090d5a20148af807a80a7132c31282da807f0a3c1408009046a00e430c836d06ee028a00ac0ab001e094c01c802d2a1a00449228871048e20cc017825503c61ae40bb84d709a6150401f85c309ea00b400a95670b4e078445a40158ad6014a008c00f04aa0064017802d015600e4a868253048e004471f801480af15c40004011805e078c2d98035005a498401c950d1ee60024147800b046a1ab440687ab100e1da41b68071012a028c02b8011077a3a9c090800106ba163463d4057851e02ac2a08376803300bc016800f03c6094c1588035007200642dd92610a3a05dc815807d013205fc747854102c23d5200cc00f04aa00b4017800b0012006457f9103218e37ec2a0825f2796010c20140198156003c1298039005a54349228871219e00bc12a82b104f64b1483b811500be3fbc04991910efa073431980e70c32428c168870e802b032c512400f92521ab440687ab005a00bc005803500121a9400c836d15fe01c4007845f014e156c26b84ff0a3a49842d98095002a01ac49f8091000215e412f4015805e117c00a86ad100e1da4005802d006a00e40048057081a3a9c090827504fa00042c68b6903da0152038d43d139a49142728a0a801f00b4055802f001e00e4352950d0ab601c403c80a1018a3bdc35c82c505a620dc06784d3007e170c27a9105086e18ac0f08386819f131c31640c58d4a00bc038855b001e0a5c89c807d008602e405e851d09a6170c25f85a681431a9400c802f014200b42ad800f006a0bcc252864e814300bc352855b1252006483d863300120db400786b9012a05342bf803f25710256004802d0072028203cc02f0a8201e402190e680f300bc0388f15007200b409d810f021a14fc494854101565434352855b0032002c01a8009052e129c1808315123614c44d280010fce171403c8d6e80e302ac352802f0ab600e4016950d00322bfc005827304ee00ac0388541021a043c25682890716246ca3b4071815609cc8d8843b003224a4356880d0f5600b4017800b001201c4035913900860a2424c902b1dfa3d540cd825e80e3025401c802d2a1a02ac139802b04ee1a94017855b0032003c49486ad100a457c0058009053a1ae41c8803f000a1ebc0388000812b00bc016801915fe003c494800b006a002477b82851bf6431c0fe87a724c2097c2a08402803324a4055802d0072032c06280192a1a21c200cc0ab018a0d3c34086830d5a24a4017945b019609ec350880d0dd2)))) (q (q (ReplayFast.packedGroup 6 0x3e0c5fe4035887600d4609844f183100de000926b006d012e0008557002e4db49d585411ea23d3407680690292390a01fd26b000100de00b845d006e0004153855711ce005c2a0843b002a15541f38f55007e012c09380350665012e9948035806a433a01fc03f17122ca40798b14807f049c16b40378002005c22e80150aae239c17a936d087615545688037147e4d8c51740378af603cc53c402b80024db40864017800200542ab88e724d60ee49b68fd30cf619e4014802b006e103c2f88543232e1be400b8370806f00047e9867b0aae0cac026800100523f4c33c867b26da0ee493580150aae239c2a185f1002e1be4305402b80023f4c33d83b926da00542ab8555227a121c0159243065a55f438480588057000400a8555041e3f4c33d936d077249ac2ab8709218500a68c980008033006474b80a11d35009e88080751d4900960ae8fb48033018c03490f2802b3efc000401198fe32a40878c3a801f003c9e38ad6801f16342c28ab880130794199954316cd0016016858d04a10006a1480050022002408d800100e6005401c804b0132031404a8693001e01447cf80f10b8e026c95c857f24721afc180881f01061f542ff401581a200060398019001200540158001011203fc907876d0fa20094028807100f5000600c802b002a00dc013812306021a4c00880090002014404180f10c66171c4fb86bc800300640158015006e009c091869301aa0cdc004807f005e02441878307007e08e4000833b0d7a3cdc0f4881d012e48043f640018c6618d401480f10002267c68f809e807f08b4092940c806f002411e88010e8a483c185816b0eda1d9c3e8911d004a041c02880ce805700541a98079019601ac081869300564ad43198128805701e400c8009018e019200cc073002a046c055833700fa015406980110012023411e807f06ae1db43b387d10ee6457ca8e854b012602dc8ec80190876150c0978025260a1772012c05d0011006608d80ab1e860232008c00500320094008811b005609fc03e402b8056009400280190022046c040827f103a015434986be8057009400c811b000a0044232857f005e01fc01f808104fe47643ba80d300aa54742c6802d012600dc07885d9005500fe08d80b70b1a09fc02a4025807e009406580f1005e00b201fc005023600641e983dd02360e340808116804b0014012827b046a1a8408d801908ca00bc18c945b0bae187c31291291f32023c36840258012001400880190152013c89484b700ce00944228a1902420d743b687d10bda10ec500402583ca15dc0964019802211940048019004a01e4065802f005a03c401f867f016e028c9b3881c807f001401280110012006411e807900a6032c017802d01e2013c23291d90bd600fc40f80a30055014e0298101102d00ae35088ef0d0a112c0158f228147032c11e858d104e4da4319861100a500fe012802f019600b42eb80f0804b00bc01f80190146039408d807d0022002411e920f0eda1ba43ad807b06160d84160865b004a3ea2051c03f210a03a201fc0110012006411e920f0ed21e3c3b3911d0eda1f44017803f0e8a4cb40b58107019e421402ec9f501e100fe00c802f0022002411e920f0ece44743b686e90fa2046c0308055005a02b406d80f11f52028401f85e70b96029c05186550c7a196c014830d096600040ba805c814f046c0288ecb0c8a029c1148520820f1a4c35f857f0b1a029200cc11b00220024046806b004e022403f802f02461a4c03080ad01b6006435f86bd0afe16342ca82e5014a05ac3a286fb292a08e412080e3020d048e91c80c90afe16340b580a48033207441287690f021e5490791410ea6470c1f58239007a048c17081c506710046098803900220062098c03900120ac409880c5012a00bc007802d00a203c2098c0c5066615dc017802d025a03c2094c02f00a204a207fc089001208f407f412d896e04aa094c009025203c208dc02f023504ae05b800106fe04aa08dc11b0ab504ae00080fa825300b44e740298c6618d401441198002134a053c07d0126029c8ba410782460b9a07bc5770035027608c809d00d243147f385672181035e340867d0c2e13ec40540d180720042043c3350d2a45b202ec6930b1a45c4725400f89a200bc00c800f01320c2c02580d707d2415c9b2878f0f261e3431980f70c7a18ec08380870fb21e04194911d053e08fc11b80d1078605d402e85e4801f0014a67800e824b0a7c08340c7818e01c431a80f082330464864411fa6ba015a04fc2350e8e027a08dd4cf0235044e0898986823b412c82080691ce9046e2aa8004823343342b38fea822b131c1bf410f8b121282086c3b9084103ee05b807681ef012c26886330c6a03c400084188017126400540e1892a002a06ec49b0015036e233800a815b11a400540a1891a002a04bc5010015021e283800a80eb123c00540698922002a031c4930015017621e800a807f10fc00540358a0a002a016c46d0015000625f8000805712ec0004025891a036a010c4ed0c6d004600884d1004a0084199402580ba004426880dd00d20012010c46b000900460028021012a0094319804b0022002405484bf1f9e4f3421d84ff0caa1fc43f787d90f02447406885e4804b00141e9802101ba0a4a010c05d0666001400ac3d3011e025a008c0fb0009) (ReplayFast.packedGroup 6 0xbea041c15b033a0cc202bc3350eea1bb43bb87690ffa20943c891d722ca04148ba83eb07d208ec0e4830905b20b9c3e4852b0a5e16b42cb404180b20cd431a8633008245343bb80830f2235341f4808f26a5010619a863f0c821a442fd80570f061e048ae87770f1e4fac1f5921b0081015e34886410c7e016402f85fb0126027c1a0911100ae0acc91f409f8d22190431f805900be17ec04983350c6a18cc01f917500ae3534697808f26a6036202bc57f066a481ca03816b0f1e1ff49f7852700ad024e19a83570222205c9b48e770ece072418491f70f8e04242a282a103ee0bec2b292071a5d010619a87830f121e048ae8721104a1e3c8b2810522ea0fac02083e881071dd43bb87690f021e440d040598c6a18cc041942900fe02a402c40838c6618d4049808281230fac04883e881270cd431f86350c821a443198093013d029ea3a8091247d024ea1480a914a2238c049409f813e24a452a88eb0125027e5068adb0127022c7924083810630044948dec810750a40548bfc80c3015434893630b8e0cd431f86350c8218cc030805f0bfa022c9f5809307d21e3c3c887690ffa1ea41ac8527013e020c047812102ba198c25484ff01b9027e02a8c01157e3fec5b68095806e44a2049c63f00aa1a449b186410c6a018402f808b27d60244a3a81cf01fa037c1f580e70f221ea42fe802f01b902460e3818081171bb43bb88250f221afc1f580f907d101862e383350d22021c1c1822703921de43bb87d30f22180c1f480610301020ea14808f00aa00e405482f51576292c11e8665060239da01fc335103a207c41287690eee1e541ac882d27d5000e01f800280f70a24001406f812a000a035c2910005018e1428002809f0a2c0014049851e000a01bc04f0005001625880048047008c01b4029a0f23c1483286fd214d009e86c90e900c63a52011c035000600bc04e8015009e033c2eb804922521ae40da81190aee000c01c802b066600a404880b12776185476c863304ca0a2442e80c5176e33cc02986932735007e199874503c900660148002802f09a4172885c8027171c00982390482038c00b823d066a1a5400c805f102621743ba86350ffa0c4c3b285ad0abe1ee200cc0e30026072419a80fd016643fc39b85ad103a207c0fd87690eee573a00bc1c9066a1a54274858b20fe207440f87690ffa1ddc8b293eb02b60bb439a94e68027171c19a869526d245d411389870f9a51d411c823d0482207402f8269038e038c3b4916524360bb439a876304e207ec1898503248d001600c8026800700d400980050196034c13d948105320bc4001839f12d60d3c5c1880b01ae027c04190e1015a44cc05f842f1361000e069800504f6004c14c9481000602ac00b40038196034c01c80bf03be053c057806f28be26c423e8002802f034c04994f9073d004e017800501a600e40a4806f0005001601780d3002e00142f080d3007246fc0014005800a031c0694005805e001443380d30072000a002c0d30072001450a8002800b01ac0698093007215cc053808b0006004c00f8023016a02fc06080c3029227348f28fe900f60012045c0d3007202940458002814f034c01c81b1000501ae0228e1b00d638bc2788ad88147029c05140d3810242d203bd13509f201da068c5810b1a00aa013c02721ed00062378000819f052c0004015802a3da2024c0150091032e1bd8000818f11cc00040c5802a0ff205cc185000101be0378000815f00549fd40ad802a2222055c015245102a6a378000814f00545c040a3802a2c8a050c0151ce5027e00a86dc813b00549df409b9e8a000204cc0150845025e3638000812b1ac400040938d3e0002048c69d0001023e3628000811b005458e4089802a2d4a02ac01500a9020e00a83e0810300541ee407f802a363203ec0151b0901ee00a821280f300541084075802a2a7a039c015153901c600a8c6080d700546c54069802a2ec2033c0151859019600a8cc280bb00546634059802a2f7a029c0151981014600a8d88809f1acc000404b802a2cba01fc00107663ffc7b0811e8057000400a802b007e10ec6f48ad7257a33dcab68145088d00fe0008039066600aca6f8001002a2b5c6f494291c421b146c480f3028a306438f9129170900ae01c8333005650a4710803f002a10ec6c4804b046a08f460c80eb03c9012e7d481e4807f005471494291c423624199803f18320c2c9b3874a807f0054000802b15ae0f4c7cc928903f213acabe903701ea1ae42cc86b320b500ae00a8b851b120054000802b164642bc093857b1bd238a4503803f0ede1da4375878f02c61c740a28c1919ee24a422c403f824e08aa01bc001002a142a01ac555000100ae000855505ad00a61d98000802f4af4000401580020ee40008017002a155c2aa8035275600ac02184cd00520b5426580b90e5202bc04e80fa80570004364913f005500d646980008057000400b80350956150400a85570aaa0f9c01584e12afa46fc1b18f5521723a3c8158f9d2b121c02015c001257a00aa01ac001002a155c4738037006a00fc95e804b14aa2ea40938afc807f0004364803f1d62295201fc001002a155c4738555054e2ef46008c1517523e0c57e4035800200dc00b936d007e117400080150aaa05040008017002a155c4738555006a30445d28bb915f2)) (q (ReplayFast.packedGroup 5 0x1540f28cdf1bd20cccac68de126ea00041fd91150676503400b88250286004a004c00b00aa37a466f9375005e00e419980371bca007c0088009007e1af431980b9225237849878bfa803f37946f48cdf00aa011487f803f1571007627680b0801b14f424f90df001a43ac068854700063e8a006c4ef0229002e01a83ed006a00749dd81e5010200bc01586930042048c00580d121d5002e017802b06a6079404080a5000605ac00f800d0df6470c3c187890eee209435e86bf09d2002c0e48325289e29e40ad8fa28043014c0398d1f1e4a02947b38774803b15fc9dd801d00a2014c4c3814500e500760f2857f06a6020400e869302461afc40e88250ed21e540a1813904560fac01e80e30e263d847d1401d805e00aa008c0cf157e004452582c3261e08d43a38aba802300d455c857b225228da005c02f2852002c00080190c6a00441f98a7d19f200745de80951652049ca9a8cb6803b00042e380190c6a00441f9823d0bce1f843b8920f196d004600c85f90c66023c331866500b2018c04083108017000431a86330016006401c806700ba023ca1480a90cca0194034804f00c608f482985fd20d5002e00580010c6a18cc00c809b00b9002e00086350bf218cc00c805d011e0cba000c0390022002c31a863300e2026c008800b0c6a00040384011801600e417a802f06fa18d42fc801d002231fc1998145005a025c089854f0afe16343c883eb03ce170c00180211f6900760058039005e00061be85f90c66023c000866506ca018c18890831412076c95a83330b0a0292005c01d00ae17f402080750a4e171c2fc80550a5214ac296807d087649fc03087df0fc2090415187ad0ee21bc48b2802f00ee002c02f8003004901f6294852706fa45f42a1876724ea00bc88e80771f6a15148ba40758b8e0cd434892e70ffa46b43b387bd08764594090801b0a960152030d4cd23ad017e07090470015010602b805f008200742e383350c7e18d4320869101164fac05380910f1e1ff42a2806080af007419a864100ae45341ba80870eea1ddc3b4879123ae0fa40ce801280af007401785c7066a1a4402a802d0c061fa4376838280834d8c00ec37d0c6a17e43198041285201fc04786650cc60c74035806300ea015c2fe801d00b203bc188809903aa20c47da405989da3ff424184330c51015ea1480410c6618d403f8075011e1994031806b063a1a441be83bb20f2048404c81d50f5d007603a807f066a007403e893d00a9010602095c3066a1d9c8ae8773229a1a44320863f00b2017c2fd826700ae4fac3c8881f07d60fa48ba830903920cd42d6808322ca1d9c3e385450abe) (q (ReplayFast.packedGroup 4 0x74445480a10189001600180010b5201e404e9225010200dc00290eb0b0202940d486b8800b00042d48003013a48940f3805519ca34d4ab2816b0aee0292001c02f0002001400184ab104603da001c007000a0204004854100161ebc0018fff098e011a005c0050012127c2a08007007200042d4808106820bd400690eb21be40c47ad8e9500aa29d4561800f039200c403680c900b60212004c007000a0204005801121d600042d4800f0012028a008c0050016001c000808103ee07bc02a8011001255b42c080328023012c04495210119002e0378039003a042a004c037014a006c0d686b8800f00042d48005032a13bc0954005800216a400281950e5202dc003870d0099001e03780050002001c040811d0b6243a2003c039201e1732002c0010b520204002853d0a7e4d7405b802700863c1487590311f463d6c0688006800b001400485f900020204005806b0086012403d8028801301bc01c8001010244d407d80b1017a03340ab80090e1a16a401d800f21d500260268026800b01bc01c8005201e1212002c001010200142a180090017047487485af21d500260378081006e01ac004870c800b01bc04080370a820014035804d00130124021807b017602f43358ed9051a00a2000c001006a0022000d429019e002c02280350072) (ReplayFast.packedGroup 1 0x32020400085a90006008c04e8015244a00bc243800521d616242c280a501f6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34269 : (runProg 6 (evenMask 217) (s34269,get4 s34269 0) p34269).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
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
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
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
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h31 h46 h52 h64 h76 h84 h93 h102 h106 h107 h108 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u118 := (R u126 (R u117 (R u102 Z2806 102) 117) 126)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s34269 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3841,(R (R Z7386 u52 52) u116 116),(R u1 Z4 1)⟩,⟨Z788,Z4668,Z788,Z788⟩,⟨Z1643,(R Z5282 u107 107),Z1643,Z1643⟩,⟨(R Z2635 u52 52),Z5818,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4061,(R (R Z7621 u52 52) u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z998 84),(R (R Z4812 u76 76) u127 127),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1813 u107 107),(R Z5388 u107 107),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u121 Z2962 121),(R (R Z6837 u52 52) u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4263,(R (R Z7825 u52 52) u116 116),(R u1 Z389 1)⟩,⟨Z1182,(R Z4936 u127 127),Z1182,Z1182⟩,⟨Z2036,Z5501,Z2036,Z2036⟩,⟨Z3378,(R Z7003 u31 31),Z3378,Z3378⟩⟩,⟨⟨Z632,(R (R Z4419 u93 93) u127 127),Z632,Z632⟩,⟨Z1361,Z5039,Z1361,Z1361⟩,⟨Z2402,Z5630,Z2402,Z2402⟩,⟨Z3591,(R (R Z7213 u52 52) u116 116),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3884,(R Z7445 u28 28),(R u65 Z29 65)⟩,⟨(R u65 Z840 65),Z4722,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1672 1),Z5304,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u117 Z2757 117),(R Z5842 u127 127),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u102 Z289 102),Z4094,(R Z7694 u28 28),(R u102 Z289 102)⟩,⟨Z1025,(R Z4833 u76 76),Z1025,Z1025⟩,⟨(R u108 Z1846 108),(R Z5407 u127 127),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u121 Z3059 121),(R (R Z6872 u52 52) u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z440,Z4305,Z440,Z440⟩,⟨(R u84 Z1220 84),Z4958,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2075,(R Z5525 u93 93),Z2075,Z2075⟩,⟨Z3437,(R (R Z7051 u52 52) u116 116),Z3437,Z3437⟩⟩,⟨⟨(R u46 Z670 46),(R Z4467 u127 127),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1389,Z5200,Z1389,Z1389⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z5673 u107 107),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3644,(R Z7262 u31 31),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3988 u76 76),(R (R Z7472 u52 52) u116 116),(R u1 Z45 1)⟩,⟨Z884,(R Z4749 u76 76),Z884,Z884⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z5327 u93 93),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2843,(R (R Z6729 u52 52) u116 116),Z2843,Z2843⟩⟩,⟨⟨(R u71 Z325 71),Z4192,(R Z7748 u28 28),(R u71 Z325 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z4874 u76 76) u107 107),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u117 Z1909 117),Z5436,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R (R (R Z3235 u31 31) u61 61) u64 64),Z6911,(R (R (R Z3235 u31 31) u61 61) u64 64),(R (R (R Z3235 u31 31) u61 61) u64 64)⟩⟩,⟨⟨Z499,Z4342,Z499,Z499⟩,⟨(R u57 Z1251 57),(R (R Z4978 u93 93) u127 127),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z5566 u93 93),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3500,Z7089,Z3500,Z3500⟩⟩,⟨⟨(R Z704 u110 110),(R Z4591 u107 107),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),(R Z5221 u127 127),(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨Z2500,(R Z5692 u127 127),Z2500,Z2500⟩,⟨Z3722,Z7295,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4023 u76 76),(R (R (R Z7529 u28 28) u52 52) u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨Z909,(R (R Z4790 u76 76) u107 107),Z909,Z909⟩,⟨(R u102 Z1757 102),Z5349,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2924,(R Z6769 u28 28),Z2924,Z2924⟩⟩,⟨⟨(R u7 Z341 7),Z4228,(R Z7782 u31 31),(R u7 Z341 7)⟩,⟨(R u7 Z1132 7),(R Z4896 u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1990 7),(R Z5476 u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3325,(R Z6949 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z557,(R (R Z4387 u93 93) u107 107),Z557,Z557⟩,⟨Z1316,Z5000,Z1316,Z1316⟩,⟨(R u46 Z2299 46),Z5592,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3546,Z7155,Z3546,Z3546⟩⟩,⟨⟨(R u71 Z749 71),Z4628,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1603 u93 93) u127 127),Z5242,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2560,(R Z5796 u107 107),Z2560,Z2560⟩,⟨Z3783,(R (R Z7341 u52 52) u116 116),Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3860,Z7396,(R u1 Z15 1)⟩,⟨Z800,Z4675,Z800,Z800⟩,⟨Z1650,Z5287,Z1650,Z1650⟩,⟨Z2652,Z5823,Z2652,Z2652⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4066 u93 93),(R Z7645 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1004 84),(R (R Z4818 u76 76) u93 93),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1817 u107 107),Z5392,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u57 Z3019 57),(R Z6842 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u1 Z402 1),Z4268,(R (R Z7852 u52 52) u116 116),(R u1 Z402 1)⟩,⟨Z1196,Z4940,Z1196,Z1196⟩,⟨(R Z2052 u38 38),(R Z5508 u127 127),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z3386,(R (R Z7014 u52 52) u116 116),Z3386,Z3386⟩⟩,⟨⟨(R Z650 u93 93),(R Z4435 u107 107),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1369,Z5044,Z1369,Z1369⟩,⟨Z2407,(R Z5637 u127 127),Z2407,Z2407⟩,⟨Z3596,Z7220,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3927,(R Z7450 u28 28),(R u65 Z33 65)⟩,⟨(R u65 Z849 65),(R Z4731 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1692 65),(R Z5311 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z5851 u127 127),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u102 Z293 102),Z4102,(R (R Z7716 u52 52) u116 116),(R u102 Z293 102)⟩,⟨(R u117 Z1053 117),(R Z4841 u76 76),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u108 Z1855 108),(R Z5416 u127 127),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z6883 u52 52) u116 116),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z461,(R Z4310 u127 127),Z461,Z461⟩,⟨Z1224,Z4963,Z1224,Z1224⟩,⟨(R u57 Z2095 57),(R Z5530 u93 93),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3446,(R Z7058 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z681,(R Z4480 u107 107),Z681,Z681⟩,⟨Z1393,Z5205,Z1393,Z1393⟩,⟨Z2454,(R Z5678 u107 107),Z2454,Z2454⟩,⟨Z3654,Z7267,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3996 u76 76) u93 93),Z7478,(R u65 Z65 65)⟩,⟨(R u84 Z892 84),(R Z4772 u76 76),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1741,(R Z5333 u93 93),Z1741,Z1741⟩,⟨(R u117 Z2855 117),Z6742,(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4200 u93 93),(R Z7754 u28 28),(R u71 Z329 71)⟩,⟨Z1107,(R Z4878 u76 76),Z1107,Z1107⟩,⟨(R u102 Z1954 102),Z5441,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u126 Z3303 126),Z6920,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z514,Z4359,Z514,Z514⟩,⟨(R u121 Z1270 121),Z4984,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2209,(R (R Z5571 u93 93) u127 127),Z2209,Z2209⟩,⟨Z3506,(R (R Z7126 u52 52) u116 116),Z3506,Z3506⟩⟩,⟨⟨(R u7 Z714 7),(R Z4596 u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u126 Z1539 126),(R Z5227 u93 93),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u57 Z2515 57),(R Z5697 u127 127),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3743,Z7300,Z3743,Z3743⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4030 u76 76),Z7546,(R u71 (R u65 Z127 65) 71)⟩,⟨Z935,(R Z4794 u76 76),Z935,Z935⟩,⟨Z1770,Z5355,Z1770,Z1770⟩,⟨(R Z2928 u118 118),(R Z6783 u28 28),(R Z2928 u118 118),(R Z2928 u118 118)⟩⟩,⟨⟨(R u71 Z361 71),Z4236,(R (R (R Z7789 u31 31) u52 52) u116 116),(R u71 Z361 71)⟩,⟨(R u7 Z1145 7),(R (R Z4903 u76 76) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1997 7),Z5482,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3335,(R Z6972 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4394 u93 93),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1322,(R Z5023 u107 107),Z1322,Z1322⟩,⟨(R Z2321 u61 61),(R Z5597 u127 127),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3564,(R (R Z7161 u52 52) u116 116),Z3564,Z3564⟩⟩,⟨⟨Z764,(R Z4646 u127 127),Z764,Z764⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R Z5249 u107 107),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R (R Z2584 u52 52) u58 58),(R (R Z5801 u107 107) u127 127),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3792,(R Z7356 u28 28),Z3792,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3864,Z7420,(R u65 Z19 65)⟩,⟨(R Z807 u76 76),Z4687,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1654,Z5292,Z1654,Z1654⟩,⟨Z2658,Z5830,Z2658,Z2658⟩⟩,⟨⟨Z247,Z4071,(R Z7655 u31 31),Z247⟩,⟨(R u84 Z1013 84),(R (R Z4823 u76 76) u93 93),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1825,Z5397,Z1825,Z1825⟩,⟨(R u57 Z3029 57),(R Z6850 u31 31),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4285,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1203 u20 20),Z4946,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u102 Z2059 102),(R Z5514 u93 93),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨Z3415,Z7024,Z3415,Z3415⟩⟩,⟨⟨Z654,Z4440,Z654,Z654⟩,⟨Z1375,(R Z5050 u127 127),Z1375,Z1375⟩,⟨Z2417,(R Z5642 u127 127),Z2417,Z2417⟩,⟨Z3616,(R (R Z7248 u28 28) u31 31),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3971 u127 127),(R (R (R Z7459 u31 31) u52 52) u116 116),(R u1 Z37 1)⟩,⟨(R u65 Z856 65),(R (R Z4737 u76 76) u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1700 65),(R Z5318 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R u117 Z2771 117) u125 125),Z5860,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u7 Z315 7),Z4111,(R (R Z7736 u28 28) u31 31),(R u7 Z315 7)⟩,⟨Z1076,(R Z4846 u76 76),Z1076,Z1076⟩,⟨(R Z1867 u116 116),(R Z5423 u93 93),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u108 Z3107 108),(R Z6891 u28 28),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u106 Z476 106),(R Z4316 u93 93),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1232,(R Z4967 u93 93),Z1232,Z1232⟩,⟨(R Z2105 u42 42),(R (R Z5554 u93 93) u107 107),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3469,Z7068,Z3469,Z3469⟩⟩,⟨⟨Z689,Z4490,Z689,Z689⟩,⟨Z1427,Z5209,Z1427,Z1427⟩,⟨(R u46 Z2469 46),Z5682,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3663,Z7273,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4002 u76 76),Z7494,(R u65 Z69 65)⟩,⟨(R u84 Z901 84),(R Z4778 u76 76),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u106 (R u102 Z1749 102) 106),(R Z5338 u93 93),(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨Z2878,Z6751,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z333 71),(R Z4218 u107 107),(R (R (R Z7766 u28 28) u52 52) u116 116),(R u71 Z333 71)⟩,⟨Z1114,(R Z4883 u76 76),Z1114,Z1114⟩,⟨(R (R u102 Z1972 102) u110 110),Z5447,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R Z3315 u127 127),Z6926,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R Z540 u76 76),Z4364,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1282 u93 93),Z4989,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R Z2214 u44 44),(R (R Z5576 u93 93) u127 127),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3522,(R Z7132 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R u71 Z733 71),(R Z4604 u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u126 Z1545 126),(R Z5232 u93 93),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5706 u127 127),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3754,Z7309,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4042 u76 76),Z7571,(R Z164 u20 20)⟩,⟨Z943,(R Z4800 u76 76),Z943,Z943⟩,⟨Z1777,Z5360,Z1777,Z1777⟩,⟨(R u57 Z2945 57),Z6788,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z365 71),Z4247,Z7800,(R u71 Z365 71)⟩,⟨(R u71 Z1163 71),Z4924,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2013 71),Z5488,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3351,(R (R Z6980 u52 52) u116 116),Z3351,Z3351⟩⟩,⟨⟨Z609,(R Z4399 u93 93),Z609,Z609⟩,⟨Z1331,(R (R Z5028 u107 107) u127 127),Z1331,Z1331⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z5620 u107 107),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3570,Z7181,Z3570,Z3570⟩⟩,⟨⟨Z774,Z4651,Z774,Z774⟩,⟨Z1634,Z5253,Z1634,Z1634⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R Z5806 u107 107) u127 127),(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,⟨Z3827,(R Z7364 u31 31),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3880,Z7433,(R u65 Z23 65)⟩,⟨(R u1 Z817 1),Z4703,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1659,(R Z5297 u127 127),Z1659,Z1659⟩,⟨(R Z2662 u116 116),(R Z5837 u127 127),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R Z271 u38 38),(R Z4088 u107 107),Z7672,(R Z271 u38 38)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z4829 u76 76) u107 107),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R (R Z1842 u44 44) u52 52),(R Z5402 u127 127),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R u57 Z3033 57),Z6866,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4291,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1212,(R Z4951 u127 127),Z1212,Z1212⟩,⟨(R u102 Z2069 102),(R Z5519 u93 93),(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨Z3425,(R Z7043 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u46 Z661 46),Z4462,(R u46 Z661 46),(R u46 Z661 46)⟩,⟨Z1384,Z5193,Z1384,Z1384⟩,⟨Z2429,Z5650,Z2429,Z2429⟩,⟨Z3632,(R Z7252 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3982 u76 76),(R (R Z7466 u52 52) u116 116),(R u1 Z41 1)⟩,⟨Z873,(R Z4743 u76 76),Z873,Z873⟩,⟨Z1706,Z5322,Z1706,Z1706⟩,⟨Z2832,(R Z5867 u127 127),Z2832,Z2832⟩⟩,⟨⟨(R u71 Z320 71),Z4116,(R Z7742 u28 28),(R u71 Z320 71)⟩,⟨Z1088,(R (R Z4869 u76 76) u107 107),Z1088,Z1088⟩,⟨(R u117 (R u102 Z1900 102) 117),(R Z5429 u93 93),(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,⟨(R u126 (R (R (R (R Z3210 u110 110) u118 118) u122 122) u125 125) 126),Z6901,(R u126 (R (R (R (R Z3210 u110 110) u118 118) u122 122) u125 125) 126),(R u126 (R (R (R (R Z3210 u110 110) u118 118) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u106 Z486 106),(R Z4334 u107 107),(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R u57 Z1244 57),(R Z4973 u93 93),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2126 121),(R Z5560 u93 93),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3489,Z7076,Z3489,Z3489⟩⟩,⟨⟨(R Z700 u110 110),Z4506,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u84 Z1438 84),Z5216,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2488,Z5687,Z2488,Z2488⟩,⟨Z3701,(R (R Z7281 u52 52) u116 116),Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4016 u76 76) u107 107),(R Z7512 u28 28),Z88⟩,⟨(R u84 Z905 84),(R (R Z4783 u76 76) u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u106 Z1753 106),Z5344,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R (R Z2903 u52 52) u64 64),Z6758,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),Z4224,(R (R (R Z7774 u31 31) u52 52) u116 116),(R u7 Z337 7)⟩,⟨(R Z1125 u118 118),(R Z4889 u76 76),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1977,Z5452,Z1977,Z1977⟩,⟨Z3320,(R Z6936 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R Z545 u107 107),(R Z4374 u93 93),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z4995,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2285 108),(R (R Z5586 u93 93) u127 127),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3530,(R Z7139 u31 31),Z3530,Z3530⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4618 u107 107) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1585,(R Z5238 u107 107),Z1585,Z1585⟩,⟨(R u121 Z2547 121),(R Z5791 u107 107),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3776,Z7325,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4055,(R (R (R Z7603 u31 31) u52 52) u116 116),(R u84 Z183 84)⟩,⟨(R u84 Z950 84),(R Z4806 u76 76),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1788,(R Z5383 u107 107),Z1788,Z1788⟩,⟨(R u121 Z2955 121),(R (R Z6804 u52 52) u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4252 u127 127),(R (R Z7815 u52 52) u116 116),(R u71 Z369 71)⟩,⟨(R u71 Z1171 71),Z4931,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2021 71),Z5496,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3357,(R Z6995 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z621,(R Z4414 u93 93),Z621,Z621⟩,⟨(R Z1339 u122 122),Z5034,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z5625,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3577,Z7196,Z3577,Z3577⟩⟩,⟨⟨Z779,Z4663,Z779,Z779⟩,⟨Z1639,(R Z5277 u107 107),Z1639,Z1639⟩,⟨Z2613,(R Z5814 u107 107),Z2613,Z2613⟩,⟨Z3832,Z7377,Z3832,Z3832⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3854,Z7387,(R u1 Z5 1)⟩,⟨Z794,(R Z4670 u127 127),Z794,Z794⟩,⟨Z1644,(R Z5283 u107 107),Z1644,Z1644⟩,⟨(R Z2637 u52 52),Z5820,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4062,(R (R Z7630 u52 52) u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z999 84),(R (R Z4813 u76 76) u93 93),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1814,(R (R Z5389 u107 107) u127 127),Z1814,Z1814⟩,⟨(R u121 Z2963 121),(R (R Z6839 u28 28) u31 31),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4264,(R (R Z7830 u52 52) u116 116),(R u1 Z392 1)⟩,⟨Z1184,Z4937,Z1184,Z1184⟩,⟨Z2038,(R Z5502 u127 127),Z2038,Z2038⟩,⟨Z3382,(R Z7006 u31 31),Z3382,Z3382⟩⟩,⟨⟨Z638,Z4422,Z638,Z638⟩,⟨(R (R Z1363 u28 28) u31 31),Z5040,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2403,(R Z5631 u127 127),Z2403,Z2403⟩,⟨Z3593,(R Z7217 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3885,(R Z7446 u28 28),(R u65 Z30 65)⟩,⟨(R u65 Z843 65),(R Z4727 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1674 1),Z5305,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u117 Z2758 117),Z5845,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z290,Z4095,(R (R (R Z7695 u28 28) u52 52) u116 116),Z290⟩,⟨Z1028,(R Z4835 u76 76),Z1028,Z1028⟩,⟨(R u108 Z1849 108),Z5410,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R (R Z3069 u107 107) u127 127),Z6873,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨Z443,Z4306,Z443,Z443⟩,⟨(R u84 Z1221 84),Z4959,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2076,(R Z5526 u93 93),Z2076,Z2076⟩,⟨Z3441,Z7054,Z3441,Z3441⟩⟩,⟨⟨(R Z673 u30 30),(R Z4477 u107 107),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1390,Z5201,Z1390,Z1390⟩,⟨(R Z2451 u127 127),(R Z5674 u107 107),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3645,(R (R (R Z7263 u31 31) u52 52) u116 116),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3990 u76 76),Z7474,(R u65 Z62 65)⟩,⟨(R Z885 u20 20),(R (R Z4750 u76 76) u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R Z1738 u38 38) u42 42),(R Z5328 u93 93),(R (R Z1738 u38 38) u42 42),(R (R Z1738 u38 38) u42 42)⟩,⟨(R Z2848 u53 53),(R Z6738 u28 28),(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u71 Z326 71),Z4195,(R Z7749 u28 28),(R u71 Z326 71)⟩,⟨Z1103,(R (R (R Z4875 u76 76) u107 107) u127 127),Z1103,Z1103⟩,⟨(R u117 Z1911 117),Z5437,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R (R Z3237 u31 31) u61 61),(R (R Z6915 u52 52) u116 116),(R (R Z3237 u31 31) u61 61),(R (R Z3237 u31 31) u61 61)⟩⟩,⟨⟨Z500,Z4343,Z500,Z500⟩,⟨(R u57 Z1253 57),Z4979,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z5567 u93 93),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3501,Z7104,Z3501,Z3501⟩⟩,⟨⟨Z705,(R Z4592 u107 107),Z705,Z705⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),(R Z5222 u93 93),(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨(R Z2504 u110 110),Z5693,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3735,Z7296,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4024 u76 76),(R Z7533 u31 31),(R u71 (R u65 Z115 65) 71)⟩,⟨Z915,(R Z4791 u76 76),Z915,Z915⟩,⟨(R u106 Z1758 106),Z5350,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R (R Z2925 u116 116) u118 118),Z6773,(R (R Z2925 u116 116) u118 118),(R (R Z2925 u116 116) u118 118)⟩⟩,⟨⟨(R u7 Z342 7),Z4229,(R Z7784 u31 31),(R u7 Z342 7)⟩,⟨(R u7 Z1135 7),(R (R Z4897 u76 76) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1993 7),(R Z5479 u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3326,Z6953,Z3326,Z3326⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4391 u93 93),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1317,(R Z5001 u127 127),Z1317,Z1317⟩,⟨(R u46 Z2302 46),Z5593,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3547,(R (R Z7156 u52 52) u116 116),Z3547,Z3547⟩⟩,⟨⟨(R u71 Z751 71),Z4632,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1604 u127 127),Z5244,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2570,(R Z5797 u107 107),Z2570,Z2570⟩,⟨Z3784,Z7350,Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3861,Z7405,(R u1 Z16 1)⟩,⟨Z804,Z4676,Z804,Z804⟩,⟨Z1651,Z5289,Z1651,Z1651⟩,⟨Z2655,Z5825,Z2655,Z2655⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4067 u93 93),(R Z7649 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1007 84),(R (R Z4819 u76 76) u93 93),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1818,Z5394,Z1818,Z1818⟩,⟨(R u57 Z3020 57),(R Z6843 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4278 u107 107),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1197,(R Z4943 u107 107),Z1197,Z1197⟩,⟨(R Z2054 u38 38),(R Z5509 u93 93),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨Z3388,Z7016,Z3388,Z3388⟩⟩,⟨⟨(R Z651 u93 93),(R Z4436 u107 107),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1372,Z5045,Z1372,Z1372⟩,⟨Z2409,Z5638,Z2409,Z2409⟩,⟨Z3613,Z7232,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3939 u107 107),(R (R (R Z7451 u28 28) u52 52) u116 116),(R u65 Z34 65)⟩,⟨(R u65 Z851 65),(R Z4734 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1694 65),(R Z5312 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z5852 u127 127),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨Z294,Z4103,(R (R Z7721 u52 52) u116 116),Z294⟩,⟨(R u117 Z1056 117),(R Z4842 u76 76),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1857,(R Z5417 u127 127),Z1857,Z1857⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6885,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4311 u127 127),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u84 Z1225 84),Z4964,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u57 Z2097 57),(R (R Z5531 u93 93) u127 127),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3447,(R Z7059 u31 31),Z3447,Z3447⟩⟩,⟨⟨Z683,Z4485,Z683,Z683⟩,⟨Z1421,Z5206,Z1421,Z1421⟩,⟨(R u46 Z2456 46),(R (R Z5679 u107 107) u127 127),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3656,Z7269,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3998 u76 76),(R (R Z7481 u52 52) u116 116),(R u65 Z66 65)⟩,⟨(R u84 Z894 84),(R (R Z4775 u76 76) u107 107),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u106 (R u102 Z1743 102) 106),(R Z5334 u93 93),(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨(R u117 Z2863 117),Z6743,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u71 Z330 71),Z4203,(R (R (R Z7757 u28 28) u52 52) u116 116),(R u71 Z330 71)⟩,⟨Z1108,(R Z4880 u76 76),Z1108,Z1108⟩,⟨(R u102 Z1957 102),(R Z5442 u127 127),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u126 Z3304 126),(R Z6922 u28 28),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z515,Z4361,Z515,Z515⟩,⟨(R u121 Z1271 121),Z4985,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2210 u44 44),(R Z5572 u93 93),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3517,(R (R Z7128 u28 28) u31 31),Z3517,Z3517⟩⟩,⟨⟨(R u7 Z716 7),(R Z4598 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u126 Z1541 126),(R Z5228 u93 93),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u57 Z2516 57),Z5700,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3747,Z7301,Z3747,Z3747⟩⟩⟩,⟨⟨⟨Z141,(R Z4038 u76 76),(R (R Z7550 u52 52) u116 116),Z141⟩,⟨(R Z938 u20 20),(R Z4796 u76 76),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1771,Z5356,Z1771,Z1771⟩,⟨(R (R Z2930 u116 116) u118 118),Z6785,(R (R Z2930 u116 116) u118 118),(R (R Z2930 u116 116) u118 118)⟩⟩,⟨⟨(R u71 Z362 71),Z4241,(R (R (R Z7794 u31 31) u52 52) u116 116),(R u71 Z362 71)⟩,⟨(R u7 Z1148 7),Z4921,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2007 71),Z5485,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3337,(R Z6973 u31 31),Z3337,Z3337⟩⟩,⟨⟨Z599,(R Z4395 u93 93),Z599,Z599⟩,⟨Z1325,(R Z5024 u107 107),Z1325,Z1325⟩,⟨Z2336,(R Z5617 u107 107),Z2336,Z2336⟩,⟨Z3566,(R (R Z7165 u52 52) u116 116),Z3566,Z3566⟩⟩,⟨⟨Z769,(R Z4647 u127 127),Z769,Z769⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),Z5250,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5802 u107 107),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3823,(R Z7357 u28 28),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3866,(R (R Z7421 u52 52) u116 116),(R u65 Z20 65)⟩,⟨(R Z809 u76 76),Z4688,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1655,Z5293,Z1655,Z1655⟩,⟨Z2659,(R Z5831 u127 127),Z2659,Z2659⟩⟩,⟨⟨Z268,Z4074,(R Z7657 u31 31),Z268⟩,⟨(R u84 Z1017 84),(R (R Z4824 u76 76) u93 93),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1831,Z5398,Z1831,Z1831⟩,⟨(R u57 Z3030 57),(R Z6853 u31 31),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4286,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1205 u20 20),Z4947,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2064,(R Z5515 u93 93),Z2064,Z2064⟩,⟨Z3417,(R (R Z7025 u52 52) u116 116),Z3417,Z3417⟩⟩,⟨⟨(R u46 Z656 46),Z4442,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1376,Z5054,Z1376,Z1376⟩,⟨Z2418,Z5644,Z2418,Z2418⟩,⟨Z3617,(R Z7249 u28 28),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3974 u76 76),Z7461,(R u1 Z38 1)⟩,⟨Z859,(R Z4738 u76 76),Z859,Z859⟩,⟨(R u65 Z1701 65),Z5319,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2825,(R Z5861 u127 127),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z317 7),Z4113,(R (R Z7738 u28 28) u31 31),(R u7 Z317 7)⟩,⟨Z1077,(R Z4847 u76 76),Z1077,Z1077⟩,⟨Z1871,(R Z5424 u93 93),Z1871,Z1871⟩,⟨(R u108 Z3116 108),(R Z6892 u31 31),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z483,Z4319,Z483,Z483⟩,⟨Z1235,(R (R Z4970 u93 93) u107 107),Z1235,Z1235⟩,⟨(R u121 (R u106 Z2115 106) 121),(R (R Z5557 u93 93) u107 107),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3470,Z7070,Z3470,Z3470⟩⟩,⟨⟨Z690,Z4492,Z690,Z690⟩,⟨(R u84 Z1429 84),Z5210,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u108 Z2485 108),Z5684,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3689,Z7275,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4003 u76 76),(R (R Z7499 u52 52) u116 116),(R u65 Z70 65)⟩,⟨(R u84 Z902 84),(R Z4779 u76 76),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u102 Z1750 102),(R (R Z5339 u93 93) u127 127),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2888,(R Z6754 u28 28),Z2888,Z2888⟩⟩,⟨⟨Z334,(R Z4220 u107 107),(R Z7767 u28 28),Z334⟩,⟨Z1116,(R Z4886 u76 76),Z1116,Z1116⟩,⟨(R (R (R u102 Z1974 102) u110 110) u118 118),Z5448,(R (R (R u102 Z1974 102) u110 110) u118 118),(R (R (R u102 Z1974 102) u110 110) u118 118)⟩,⟨Z3317,Z6929,Z3317,Z3317⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4366 u127 127),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1288,(R Z4990 u127 127),Z1288,Z1288⟩,⟨(R u108 (R u106 Z2279 106) 108),(R Z5578 u93 93),(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨Z3524,(R Z7134 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u71 Z736 71),(R Z4611 u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u126 Z1546 126),(R Z5233 u93 93),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2541 121),(R Z5707 u127 127),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3756,(R Z7310 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4044 u76 76),(R (R Z7576 u52 52) u116 116),(R Z165 u20 20)⟩,⟨(R u84 Z945 84),(R Z4801 u76 76),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1779,Z5361,Z1779,Z1779⟩,⟨(R u57 Z2946 57),Z6790,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4248,(R (R Z7801 u52 52) u116 116),(R u71 Z366 71)⟩,⟨(R u71 Z1165 71),Z4925,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2016 71),Z5491,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3352,(R Z6982 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z615,(R Z4400 u93 93),Z615,Z615⟩,⟨(R Z1336 u122 122),Z5029,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z5622 u107 107),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3572,Z7182,Z3572,Z3572⟩⟩,⟨⟨Z775,Z4654,Z775,Z775⟩,⟨Z1635,Z5255,Z1635,Z1635⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),(R Z5808 u107 107),(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,⟨Z3828,(R (R (R Z7368 u31 31) u52 52) u116 116),Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3881,(R Z7434 u28 28),(R u65 Z25 65)⟩,⟨(R u1 Z819 1),Z4704,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u1 Z1663 1),Z5300,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2663 u116 116),Z5838,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u102 Z286 102),Z4089,(R (R Z7676 u52 52) u116 116),(R u102 Z286 102)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z4830 u76 76),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R (R Z1843 u44 44) u52 52),Z5403,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u57 Z3034 57),(R (R Z6867 u52 52) u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4295,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1213 84),(R Z4952 u93 93),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u102 Z2070 102),(R (R Z5520 u93 93) u127 127),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z3427,(R Z7044 u31 31),Z3427,Z3427⟩⟩,⟨⟨Z663,Z4463,Z663,Z663⟩,⟨Z1385,(R Z5194 u93 93),Z1385,Z1385⟩,⟨Z2431,(R Z5651 u127 127),Z2431,Z2431⟩,⟨Z3633,(R Z7254 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3983 u76 76),Z7468,(R u1 Z42 1)⟩,⟨Z881,(R Z4744 u76 76),Z881,Z881⟩,⟨Z1712,Z5324,Z1712,Z1712⟩,⟨Z2833,(R Z5868 u127 127),Z2833,Z2833⟩⟩,⟨⟨(R u71 Z321 71),(R Z4119 u127 127),(R Z7743 u28 28),(R u71 Z321 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z4870 u76 76) u107 107),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u102 Z1902 102),(R (R Z5430 u93 93) u127 127),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6905,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R Z487 u76 76),(R Z4335 u107 107),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u57 Z1245 57),(R Z4974 u93 93),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2128 121),(R Z5563 u93 93),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3491,Z7079,Z3491,Z3491⟩⟩,⟨⟨(R Z701 u110 110),Z4508,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R Z1443 u76 76),Z5217,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u108 Z2497 108),Z5688,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3716,(R (R Z7285 u52 52) u116 116),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4018 u76 76),(R (R Z7520 u52 52) u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z906 84),(R (R Z4785 u76 76) u93 93),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1754,Z5345,Z1754,Z1754⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6759,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),Z4225,(R Z7776 u31 31),(R u7 Z338 7)⟩,⟨(R Z1126 u118 118),(R Z4891 u76 76),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u7 Z1984 7),(R Z5453 u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3321,(R Z6937 u31 31),Z3321,Z3321⟩⟩,⟨⟨Z547,(R Z4375 u93 93),Z547,Z547⟩,⟨(R (R Z1312 u28 28) u58 58),Z4996,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u108 (R (R Z2293 u76 76) u107 107) 108),(R Z5589 u107 107),(R u108 (R (R Z2293 u76 76) u107 107) 108),(R u108 (R (R Z2293 u76 76) u107 107) 108)⟩,⟨Z3531,(R (R (R Z7143 u31 31) u52 52) u116 116),Z3531,Z3531⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4619 u107 107) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1600 u93 93),Z5239,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u121 Z2548 121),(R Z5793 u107 107),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3778,(R Z7333 u28 28),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4056,Z7612,(R u84 Z186 84)⟩,⟨(R u84 Z952 84),(R Z4807 u76 76),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1791,(R Z5384 u107 107),Z1791,Z1791⟩,⟨(R u121 Z2956 121),(R Z6808 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z370 71),Z4255,Z7818,(R u71 Z370 71)⟩,⟨(R u71 Z1172 71),Z4932,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2022 71),Z5497,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3372,(R Z6998 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z625,(R Z4415 u93 93),Z625,Z625⟩,⟨(R Z1340 u122 122),(R Z5035 u127 127),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z5626,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3578,Z7199,Z3578,Z3578⟩⟩,⟨⟨Z780,Z4665,Z780,Z780⟩,⟨Z1640,(R Z5278 u107 107),Z1640,Z1640⟩,⟨Z2626,(R (R Z5815 u107 107) u127 127),Z2626,Z2626⟩,⟨Z3833,(R (R Z7381 u52 52) u116 116),Z3833,Z3833⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3858,Z7389,(R u1 Z6 1)⟩,⟨Z798,(R Z4671 u127 127),Z798,Z798⟩,⟨Z1646,(R (R Z5284 u107 107) u127 127),Z1646,Z1646⟩,⟨Z2639,Z5821,Z2639,Z2639⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4064,(R Z7633 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1001 84),(R (R Z4814 u76 76) u93 93),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1815 u107 107),Z5390,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z6840 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u1 Z396 1),Z4265,(R (R Z7832 u52 52) u116 116),(R u1 Z396 1)⟩,⟨Z1186,(R Z4938 u93 93),Z1186,Z1186⟩,⟨Z2047,Z5506,Z2047,Z2047⟩,⟨Z3384,(R (R (R Z7007 u31 31) u52 52) u116 116),Z3384,Z3384⟩⟩,⟨⟨(R Z646 u93 93),Z4424,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5041 u127 127),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2404,Z5632,Z2404,Z2404⟩,⟨Z3594,(R Z7218 u31 31),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3886,(R Z7447 u28 28),(R u65 Z31 65)⟩,⟨(R u65 Z845 65),(R Z4729 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1675 1),(R Z5306 u127 127),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u117 Z2761 117),(R Z5846 u127 127),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u102 Z291 102),Z4096,(R Z7699 u31 31),(R u102 Z291 102)⟩,⟨(R Z1046 u53 53),(R Z4836 u76 76),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1851,(R Z5411 u127 127),Z1851,Z1851⟩,⟨Z3071,(R (R Z6876 u52 52) u116 116),Z3071,Z3071⟩⟩,⟨⟨Z446,Z4307,Z446,Z446⟩,⟨Z1222,Z4960,Z1222,Z1222⟩,⟨Z2081,(R Z5527 u93 93),Z2081,Z2081⟩,⟨Z3443,Z7056,Z3443,Z3443⟩⟩,⟨⟨Z679,(R Z4478 u107 107),Z679,Z679⟩,⟨Z1391,Z5202,Z1391,Z1391⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z5675 u107 107),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3647,Z7265,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z3994 u76 76) u93 93),Z7476,(R u65 Z63 65)⟩,⟨(R Z887 u20 20),(R (R Z4770 u76 76) u93 93),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u102 Z1739 102),(R (R Z5331 u93 93) u107 107),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R u117 Z2852 117),Z6740,(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R u71 Z327 71),Z4196,(R Z7751 u28 28),(R u71 Z327 71)⟩,⟨Z1104,(R Z4876 u76 76),Z1104,Z1104⟩,⟨(R u117 Z1914 117),Z5438,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u126 Z3301 126),Z6917,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z503,Z4344,Z503,Z503⟩,⟨(R u57 Z1254 57),(R Z4982 u107 107),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2202,(R Z5569 u93 93),Z2202,Z2202⟩,⟨Z3503,(R (R Z7105 u52 52) u116 116),Z3503,Z3503⟩⟩,⟨⟨(R u7 Z707 7),(R Z4594 u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5223 u93 93),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2507,Z5695,Z2507,Z2507⟩,⟨Z3739,(R Z7297 u28 28),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4026 u76 76),(R (R (R Z7537 u31 31) u52 52) u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨Z917,(R Z4792 u76 76),Z917,Z917⟩,⟨Z1765,(R Z5351 u127 127),Z1765,Z1765⟩,⟨(R (R Z2926 u116 116) u118 118),Z6776,(R (R Z2926 u116 116) u118 118),(R (R Z2926 u116 116) u118 118)⟩⟩,⟨⟨(R u7 Z343 7),Z4232,(R (R (R Z7785 u31 31) u52 52) u116 116),(R u7 Z343 7)⟩,⟨(R u7 Z1139 7),(R Z4901 u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1995 7),(R (R Z5480 u107 107) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3328,(R (R Z6957 u52 52) u116 116),Z3328,Z3328⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z4392 u93 93),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1319,(R Z5021 u107 107),Z1319,Z1319⟩,⟨Z2308,Z5595,Z2308,Z2308⟩,⟨Z3550,Z7158,Z3550,Z3550⟩⟩,⟨⟨Z754,Z4643,Z754,Z754⟩,⟨(R (R Z1605 u93 93) u127 127),Z5245,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z5799 u107 107),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3787,(R (R Z7353 u28 28) u31 31),Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3862,(R (R Z7409 u52 52) u116 116),(R u1 Z17 1)⟩,⟨(R Z805 u76 76),Z4681,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1652,Z5290,Z1652,Z1652⟩,⟨Z2656,Z5826,Z2656,Z2656⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4068 u93 93),(R (R (R Z7650 u28 28) u52 52) u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1008 84),(R (R Z4820 u76 76) u93 93),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1819,Z5395,Z1819,Z1819⟩,⟨(R u57 Z3021 57),(R Z6845 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4279 u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1198,Z4944,Z1198,Z1198⟩,⟨(R u102 Z2057 102),(R (R Z5512 u93 93) u107 107),(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨Z3390,(R (R Z7020 u52 52) u116 116),Z3390,Z3390⟩⟩,⟨⟨Z652,Z4438,Z652,Z652⟩,⟨Z1373,(R Z5046 u127 127),Z1373,Z1373⟩,⟨Z2413,Z5640,Z2413,Z2413⟩,⟨Z3614,(R (R Z7236 u52 52) u116 116),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z35,Z3947,(R Z7455 u31 31),Z35⟩,⟨(R u65 Z853 65),(R Z4735 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1695 65),Z5314,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z5855,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z302 7),Z4104,(R (R Z7734 u28 28) u31 31),(R u7 Z302 7)⟩,⟨(R u117 Z1062 117),(R Z4843 u76 76),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u108 Z1859 108),(R Z5418 u93 93),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z6887,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z472,(R Z4312 u127 127),Z472,Z472⟩,⟨(R u84 Z1226 84),(R Z4965 u127 127),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u57 Z2099 57),(R (R Z5552 u93 93) u107 107),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3452,Z7062,Z3452,Z3452⟩⟩,⟨⟨Z684,Z4486,Z684,Z684⟩,⟨(R u84 Z1422 84),(R Z5207 u127 127),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u46 Z2458 46),Z5680,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3658,(R (R Z7270 u52 52) u116 116),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3999 u76 76),(R (R Z7486 u52 52) u116 116),(R u65 Z67 65)⟩,⟨Z895,(R Z4776 u76 76),Z895,Z895⟩,⟨(R u102 Z1744 102),(R Z5335 u93 93),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u117 Z2864 117),Z6745,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u71 Z331 71),Z4204,(R Z7760 u28 28),(R u71 Z331 71)⟩,⟨Z1110,(R Z4881 u76 76),Z1110,Z1110⟩,⟨(R u102 Z1963 102),(R Z5445 u107 107),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u126 Z3305 126),(R Z6923 u31 31),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z519,Z4362,Z519,Z519⟩,⟨(R u121 Z1276 121),Z4986,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2212 u44 44),(R Z5574 u93 93),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3519,(R Z7130 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z720 7),(R Z4600 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u126 Z1542 126),(R Z5229 u93 93),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u57 Z2521 57),(R Z5701 u127 127),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3752,(R (R Z7305 u52 52) u116 116),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4039 u76 76),Z7554,(R Z162 u20 20)⟩,⟨(R Z940 u20 20),(R Z4797 u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1773,Z5357,Z1773,Z1773⟩,⟨(R u57 Z2939 57),Z6786,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4245,(R (R (R Z7796 u31 31) u52 52) u116 116),(R u71 Z363 71)⟩,⟨(R u71 Z1158 71),Z4922,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2010 71),Z5486,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3339,Z6975,Z3339,Z3339⟩⟩,⟨⟨Z602,(R Z4396 u93 93),Z602,Z602⟩,⟨Z1326,(R Z5026 u107 107),Z1326,Z1326⟩,⟨Z2339,(R Z5618 u107 107),Z2339,Z2339⟩,⟨Z3568,(R (R Z7170 u52 52) u116 116),Z3568,Z3568⟩⟩,⟨⟨Z770,(R Z4648 u127 127),Z770,Z770⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5251,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z5804 u107 107),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3824,(R Z7359 u28 28),Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3868,(R Z7425 u31 31),(R u65 Z21 65)⟩,⟨(R Z810 u76 76),(R Z4692 u127 127),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1657,Z5295,Z1657,Z1657⟩,⟨(R Z2660 u116 116),Z5835,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4086 u107 107),(R (R (R Z7658 u31 31) u52 52) u116 116),(R Z269 u38 38)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R (R Z4825 u76 76) u93 93) u127 127),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R (R Z1839 u44 44) u52 52),Z5400,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u57 Z3031 57),(R (R (R Z6854 u31 31) u52 52) u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4287,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1209 84),Z4949,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u102 Z2067 102),(R Z5516 u93 93),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨Z3422,Z7039,Z3422,Z3422⟩⟩,⟨⟨Z657,Z4443,Z657,Z657⟩,⟨Z1377,(R Z5055 u127 127),Z1377,Z1377⟩,⟨Z2420,Z5645,Z2420,Z2420⟩,⟨Z3619,(R Z7250 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3975 u76 76),Z7463,(R u1 Z39 1)⟩,⟨Z864,(R Z4739 u76 76),Z864,Z864⟩,⟨(R u65 Z1703 65),Z5320,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2830,(R Z5862 u127 127),Z2830,Z2830⟩⟩,⟨⟨(R u71 Z318 71),Z4114,(R (R (R (R Z7739 u28 28) u31 31) u52 52) u116 116),(R u71 Z318 71)⟩,⟨Z1079,(R (R Z4848 u76 76) u127 127),Z1079,Z1079⟩,⟨(R (R Z1894 u38 38) u53 53),(R Z5425 u93 93),(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨(R (R Z3119 u116 116) u122 122),Z6895,(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R u106 Z484 106),Z4322,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R u57 Z1239 57),(R Z4971 u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R (R Z5558 u93 93) u107 107) u127 127),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3471,(R Z7072 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z692,Z4494,Z692,Z692⟩,⟨(R u84 Z1431 84),Z5214,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u108 Z2486 108),Z5685,(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3696,(R (R Z7276 u52 52) u116 116),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4004 u76 76),(R Z7502 u28 28),(R u65 Z71 65)⟩,⟨(R u84 Z903 84),(R Z4781 u76 76),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u102 Z1751 102),Z5340,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z6755 u31 31),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),Z4221,(R (R (R Z7768 u28 28) u52 52) u116 116),(R u7 Z335 7)⟩,⟨Z1119,(R Z4887 u76 76),Z1119,Z1119⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),Z5449,(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,⟨Z3318,(R (R Z6930 u52 52) u116 116),Z3318,Z3318⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4367 u127 127),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1296,(R Z4993 u107 107),Z1296,Z1296⟩,⟨(R u108 (R u106 Z2280 106) 108),(R Z5579 u93 93),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨Z3527,(R (R (R Z7135 u28 28) u52 52) u116 116),Z3527,Z3527⟩⟩,⟨⟨(R u71 Z739 71),(R Z4614 u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1547 u93 93),(R (R Z5234 u93 93) u127 127),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R u121 Z2542 121),(R Z5789 u107 107),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3763,Z7313,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4046 u76 76) u127 127),(R Z7594 u28 28),(R Z166 u20 20)⟩,⟨(R u84 Z947 84),(R (R Z4804 u76 76) u107 107),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1782,(R Z5362 u127 127),Z1782,Z1782⟩,⟨(R u57 Z2947 57),(R (R Z6791 u52 52) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4249 u127 127),Z7809,(R u71 Z367 71)⟩,⟨(R u71 Z1167 71),Z4929,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2018 71),Z5492,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3353,(R (R Z6990 u52 52) u116 116),Z3353,Z3353⟩⟩,⟨⟨Z618,(R Z4403 u93 93),Z618,Z618⟩,⟨(R Z1337 u122 122),Z5030,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z5623 u107 107),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3574,Z7189,Z3574,Z3574⟩⟩,⟨⟨Z776,Z4655,Z776,Z776⟩,⟨Z1637,Z5256,Z1637,Z1637⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z5809 u107 107),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3829,Z7370,Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3882,(R (R Z7442 u52 52) u116 116),(R u65 Z26 65)⟩,⟨(R u1 Z823 1),(R Z4706 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1666 1),Z5301,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2664 u116 116),Z5840,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z287,Z4091,(R Z7690 u28 28),Z287⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z4831 u76 76),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R (R Z1844 u44 44) u52 52),Z5405,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u121 Z3046 121),Z6869,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4303,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1215 84),Z4953,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u102 Z2071 102),(R (R Z5523 u93 93) u107 107),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z3428,Z7047,Z3428,Z3428⟩⟩,⟨⟨(R u46 Z665 46),Z4464,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1387,Z5195,Z1387,Z1387⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z5652 u127 127),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3639,(R (R (R Z7255 u28 28) u52 52) u116 116),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3984 u76 76),Z7469,(R u1 Z43 1)⟩,⟨Z882,(R Z4745 u76 76),Z882,Z882⟩,⟨Z1715,Z5325,Z1715,Z1715⟩,⟨Z2834,(R Z5872 u127 127),Z2834,Z2834⟩⟩,⟨⟨(R u71 Z322 71),(R Z4120 u127 127),(R Z7745 u28 28),(R u71 Z322 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z4871 u76 76) u107 107),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u117 (R u102 Z1903 102) 117),Z5431,(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨(R (R (R Z3233 u31 31) u61 61) u64 64),(R Z6907 u28 28),(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R (R Z3233 u31 31) u61 61) u64 64)⟩⟩,⟨⟨Z493,Z4340,Z493,Z493⟩,⟨(R u57 Z1248 57),(R Z4976 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z5564 u93 93),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨Z3495,(R (R Z7080 u52 52) u116 116),Z3495,Z3495⟩⟩,⟨⟨(R Z702 u110 110),(R Z4510 u127 127),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1464,Z5219,Z1464,Z1464⟩,⟨(R u108 Z2498 108),Z5690,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3718,(R (R Z7290 u52 52) u116 116),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4020 u76 76),(R Z7525 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z907,(R Z4786 u76 76),Z907,Z907⟩,⟨(R u106 (R u102 Z1755 102) 106),Z5346,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨Z2912,Z6761,Z2912,Z2912⟩⟩,⟨⟨(R u7 Z339 7),Z4226,(R Z7779 u31 31),(R u7 Z339 7)⟩,⟨(R Z1127 u118 118),(R Z4892 u76 76),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u7 Z1986 7),(R Z5473 u107 107),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3322,Z6939,Z3322,Z3322⟩⟩,⟨⟨Z548,(R Z4376 u93 93),Z548,Z548⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z4997,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2295,Z5590,Z2295,Z2295⟩,⟨Z3534,Z7145,Z3534,Z3534⟩⟩,⟨⟨(R u71 Z746 71),Z4623,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1601 u93 93) u127 127),Z5240,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5794 u107 107),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3780,Z7336,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4059,(R (R Z7616 u52 52) u116 116),(R Z189 u76 76)⟩,⟨Z969,(R Z4810 u76 76),Z969,Z969⟩,⟨Z1794,(R Z5385 u107 107),Z1794,Z1794⟩,⟨(R u121 Z2957 121),(R (R Z6816 u52 52) u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z386,(R Z4259 u93 93),(R (R Z7821 u52 52) u116 116),Z386⟩,⟨(R u71 Z1174 71),Z4934,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2023 71),(R Z5498 u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3373,(R (R (R Z6999 u28 28) u52 52) u116 116),Z3373,Z3373⟩⟩,⟨⟨Z626,(R Z4416 u93 93),Z626,Z626⟩,⟨Z1341,Z5036,Z1341,Z1341⟩,⟨(R u46 (R (R Z2370 u38 38) u42 42) 46),Z5627,(R u46 (R (R Z2370 u38 38) u42 42) 46),(R u46 (R (R Z2370 u38 38) u42 42) 46)⟩,⟨Z3579,(R (R Z7200 u52 52) u116 116),Z3579,Z3579⟩⟩,⟨⟨Z783,Z4666,Z783,Z783⟩,⟨Z1641,(R Z5279 u107 107),Z1641,Z1641⟩,⟨Z2632,(R (R Z5816 u107 107) u127 127),Z2632,Z2632⟩,⟨Z3835,Z7383,Z3835,Z3835⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3859,(R (R Z7390 u52 52) u116 116),(R u1 Z7 1)⟩,⟨Z799,(R Z4672 u127 127),Z799,Z799⟩,⟨Z1649,Z5285,Z1649,Z1649⟩,⟨Z2651,(R Z5822 u127 127),Z2651,Z2651⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4065 u93 93),(R (R Z7641 u52 52) u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1002 84),(R (R (R Z4817 u76 76) u93 93) u107 107),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1816 u107 107),Z5391,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z3018,(R Z6841 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z398 1),Z4266,(R (R Z7835 u52 52) u116 116),(R u1 Z398 1)⟩,⟨Z1191,Z4939,Z1191,Z1191⟩,⟨Z2049,(R Z5507 u127 127),Z2049,Z2049⟩,⟨Z3385,Z7010,Z3385,Z3385⟩⟩,⟨⟨(R Z649 u93 93),(R Z4434 u107 107),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R Z1365 u28 28),Z5042,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2406,Z5636,Z2406,Z2406⟩,⟨Z3595,Z7219,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3895 u76 76),(R Z7448 u28 28),(R u65 Z32 65)⟩,⟨(R u65 Z847 65),(R Z4730 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1689 65),Z5310,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2764 117),Z5850,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u102 Z292 102),Z4100,(R (R (R Z7703 u31 31) u52 52) u116 116),(R u102 Z292 102)⟩,⟨(R Z1049 u53 53),(R (R Z4837 u76 76) u127 127),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u108 Z1853 108),Z5415,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R Z6881 u52 52) u116 116),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z452,Z4308,Z452,Z452⟩,⟨Z1223,Z4961,Z1223,Z1223⟩,⟨Z2083,(R Z5529 u93 93),Z2083,Z2083⟩,⟨Z3445,Z7057,Z3445,Z3445⟩⟩,⟨⟨Z680,(R Z4479 u107 107),Z680,Z680⟩,⟨Z1392,Z5203,Z1392,Z1392⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z5677 u107 107),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3649,Z7266,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z3995 u76 76) u93 93),(R (R Z7477 u52 52) u116 116),(R u65 Z64 65)⟩,⟨(R u84 Z891 84),(R Z4771 u76 76),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u106 Z1740 106),(R Z5332 u93 93),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u117 Z2854 117),Z6741,(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4199 u93 93),(R (R (R Z7752 u28 28) u52 52) u116 116),(R u71 Z328 71)⟩,⟨Z1105,(R Z4877 u76 76),Z1105,Z1105⟩,⟨(R u102 Z1951 102),Z5440,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u126 Z3302 126),Z6918,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z512,Z4347,Z512,Z512⟩,⟨(R u121 Z1265 121),Z4983,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2207,(R Z5570 u93 93),Z2207,Z2207⟩,⟨Z3505,Z7112,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z710 7),(R Z4595 u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1473 u31 31) u61 61),(R (R Z5226 u93 93) u107 107),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨(R u57 Z2509 57),Z5696,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3742,(R Z7298 u31 31),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4028 u76 76),Z7540,(R u71 (R u65 Z126 65) 71)⟩,⟨Z932,(R Z4793 u76 76),Z932,Z932⟩,⟨Z1767,(R Z5354 u107 107),Z1767,Z1767⟩,⟨(R (R Z2927 u116 116) u118 118),(R (R Z6777 u52 52) u116 116),(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩⟩,⟨⟨(R u7 Z344 7),Z4235,(R Z7788 u31 31),(R u7 Z344 7)⟩,⟨(R u7 Z1141 7),(R (R Z4902 u76 76) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1996 7),Z5481,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3333,Z6959,Z3333,Z3333⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4393 u93 93),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1320,(R Z5022 u107 107),Z1320,Z1320⟩,⟨Z2310,Z5596,Z2310,Z2310⟩,⟨Z3563,Z7160,Z3563,Z3563⟩⟩,⟨⟨Z758,Z4644,Z758,Z758⟩,⟨Z1606,(R Z5246 u127 127),Z1606,Z1606⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z5800 u107 107),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3789,(R Z7355 u28 28),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3863,(R Z7413 u28 28),(R u1 Z18 1)⟩,⟨(R Z806 u76 76),Z4686,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1653,(R Z5291 u127 127),Z1653,Z1653⟩,⟨Z2657,(R Z5827 u127 127),Z2657,Z2657⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4070,(R Z7654 u31 31),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1010 84),(R (R Z4821 u76 76) u93 93),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1822,(R Z5396 u127 127),Z1822,Z1822⟩,⟨(R u57 Z3022 57),(R (R (R Z6846 u28 28) u52 52) u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4284,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1202,Z4945,Z1202,Z1202⟩,⟨(R u102 Z2058 102),(R Z5513 u93 93),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨Z3413,Z7022,Z3413,Z3413⟩⟩,⟨⟨Z653,Z4439,Z653,Z653⟩,⟨Z1374,Z5049,Z1374,Z1374⟩,⟨Z2415,Z5641,Z2415,Z2415⟩,⟨Z3615,(R (R Z7246 u52 52) u116 116),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3955,(R Z7458 u31 31),(R u1 Z36 1)⟩,⟨(R u65 Z854 65),(R Z4736 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1698 65),Z5315,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z5856 u127 127),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z305 7),Z4110,(R (R Z7735 u28 28) u31 31),(R u7 Z305 7)⟩,⟨(R Z1070 u93 93),(R Z4844 u76 76),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u108 Z1862 108),(R Z5419 u93 93),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u108 Z3103 108),Z6889,(R u108 Z3103 108),(R u108 Z3103 108)⟩⟩,⟨⟨(R u106 Z473 106),(R Z4315 u93 93),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R u84 Z1227 84),(R Z4966 u93 93),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u57 Z2100 57),(R (R Z5553 u93 93) u107 107),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3454,(R (R Z7066 u52 52) u116 116),Z3454,Z3454⟩⟩,⟨⟨Z686,Z4488,Z686,Z686⟩,⟨(R u84 Z1425 84),(R Z5208 u93 93),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2463,Z5681,Z2463,Z2463⟩,⟨Z3661,Z7272,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4001 u76 76),(R (R Z7488 u52 52) u116 116),(R u65 Z68 65)⟩,⟨Z897,(R Z4777 u76 76),Z897,Z897⟩,⟨(R u106 Z1746 106),(R Z5337 u93 93),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R Z2876 u127 127),(R (R Z6746 u52 52) u116 116),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 Z332 71),Z4205,(R (R (R Z7761 u28 28) u52 52) u116 116),(R u71 Z332 71)⟩,⟨Z1113,(R (R Z4882 u76 76) u127 127),Z1113,Z1113⟩,⟨(R (R (R u102 Z1971 102) u110 110) u118 118),Z5446,(R (R (R u102 Z1971 102) u110 110) u118 118),(R (R (R u102 Z1971 102) u110 110) u118 118)⟩,⟨(R u126 Z3306 126),Z6925,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z531,Z4363,Z531,Z531⟩,⟨(R u121 Z1277 121),Z4988,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2213 u44 44),(R Z5575 u93 93),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3521,(R Z7131 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u7 Z723 7),(R Z4603 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u126 Z1544 126),(R Z5230 u93 93),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u121 Z2535 121),Z5705,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3753,Z7308,Z3753,Z3753⟩⟩⟩,⟨⟨⟨Z163,(R Z4041 u76 76),(R (R Z7555 u52 52) u116 116),Z163⟩,⟨(R Z942 u20 20),(R (R Z4798 u76 76) u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1776,Z5358,Z1776,Z1776⟩,⟨(R u57 Z2941 57),Z6787,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z364 71),Z4246,Z7797,(R u71 Z364 71)⟩,⟨(R u71 Z1161 71),(R Z4923 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2012 71),(R Z5487 u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3341,Z6976,Z3341,Z3341⟩⟩,⟨⟨Z605,(R Z4397 u93 93),Z605,Z605⟩,⟨Z1328,(R Z5027 u107 107),Z1328,Z1328⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z5619 u107 107),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3569,(R (R Z7172 u52 52) u116 116),Z3569,Z3569⟩⟩,⟨⟨Z771,Z4650,Z771,Z771⟩,⟨Z1633,Z5252,Z1633,Z1633⟩,⟨Z2596,(R Z5805 u107 107),Z2596,Z2596⟩,⟨Z3826,(R (R (R Z7360 u28 28) u52 52) u116 116),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3875,(R (R Z7432 u52 52) u116 116),(R u65 Z22 65)⟩,⟨(R u1 Z814 1),Z4702,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1658,Z5296,Z1658,Z1658⟩,⟨(R Z2661 u116 116),(R Z5836 u127 127),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4087 u107 107),(R (R Z7671 u52 52) u116 116),(R Z270 u38 38)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z4826 u76 76),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R Z1840 u44 44),Z5401,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u57 Z3032 57),(R (R Z6861 u52 52) u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4288,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1210,Z4950,Z1210,Z1210⟩,⟨(R u102 Z2068 102),(R Z5518 u93 93),(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨Z3424,Z7040,Z3424,Z3424⟩⟩,⟨⟨(R u46 Z659 46),Z4447,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1378,(R Z5056 u127 127),Z1378,Z1378⟩,⟨Z2423,(R Z5646 u127 127),Z2423,Z2423⟩,⟨Z3620,(R Z7251 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3976 u76 76),Z7465,(R u1 Z40 1)⟩,⟨Z871,(R (R Z4742 u76 76) u107 107),Z871,Z871⟩,⟨(R u65 Z1704 65),Z5321,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2831,Z5866,Z2831,Z2831⟩⟩,⟨⟨(R u71 Z319 71),Z4115,(R Z7741 u28 28),(R u71 Z319 71)⟩,⟨Z1082,(R (R Z4868 u76 76) u107 107),Z1082,Z1082⟩,⟨(R u102 Z1899 102),(R Z5428 u93 93),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u126 Z3203 126),(R (R Z6899 u52 52) u116 116),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u106 Z485 106),Z4324,(R u106 Z485 106),(R u106 Z485 106)⟩,⟨(R u57 Z1242 57),(R Z4972 u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5559 u93 93),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3472,(R Z7073 u31 31),Z3472,Z3472⟩⟩,⟨⟨Z695,Z4502,Z695,Z695⟩,⟨(R u84 Z1435 84),Z5215,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u108 Z2487 108),(R Z5686 u127 127),(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3697,Z7278,Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4014 u76 76) u107 107),(R (R Z7510 u52 52) u116 116),Z87⟩,⟨(R u84 Z904 84),(R Z4782 u76 76),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u106 Z1752 106),(R Z5343 u107 107),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6756,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),Z4223,(R Z7770 u31 31),(R u7 Z336 7)⟩,⟨(R Z1124 u118 118),(R (R Z4888 u76 76) u127 127),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R (R (R u102 Z1976 102) u110 110) u118 118),Z5451,(R (R (R u102 Z1976 102) u110 110) u118 118),(R (R (R u102 Z1976 102) u110 110) u118 118)⟩,⟨Z3319,Z6934,Z3319,Z3319⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4371 u93 93),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z4994,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u108 (R u106 Z2282 106) 108),(R Z5584 u93 93),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨Z3528,(R Z7138 u31 31),Z3528,Z3528⟩⟩,⟨⟨(R u71 Z740 71),(R Z4615 u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1584,Z5235,Z1584,Z1584⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5790 u107 107),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3775,Z7314,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R Z4047 u76 76) u127 127),(R (R (R Z7595 u28 28) u52 52) u116 116),(R u84 Z179 84)⟩,⟨(R u84 Z948 84),(R Z4805 u76 76),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1787,(R Z5382 u107 107),Z1787,Z1787⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6800,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4251 u127 127),(R (R Z7810 u52 52) u116 116),(R u71 Z368 71)⟩,⟨(R u71 Z1169 71),Z4930,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2019 71),(R Z5493 u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3355,(R Z6994 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z620,(R Z4411 u93 93),Z620,Z620⟩,⟨(R Z1338 u122 122),Z5031,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R (R Z5624 u107 107) u127 127),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3575,(R Z7192 u28 28),Z3575,Z3575⟩⟩,⟨⟨Z777,Z4662,Z777,Z777⟩,⟨Z1638,(R Z5257 u127 127),Z1638,Z1638⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R Z5810 u107 107) u127 127),(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,⟨Z3830,Z7371,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3883,(R (R Z7444 u28 28) u31 31),(R u65 Z28 65)⟩,⟨(R u1 Z825 1),(R Z4707 u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u1 Z1668 1),(R Z5302 u127 127),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2665,Z5841,Z2665,Z2665⟩⟩,⟨⟨(R u102 Z288 102),Z4092,(R Z7692 u28 28),(R u102 Z288 102)⟩,⟨Z1023,(R Z4832 u76 76),Z1023,Z1023⟩,⟨Z1845,Z5406,Z1845,Z1845⟩,⟨(R u121 Z3048 121),Z6871,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z436,Z4304,Z436,Z436⟩,⟨(R u84 Z1219 84),Z4954,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u102 Z2072 102),(R Z5524 u93 93),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z3433,Z7050,Z3433,Z3433⟩⟩,⟨⟨(R u46 Z667 46),(R Z4466 u127 127),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1388,Z5196,Z1388,Z1388⟩,⟨(R Z2449 u107 107),(R Z5672 u107 107),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3642,(R Z7259 u31 31),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3986 u76 76),Z7471,(R u1 Z44 1)⟩,⟨Z883,(R Z4746 u76 76),Z883,Z883⟩,⟨Z1728,(R Z5326 u127 127),Z1728,Z1728⟩,⟨Z2842,Z6725,Z2842,Z2842⟩⟩,⟨⟨(R u71 Z324 71),Z4191,(R (R (R Z7746 u28 28) u52 52) u116 116),(R u71 Z324 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z4873 u76 76) u107 107),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u117 (R u102 Z1905 102) 117),Z5435,(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨(R (R (R Z3234 u31 31) u61 61) u64 64),(R Z6908 u31 31),(R (R (R Z3234 u31 31) u61 61) u64 64),(R (R (R Z3234 u31 31) u61 61) u64 64)⟩⟩,⟨⟨Z497,Z4341,Z497,Z497⟩,⟨(R u57 Z1250 57),(R Z4977 u93 93),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u108 (R u106 Z2166 106) 108),(R (R Z5565 u93 93) u127 127),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z3498,(R Z7086 u31 31),Z3498,Z3498⟩⟩,⟨⟨(R Z703 u110 110),(R Z4590 u107 107),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),Z5220,(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨(R u108 Z2499 108),Z5691,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3719,Z7293,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4022 u76 76),(R Z7528 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z908,(R Z4787 u76 76),Z908,Z908⟩,⟨(R u106 (R u102 Z1756 102) 106),Z5347,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨Z2914,(R (R Z6762 u52 52) u116 116),Z2914,Z2914⟩⟩,⟨⟨(R u7 Z340 7),Z4227,(R (R (R Z7780 u31 31) u52 52) u116 116),(R u7 Z340 7)⟩,⟨(R Z1128 u118 118),(R (R Z4893 u76 76) u127 127),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u7 Z1987 7),(R Z5474 u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3323,Z6940,Z3323,Z3323⟩⟩,⟨⟨Z551,(R (R Z4386 u93 93) u107 107),Z551,Z551⟩,⟨Z1315,Z4999,Z1315,Z1315⟩,⟨(R u46 Z2296 46),Z5591,(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3545,(R (R Z7150 u52 52) u116 116),Z3545,Z3545⟩⟩,⟨⟨(R u71 Z748 71),Z4624,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1602 u93 93) u127 127),Z5241,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z5795 u107 107) u127 127),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3782,Z7337,Z3782,Z3782⟩⟩⟩,⟨⟨⟨Z194,Z4060,Z7617,Z194⟩,⟨(R u84 Z997 84),(R Z4811 u76 76),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1803,(R Z5387 u107 107),Z1803,Z1803⟩,⟨(R u121 Z2961 121),(R (R Z6827 u52 52) u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z387,(R Z4260 u93 93),Z7824,Z387⟩,⟨(R u71 Z1175 71),Z4935,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2030,Z5500,Z2030,Z2030⟩,⟨Z3375,(R Z7002 u31 31),Z3375,Z3375⟩⟩,⟨⟨Z629,(R (R Z4418 u93 93) u127 127),Z629,Z629⟩,⟨Z1355,Z5037,Z1355,Z1355⟩,⟨Z2401,Z5629,Z2401,Z2401⟩,⟨Z3589,Z7209,Z3589,Z3589⟩⟩,⟨⟨Z787,Z4667,Z787,Z787⟩,⟨Z1642,(R Z5280 u107 107),Z1642,Z1642⟩,⟨(R Z2634 u52 52),Z5817,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3837,Z7385,Z3837,Z3837⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34269 ok34269)
