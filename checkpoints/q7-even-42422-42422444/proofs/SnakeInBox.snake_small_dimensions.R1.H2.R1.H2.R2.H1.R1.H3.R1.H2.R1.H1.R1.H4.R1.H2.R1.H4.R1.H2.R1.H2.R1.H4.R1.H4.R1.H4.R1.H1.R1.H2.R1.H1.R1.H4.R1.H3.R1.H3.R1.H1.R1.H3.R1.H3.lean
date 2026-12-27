import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s12076 : Store4 := (node (node (node (node (node (lf 155653) (lf 119311441748119) (lf 94569274638376) (lf 1035944469373550650)) (node (lf 15944730714125) (lf 15772475619) (lf 6715371531134182948888) (lf 1080990362460094566)) (node (lf 1417261) (lf 131957436268774) (lf 8486322014807327686684) (lf 2818785292)) (node (lf 6778626117) (lf 3342667) (lf 1080958476622889004) (lf 891803990382428198))) (node (node (lf 42334217805837) (lf 6510288981) (lf 119858847760436) (lf 8486484170782192386124)) (node (lf 15033704604) (lf 108203214782563847118798886) (lf 8855256894083166552088) (lf 720650709317664776)) (node (lf 3288703017) (lf 16510632146) (lf 8412697168098940895260) (lf 999917870841004044)) (node (lf 7047012421) (lf 3391851) (lf 8043735278220454035508) (lf 999917870841004074))) (node (node (lf 116560313417877) (lf 52232909840411) (lf 15033172026) (lf 8412724220483030745172)) (node (lf 125356406571173) (lf 7047274597) (lf 8855401009271242670104) (lf 792708304429465608)) (node (lf 1499191) (lf 210014640521278) (lf 8486313014205142695976) (lf 8191075027137100775446)) (node (lf 7047094281) (lf 3187075) (lf 918834387595395126) (lf 130849266286654))) (node (node (lf 5972959257) (lf 6510338139) (lf 125358956118106) (lf 1008926171352268890)) (node (lf 128104447402149) (lf 128108541542568) (lf 774704901707366428) (lf 7969876220142187741192)) (node (lf 335897) (lf 3277079) (lf 1008898683561574440) (lf 118753161887770)) (node (lf 16107839692) (lf 125354526933016) (lf 8412697182392592056374) (lf 16107839692)))) (node (node (node (lf 872488965) (lf 9076798002144061571222) (lf 119858042454056) (lf 119854821228602)) (node (lf 10738704532) (lf 1603338648727339044) (lf 7895981166252251250712) (lf 720650709317550088)) (node (lf 26941055082509) (lf 1657386792662138960) (lf 954848888547131420) (lf 87965091233804)) (node (lf 15302492357) (lf 3318163) (lf 8043600170231632674868) (lf 96761184387114))) (node (node (lf 9961593105864873607174) (lf 8120967257) (lf 128654940913716) (lf 1026932873280389196)) (node (lf 2886000675) (lf 131407277777095) (lf 7896161310237346398232) (lf 720650711330979848)) (node (lf 11879678120) (lf 8121147479) (lf 8486511165991677591580) (lf 81366679240724)) (node (lf 5436399625) (lf 3375473) (lf 8265123228703135580212) (lf 972874282441359408))) (node (node (lf 12215058583) (lf 1794258) (lf 116561923440716) (lf 8855464092651374805076)) (node (lf 12215189671) (lf 66528037642341) (lf 8486529178191163850776) (lf 792708305369038856)) (node (lf 12282282134) (lf 3293443) (lf 8043600163634562908200) (lf 972859988790198294)) (node (lf 58829979623499) (lf 3383707) (lf 8412670160794827784246) (lf 7674737355146901635140))) (node (node (lf 119307280507029) (lf 123160269373654) (lf 125359358771296) (lf 8634112174264247173210)) (node (lf 792726454291169416) (lf 1630363545429098570) (lf 7527082315773431414812) (lf 7969885227341442498568)) (node (lf 1414164371814629418) (lf 3260711) (lf 7896026213243641315372) (lf 1044953867785797658)) (node (lf 14698586323) (lf 92369446043676) (lf 8412724203990356328502) (lf 14698586323)))) (node (node (node (lf 319495) (lf 1777753) (lf 11275272232) (lf 8043735291414593568844)) (node (lf 4228112411) (lf 128108474179749) (lf 819738698957897752) (lf 5903624711100845686792)) (node (lf 11812577444) (lf 132507191877809) (lf 8855355975473992138780) (lf 4161093644)) (node (lf 6912925767) (lf 3424613) (lf 8633895980591412068404) (lf 108856349278250))) (node (node (lf 1220629) (lf 119311441764505) (lf 117659958689846) (lf 8634040113371674230868)) (node (lf 88253503491431971867082756) (lf 9076870068535266394278) (lf 8634031073187070640152) (lf 7969714090555602108424)) (node (lf 3959857203) (lf 974903) (lf 8634112140179386712092) (lf 720657308400746516)) (node (lf 5973352517) (lf 3482023) (lf 1080962874669400116) (lf 7674737344151785357360))) (node (node (lf 1253401) (lf 745501) (lf 13691191372) (lf 1035944470581657684)) (node (lf 3288670247) (lf 8121098345) (lf 1080947481506611224) (lf 8560081958509419560968)) (node (lf 450613) (lf 3195149) (lf 918826691014000680) (lf 7674737329858134196246)) (node (lf 1704141) (lf 983047) (lf 954863184614424630) (lf 8560226106682844512324))) (node (node (lf 119307817394313) (lf 123710025113761) (lf 131956831289446) (lf 1026943868396666976)) (node (lf 1044931881915957384) (lf 1925346) (lf 810733702887145500) (lf 7969930263337716285448)) (node (lf 516151) (lf 3522861) (lf 8043699245025388494892) (lf 7674728328156437577760)) (node (lf 119311307530437) (lf 116558702215196) (lf 1008906380142968886) (lf 119311307530437)))) (node (node (node (lf 11275534473) (lf 6510288983) (lf 11543707692) (lf 954875279242330188)) (node (lf 6375858207) (lf 61029942616135) (lf 8264961083723387158552) (lf 7305586267904576503816)) (node (lf 3288719403) (lf 1666396739890462770) (lf 8486457122796149047324) (lf 972874282441244684)) (node (lf 15436792007) (lf 3359079) (lf 8043699249423435006004) (lf 972885277557686314))) (node (node (lf 117110136348821) (lf 119311374647448) (lf 131953610063926) (lf 8412697198885266473044)) (node (lf 125906229502117) (lf 9076870067985174806694) (lf 8265105198911463276568) (lf 747672307753074696)) (node (lf 1482916) (lf 16577650871) (lf 7527082322370501181480) (lf 82467533045782)) (node (lf 5973254153) (lf 3408249) (lf 100063611666486) (lf 891820483057057854))) (node (node (lf 5972893719) (lf 696397) (lf 131955623329876) (lf 8486511197877514797142)) (node (lf 7046832169) (lf 128108608659625) (lf 8264898035527627112476) (lf 936823494652968968)) (node (lf 8120623129) (lf 3211535) (lf 8855392010868080934952) (lf 87965091233818)) (node (lf 1712209) (lf 100065759117336) (lf 8486466144289054965814) (lf 8560262136579375169606))) (node (node (lf 10404368998033204142098) (lf 7181475939) (lf 16107110512) (lf 1035953266674679908)) (node (lf 58827831877675) (lf 7584211047) (lf 7896026204447548293148) (lf 747678904554258444)) (node (lf 401441) (lf 3350935) (lf 963864886311043116) (lf 891802890870800420)) (node (lf 117112082825364) (lf 126454307012636) (lf 8855473083357955145782) (lf 117112082825364))))) (node (node (node (node (lf 286725) (lf 135804250415255) (lf 98967321215016) (lf 1080980466318344250)) (node (lf 1946378253) (lf 128658297356515) (lf 7527028270378879615000) (lf 1080992561483350122)) (node (lf 26941055131685) (lf 16108085482) (lf 8633895967397272535068) (lf 4160962572)) (node (lf 6778691653) (lf 3490133) (lf 7527091336166825705524) (lf 1071947978161602598))) (node (node (lf 9887652997286160605188) (lf 8120901717) (lf 123157382692916) (lf 8855419052257054507084)) (node (lf 15033704600) (lf 108203214755541699262988326) (lf 819738703118647320) (lf 738665108095582216)) (node (lf 7583703085) (lf 2023543) (lf 8855419025868775440412) (lf 1044953867785797644)) (node (lf 4765294601) (lf 3457387) (lf 8265096207105371308084) (lf 1044953867785797674))) (node (node (lf 1237015) (lf 14899962066) (lf 15704342586) (lf 8486511196778003169364)) (node (lf 1368103) (lf 66528037642343) (lf 963853891194765336) (lf 74770951782408)) (node (lf 4228309031) (lf 1974497) (lf 810740299956912168) (lf 7969741119849947774998)) (node (lf 7047159817) (lf 3219847) (lf 7896161326730020814902) (lf 999917870841004094))) (node (node (lf 5972893705) (lf 6510338135) (lf 126458467762266) (lf 8486529214475047567450)) (node (lf 97318121824393) (lf 131957033582760) (lf 7527046286976412385308) (lf 8560172030501967134728)) (node (lf 991273) (lf 3277083) (lf 1080956277599633448) (lf 122052099424282)) (node (lf 1728595) (lf 126454038577176) (lf 8634058111277509328950) (lf 1728595)))) (node (node (node (lf 2483134469) (lf 9076770979996205891734) (lf 125355600674856) (lf 125352379449402)) (node (lf 1310877) (lf 1603336999258325028) (lf 774702706844860440) (lf 74770951536648)) (node (lf 1351106279510458404) (lf 1657386792662138928) (lf 981870486714007580) (lf 90164114522124)) (node (lf 15302557893) (lf 3514795) (lf 8264961099116549947444) (lf 891809487940616234))) (node (node (lf 1140957193) (lf 6510288921) (lf 131953475846196) (lf 8265105231896812109908)) (node (lf 1351717) (lf 135805324288167) (lf 8265096191712208519192) (lf 7231844327605877866504)) (node (lf 16107577516) (lf 8121147447) (lf 8634085118581622439964) (lf 81368021418004)) (node (lf 7047159879) (lf 3408241) (lf 981883682867068980) (lf 1044931877553029168))) (node (node (lf 14362542231) (lf 794715) (lf 119860458373196) (lf 1026937271326900308)) (node (lf 15436415143) (lf 7584161893) (lf 8855464059666025971736) (lf 7231916385199915925512)) (node (lf 16510279846) (lf 3482023) (lf 8264961092519480180776) (lf 999881586957074454)) (node (lf 12175256455500821782594) (lf 3408255) (lf 8486457137089800208438) (lf 7969885260326791331908))) (node (node (lf 88520954929289) (lf 15034212570) (lf 15033368672) (lf 1035947769116541018)) (node (lf 1044931881915957412) (lf 1630363545429098538) (lf 7822230220953321111580) (lf 8191246156226359771144)) (node (lf 1414164371814629402) (lf 3195179) (lf 954857684640153644) (lf 7969786161343779700768)) (node (lf 14698602707) (lf 98966515908636) (lf 8486511180285328752694) (lf 14698602707)))) (node (node (node (lf 581639) (lf 5973401685) (lf 98967589650476) (lf 8265096220299510841420)) (node (lf 6375596059) (lf 127558718603460) (lf 7822239225953552613400) (lf 5903633718300100444168)) (node (lf 1441965) (lf 16175145169) (lf 918820093944234012) (lf 108856349114380)) (node (lf 1753287) (lf 3457381) (lf 8855256909476329340980) (lf 4966563882))) (node (node (lf 99516339658901) (lf 123709622509721) (lf 119858981978166) (lf 8855401042256591503444)) (node (lf 99517413531813) (lf 8781695141208057757862) (lf 8855392002071987912728) (lf 8191075019440519381000)) (node (lf 3959873587) (lf 7986798679) (lf 8855473069064303984668) (lf 891794094777778196)) (node (lf 7047094341) (lf 3391859) (lf 954863182198292534) (lf 8191327243009885143088))) (node (node (lf 1677910037) (lf 794709) (lf 123159530176596) (lf 8855491114249139077204)) (node (lf 2751782921) (lf 7584161833) (lf 6641584557038233780252) (lf 882780298319216648)) (node (lf 450601) (lf 3244301) (lf 7896161319033439420456) (lf 8191327228716233981974)) (node (lf 1679556) (lf 85772107743256) (lf 8043744286519220420662) (lf 8560262135479863541828))) (node (node (lf 972865490711117960) (lf 15101206689) (lf 15436021862) (lf 1035951067651424352)) (node (lf 1044931881915941000) (lf 1957999) (lf 819740897981153308) (lf 8560226073697495678984)) (node (lf 4228341815) (lf 3391803) (lf 7896161321232462676012) (lf 7674737335355692335136)) (node (lf 119311307415701) (lf 119857237147676) (lf 8486529194683838267446) (lf 119311307415701)))) (node (node (node (lf 1245321) (lf 8120901719) (lf 112162266251316) (lf 963882478497087564)) (node (lf 1318945) (lf 61029942616103) (lf 8412535036313332006936) (lf 7674521149379438624776)) (node (lf 4228259887) (lf 2023651) (lf 8634031075386093895708) (lf 118753161887756)) (node (lf 15436792007) (lf 3424615) (lf 8265060178308352278580) (lf 936857579513495594))) (node (node (lf 98966516727957) (lf 123159866687640) (lf 12214796342) (lf 8486484175180238897236)) (node (lf 98967590600869) (lf 1908841) (lf 8412679151501408124952) (lf 6494001586253917896712)) (node (lf 1482900) (lf 8121032793) (lf 7822230227550390878248) (lf 999881586956779542)) (node (lf 7046995977) (lf 3449251) (lf 7822338321638029361206) (lf 936856480001851454))) (node (node (lf 2214797333) (lf 696349) (lf 14228062292) (lf 1008923972329013334)) (node (lf 7046766601) (lf 132506789404841) (lf 8855193845887406506012) (lf 972852292208803848)) (node (lf 434217) (lf 3260687) (lf 954855488033030184) (lf 4161093658)) (node (lf 7584096337) (lf 117657945423896) (lf 8634040096878999814198) (lf 1044953867785797706))) (node (node (lf 1286173) (lf 7181492323) (lf 6198808653873847435288) (lf 1053967665184194660)) (node (lf 58827831894059) (lf 7449960551) (lf 8043600157037493141532) (lf 81366679191564)) (node (lf 5033746499) (lf 3547567) (lf 981879284820557868) (lf 972867685371428900)) (node (lf 118761551593620) (lf 128653330300956) (lf 1080963974181027894) (lf 118761551593620))))) (node (node (node (node (lf 286739) (lf 118211661586583) (lf 11274764328) (lf 116556286296122)) (node (lf 18143888187405) (lf 1876069) (lf 756688308335345688) (lf 666607512983797768)) (node (lf 26941055131661) (lf 16108085478) (lf 8855256896282189807644) (lf 747685501624123404)) (node (lf 125908377247941) (lf 3359063) (lf 7822239241346715402292) (lf 8560081975002093977638))) (node (node (lf 9887797121270329483268) (lf 5973385241) (lf 125356405981236) (lf 981896877006602316)) (node (lf 123156108116120) (lf 108203214782563847118569510) (lf 954846689523875864) (lf 74770951651336)) (node (lf 7583703081) (lf 991351) (lf 981870488727535644) (lf 5903633724897170210836)) (node (lf 5973352519) (lf 3539307) (lf 954862085102796852) (lf 891809487940730928))) (node (node (lf 84022336846697872777953286) (lf 14899962066) (lf 16107044922) (lf 8634085149367948017748)) (node (lf 88858040197222780681601030) (lf 7584161895) (lf 8265123213309972791320) (lf 891787497708011528)) (node (lf 4228309015) (lf 1966304) (lf 7822239234749645635624) (lf 891795194289405974)) (node (lf 12101532535098593296452) (lf 3416479) (lf 8043735279319965663286) (lf 1044953867785797694))) (node (node (lf 88520954929301) (lf 6376087639) (lf 131956025983066) (lf 8634103167064992415834)) (node (lf 97318121808009) (lf 131957033566376) (lf 8043555121041219354652) (lf 891787497976676360)) (node (lf 991257) (lf 3293467) (lf 819749694074175532) (lf 130849266188314)) (node (lf 5839167571) (lf 131951596797976) (lf 8855419040162426601526) (lf 5839167571)))) (node (node (node (lf 73735) (lf 9076798002144061472918) (lf 128654135607336) (lf 126451891093562)) (node (lf 1286292) (lf 1603338648727093284) (lf 6715425574329711493144) (lf 5534689829625983565832)) (node (lf 1351106279510458380) (lf 16175194321) (lf 1035913683047759900) (lf 972867685371379724)) (node (lf 125358554316997) (lf 3375461) (lf 8412535051706494795828) (lf 972874282441244714))) (node (node (lf 3288473613) (lf 8120901657) (lf 12080578612) (lf 8412679184486756958292)) (node (lf 55528894308389) (lf 131407143297191) (lf 8412670144302153367576) (lf 7305631303900850290696)) (node (lf 16107577512) (lf 974951) (lf 1008892086491807772) (lf 6125039689778361270292)) (node (lf 5973270537) (lf 3441009) (lf 1008905280631341108) (lf 7305793455477668479024))) (node (node (lf 117659959230615) (lf 745557) (lf 123158993305676) (lf 8634112170965712289876)) (node (lf 15436529831) (lf 8121032805) (lf 1026904285978066968) (lf 7305703361494888349704)) (node (lf 16510279830) (lf 3178761) (lf 819747499211669544) (lf 7305793441184017317910)) (node (lf 1679437) (lf 3441023) (lf 8634031089679745056822) (lf 8560181070686570725444))) (node (node (lf 88520954912905) (lf 15034212566) (lf 131956697071716) (lf 1053962167626055770)) (node (lf 8560081976655523119240) (lf 15973834978) (lf 8043591149838238384156) (lf 8560181037701221892104)) (node (lf 4228341815) (lf 3309867) (lf 1026915279751823404) (lf 972865486348337184)) (node (lf 119861130461395) (lf 100066027552796) (lf 8634085132875273601078) (lf 119861130461395)))) (node (node (node (lf 1122313) (lf 66526426882133) (lf 100067101294636) (lf 8412670172889455689804)) (node (lf 4228112407) (lf 127558718603428) (lf 7896026202248525037592) (lf 675614715057192968)) (node (lf 1417380) (lf 132506789224625) (lf 7896161312436369653788) (lf 118753161723916)) (node (lf 1884359) (lf 3506533) (lf 819754096281436212) (lf 127550328651818))) (node (node (lf 117108525703317) (lf 123709622493337) (lf 123157516910646) (lf 963886876543598676)) (node (lf 125905692598437) (lf 9076843046387410583718) (lf 954846691940007960) (lf 738665108498317320)) (node (lf 1482805) (lf 16577781975) (lf 774711502937882664) (lf 972858889278570516)) (node (lf 5436383241) (lf 3252619) (lf 1053942375476838454) (lf 8560262124484747264048))) (node (node (lf 2214797335) (lf 794701) (lf 125358553464916) (lf 1053958869091172436)) (node (lf 7046766631) (lf 8121032745) (lf 6715371533333206204444) (lf 891787497708175368)) (node (lf 450585) (lf 3260685) (lf 8265096200508301541416) (lf 747685501624123418)) (node (lf 13960323268) (lf 94568200896536) (lf 8265105215404137693238) (lf 7969930297422576746566))) (node (node (lf 50031738724379) (lf 1859683) (lf 131957099724906) (lf 1080987063925211232)) (node (lf 32438747504683) (lf 62129856929895) (lf 7527091322972686172188) (lf 8191327221019652587528)) (node (lf 516145) (lf 3473723) (lf 8486457131592242069548) (lf 8560262115688654241824)) (node (lf 118761551708356) (lf 123155772080156) (lf 8634103147273783115830) (lf 118761551708356)))) (node (node (node (lf 1376393) (lf 5973401625) (lf 116560312827956) (lf 8265123241897275113548)) (node (lf 123705863938201) (lf 57731273252903) (lf 8486322012608304431128) (lf 7969669054559328321544)) (node (lf 3154468903) (lf 2023635) (lf 8855392004271011168284) (lf 127550328651788)) (node (lf 5436399685) (lf 3457383) (lf 918833288083767348) (lf 972886377069330474))) (node (node (lf 116558702772373) (lf 1794139) (lf 13690830906) (lf 8855419056655101018196)) (node (lf 125355869667493) (lf 62129454243941) (lf 8486466127796380549144) (lf 747672309095251976)) (node (lf 12148048020) (lf 1693419988264484952) (lf 7896017203845363302440) (lf 720658407912374294)) (node (lf 7047159889) (lf 3473785) (lf 8043699250522946633782) (lf 936857579513495614))) (node (node (lf 1677893641) (lf 630813) (lf 14362280022) (lf 1035945570093285462)) (node (lf 97318121824421) (lf 132506789388457) (lf 756690507358601244) (lf 7305793433487435923464)) (node (lf 434201) (lf 3326223) (lf 963862687287787560) (lf 108856349114394)) (node (lf 132506252353741) (lf 119856968712216) (lf 8855401025763917086774) (lf 8560262142076933308496))) (node (node (lf 18143888236565) (lf 15504023779) (lf 6715317487938654404632) (lf 1080989262948466788)) (node (lf 58827831861283) (lf 132507192090855) (lf 8264961085922410414108) (lf 81368021368844)) (node (lf 1613893) (lf 3457353) (lf 1026915281094344748) (lf 792723698531827748)) (node (lf 103367511432038939215151126) (lf 131951865233436) (lf 981901273039798330) (lf 103367511432038939215151126))))) (node (node (node (node (lf 9518817198302440767492) (lf 8191327264458147414166) (lf 117659019165736) (lf 1026940568519524410)) (node (lf 10738704532) (lf 1603338648727339076) (lf 7822194189957278826520) (lf 74768535617544)) (node (lf 24741897609229) (lf 16040935654) (lf 819740902141902876) (lf 87963749056524)) (node (lf 14228750533) (lf 3424599) (lf 7896026217641687826484) (lf 972868784883220518))) (node (node (lf 9887797121271134814221) (lf 66526426865689) (lf 126455917625396) (lf 1008918474770874444)) (node (lf 2885984291) (lf 128108608643239) (lf 963853888912834584) (lf 891787497707880456)) (node (lf 132503030833321) (lf 8121147495) (lf 8412724189696705167388) (lf 747678904554307604)) (node (lf 7047094343) (lf 3285391) (lf 8486466143189543338036) (lf 96761989808176))) (node (node (lf 118209782161559) (lf 1818843) (lf 983098) (lf 1008922872817385556)) (node (lf 127005875314855) (lf 8121032807) (lf 1008889887468552216) (lf 1071931485487185928)) (node (lf 3691307031) (lf 3195139) (lf 7896026211044618059816) (lf 792716001950433302)) (node (lf 12101532535098593280008) (lf 3359103) (lf 8265096208204882935862) (lf 1071984262045827134))) (node (node (lf 84122774184073) (lf 123710025195735) (lf 14630715482) (lf 1026940569861783642)) (node (lf 128104447385737) (lf 61030076604459) (lf 6715425576528734748700) (lf 7674737322161552801800)) (node (lf 34638576050203) (lf 3309861) (lf 7822239236948668891180) (lf 999917870841004058)) (node (lf 14430150867) (lf 10201530392) (lf 981884782378696758) (lf 14430150867)))) (node (node (node (lf 188423) (lf 9076798001593970114710) (lf 131952670539816) (lf 131949449314362)) (node (lf 2080595991) (lf 125909316706469) (lf 810731503863889944) (lf 666607513386516488)) (node (lf 11812577444) (lf 16175194289) (lf 8486421093999130017820) (lf 96760244813836)) (node (lf 125358554316997) (lf 3391845) (lf 8486322028001467220020) (lf 1071953475719790634))) (node (node (lf 1812127763) (lf 123709622509781) (lf 12214288438) (lf 8486466160781729382484)) (node (lf 55528894341157) (lf 9076870068535266394310) (lf 8486457120597125791768) (lf 7674566185375712411656)) (node (lf 131953275011240) (lf 974935) (lf 8855464061865049227292) (lf 720657307058569236)) (node (lf 7047012361) (lf 3457393) (lf 1053941276905127988) (lf 7674728336952530599984))) (node (node (lf 14362787991) (lf 745549) (lf 131955086458956) (lf 8855473099850629562452)) (node (lf 1384489) (lf 7047258153) (lf 1035911485232824344) (lf 7674638242969750470664)) (node (lf 135252212498582) (lf 3227913) (lf 954855485616898088) (lf 7674728322658879438870)) (node (lf 5167996941) (lf 3473791) (lf 8855392018564662329398) (lf 7969930296323065118788))) (node (node (lf 119307817394325) (lf 123710025179297) (lf 15301804132) (lf 1080983765390327898)) (node (lf 1044928033423917192) (lf 1949931) (lf 8264952078723155656732) (lf 8781541966586139164680)) (node (lf 516155) (lf 3375405) (lf 94566053527596) (lf 7305793446681575456800)) (node (lf 12544182333624451366932) (lf 112160655638556) (lf 8855446061760190873654) (lf 12544182333624451366932)))) (node (node (node (lf 79790579942186610048679940) (lf 48934106603545) (lf 131952938975276) (lf 8486457149184428113996)) (node (lf 6375596055) (lf 127558718357668) (lf 8043600154838469885976) (lf 7231799291609604079624)) (node (lf 11812577444) (lf 16174948529) (lf 8412670146501176623132) (lf 96761184387084)) (node (lf 15436792007) (lf 3539301) (lf 7822338320538517733428) (lf 130849266188330))) (node (node (lf 117110136316053) (lf 123159866687700) (lf 128655075131446) (lf 8265123246295321624660)) (node (lf 125906229469349) (lf 9076870068535266164902) (lf 8043744270026546003992) (lf 738665109840494600)) (node (lf 3557072917) (lf 16577781943) (lf 6715425583125804515368) (lf 8560262109091584475156)) (node (lf 7047159877) (lf 3375481) (lf 1080963973643714614) (lf 8781695110963702595632))) (node (node (lf 1677910025) (lf 794653) (lf 126458065109076) (lf 1080980466855444564)) (node (lf 3288670217) (lf 132506789404901) (lf 7822176177757792567324) (lf 74771757252616)) (node (lf 991287) (lf 3293453) (lf 8486457129393218813992) (lf 87963749056538)) (node (lf 5302214727) (lf 98966247473176) (lf 8412679167994082541622) (lf 8560226107782356140102))) (node (node (lf 10404224882845128286226) (lf 6913040483) (lf 15704457322) (lf 8855473108646722584676)) (node (lf 32438613270563) (lf 7584211051) (lf 7822239228152575868956) (lf 8560262102494514708488)) (node (lf 516129) (lf 3522875) (lf 954857687056285740) (lf 90164114571300)) (node (lf 118761551708308) (lf 125354795368476) (lf 8855464076158700388406) (lf 118761551708308)))) (node (node (node (lf 42333143932933) (lf 66526426882073) (lf 117659824472116) (lf 8412697194487219961932)) (node (lf 10805805208) (lf 108203214782563847118798918) (lf 8633895965198249279512) (lf 8191029983444245594120)) (node (lf 1450033) (lf 1859795) (lf 954848890963263516) (lf 130849266188300)) (node (lf 5973270597) (lf 3359083) (lf 7896161325630509187124) (lf 1071965570347876394))) (node (node (lf 116560313385109) (lf 6107521051) (lf 14630469690) (lf 981901275053113428)) (node (lf 125356406538405) (lf 66527500755045) (lf 8634040080386325397528) (lf 8560036922513145774088)) (node (lf 12148048020) (lf 210014640652350) (lf 8264952085320225423400) (lf 7969714098252183502870)) (node (lf 5973352457) (lf 3506553) (lf 8265060179407863906358) (lf 127550328750142))) (node (node (lf 2214797321) (lf 1826911) (lf 123159932829786) (lf 1080981566367072342)) (node (lf 92919941079177) (lf 131957033582820) (lf 6715389547731715719196) (lf 7674728314962298044424)) (node (lf 991285) (lf 3162391) (lf 981877085797302312) (lf 96761184387098)) (node (lf 15034097868) (lf 123155503644696) (lf 963870383869182006) (lf 8781695132953935151192))) (node (node (lf 18143888236557) (lf 15772459235) (lf 6641584554839210524696) (lf 1053968764695822438)) (node (lf 10994520702001000833058) (lf 131957436268774) (lf 8412535038512355262492) (lf 91262015455244)) (node (lf 5704884293) (lf 3490121) (lf 1035922480349102124) (lf 7969786163542802956324)) (node (lf 103367511405016791359471638) (lf 10469965852) (lf 1026937269984591930) (lf 103367511405016791359471638))))))
set_option maxRecDepth 524288 in
private def p12076 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x20560af815102ba128a409c15b0a9920460af87608cc3064c15a45a98b52093c12586268b53198412a86248b37166c12785a88a7b058c29e480f8fce0cf2346c0350d1906ae0de81b703561f2214bc2dd052d1fee19a83208a5b1fec28982550a591fee12e82570c4d13be3fd859b04ba13ba3fdc25504ae13a231dc63b049e185a1d0c2fb0ff60e8406b4117824e045a30fc24d04b2187a35fc0c70d7d1876126825904a61872406c25309f9202e0af85069013095c323480784ae168a402c25309dd200e19b814e9003094c29647ff859a0eb23fec047018e0ce40a747fb84f60bec17447f98a3e097430c47f382be165a3b7c5850ede16922c2c15f0b091d660af87588ec305442f843138626057c3b0429382be0a4a3f7c1270e0117060a885c08aa3056c2a8478584fa0b5c14a477d85f6035a3b8c15102be17423b7c1510ba11d860ad85608eb30544283475782a2179a2a1c54302a616522c8c15f0b211c9600d80f08a77058c29d466385f6198a19fc33102e20cfa2c2c1570b091bee0ab85888d7f0cdc0a5469b85a20cf2161c2f905861f922c7c1570b1d162e0ab858a8b630b24185453f8ca60be432644d385ee0bec32743138a7e058c2d6429382c6134a0eac2930626075214fc191053d16be0b7860a879f0bdc3f2438187020f3c19f458d82ae16322c9c2f901ad16462d781570b2112362c981570b61046e24781570919000608d800085430af415044398df610e21cdc23107350f060ec869a86b306bc1ac43bf877e0f02357c1650ead1ab615e83c6804b00ac0124435886a1d82350c2cb058a0b4433c469b83521a3a349c33704fa0aba150c277078e0be41504691805e023c1a3468f8d1e06d40dd87d68d1f1f240e087cc8d1b0a4c18f81f88d131aac357819d0d591a1e0ce869a86b3069c1ac4685835606dc36e43c187821f2c0e187cc878306e40dd87d8877f068c0d781ad0fa50e6e19c86be86ff1bb40cf86e286cb1dbc0d4877086b3068436f42b784fa0a520e3c1c706fe0efa143c277050d0ace15b831b05650d5e0b787f286ab0d54348868500fe1a3a1aac3550d1202043504355810a01f43434119815e0a3203bc2b507360ada02ec0590d25014e02a868c80471a4c0298690800b017c02e80570e49000e13e82b48003059c082800300ee0004002811880070d941b1835906aa0f040018022823304641ab475782c205742a144a182ca128239ac32706791cc60f3872f86720c821d6c183070b09e414341f7846a07da1bdc37b075907f61c281fc8e570994131845e8e53097c123471b84fe1c22385c32506791c260c581d28e070974128844a8e0302d408746fd845e02e237dc10702061c5a21cc70b020a1df20eec1dd03a110de13c8288886703e41f6c43307da01fc040872e87db10cc37d807d0e0d07a60f48248802f002400b404f87da1cac02783ff04a20d84233437587020dd2219c7010eae0214394442f886610ba21ac73501021c6a219c6fd0e620204384442f8e061d621f6c04f06c21e141f6815708650fb6395842f02ae0fb421a807506860e4421c82ef02de10dc17b87648f0b1cac0ab825707d91d8e04e808a8e9710ec3a1c15108591cae045804901191c0e39580850e051bf603e807f0df910be2178446887f098421f442f82ae10ba368c0dd01951afe02381e7032a082a06bc32d067d034606886d101a61e12068c0d901a2035c35f43a7874e0eda39dc22f03ce1fba145c27905151ce6185834b07790d5e082802306ae03fa156c2ad019913ce19b8320879303e417b8796828b05143a143c784ee0a221e2c2f9067d0a8615080a9071909160f5824487870bdc19f43bb83d207d21d9c0ab027107de0f481f6876307a40fc43a38672083a1cfc31f030e0a4a05cc1e703ed026619c80470299025e05c8138812b02cc09c4093812a023c0494095812a1ce404b8762812b025404880990e75024e04980910e950e7614082ec87370a04181439983d6099c121439383ce07d21c8c30506060d7e14082f0802304c40b4400f80220d7c007434d802e0d34007438b80960ce40a54017801a005a1c4c3bb07350e1e1dd838686f70eec1c8437786f60dda1b8c37b06e10e0e1c5838286ff0e2c1bf438187620e8a1bec3b107390de61d8837c86cf0ec41c9434987920e7a054c3c9073101161c48366800f0d240034011802202a2007c02f001e0112024c065009109fe13f82f086db09ac136836183d609221adc379070100a61ad802884df05c4279411d84de082a054c11d01510096004802486bb0d740144319878a0ecc18c4347800e00a41b0834686b30e241b6435386b200a21a7c34f06a50f060b380fe876b0f2c1b9c3c506e50d5e1b6838906ad0ebe063814a86830cbc1318340874f0f241e387f2869f0ed41a7435187860d421b5c7e307190da61e1836a86c70e9c1b14045811e01121b0c3c306b10d7e1b083a706d10d361af83c106990e861e580c5878a0e82054c0a901890d2e1a583ae8fcb0c9419f87e506791fde05b81388feb011c0a747f3864a0d023f8c03302751fbe01c81f68fdb079c118803503ed1fae01b813a870b0f241c247e986860b92036c06d00350836035809e840f083418e82068fcf0ee41c7c3c5071d1f961db87e387920f1a3f0c13302da05a22eac21b045217520e2c1910389) (ReplayFast.packedGroup 6 0xcc40b8847704f20acc1798447067e04cc1e58373018a0c6402d82e9047e078c124846680db10440a9843a808b001c15d846f003a011423c82bd08e60cdc0638076808b11bc022808500150116003801d08ee111c0b78045012a106407c806d018e11cc18382fb0f2d01b60a485a307160ffc1068067085d01162238045018203940894045822e106405780f90eed004e0ad842c80170b04239400784c6026c009806d085a111c056843b009e05cc34a868b0dae1a94361802f028e05ec35e80c9019e02cc35b800b014e041c0038045016102ce361868b01ba02cc3648105083102b62378337075e0b3a036c46f026a01b419b83af088e104405f80ad0d6e1a8c0b386b4859f0b3c2084369882e11d407c8444831b059c36a409b84c60d7c23b86c50dca0b9c377846f01360e440ee8451031a060436e426388e60916160846e831b11440c681c903d2119a04dc46b06da1a9c375809b04c6119c122845c86cf0b3419482c9901e0e1215fc2cd057d01d61648325067a1ce403a83bc86bb200428f435b84ae094c28b434f869e09441268508869f142c12d85fc804b0d3c012435385720b7a1a8c15f083d0cb611384ba83eb12dc1e14075823e01d20c2c18503e90a7e162829e84170ce4023820a857f1ffc111880e810b0bf41ce407d810a01f437f42178cba133c10b865084830c740a5416b8df21c9c03f872c815f11bc20c80af0859018602a805f00c21a7204dc6eb04821b9202dc13302d5014e02d809b000a014a07fc27d01fd0a8e15f82a2862f055c0af8582827f00dc09f42b18986122a150c2c90306088c14687e70d350a2617c86ad06f616c2132c2810561072e061814a81ff0b6414a40938b260dac356407584f20d9c0498288804f05ec0eb8013011e0d741a9835b06d20d440e580ff00ea009a076c0c101d9081e0158009069904c6098816a83ab068c3e84111878e1f9c39a40938156044203dc32d054101be0b2849e807f07543fb8343073e14e401f4065877e1b8429e86f6807f019401f857880cb0e7c0ea82dd00ca06143464065873e075416e806503a101b60a8843a80cb09b4135807b00de0234045831700ca01b407880930c22086413280c7040d184613586110e5616140638207083e057c22e45858b0a1aee23586af84a6116a1cfc343073d166e13e85a8873f0e7c0f4859a8cb70f9c0ae842c87af05940af83d68b530cdc06386608b3716a40af859a82ef05dc3d481790ed90e7e1a1839e8c231c843d087b30ece1f0c000c02d000116162c282530b1720442c5439f83aa0b741cf82490c21191e114822d07bd16e618d814c843b117410e83e68b4b0c942d2449182de12422a8c337056908862dc82208a7306140e944c7806a0232242c08d006a2062189c31b029507e618b81d083ab131c40e84c7062606140ea81f9006a11fe23f848483ab061418f81d486270d0c29c831304aa154229cc53906860c4a23fc15f08fd14e60b1815f04aa14e2263c4c70c4f0d0c2cec7f11031131e1a184c68aa315442ce410b81f2042a1d0c1c9074110e621c864704aa186221cc25304b2189a084c4390f121c4408487768207040c3c68719020e1dfa081c65b0206042438a465b8e1a04143bd456582e205bc2b2426d86c209b4123463183d61cba2dcc22910291696197882e8ac3054c2ad82530ac1168e3f8838b871605222a6c6cf0f5e068c3d8453d83421ba205dc0bb0f090d261a482ea8a7708a440b44c78626131c12985a4898f094c101c15f0a7508061018201064113160af853c8457206c263822b0c8d081e0238195040d12e610d8494891f00cc09f42658b46057c0a88221844217420bbc17502ee1daa130c261098a099425c415589020552242c48f0d5e196a23fc6af02c611fa0aac54d02a60554242454d894605842a6448182ca055c0b184808b4b156c0ad85a481ab05c40b785b881a3034406d80d901aa1aea037c08d007e022c037808c8af3028c043454382de164a29bc5371026150a29bc15f0a6d15ce10f84b2890f088c11684868963088c11684b08953086c111822d0951130e2618215044e1222261c573043e121a25ac223043618c2112c4b5044a130a25ac635043a12d2261c2130985122e2bb8579042e122a34bc74f0d2e06a43a6411b82ca046a417c32d0cb9123e357848e85d309e4174482d85821a02415c1750e7117960ab85e490530594258482782461ce617b87390e1520960ab85ce853f0bd414f4823904609341278618904718fc12c86248b1b057c2c641fd83fa0eda2a4c1570a911fd60ab85448ec30ce43fa45ad8ec216b237dc15f0df517062e0859c8eaf1d5c2d54821867a1f9c21b463782ca124a30ec2f7070112de1b58436827b02ac09e426184c2098c25b4381870209e4175461385820f1a2f7c1570bdd0ea6091830a815302a41d446118c3a184c12a824b0c21184e309824f0c6d13ce13e84f290370894263453782ae058c29b45f186560c9c2e54221844217c22d1c5a30b5a08842d245a38452088c2d148158446171a409c1511025131e26382210969196e0ad84848237205408d43a7874e1c2a10cc65b044208a410c465b9036088c32d481b8c56086c323465b8426196a10cc2190c69166e40d859a903f0c0c157481d807204ea40dc2550496166240cc0a30115205e116821b0971)) (q (ReplayFast.packedGroup 6 0x4740dc81b10dcd04763e481bf0db9018603087ca817300dc05c411783fa0cf208ac1970fb1018603087d4821f12340a8815f0bf50436086868105f61a0a086c2f705f219fa084c17d06cd041e0b7834081ff0bac1ba816881fb162c2d640fb8d4203ec16682c70ced03ee350867d050a1a8441640ed81da0b3440740f78cc6199207ac0f50e82015c35940f580be015434f40f3863a0532078c1910549018606d81b50dd10176030805c81df079c0c240b9846202e2076c2cd051903ae1ae825b1011002e17a827b001502d605a80fe81cb05c424840e3823a083a06dc0db0dc206a43e740db833a068c37840d98456088c11682290955033601e813a8193059426440bf82de153a02ec05d0d62015c39f405d80c6017203cc2770545001e003811480a70bf4132402384a6095c26b4005800a014c011404183520674371402983661f52010c25b04ba185a001c0210052000c0b184048053008405f8003005201040b1828500f203e40b78793047e1d6a05fc0030052008405f8401012e029e0af8402804300a43fb8029000601040108539014d02ce0af84268163079c3fd4021804200a4020803f011902be0af841a814f093404dc15f0839023611e8083049e0fba014c003059a000c014808782be1092014c02900821fc412883f6804302c404d802108b209340204021800602cc29c8020808302340f48087011a07a400180a7011a07a405f8409008202dc05740bf85aa000a046c041011a00a4038c7f1011d008604b812b04fe00a400182bb0fe2026c22783fd06d2105c010870f0676058c0bc8715081e1c1c05b807101e502360438249063e0bc40644067816e03fa020c067011a02fc04580408193092418f831d06c2000c15d819306060abc16382d108e103160af8412817f02fc00140af83d2000c3c280ae811b00a400180c5013a09b404640c580ce000c02080bf83d202360af842080cf019c0468343000602ce04d815f0855023604680a08163000c16682d108d9029e1668460810f029c0014067810e019c21040af858e118a043c087000602bc0af83ea815f000c0af81e9015b096c20e40a785a2119202dc08707d2100421980788053016c014409b85a2000a02dc05b010b026c041808b07e6093c1258084813707a40068087011f023c12d825d04ae11240ee8452811f0fc412c8253010b0fbc0ee83f48107095c128870303ba117a03cc40d04fe102a03bc3e3044e115a035c06b089a092c225406b849e095422f4007800e02fa033c15f0005016e05183430053000c0b282d107c9007e0b283d8802b0d84009c04b029900360f4808b0079001e09380c08007001c001846b03d200261258466800f1aec001c34300060d7c223847708f20c0c17b816f0f821c7c3b2823f0106073c23383ff08a2091c045827103a1000e0ca800300261fdc13180030026001c00a82bb088e007c21d8009012a10640b6839d08ee03e40d7879080130aec00380150026000c00f8095009e10ec223800d083205b401484790256048c3af87890f4a1c5c3d3874701ee03d40eb817b00560024348402985e6021423b80f90fc20ed419f401f888e031c04a82b30aa203c4077841905e609d4140811f015611dc005c10b01f20d241b740038e96001c00980150576016c00181270e0211bc00580c701e1000e3a580070026005415d801f066e031c00180c101dd007e003841900b611cc122827f0052019c23b844701f2007c18881af03821e6a033c473083209fc23b8029023e1b440368007002610b43a58141019e019c0158009038606bc3bc879d0eba196c0ae8137069a1ccc034874480cf09ec086871306de0a641a44029800e11cc13f847704f610b422380f900520bcc17583a506ee00440ba81af0f15016e3a580070026005415d847900b61064095812300ce11cc15e846f04fe11dc18082f500da1e3a033c337018e000c076405b802611e403382bb016a0adc02d4067859611ba017c2bb035e1a3a013c12d0225004e00380db0821001e003827f004e004c065847708e6111c0168097083203e4183801f803e0a6c14c87808027001c0098701083209fc23b802708e6111c07c83070053111c17d816f0f2d007e3cf829d0f05004e0098027003e001c13f82bb08ee11cc02d8127083200a414a831b0272111c07c807701c6053c32d806b00ce00ba03bc6c505320c1c3634029800e004c013805b024e1064239827f08ee0374072802900db03e4223405b88e60b1423c4013800e10440948097002501160408704805f0fb404383fe804f007c00382bb04fa15440638027025a001c00f82bb0d2609f42a8830f004f009c063811304fe11dc2088447083203e406c86c0805b004c2084027818e007200fc007003e009c01680970e9500b609581290f0a02dc3a540298d8a0a7435c4027800e01b400e87f70e95007e003827f008a0f4421d8477009e111c02d816d0d4a1b0c34586d70d921a5407d80f901fa00b40eb817b011e00bc0138029068e07241b1801f00f101b621d8473019a111c02d816d053a1af202dc6c5031a1a9a022c43b008a054c208404584fe11dc21d87010832011406680df0f0a11e4091844702da03e43c4404588760aec07580b70e85001e003804508de0aec160847300da0b2c23c8085087605c402d80e301be043c084841880b7) (q (ReplayFast.packedGroup 6 0x161205cc15700de09e405c8281044102e613c815700de000c05c827105aa123c0558821064e04f412985eb02c6019c2a5413d82c6099a05cc27902ae01bc00180b9006e05ec3f8827b027a2082140c0b90ba909e60ab806f0b0a03f42c682570496020437d87ed006a09d407f83b084db02542a2425582ae01ac12a426782ae151403385f082f70ca40bd8067053104ce099825304b614aa113c2bf0edd001e003811280d707a4035420f8446086c2cf41eb843618ca0edc515032214620ebc4e9049e13b20c3c0b7052e07740c3411b871e0ecc21b40ef813a00d4044406f80de055c0b280ef0446124a077c15702ca03bc0ed847d056e09441cc849681df055c0b284b900dd03b61a1827080df12040ab806f02ae03b4001822704da099c13c820f0236019c0f583bd01de0d2c15d829f0c6e075c12d8504841f055c08d806704da089c076800303d60ee41c7829d041e05f41c281e905d109e61a1826c81df08bc07781e9043d09b611382b683d71cd40f5422782ae000c08d8067044e099c38583b70fc609b2137c565079d09b613785b70bf205bc3be42278686055c0ed863702ca094c24c41eb82ca12720edc81d0235073e0ed81ce81db09b407680030472055c08d806705320cf41de837d069607ac133822704f20a3c0b281090939089e00182dd032e1f6401f82270b8606442e54267812a046a0f5c0030236019c14c833d077a0df41dc838f02ae03b40f586370ffe099a0f5c29903d60afc31b42798bba17640eb8568844f096c129834309f9087e14084f5049e13ea076c11b103a03b414c8003067a0ef41be815702ca125424f849d02120a3c1a182b6842f141427c81090a0107ae2fb85f30bea04242eb417384360d9a0b5c21f042d042619981ea81db019c08d408384a21662033c09500ce1afc0768343010604243f8829a810703b40f4881d01060fcc12583f4821304241a180ec8213042440c829a8213207415b40ed8d7e03b207fc21b021103b613c80ff000605cc0b587eb044e0cf41dc838f02721fc405580ed0419089e113882482e709e407f80b902e6209412683990bc905ce05c8172844f085411342798d7e09e2076c00301d909e607f828e841b192412d852e82e717bc129882481db03b421b81830ca5041e111822d096503fe35f820d020e03fa099c64504ae146a083c325000604cc137810702e6055c1504173806e08d440e844302de10d41fd410780060c9419e83b70fc6055c2da85ed020e176a099c21b05d503fe10682fb043608b42538495091212ec25f813302e603e417b827901fd0bee001826f04db055c037420d80060d1413682b3041a0c940ab826f05430b042e685f5091e02ac150426f879e1ce40918564841b0acc111832502ae09bc2d985670b9a05bc106426d868a0bec17e80030e160ee41c7815704da01bc3ff863685fb088c116848704ca12c424984a501f20cac0b9861c85f71cec11781e9009e027c00d805d07a609441ee42f58fd614ea176c2ed04b6093427d42ed8b8a094427b42eb82ae10c2174c4ff04a2178216ac5c904a617a2167c16f079d0b1e17b83a88583140c12d85cc8577159c12d84de856f055c0b2847d04ae1262159c0370df9089e0ab85dc826f04dc319822709810a8e27b821509f10916122825304b614a2122c64304ae1462010c2a300420912157c2af09d6096427442af84b609742cb416b86520cac2ee407d863a0c7c40f404582d601f40228754854b187c30a824f0c710a66193829884ef055c13b42a38042146214fc5cb04b6140212ac2550b7e09642e3425584aa094c2dd429d82ca055c249825b08f90a6e0ab827184e2171c12b84f684ef09dc2dd825d09ed09de12d825909e908961ad82250c81008e13b80230aa90a66194832b0bb10a560af858e851f055c250428d851a14441278522851b09741288622805f00bc1ac86dd03661b9a140c25d04a216f2058c27d016109ee27f82570bd109de12d825309b109d60af858684e3096c40642678b92094c133426f84461722136c1650935099e1a185e884cb08b411184ac83e30a3c0f8426184fa198211ec23d100e13aa103c05d04c21c8437a8753040e1d9a131c16308f5091e0af84ee83e307c4190423184620cb4316421f848e18bc10f84ae848f089c10a84bc848b0964287424382be169a11fc189072508f612d88048463087c10a84ac8457096c126852084530594265422586b6096c293420f845e0e4a09ac2670269083617b820981f20e020fbc03703ed042e21b810b072d07f60af842883d709ec14f41e783461dca0ebc2f50751075602a86aa839f0bd418441c985da0c7c121404180821bcc0ea87d6835f04343e341ad81c20d4a0d0c18101d901061e080410dd906363e387bf05ce1e52085c3710215037e06f801c8053068401441858fa61f640ce87dc824b0484092858082f705ec0ab81530ab905ee2a381630bbd05b60b1854482d30cdc0a6416782ce054c0b1850682cf13540ab84dc829f158c0918534826f08542b9413583d60822098c7f904b60964289412d8afa1604049857e8103202c273402b82de09ba000c0810001005e0158016824f0c5c2e0409182de04c2020c1a7008101e6193807880030244000411f87ae196a08ec4a90449036e37d875680c3018406d81ad034a067c36f406180c2) (ReplayFast.packedGroup 6 0x8409c80570156207400187eb064a0cf41db87e3077a0d2c1dc838f00be0f1c02a405f819201b4114405783d2008202ac3f904a2118a010c0050d7e04e405580030042015c38d806300de1c2c0b7805f00aa093407b406d8a860be41d4856c80bf0edc3f183bd0696017c3244021804200143f88015063a0922031c325067a20841dc838f078e19a4126864c80af015c08882a480af18ec12682590c41008601080cc809b0ecc0874021800a1afc02b8003069e0134167816f058600840b6866904a214c202bc003064a0cf41dc83b7071e1f8c02b820d00c6193c301816f06ae035c12f82f3039205c2031c25b0a66060c1434057864a0cf41db87e3077a0d2c036825b00ae05bc1ab807500bd015e02b80630c0101b6192833d076e1f8c1de834b00da0b3c2a1816f06ae14c403ac02f0fc901b602b850d00c70be41d4405f82e20ea42b585430ae9015e270825b0ad5013605a825b049a148a024c67b0c5219e41d0866680731a241b281b503cd00be12f82f30391007e30d82590c69003630580f90af900160b98343003e003417f800500ea03543fb806c801b001409d8039027202dc3f8801f005e013402f82df001900be002813b003e05cc178808b063e0c6c031401f800a02543f8813b0072007c00180490e3604ac01780d5009e1062017c003005e013c1ea8159082900be0b780f504b210f2006c11d0472003400d8056803f001409d8039005e04e43f8804d01ce038408e82390286007c06a80570945012603a830303090036072800d0f8900be0b980050e76025409c87f102761fdc0c6808b025600bc39282ad02fd00be19a8049063e01f415a871b01be00ba0c6c005027604e43fb8095066a05cc045818d055205fe1ce807502fd0636024831f072206b20c3c657049a19ba0c2c00308ee03540c6417f88ee1064223847901aa0f220b9c59d000903fe32a80ff0c0905c6269853e805301840738028828f055c1764029805206ac0a387d1034a1f32014c18500521f3c0d387ca828f06c40cf87d681a7048c144406d85be03ec0d7405d80ba01b43254005800a034c0b68146805700ac12d80f482db1fac38d414780661fac082c45b04b60ffa076c0ed0c7e094428f40d3800a1fac069402f83c200ba07ac16f02e216ca069c2770261027e309828b0cfd0026004846a80db05fc0c1862880bb06040c1861880b301b420c405580061f92027c7950f56041438e400580360012006c059028d001604f804f000a01741ec815707cd001604f8005007a0034117819303e6013c02a80d303a60782031c1950091016616882cd0995015e02c874900ae1b6a02cc05900c61a5202ac343001b029400d8005001a013c052826b02da015407a816f087e11020b6c3df04960f72002c04f000a039421783d2828b03640bb405f81ca059406a4055828a017c02a8694828b1cf402b86a881a705b406980e4824f0c14177410f844a208409940e38316043a024c04901c5046e117823e81a7046c093402f831e00ba022c35501a6011209ac7db026a1e8a087c173028a070c0db81bd0dbd019603283bf0d0a043a000c7b50ed21e8c3e2873700021c8a0b6c18702da068c0da87bc830f1eec36981a90f7105ee0da81a90f5905ce0a28173037206c437941738dc606fc3e84145828a05cc0d981b50ded05ce37881bb0fb905b636a819d0db1051e26882cb0999049e344812700aa1a1c34c41458fa61f3c0e086e0828705140a381430e9105160a28786827b0664032413585ce1f7a020c6cb033a1b32017c02f0081046e02b811b0d2d049e0ea8696823706d40d18750821f0efc1bf40ff81f215da076c25b049a149205cc3390466011c09a40b58c7a094428e409d845a086c1ed408d811a1c0c1f9408383ae097404140898112097412784e48113138c128857081030204276824d09d5020612d82510b4101be303824d0bfd00d6115863904a2145a019c08102ae00cc03a850300de00d4160825103ee178a040c157006601d428182570bd901d603787f1006b1644019c157017201d401a80ed017201bc04e8033010201d4001876f021e0bdc111882b0fc902061a180b8806b01d40ab8003010202d4044817b006a096c1518167067a019c1de837d042d00d6040803500ea055c3fb816c816b020403a80350172055c0c3803f02ce096c0b64089827a020603a80350172055c001853704ea1dbc1948215067a0ef41a1837d0696043c0848295016a0b1c1374075806a02e40ab806f01de01d429c81f7043d01d603780b9006a03bc0ab853901020974093403580de055c05c803501fe01d404480ed87320bb203ac06f02ae02e401a80ff02e601d42e4825b09fd01d603a800300de055c05c803501fe05cc1a180ed04b60a8c26f88270a0903b60ab806f017200d407f834300ea000c2e7856705ee0ea408d83aa80eb01bc0ab80b9006a03fc0b9816301da088412d82a300e9088601a806f02ae02e407f826c80eb01d42824173806a04f605c808900dd03fe11a81f7056600dc0fd817d0ec60ba40b985d304a213e201ac58d0172055c037803501fe1dbc12683990df503fe3f6808104a207a437d40358172055c03782750652089c11a80350102094437d80ff0775022604e80338066022201ac2350fda00d413a80ff03f502e60ab806f04aa02e429c82710fe2)))) (q (q (ReplayFast.packedGroup 6 0x1c24228404d83d21d8c025c46704a20ffa01dc00708d6092c23381e90d5d009e0e780a90211001e1428007007602f409c803b004e11fa01dc065004f001c1428027017a0132013c285000e001406080030076012c04d82230136031414280c10ec601540ee871b0256040c11983510652060c013404b80b608d400280c50ec601540ee812b0206086c1a8403b800a00d4029803984a6026a01ac15f084500be0b18029844600d2013c33d07720e3c16481190851001e01c8007000a009c0038029027200141c580cb06be000c0258019064a00e4055828500ba00bc038834304220784071402783ba009a017c0070fd620740174039800e0014089802703f2001c0148139000a0c94055805d0c8e0682017c00500ae097402e4029800e04ec00bc0370fe200140478026800f047c0248007018e1d8400380c700960c4c2d44007800e1d8c0038017017200e401d4017800e0d0c0038763000e012c0018017098a086c0148191052600bc12d8202805f08d408a402982be058c2a04017807a001c028804b0202000c14280cf0052073438481d303a208d40be81d906a2086c391833d002e071a014c007050a015401782350312066c0f080288097017c02582850fd1012e025806700da04e4055805f00060a14192806f00d20d7c06c80710e120172038c82104b220a2037c28505c21cc415383128097019c02f804b0292053415580ca80cf01b409d803700e2019a036c05f009101a6142805f05c1019e02f828505c9017e0338343050a0b7c02f80050ffa047a033c005000f0a14003834480bf017c032c005023d017e142806500be131c384406580be0014001806500ce03bc018870b0772000c1c7800506be01a41c281fc80d3060c0c087f280cf019416d834480cb0a1416f8005000d017e142805f0e1200ba02fc05f066e0b6c063839103260c4c15c4063818e200a02fc28505be0d0c002805382be07a4211824b084100ee0af8080805f001401d402b859a00bc00284810fd600ac0a3402f82ae00ac0af805e805707a4015800502ce096c00f402b80661dbc12980fd0732014c10a802b0fca00bc1d3405f89ce09442c4405d82ca058c241405b8ffa0e6a02bc16504c5015609c803b03d20102029c15f02ae161a026c1390093058c053404182be020a01cc39b007100f61948327048500ee0af82ae807300ec37e40358436154a012c3cf058614c200bc025002d00c60af820e8043155c05f83c50ab1007e0b187f4803704843c44015824a053a006c329022d002602d8404800b002435f80048017002c0bc8038801715340bd804080130024313800d000a04e405580210fee002c19c80950036007c00a82530cea19c402f8672802b006c010800d027202ac04a87f7003e002c1cc8187049a00c2006c0210e360032005c0090036001404a87f10fee04e405580630c4e0434005860f0b0219f434185a502de0822005c10d0016005401a803d0cfe16940b78380807b1ab41c687e30a8500d6086800b002a05bc096809301f219fa00ac60d0ade005415e837b0751002e30586790afa002c33d40318cd618242bd866d0017048c005401f8c0a007c3284021903a0026004802100360d0c0754009801a008400d81e903ba0022010c0050036049c0108031027202dc02b80ec8063049c0028021001a14e402a40218036041409d800d0a72006c093810d05fe03ec16f81d3006e006c0f9821d0fbd007e2bb864b0cae195409182bd02150056306860b0d5a183a006c015012a008409c80ab027600c43fb881d0fe2006c0068823073210e2006c18f00ba047411c879901fe003404f8395070607bc0f2801e802b008401a8015000a026440c4015806a008400d873b000a026419c8015104500d601080050fe2018a010c01b026207a409d8035000a008404c803c806b008400d87f7023614b2010c01b004204e405b8095015601242968343006a027c1c783ab021a03ec14683a90111012601a81810a26094431240358b5e0122010c021003604c2010c13b000a00dc031400d801a19ea00dc0950fee008400d82db00ce001419b80c700a5006e03280050036015401083430b3a033400d80990009006e010804d00360d0c17a401b80420d0c002804d103a05040678069014a08ec0f4801b009600d2034c7eb009b00840268343043101360108343009a20640018065064a0cf41dc838f009a08e4010810f02660894055838500d205f40cb80c3003604f4030831501d101a60018069077a0df41dc838f0266089412283ad00f2076c0c882570c55013601083430fe201940018325009901a619e873506521964129862e80cb019401082ef061a0742032c069000a2074032802100c6046c052808480d3019401080cd06862062032c7eb000a04e4010806506260bc2032c0990fe203741a1813b05e2086405085b900d205da01ac269040d008600286bf000a00d4010812700ab0a0c398402180aa0274010406385e2012c2dc40558fd600d600286bf004200d41328021006a041c0028021006a04e40558055067201dc02fc1cb00f5015e141863080ab0ecc02a4035800a02640018021024e1fc402f8035064a04e405584b500ae07d40b7834e80bf00140108211013204e40cd82490482037c070818b00c9015e11181ea80ab08c4158813701a605aa010c0050d7e) (ReplayFast.packedGroup 5 0x1fc4283825b0fd61742004c0510007000c08f4007800e094c000876f0016001c129800100121742005c00704a600043b78005003d001e00380010b3a03f2004c0050ac1001e0008271000e054411e4007800209c400281530045000e00281550003004c04c800f000a001c00b827f012e002c008800300020024017816909e6010c0f181ed0e520032008c163080d002e0948411088e1064013816f00350026000800f000a004c3f880070012005c04b827f0196052c12083230492002c0ee808c801700140658193003a04a400182e30022034401480148003003c00280070026002400b80970252000c09f8037046a07ec14880010016058c10d84068017000c223841902de013a004c00f0012001c002801700261fc404b8129066e02840c98019001e001400e80970252004c3f880a1027e00dc29c807303be07c40054009801e004c3f88007000a005c04b81290196028400e80090033086411b81768013001400b8097006e0024022816307fd005e205816308dd003e009800f002e00643fe8052802f00640238063032a011c079836d0745003e00b83430032001c010803b0026005c0128019019e01440a0800f000600c401e835101360cf41de837904b202bc0e881d303b205f40e280b2801f11e4216847308ba111c22d8213001d0096003802103d214e43b180410095005e00b8019000e00843f7804d0049009e02c8476804b0094003802104fe0b74183821904fe000c11b803f026a1da439180a107f601fc3ba4025800e00840f48539000e008401f82470095005e00b8019809200b200bc01700320cdc0638025004d006600b805504fe006401c803480ab005c013c00708d2094c22a402584fa0b643304021884a057c2374017802e14e4035401988e611dc22e8479004e11aa00bc1e9000e11a412584608027047c02a8017012e00140948021066e004c058827d09e603cc1008025011604e4102801904fe00fc1818693052209cc0304055802e047c0108337002602c4066402581460512010c00501960e2a00bc00707c205740b08425000a102a00ac33d076e1f8c1de834b000a008412d802509b5004617f82e3025e005402b810d00aa0b4c00b400f83ca064417c82c5065e150c0b783cb079a0dcc1c38389012200440ff800f01e10096012817506161ce417c8530802f160432f86810c1e1a0c0c88016809b0cdc16b80bb018e098201dc2d90b35009e1628026802f03e43cf4007850a001c026803b082204e405e813b02c2005c1f3405789ba096c2ad405585fe04343db404d800a00ee08f803b000e0132029c233008e0654079820a809b0a14026845b04b2)) (q (ReplayFast.packedGroup 2 0xc216401380060ffa008c00309b9003e00184f0800f156c001c001006609fc007800700561d8c001400f810e001400b400b80120004007800b000a1522007c0010bce05440a985ab000a157a006c7f1000500260b18008800f001c0008485005500260ad80088017000406d400982a600042ca80090946) (q (ReplayFast.packedGroup 1 0xa003c00d0029001600281e900160944009400580020014003825b0eb1001e3b880058012001c00280ad001d001e008825b000d000e001843a802b) (ReplayFast.packedGroup 0 0x14000800702a2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12076 : (runProg 6 (evenMask 217) (s12076,get4 s12076 0) p12076).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h36 h46 h54 h63 h64 h66 h69 h81 h89 h94 h100 h124 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u71 (R u69 Z318 69) 71)
  have u79 := (R u71 (R u69 Z324 69) 71)
  have u87 := (R u71 (R u69 Z325 69) 71)
  have u103 := (R u71 (R u69 Z326 69) 71)
  have u92 := (R u28 Z1394 28)
  have u96 := (R u32 Z1606 32)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u127 := (R u63 Z3211 63)
  have u70 := (R u71 (R u69 (R u65 Z221 65) 69) 71)
  have u77 := (R u71 (R u69 (R u65 Z231 65) 69) 71)
  have u85 := (R u71 (R u69 (R u65 Z232 65) 69) 71)
  have u101 := (R u71 (R u69 (R u65 Z233 65) 69) 71)
  have u93 := (R (R (R (R (R Z1498 u77 77) u85 85) u89 89) u94 94) u125 125)
  have u95 := (R (R (R (R (R Z1603 u79 79) u87 87) u93 93) u96 96) u127 127)
  have good : Claims4 f s12076 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z2219,(R u69 Z4124 69),(R Z5546 u93 93)⟩,⟨Z657,(R u121 Z2544 121),Z4753,(R Z5866 u124 124)⟩,⟨Z1076,(R (R Z2874 u87 87) u103 103),Z4961,(R (R (R Z6920 u70 70) u77 77) u85 85)⟩,⟨(R u36 Z1724 36),Z3670,(R Z5310 u124 124),(R Z7571 u85 85)⟩⟩,⟨⟨Z267,(R u36 Z2253 36),(R u69 Z4284 69),Z5727⟩,⟨(R (R (R Z808 u72 72) u79 79) u96 96),Z2635,Z4810,(R Z6764 u77 77)⟩,⟨(R u32 Z1193 32),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),Z5030,(R Z7031 u70 70)⟩,⟨(R u36 Z1821 36),Z3803,Z5374,(R Z7682 u85 85)⟩⟩,⟨⟨(R (R Z491 u66 66) u73 73),Z2310,(R (R u69 Z4396 69) u93 93),Z5768⟩,⟨(R (R Z915 u66 66) u81 81),(R u36 Z2669 36),Z4873,(R Z6818 u85 85)⟩,⟨Z1341,(R (R u63 (R Z3234 u61 61) 63) u64 64),Z5083,Z7199⟩,⟨(R u36 Z1837 36),Z3866,(R Z5462 u124 124),(R (R Z7786 u95 95) u101 101)⟩⟩,⟨⟨(R u28 Z565 28),(R u63 Z2404 63),(R u69 Z4628 69),(R Z5821 u124 124)⟩,⟨Z1000,(R (R Z2716 u100 100) u124 124),(R Z4923 u93 93),Z6859⟩,⟨(R u32 (R u28 Z1411 28) 32),Z3427,(R Z5176 u124 124),(R (R Z7366 u77 77) u95 95)⟩,⟨(R (R (R Z2079 u72 72) u100 100) u103 103),(R u69 Z4028 69),Z5482,(R (R (R Z2079 u72 72) u100 100) u103 103)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z2238,(R u69 Z4160 69),(R (R Z5564 u93 93) u124 124)⟩,⟨(R (R (R Z701 u77 77) u94 94) u110 110),(R (R Z2582 u54 54) u58 58),Z4775,(R Z6716 u70 70)⟩,⟨Z1088,(R (R Z2899 u54 54) u64 64),(R Z4969 u93 93),(R (R Z6937 u70 70) u95 95)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u100 100),Z3756,Z5319,(R (R Z7634 u85 85) u95 95)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u36 Z2259 36),(R u69 Z4300 69),(R Z5741 u124 124)⟩,⟨(R u1 Z823 1),Z2645,Z4859,(R Z6784 u95 95)⟩,⟨(R (R (R Z1229 u72 72) u87 87) u96 96),(R u57 Z3021 57),Z5037,(R (R Z7056 u77 77) u85 85)⟩,⟨(R u36 Z1825 36),Z3826,Z5390,(R Z7701 u95 95)⟩⟩,⟨⟨(R (R (R Z540 u67 67) u73 73) u79 79),(R (R (R (R Z2346 u77 77) u101 101) u110 110) u125 125),(R u69 Z4516 69),Z5776⟩,⟨(R (R (R Z964 u67 67) u81 81) u87 87),Z2677,Z4889,(R Z6830 u95 95)⟩,⟨(R (R (R Z1388 u89 89) u92 92) u95 95),Z3325,Z5094,(R Z7261 u95 95)⟩,⟨Z1879,Z3881,Z5467,Z7798⟩⟩,⟨⟨Z576,(R (R Z2450 u79 79) u127 127),(R u69 Z4652 69),Z5828⟩,⟨(R Z1017 u92 92),(R (R Z2740 u54 54) u61 61),Z4941,Z6865⟩,⟨(R (R Z1469 u30 30) u61 61),Z3503,Z5213,(R Z7393 u77 77)⟩,⟨(R u121 Z2115 121),(R u69 Z4052 69),Z5488,(R u121 Z2115 121)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2242,(R (R u69 Z4184 69) u124 124),Z5709⟩,⟨(R u7 Z719 7),Z2602,(R Z4799 u93 93),Z6733⟩,⟨(R (R (R Z1124 u85 85) u94 94) u118 118),Z2914,Z5009,(R (R (R Z6973 u70 70) u85 85) u95 95)⟩,⟨(R u36 Z1773 36),Z3778,Z5323,(R (R Z7653 u85 85) u95 95)⟩⟩,⟨⟨Z440,Z2272,(R u69 Z4336 69),Z5757⟩,⟨Z885,Z2661,Z4864,Z6789⟩,⟨(R u57 Z1242 57),(R u63 (R u57 Z3031 57) 63),Z5047,(R Z7073 u95 95)⟩,⟨(R u36 Z1829 36),Z3830,(R Z5415 u124 124),Z7713⟩⟩,⟨⟨Z546,(R u62 (R u46 Z2358 46) 62),(R (R u69 Z4548 69) u124 124),(R Z5781 u124 124)⟩,⟨(R u28 Z975 28),(R u36 Z2683 36),(R Z4901 u124 124),Z6837⟩,⟨(R u32 (R u28 Z1395 28) 32),Z3373,(R Z5146 u124 124),Z7273⟩,⟨(R (R (R (R Z1974 u70 70) u101 101) u110 110) u118 118),(R (R u69 Z3966 69) u124 124),(R Z5471 u124 124),Z7810⟩⟩,⟨⟨Z590,Z2489,(R u69 Z4700 69),(R Z5841 u124 124)⟩,⟨(R Z1021 u92 92),(R (R (R (R Z2770 u85 85) u101 101) u118 118) u125 125),(R Z4950 u124 124),Z6874⟩,⟨(R u63 (R u32 Z1560 32) 63),Z3534,Z5260,Z7463⟩,⟨Z2164,(R u69 Z4084 69),(R Z5492 u124 124),Z2164⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R u36 Z2247 36),(R (R u69 Z4248 69) u124 124),(R Z5715 u124 124)⟩,⟨(R u7 Z725 7),Z2619,Z4806,Z6757⟩,⟨(R u7 Z1132 7),(R (R (R u57 Z2948 57) u58 58) u61 61),Z5016,(R Z6988 u70 70)⟩,⟨(R (R (R Z1816 u67 67) u100 100) u103 103),Z3784,Z5365,(R Z7663 u85 85)⟩⟩,⟨⟨Z485,(R (R Z2292 u100 100) u124 124),(R u69 Z4360 69),Z5762⟩,⟨Z908,Z2665,Z4869,(R Z6806 u85 85)⟩,⟨(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122),(R u121 Z3060 121),Z5077,(R (R Z7179 u77 77) u95 95)⟩,⟨(R u36 Z1833 36),Z3859,(R (R Z5429 u93 93) u124 124),(R Z7769 u95 95)⟩⟩,⟨⟨(R u28 Z556 28),(R u62 (R u46 Z2365 46) 62),(R u69 Z4580 69),Z5797⟩,⟨(R u28 Z988 28),Z2696,Z4914,(R Z6851 u95 95)⟩,⟨(R u28 Z1404 28),Z3384,Z5154,(R (R Z7298 u77 77) u95 95)⟩,⟨Z2030,(R u69 Z3992 69),Z5476,Z7828⟩⟩,⟨⟨(R Z621 u5 5),(R u57 Z2512 57),(R (R u69 Z4724 69) u124 124),(R Z5855 u124 124)⟩,⟨Z1032,(R u63 Z2830 63),Z4957,(R Z6888 u70 70)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z3613,(R Z5283 u124 124),(R Z7505 u85 85)⟩,⟨(R (R Z2187 u110 110) u122 122),(R u69 Z4104 69),Z5500,(R (R Z2187 u110 110) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z2225,(R u69 Z4128 69),(R Z5548 u93 93)⟩,⟨(R u46 Z661 46),(R (R Z2556 u81 81) u97 97),Z4757,(R Z5869 u124 124)⟩,⟨Z1077,(R (R (R Z2875 u87 87) u103 103) u127 127),Z4962,(R (R (R Z6923 u70 70) u77 77) u95 95)⟩,⟨(R u36 Z1726 36),Z3713,Z5316,(R Z7577 u85 85)⟩⟩,⟨⟨(R Z268 u5 5),(R u36 Z2256 36),(R u69 Z4288 69),Z5729⟩,⟨(R (R (R Z809 u72 72) u79 79) u96 96),Z2637,(R Z4811 u124 124),(R Z6765 u77 77)⟩,⟨(R u32 Z1197 32),Z3018,Z5033,(R Z7032 u70 70)⟩,⟨(R u36 Z1822 36),Z3806,Z5375,(R Z7683 u85 85)⟩⟩,⟨⟨Z493,(R (R (R Z2342 u101 101) u110 110) u125 125),(R (R u69 Z4408 69) u93 93),Z5769⟩,⟨Z917,Z2671,(R Z4874 u124 124),(R (R Z6820 u85 85) u95 95)⟩,⟨(R u28 Z1346 28),(R u128 (R u126 Z3304 126) 128),(R Z5086 u124 124),Z7223⟩,⟨(R u36 Z1838 36),Z3868,Z5464,(R Z7791 u95 95)⟩⟩,⟨⟨(R u28 Z566 28),(R u63 Z2407 63),(R u69 Z4632 69),Z5823⟩,⟨Z1002,(R (R Z2717 u100 100) u124 124),Z4926,Z6861⟩,⟨(R u32 (R u28 Z1412 28) 32),Z3446,(R Z5190 u124 124),(R (R Z7367 u77 77) u95 95)⟩,⟨Z2083,(R u69 Z4032 69),Z5484,Z2083⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z2239,(R u69 Z4168 69),(R (R Z5575 u93 93) u124 124)⟩,⟨(R (R (R (R Z702 u70 70) u77 77) u94 94) u110 110),(R (R Z2585 u54 54) u58 58),(R Z4782 u124 124),(R (R Z6722 u70 70) u95 95)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z2900 u54 54) u64 64),(R Z4971 u93 93),(R (R Z6950 u70 70) u95 95)⟩,⟨(R (R (R Z1762 u66 66) u97 97) u100 100),Z3763,Z5320,(R Z7636 u85 85)⟩⟩,⟨⟨(R u7 Z335 7),(R u36 Z2260 36),(R u69 Z4304 69),Z5754⟩,⟨Z864,Z2648,Z4861,Z6785⟩,⟨(R (R (R Z1232 u72 72) u87 87) u96 96),(R u57 Z3022 57),Z5038,(R (R Z7059 u77 77) u95 95)⟩,⟨(R u36 Z1826 36),Z3827,(R Z5395 u124 124),(R Z7703 u95 95)⟩⟩,⟨⟨(R (R (R Z541 u67 67) u73 73) u79 79),(R u62 (R u46 Z2351 46) 62),(R u69 Z4524 69),(R Z5777 u124 124)⟩,⟨(R (R (R Z966 u67 67) u81 81) u87 87),(R u36 Z2678 36),Z4891,Z6831⟩,⟨(R (R (R Z1389 u89 89) u92 92) u95 95),Z3335,Z5095,(R Z7262 u95 95)⟩,⟨(R Z1893 u5 5),Z3882,Z5468,Z7799⟩⟩,⟨⟨Z577,(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R u69 Z4668 69) u124 124),(R Z5830 u124 124)⟩,⟨(R Z1018 u92 92),(R (R Z2741 u54 54) u61 61),Z4942,Z6866⟩,⟨(R (R Z1470 u30 30) u61 61),Z3519,(R Z5225 u93 93),Z7440⟩,⟨(R u121 Z2121 121),(R u69 Z4060 69),Z5489,(R u121 Z2121 121)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u36 Z2244 36),(R u69 Z4192 69),Z5710⟩,⟨(R u7 Z720 7),(R (R Z2607 u118 118) u122 122),Z4803,Z6749⟩,⟨(R (R (R (R Z1126 u70 70) u85 85) u94 94) u118 118),(R u128 Z2921 128),(R Z5010 u124 124),(R (R Z6975 u70 70) u85 85)⟩,⟨(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),Z3780,Z5324,(R (R (R Z7654 u85 85) u95 95) u101 101)⟩⟩,⟨⟨Z478,Z2275,(R u69 Z4340 69),Z5758⟩,⟨Z901,Z2662,Z4865,Z6790⟩,⟨(R u57 Z1248 57),(R u57 Z3032 57),Z5048,(R Z7111 u85 85)⟩,⟨(R u36 Z1830 36),Z3835,(R Z5421 u93 93),Z7727⟩⟩,⟨⟨(R u28 Z549 28),(R u62 (R u46 Z2360 46) 62),(R u69 Z4564 69),Z5783⟩,⟨(R u28 Z978 28),(R u36 Z2685 36),Z4905,(R Z6848 u95 95)⟩,⟨(R u32 (R u28 Z1399 28) 32),Z3375,Z5148,Z7287⟩,⟨(R (R (R (R Z1975 u70 70) u101 101) u110 110) u118 118),(R u69 Z3976 69),Z5473,Z7813⟩⟩,⟨⟨(R Z598 u92 92),(R u128 Z2500 128),(R (R u69 Z4704 69) u124 124),(R Z5845 u124 124)⟩,⟨(R Z1022 u92 92),Z2825,(R Z4952 u93 93),Z6876⟩,⟨(R u63 Z1566 63),Z3591,Z5268,Z7469⟩,⟨Z2177,(R u69 Z4092 69),Z5494,Z2177⟩⟩⟩,⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R u36 Z2250 36),(R u69 Z4272 69),(R Z5723 u124 124)⟩,⟨Z758,Z2620,Z4807,Z6759⟩,⟨(R u7 Z1137 7),(R u121 Z2955 121),Z5017,(R (R Z7005 u70 70) u95 95)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u103 103),Z3787,Z5366,(R Z7668 u85 85)⟩⟩,⟨⟨(R (R Z487 u66 66) u73 73),(R (R Z2293 u100 100) u124 124),(R (R u69 Z4364 69) u124 124),Z5763⟩,⟨(R (R Z911 u66 66) u81 81),Z2666,Z4870,Z6807⟩,⟨(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122),(R u28 Z3091 28),Z5078,(R Z7185 u77 77)⟩,⟨(R u36 Z1834 36),Z3861,Z5454,(R Z7771 u95 95)⟩⟩,⟨⟨(R u28 Z558 28),(R u62 (R u46 Z2367 46) 62),(R (R u69 Z4584 69) u124 124),(R Z5800 u124 124)⟩,⟨(R u28 Z990 28),Z2699,Z4918,(R Z6852 u95 95)⟩,⟨(R u32 (R u28 Z1405 28) 32),Z3386,(R Z5155 u124 124),(R (R (R Z7334 u77 77) u85 85) u95 95)⟩,⟨(R u36 Z2047 36),(R u69 Z4016 69),Z5477,(R Z7838 u101 101)⟩⟩,⟨⟨Z652,(R u57 Z2518 57),Z4733,(R Z5858 u124 124)⟩,⟨Z1038,(R u63 Z2836 63),Z4958,(R (R Z6889 u70 70) u85 85)⟩,⟨(R u1 Z1672 1),Z3620,(R Z5290 u124 124),(R Z7508 u85 85)⟩,⟨(R (R Z2188 u110 110) u122 122),(R u69 Z4108 69),(R Z5506 u124 124),(R (R Z2188 u110 110) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2230,(R (R u69 Z4136 69) u93 93),(R (R Z5549 u93 93) u124 124)⟩,⟨Z663,Z2560,(R Z4766 u124 124),(R Z6713 u70 70)⟩,⟨Z1079,(R (R (R Z2876 u87 87) u103 103) u127 127),Z4963,(R Z6933 u70 70)⟩,⟨Z1755,Z3716,Z5317,Z7586⟩⟩,⟨⟨(R Z270 u5 5),(R u36 Z2257 36),(R u69 Z4292 69),(R Z5730 u124 124)⟩,⟨(R (R Z810 u72 72) u96 96),Z2638,(R Z4816 u93 93),(R (R Z6770 u77 77) u95 95)⟩,⟨(R u32 Z1200 32),(R u63 (R u57 Z3019 57) 63),(R Z5034 u124 124),Z7038⟩,⟨(R u36 Z1823 36),Z3809,(R Z5380 u124 124),(R Z7698 u95 95)⟩⟩,⟨⟨Z514,(R (R (R Z2344 u77 77) u110 110) u125 125),(R (R u69 Z4412 69) u93 93),Z5770⟩,⟨Z938,(R u36 Z2672 36),Z4876,(R Z6822 u85 85)⟩,⟨(R u28 Z1347 28),(R u128 (R (R (R Z3315 u96 96) u124 124) u127 127) 128),Z5092,(R Z7231 u85 85)⟩,⟨(R u36 Z1839 36),Z3875,Z5465,(R Z7792 u95 95)⟩⟩,⟨⟨Z573,(R u63 Z2413 63),(R u69 Z4640 69),Z5824⟩,⟨Z1008,(R (R Z2718 u100 100) u124 124),Z4929,(R Z6863 u101 101)⟩,⟨(R u32 (R u28 Z1413 28) 32),Z3447,(R Z5208 u93 93),(R (R Z7369 u77 77) u95 95)⟩,⟨(R u57 Z2086 57),(R u69 Z4040 69),Z5485,(R u57 Z2086 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2240,(R u69 Z4176 69),(R (R Z5579 u93 93) u124 124)⟩,⟨(R (R (R (R Z703 u70 70) u77 77) u94 94) u110 110),(R (R Z2586 u54 54) u58 58),Z4784,Z6731⟩,⟨(R (R Z1100 u30 30) u54 54),(R u128 Z2912 128),(R Z4974 u93 93),(R Z6955 u70 70)⟩,⟨(R (R Z1763 u66 66) u97 97),Z3775,Z5321,(R Z7639 u85 85)⟩⟩,⟨⟨(R u7 Z337 7),(R u36 Z2262 36),(R (R u69 Z4308 69) u124 124),Z5755⟩,⟨Z879,Z2658,Z4862,Z6786⟩,⟨(R (R (R Z1233 u72 72) u87 87) u96 96),(R u63 (R u57 Z3029 57) 63),(R Z5040 u124 124),Z7069⟩,⟨(R u36 Z1827 36),Z3828,(R Z5401 u124 124),Z7705⟩⟩,⟨⟨(R (R Z543 u67 67) u73 73),(R u62 (R u46 Z2354 46) 62),(R u69 Z4528 69),Z5779⟩,⟨(R (R (R Z969 u67 67) u81 81) u87 87),(R u36 Z2680 36),(R Z4892 u124 124),Z6832⟩,⟨(R (R (R Z1390 u89 89) u92 92) u95 95),Z3351,(R Z5100 u124 124),Z7265⟩,⟨Z1924,Z3883,Z5469,Z7801⟩⟩,⟨⟨Z583,(R (R (R Z2452 u79 79) u103 103) u127 127),(R u69 Z4684 69),(R Z5833 u124 124)⟩,⟨Z1019,(R (R (R Z2766 u101 101) u118 118) u125 125),Z4944,Z6867⟩,⟨(R u32 Z1554 32),Z3524,(R Z5229 u93 93),(R Z7457 u95 95)⟩,⟨(R (R Z2131 u73 73) u97 97),(R u69 Z4064 69),Z5490,(R (R Z2131 u73 73) u97 97)⟩⟩⟩,⟨⟨⟨Z141,Z2245,(R u69 Z4196 69),Z5711⟩,⟨(R u7 Z722 7),(R (R Z2608 u118 118) u122 122),Z4804,(R Z6755 u95 95)⟩,⟨(R (R (R (R Z1127 u70 70) u85 85) u94 94) u118 118),Z2923,Z5012,(R (R Z6978 u70 70) u85 85)⟩,⟨(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),Z3782,(R Z5325 u124 124),(R (R Z7658 u85 85) u95 95)⟩⟩,⟨⟨Z479,Z2281,(R u69 Z4344 69),(R Z5759 u124 124)⟩,⟨Z903,Z2663,(R Z4866 u124 124),(R Z6794 u85 85)⟩,⟨Z1288,(R u121 Z3058 121),(R Z5071 u124 124),(R Z7141 u95 95)⟩,⟨(R u36 Z1831 36),Z3854,(R Z5427 u93 93),Z7728⟩⟩,⟨⟨(R u28 Z552 28),(R u62 (R u46 Z2362 46) 62),(R u69 Z4568 69),(R Z5784 u124 124)⟩,⟨(R u28 Z979 28),(R u36 Z2686 36),Z4906,(R Z6849 u95 95)⟩,⟨(R u32 (R u28 Z1400 28) 32),Z3376,Z5150,(R Z7294 u77 77)⟩,⟨(R (R (R Z1976 u70 70) u110 110) u118 118),(R u69 Z3984 69),Z5474,Z7823⟩⟩,⟨⟨Z609,Z2507,(R u69 Z4712 69),(R Z5850 u124 124)⟩,⟨Z1025,Z2826,Z4955,Z6878⟩,⟨(R u32 (R u28 Z1611 28) 32),Z3594,Z5272,Z7484⟩,⟨(R (R Z2183 u110 110) u122 122),(R u69 Z4096 69),Z5495,(R (R Z2183 u110 110) u122 122)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R u36 Z2251 36),(R u69 Z4276 69),Z5725⟩,⟨Z797,Z2623,Z4808,Z6760⟩,⟨(R u7 Z1141 7),(R u121 Z2956 121),Z5018,(R (R Z7007 u70 70) u95 95)⟩,⟨(R u36 Z1819 36),Z3789,(R Z5371 u124 124),(R Z7669 u85 85)⟩⟩,⟨⟨(R (R Z488 u66 66) u73 73),Z2295,(R (R u69 Z4380 69) u93 93),Z5765⟩,⟨(R (R Z913 u66 66) u81 81),Z2667,Z4871,(R Z6809 u95 95)⟩,⟨(R (R (R Z1339 u89 89) u94 94) u122 122),(R (R Z3092 u58 58) u64 64),Z5079,(R Z7193 u95 95)⟩,⟨(R u36 Z1835 36),Z3862,Z5456,(R Z7777 u95 95)⟩⟩,⟨⟨(R u28 Z560 28),(R u62 (R u46 Z2368 46) 62),(R (R u69 Z4616 69) u124 124),(R Z5809 u124 124)⟩,⟨Z997,Z2705,(R Z4919 u124 124),Z6856⟩,⟨(R u32 (R u28 Z1406 28) 32),Z3390,(R Z5163 u124 124),(R (R Z7336 u77 77) u85 85)⟩,⟨Z2070,(R u69 Z4020 69),Z5478,Z7844⟩⟩,⟨⟨Z653,(R u121 Z2535 121),Z4736,(R Z5860 u124 124)⟩,⟨Z1041,Z2852,Z4959,(R (R Z6892 u70 70) u95 95)⟩,⟨Z1712,Z3656,(R Z5301 u124 124),(R Z7513 u95 95)⟩,⟨Z2212,(R u69 Z4112 69),(R Z5543 u93 93),Z2212⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2237,(R u69 Z4156 69),(R Z5560 u93 93)⟩,⟨(R (R (R Z699 u70 70) u77 77) u94 94),(R (R Z2581 u54 54) u58 58),Z4774,(R (R Z6715 u70 70) u77 77)⟩,⟨Z1082,(R (R (R Z2877 u87 87) u103 103) u127 127),(R Z4964 u124 124),(R (R Z6934 u70 70) u85 85)⟩,⟨(R (R (R Z1760 u66 66) u97 97) u100 100),Z3719,Z5318,(R Z7601 u95 95)⟩⟩,⟨⟨(R Z271 u5 5),Z2258,(R u69 Z4296 69),(R Z5736 u124 124)⟩,⟨(R u1 Z817 1),Z2643,(R Z4817 u93 93),(R Z6772 u77 77)⟩,⟨Z1221,(R u57 Z3020 57),Z5036,(R Z7055 u77 77)⟩,⟨(R u36 Z1824 36),Z3823,Z5385,(R (R Z7699 u95 95) u101 101)⟩⟩,⟨⟨Z529,(R (R (R (R Z2345 u77 77) u101 101) u110 110) u125 125),(R (R (R u69 Z4416 69) u93 93) u124 124),(R Z5772 u124 124)⟩,⟨Z952,(R u36 Z2674 36),(R Z4887 u124 124),(R Z6828 u85 85)⟩,⟨(R u28 Z1349 28),Z3319,Z5093,(R Z7239 u95 95)⟩,⟨(R u36 Z1844 36),Z3880,Z5466,(R Z7796 u95 95)⟩⟩,⟨⟨Z574,Z2428,(R (R u69 Z4644 69) u124 124),(R Z5826 u124 124)⟩,⟨Z1012,Z2735,Z4937,Z6864⟩,⟨Z1461,Z3495,Z5212,(R Z7392 u77 77)⟩,⟨(R u121 Z2112 121),(R (R u69 Z4044 69) u124 124),(R Z5486 u124 124),(R u121 Z2112 121)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2241,(R u69 Z4180 69),(R (R Z5584 u93 93) u124 124)⟩,⟨(R u7 Z716 7),Z2596,(R Z4797 u124 124),(R Z6732 u77 77)⟩,⟨(R (R (R Z1123 u70 70) u85 85) u94 94),(R u128 Z2913 128),Z5007,(R (R Z6971 u70 70) u85 85)⟩,⟨(R (R Z1764 u66 66) u100 100),Z3776,Z5322,(R Z7642 u85 85)⟩⟩,⟨⟨(R u1 Z398 1),Z2269,(R (R u69 Z4316 69) u93 93),Z5756⟩,⟨Z882,Z2660,Z4863,Z6788⟩,⟨(R (R Z1234 u72 72) u96 96),(R u63 (R u57 Z3030 57) 63),Z5044,(R Z7070 u85 85)⟩,⟨(R u36 Z1828 36),Z3829,(R Z5413 u124 124),Z7707⟩⟩,⟨⟨(R (R (R Z545 u67 67) u73 73) u79 79),(R u62 (R u46 Z2356 46) 62),(R u69 Z4544 69),Z5780⟩,⟨Z970,(R u36 Z2682 36),(R Z4896 u124 124),Z6834⟩,⟨(R (R Z1391 u89 89) u92 92),Z3353,(R Z5105 u93 93),Z7267⟩,⟨(R u46 Z1933 46),Z3884,Z5470,Z7808⟩⟩,⟨⟨Z585,Z2487,(R (R u69 Z4688 69) u124 124),(R Z5835 u124 124)⟩,⟨(R Z1020 u92 92),(R (R (R (R Z2769 u85 85) u101 101) u118 118) u125 125),Z4945,Z6868⟩,⟨(R u63 (R u32 Z1557 32) 63),Z3527,(R (R Z5233 u93 93) u124 124),Z7461⟩,⟨(R Z2160 u58 58),(R u69 Z4080 69),Z5491,(R Z2160 u58 58)⟩⟩⟩,⟨⟨⟨Z162,Z2246,(R u69 Z4244 69),Z5712⟩,⟨(R u7 Z723 7),(R (R Z2612 u118 118) u122 122),Z4805,Z6756⟩,⟨(R (R (R Z1128 u70 70) u94 94) u118 118),(R u128 Z2924 128),Z5015,(R (R Z6983 u70 70) u95 95)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u100 100),Z3783,Z5363,(R (R Z7659 u85 85) u95 95)⟩⟩,⟨⟨Z482,(R (R Z2289 u100 100) u124 124),(R u69 Z4356 69),Z5761⟩,⟨Z905,Z2664,Z4868,(R Z6797 u95 95)⟩,⟨(R u28 Z1302 28),(R u121 Z3059 121),Z5073,Z7168⟩,⟨(R u36 Z1832 36),Z3858,(R Z5428 u93 93),Z7732⟩⟩,⟨⟨(R u28 Z554 28),(R u62 (R u46 Z2364 46) 62),(R u69 Z4572 69),(R Z5786 u124 124)⟩,⟨(R u28 Z987 28),Z2693,Z4911,(R (R Z6850 u95 95) u101 101)⟩,⟨(R u32 (R u28 Z1401 28) 32),Z3378,Z5152,(R (R Z7295 u77 77) u85 85)⟩,⟨(R u7 Z1990 7),(R u69 Z3988 69),Z5475,Z7825⟩⟩,⟨⟨(R Z620 u5 5),(R u57 Z2509 57),(R (R u69 Z4716 69) u124 124),Z5854⟩,⟨Z1028,(R u63 Z2827 63),Z4956,Z6879⟩,⟨(R u32 (R u28 Z1612 28) 32),Z3596,(R Z5275 u124 124),(R (R Z7503 u85 85) u95 95)⟩,⟨(R (R Z2185 u110 110) u122 122),(R u69 Z4100 69),Z5496,(R (R Z2185 u110 110) u122 122)⟩⟩⟩,⟨⟨⟨Z265,Z2252,(R u69 Z4280 69),Z5726⟩,⟨(R (R (R Z805 u72 72) u79 79) u96 96),Z2634,Z4809,Z6761⟩,⟨Z1182,(R u121 Z2961 121),(R Z5019 u124 124),(R (R Z7008 u70 70) u95 95)⟩,⟨(R u36 Z1820 36),Z3801,Z5373,(R Z7672 u85 85)⟩⟩,⟨⟨(R (R Z490 u66 66) u73 73),(R u46 Z2304 46),(R (R u69 Z4392 69) u93 93),(R Z5766 u124 124)⟩,⟨(R (R Z914 u66 66) u81 81),Z2668,Z4872,Z6816⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R u63 (R Z3233 u61 61) 63) u64 64),Z5081,Z7198⟩,⟨(R u36 Z1836 36),Z3863,Z5457,(R (R Z7785 u95 95) u101 101)⟩⟩,⟨⟨(R u28 Z563 28),Z2401,(R u69 Z4624 69),(R Z5814 u124 124)⟩,⟨Z999,(R (R Z2713 u100 100) u124 124),Z4922,Z6858⟩,⟨(R u32 (R u28 Z1407 28) 32),Z3422,(R Z5170 u124 124),(R (R Z7344 u77 77) u95 95)⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),(R u69 Z4024 69),(R Z5479 u124 124),Z7851⟩⟩,⟨⟨Z654,(R u121 Z2538 121),Z4752,(R Z5864 u124 124)⟩,⟨(R Z1044 u5 5),(R (R Z2872 u103 103) u127 127),Z4960,(R (R Z6919 u70 70) u77 77)⟩,⟨(R u36 Z1723 36),Z3658,(R Z5305 u124 124),Z7518⟩,⟨Z2213,(R (R u69 Z4116 69) u124 124),(R Z5545 u93 93),Z2213⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p12076 ok12076)
