import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s28240 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 125353654567012) (lf 90117) (lf 90117)) (node (lf 26941055082509) (lf 8855473085556978401338) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695949) (lf 666607518621007880) (lf 1695949) (lf 1695949)) (node (lf 136905708437720) (lf 1071965570347876408) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 95118293082253) (lf 12214845494) (lf 95118293082253) (lf 95118293082253)) (node (lf 134152566751380) (lf 119855224012890) (lf 134152566751380) (lf 134152566751380)) (node (lf 8191327264458147414166) (lf 666609714423037964) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3227943)) (node (node (lf 84023517546408279781031942) (lf 136354877866086) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12953567408) (lf 1103490770423824406) (lf 12953567408) (lf 12953567408)) (node (lf 1035953273856082082) (lf 81370840039444) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3424613)) (node (node (lf 1351717) (lf 7527091336166825705524) (lf 1351717) (lf 1351717)) (node (lf 57730333745221) (lf 1130525563669954602) (lf 57730333745221) (lf 57730333745221)) (node (lf 69826438324271) (lf 6979780640) (lf 69826438324271) (lf 69826438324271)) (lf 1026915282369413164))) (node (node (node (lf 1597579) (lf 102265050841116) (lf 1597579) (lf 1597579)) (node (lf 3288719399) (lf 8855473088855513284672) (lf 3288719399) (lf 3288719399)) (node (lf 5839167571) (lf 6493992579054663139336) (lf 5839167571) (lf 5839167571)) (node (lf 1040449) (lf 972886378143219782) (lf 1040449) (lf 1040449))) (node (node (lf 1695889) (lf 131954281152576) (lf 1695889) (lf 1695889)) (node (lf 1107989974220161190) (lf 1117024657439916144) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 136903762043093) (lf 891789696731136012) (lf 136903762043093) (lf 136903762043093)) (lf 3359035)) (node (node (lf 85231410240267290920763402) (lf 837755299711893532) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 15235375299) (lf 138002265882650) (lf 15235375299) (lf 15235375299)) (node (lf 57731273252903) (lf 891794097059708948) (lf 57731273252903) (lf 57731273252903)) (lf 3473785)) (node (node (lf 3691307043) (lf 1080962875072053300) (lf 3691307043) (lf 3691307043)) (node (lf 58829174317131) (lf 16845176888) (lf 58829174317131) (lf 58829174317131)) (node (lf 132507124990128) (lf 7010528451209908797478) (lf 132507124990128) (lf 132507124990128)) (lf 981884783653765174))) (node (node (node (lf 319495) (lf 116559775957036) (lf 319495) (lf 319495)) (node (lf 7583834161) (lf 9150611991234194735176) (lf 7583834161) (lf 7583834161)) (node (lf 48933972254741) (lf 7010555456314998652936) (lf 48933972254741) (lf 48933972254741)) (lf 3227913)) (node (node (lf 1187981) (lf 125358016593996) (lf 1187981) (lf 1187981)) (node (lf 34638576050203) (lf 1130514566271811592) (lf 34638576050203) (lf 34638576050203)) (node (lf 1126021967331868874) (lf 7453250294686092181516) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3342663)) (node (node (lf 2214846487) (lf 1035913684658733084) (lf 2214846487) (lf 2214846487)) (node (lf 125908377215173) (lf 1130494776941264932) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047274597) (lf 7305658333195195957270) (lf 7047274597) (lf 7047274597)) (lf 13422911560)) (node (node (lf 3825524745) (lf 963870384271835190) (lf 3825524745) (lf 3825524745)) (node (lf 42336231399437) (lf 1103500669249847366) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056419) (lf 8191210143922015158310) (lf 2056419) (lf 2056419)) (lf 918839886428602432))) (node (node (node (lf 1138699) (lf 12080463924) (lf 1138699) (lf 1138699)) (node (lf 12550840499) (lf 9150611997831264501844) (lf 12550840499) (lf 12550840499)) (node (lf 1761367) (lf 7969885227341442498568) (lf 1761367) (lf 1761367)) (lf 3277077)) (node (node (lf 46732801187861) (lf 14362165334) (lf 46732801187861) (lf 46732801187861)) (node (lf 96111964126363120197550110) (lf 1130507969470382092) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14967038159) (lf 765693303332225044) (lf 14967038159) (lf 14967038159)) (lf 3539285)) (node (node (lf 10625612834976808796176) (lf 864785694911365164) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 118210990497987) (lf 1130507971215212582) (lf 118210990497987) (lf 118210990497987)) (node (lf 16175177957) (lf 118753161642010) (lf 16175177957) (lf 16175177957)) (lf 810733704162213916)) (node (node (lf 58827831877675) (lf 8486367067296275890234) (lf 58827831877675) (lf 58827831877675)) (node (lf 5302214727) (lf 630578716367486984) (lf 5302214727) (lf 5302214727)) (node (lf 8523800679) (lf 7305793455477668479024) (lf 8523800679) (lf 8523800679)) (lf 1117002668079775816)))) (node (node (node (node (lf 155655) (lf 1080990363735162982) (lf 155655) (lf 155655)) (node (lf 95119232770189) (lf 9150666026733141884986) (lf 95119232770189) (lf 95119232770189)) (node (lf 1679561) (lf 7453160220494521352200) (lf 1679561) (lf 1679561)) (node (lf 2056411) (lf 130849266532408) (lf 2056411) (lf 2056411))) (node (node (lf 918820095555379338) (lf 117660227125306) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 34638441930791) (lf 9150621013826612281444) (lf 34638441930791) (lf 34638441930791)) (node (lf 9076798001593970114710) (lf 7453151215494289850380) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3244331)) (node (node (lf 819742003734659206) (lf 16107159664) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1597507) (lf 137998776467478) (lf 1597507) (lf 1597507)) (node (lf 1603338648727339044) (lf 855765297222058004) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3359079)) (node (node (lf 6778429477) (lf 864790092957876276) (lf 6778429477) (lf 6778429477)) (node (lf 12101532535098123534404) (lf 1130507971886301232) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 131957436235982) (lf 747687705076613156) (lf 131957436235982) (lf 131957436235982)) (lf 94567329153068))) (node (node (node (lf 873787397950750854) (lf 116558702215196) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 4228243499) (lf 105561572851776) (lf 4228243499) (lf 4228243499)) (node (lf 6107619411) (lf 6272640657369000624136) (lf 6107619411) (lf 6107619411)) (node (lf 3162371) (lf 1071975465952804952) (lf 3162371) (lf 3162371))) (node (node (lf 1695879) (lf 116561655005256) (lf 1695879) (lf 1695879)) (node (lf 9076653868811560468630) (lf 137997836304392) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564368585) (lf 747674506507845644) (lf 14564368585) (lf 14564368585)) (lf 3309887)) (node (node (lf 1286173) (lf 864776898818342940) (lf 1286173) (lf 1286173)) (node (lf 55531042054213) (lf 137999715434528) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407143526567) (lf 972858890352525332) (lf 131407143526567) (lf 131407143526567)) (lf 3416479)) (node (node (lf 127005875298467) (lf 8486340043499488362550) (lf 127005875298467) (lf 127005875298467)) (node (lf 58829979607107) (lf 1130514569895690302) (lf 58829979607107) (lf 58829979607107)) (node (lf 811091) (lf 792724797640802342) (lf 811091) (lf 811091)) (lf 1116992772206690358))) (node (node (node (lf 1368199) (lf 126455380754476) (lf 1368199) (lf 1368199)) (node (lf 132503030833297) (lf 109959619362888) (lf 132503030833297) (lf 132503030833297)) (node (lf 1531272257522401300) (lf 891787497708126216) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3195149)) (node (node (lf 1204243) (lf 136353133035596) (lf 1204243) (lf 1204243)) (node (lf 1126004372998078634) (lf 137997836943368) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1810645) (lf 7305793435686459179020) (lf 1810645) (lf 1810645)) (lf 3195211)) (node (node (lf 4228112411) (lf 9150395803058917769260) (lf 4228112411) (lf 4228112411)) (node (lf 1026937276696404162) (lf 1130507971080994852) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7047274569) (lf 7305766419586253045782) (lf 7047274569) (lf 7047274569)) (lf 14630871130)) (node (node (lf 3288637449) (lf 981884782781349942) (lf 3288637449) (lf 3288637449)) (node (lf 13758980237) (lf 138001997692998) (lf 13758980237) (lf 13758980237)) (node (lf 1859763) (lf 7453376409769309945894) (lf 1859763) (lf 1859763)) (lf 1035933476472012864))) (node (node (node (lf 614411) (lf 102266795671606) (lf 614411) (lf 614411)) (node (lf 12282388643) (lf 1080980467258097748) (lf 12282388643) (lf 12282388643)) (node (lf 52232641372183) (lf 909801898499457032) (lf 52232641372183) (lf 52232641372183)) (lf 3277079)) (node (node (lf 117108525670547) (lf 125358956118106) (lf 117108525670547) (lf 117108525670547)) (node (lf 106115691372703) (lf 1130525561656688652) (lf 106115691372703) (lf 106115691372703)) (node (lf 1827037) (lf 909808493555564564) (lf 1827037) (lf 1827037)) (lf 3227993)) (node (node (lf 2885984291) (lf 918828890439909420) (lf 2885984291) (lf 2885984291)) (node (lf 7896134315035445444742) (lf 1130514568285077542) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15906676909) (lf 891803990382395418) (lf 15906676909) (lf 15906676909)) (lf 918820095219302428)) (node (node (lf 90068884478223274941366282) (lf 9150485882748046737466) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449731143) (lf 7010393326728413020168) (lf 7449731143) (lf 7449731143)) (node (lf 16712130791) (lf 891809490222497840) (lf 16712130791) (lf 16712130791)) (lf 1117004867103031372)))) (node (node (node (node (lf 548899) (lf 9329164394) (lf 548899) (lf 548899)) (node (lf 130304007577741) (lf 900825487046672448) (lf 130304007577741) (lf 130304007577741)) (node (lf 1679505) (lf 738665108095582216) (lf 1679505) (lf 1679505)) (node (lf 1941725) (lf 891820485338775620) (lf 1941725) (lf 1941725))) (node (node (lf 253969) (lf 131953878499386) (lf 253969) (lf 253969)) (node (lf 93696104730989123407855654) (lf 1117018060370149476) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 66526426882121) (lf 8781316788803793485836) (lf 66526426882121) (lf 66526426882121)) (lf 3522861)) (node (node (lf 7896026205551422750854) (lf 9150359765465805717532) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 13356277955) (lf 137999849668634) (lf 13356277955) (lf 13356277955)) (node (lf 1099008066820260036) (lf 81370840236052) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3457387)) (node (node (lf 125906229436579) (lf 918833288486420532) (lf 125906229436579) (lf 125906229436579)) (node (lf 14564270279) (lf 1130525564072607792) (lf 14564270279) (lf 14564270279)) (node (lf 131957436235982) (lf 792723701350400036) (lf 131957436235982) (lf 131957436235982)) (lf 98965375500340))) (node (node (node (lf 4630585349) (lf 126454307012636) (lf 4630585349) (lf 4630585349)) (node (lf 7449600047) (lf 9150503904843137646664) (lf 7449600047) (lf 7449600047)) (node (lf 14295916691) (lf 7305658325498614562824) (lf 14295916691) (lf 14295916691)) (lf 3227907)) (node (node (lf 1140957193) (lf 126457259802696) (lf 1140957193) (lf 1140957193)) (node (lf 4362543159) (lf 1130496974085505032) (lf 4362543159) (lf 4362543159)) (node (lf 1794139) (lf 891789696731185164) (lf 1794139) (lf 1794139)) (lf 3195205)) (node (node (lf 18143888187405) (lf 9150485866255372320796) (lf 18143888187405) (lf 18143888187405)) (node (lf 97926681115941660810297348) (lf 16844783648) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 135805189808295) (lf 82467130392598) (lf 135805189808295) (lf 135805189808295)) (lf 10470088732)) (node (node (lf 126456052375686) (lf 8486367065097252634678) (lf 126456052375686) (lf 126456052375686)) (node (lf 99740291233317385788735498) (lf 1130534361105285182) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023669) (lf 891803990382542886) (lf 2023669) (lf 2023669)) (lf 981886982677020730))) (node (node (node (lf 4899086345) (lf 100067638165556) (lf 4899086345) (lf 4899086345)) (node (lf 131953275011216) (lf 9150539935839179931724) (lf 131953275011216) (lf 131953275011216)) (node (lf 121510599237829) (lf 7453340364479616499720) (lf 121510599237829) (lf 121510599237829)) (lf 3211535)) (node (node (lf 1812127763) (lf 125358553464916) (lf 1812127763) (lf 1812127763)) (node (lf 1564735) (lf 1130485979237498892) (lf 1564735) (lf 1564735)) (node (lf 14832803997) (lf 909804097522712588) (lf 14832803997) (lf 14832803997)) (lf 3440973)) (node (node (lf 6375858207) (lf 7379535393577343860780) (lf 6375858207) (lf 6375858207)) (node (lf 56629748359235) (lf 1130514568150859812) (lf 56629748359235) (lf 56629748359235)) (node (lf 8121032805) (lf 8191246163922941165590) (lf 8121032805) (lf 8121032805)) (lf 1138794)) (node (node (lf 7046733833) (lf 1080963973644107830) (lf 7046733833) (lf 7046733833)) (node (lf 14832738501) (lf 138002266128458) (lf 14832738501) (lf 14832738501)) (node (lf 2007269) (lf 8781559997477323096102) (lf 2007269) (lf 2007269)) (lf 1116998270033264704))) (node (node (node (lf 1155085) (lf 116560447045686) (lf 1155085) (lf 1155085)) (node (lf 6863008549520194945170) (lf 981902374967394390) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 119311441649815) (lf 1071931485487693832) (lf 119311441649815) (lf 119311441649815)) (lf 3195163)) (node (node (lf 116558702747794) (lf 136354072559706) (lf 116558702747794) (lf 116558702747794)) (node (lf 105565935583390) (lf 137998775877654) (lf 105565935583390) (lf 105565935583390)) (node (lf 6913040483) (lf 738671705165398036) (lf 6913040483) (lf 6913040483)) (lf 3473755)) (node (node (lf 12013838499) (lf 9150566939844758159404) (lf 12013838499) (lf 12013838499)) (node (lf 8486466157489704943750) (lf 1130534359494672422) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129856929895) (lf 118753161838618) (lf 62129856929895) (lf 62129856929895)) (lf 1035913685531148316)) (node (node (lf 94569476931722) (lf 9150539925943575281722) (lf 94569476931722) (lf 94569476931722)) (node (lf 1827023) (lf 6051198663690790535176) (lf 1827023) (lf 1827023)) (node (lf 16577781943) (lf 999903577189630008) (lf 16577781943) (lf 16577781943)) (lf 981902375839809622)))) (node (node (node (node (lf 1335431) (lf 136348502573176) (lf 1335431) (lf 1335431)) (node (lf 1062946280693907596) (lf 9150548936441364922432) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16174882961) (lf 891787497707880456) (lf 16174882961) (lf 16174882961)) (node (lf 8523604031) (lf 1071964470836527172) (lf 8523604031) (lf 8523604031))) (node (node (lf 81605370723245044590002182) (lf 116561118134336) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 105015642742935) (lf 1117019159881777254) (lf 105015642742935) (lf 105015642742935)) (node (lf 12691900403601495457864) (lf 747674506507796492) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 3424565)) (node (node (lf 50029725442067) (lf 8486322014807327686684) (lf 50029725442067) (lf 50029725442067)) (node (lf 13624729795) (lf 138001460477978) (lf 13624729795) (lf 13624729795)) (node (lf 1099008066820014244) (lf 7969876226739257507860) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3359091)) (node (node (lf 125356406513826) (lf 1026919679543509044) (lf 125356406513826) (lf 125356406513826)) (node (lf 14564270217) (lf 138002265882680) (lf 14564270217) (lf 14564270217)) (node (lf 7584210993) (lf 891802893152731172) (lf 7584210993) (lf 7584210993)) (lf 837769590141796359))) (node (node (node (lf 4630814725) (lf 10470015004) (lf 4630814725) (lf 4630814725)) (node (lf 4362477613) (lf 9150566955237920948296) (lf 4362477613) (lf 4362477613)) (node (lf 14698569923) (lf 7010528434717234380808) (lf 14698569923) (lf 14698569923)) (lf 3318163)) (node (node (lf 3288473609) (lf 13422805064) (lf 3288473609) (lf 3288473609)) (node (lf 66524816023605) (lf 1130507969201946632) (lf 66524816023605) (lf 66524816023605)) (node (lf 9224371956933029675210) (lf 7453223273088327909388) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3211591)) (node (node (lf 120956816359564) (lf 981870487788011548) (lf 120956816359564) (lf 120956816359564)) (node (lf 125907840311491) (lf 138002265882656) (lf 125907840311491) (lf 125907840311491)) (node (lf 1108012517094375590) (lf 999881586956779542) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 12214919222)) (node (node (lf 7046750245) (lf 900819989488533558) (lf 7046750245) (lf 7046750245)) (node (lf 981897982156300426) (lf 1130522266879852612) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2056439) (lf 91266444886054) (lf 2056439) (lf 2056439)) (lf 1116994971498381370))) (node (node (node (lf 109960827576454) (lf 116560312827956) (lf 109960827576454) (lf 109960827576454)) (node (lf 3691421747) (lf 112158642618444) (lf 3691421747) (lf 3691421747)) (node (lf 9003002018649834406036) (lf 7969876220142187741192) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3326223)) (node (node (lf 12013723795) (lf 14228111444) (lf 12013723795) (lf 12013723795)) (node (lf 69823350956087) (lf 1130494775330652172) (lf 69823350956087) (lf 69823350956087)) (node (lf 12913148743045081579550) (lf 7305586274501646270484) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3391829)) (node (node (lf 122058542669974) (lf 7896071249239915102252) (lf 122058542669974) (lf 122058542669974)) (node (lf 98531217785703672605851654) (lf 1130496976098770982) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8121032777) (lf 3758358554) (lf 8121032777) (lf 8121032777)) (lf 16644137080)) (node (node (lf 7046897673) (lf 7379562422871689527354) (lf 7046897673) (lf 7046897673)) (node (lf 15906480269) (lf 1130534363252768862) (lf 15906480269) (lf 15906480269)) (node (lf 8523817079) (lf 93465468141610) (lf 8523817079) (lf 8523817079)) (lf 954873077803057159))) (node (node (node (lf 80999653353768227677749252) (lf 126456051843126) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1387137825643986964) (lf 1035947768177016922) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 118211661586583) (lf 6051198665889813790732) (lf 118211661586583) (lf 118211661586583)) (lf 3211553)) (node (node (lf 1237015) (lf 136354743648356) (lf 1237015) (lf 1237015)) (node (lf 35738356228129) (lf 1130500273559961622) (lf 35738356228129) (lf 35738356228129)) (node (lf 15369789635) (lf 882786895388737556) (lf 15369789635) (lf 15369789635)) (lf 3318163)) (node (node (lf 15235080355) (lf 94566456573996) (lf 15235080355) (lf 15235080355)) (node (lf 40136939708425) (lf 1130511270018580522) (lf 40136939708425) (lf 40136939708425)) (node (lf 69826438324327) (lf 118754235842586) (lf 69826438324327) (lf 69826438324327)) (lf 85771236130844)) (node (node (lf 1417261) (lf 981886980462428218) (lf 1417261) (lf 1417261)) (node (lf 16040714443) (lf 7305577260705321746440) (lf 16040714443) (lf 16040714443)) (node (lf 8121032793) (lf 107759119401016) (lf 8121032793) (lf 8121032793)) (lf 119856096428122))))) (node (node (node (node (node (lf 155653) (lf 1117018060974129252) (lf 155653) (lf 155653)) (node (lf 1351106279510458404) (lf 1035930177333149754) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1695945) (lf 675614712641273864) (lf 1695945) (lf 1695945)) (node (lf 16712122612) (lf 972888576092618808) (lf 16712122612) (lf 16712122612))) (node (node (lf 112710479126669) (lf 105565599039546) (lf 112710479126669) (lf 112710479126669)) (node (lf 1098977826827436180) (lf 1080983765792981082) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9076798002144061571222) (lf 7010429357724455305228) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3260711)) (node (node (lf 100615985488019) (lf 15436071014) (lf 100615985488019) (lf 100615985488019)) (node (lf 1581246) (lf 1130512368188047382) (lf 1581246) (lf 1581246)) (node (lf 1876069) (lf 747678905762365460) (lf 1876069) (lf 1876069)) (lf 3457381)) (node (node (lf 6778298403) (lf 8855256909476329340980) (lf 6778298403) (lf 6778298403)) (node (lf 48933166948361) (lf 138000118644778) (lf 48933166948361) (lf 48933166948361)) (node (lf 110620845065368920025317422) (lf 108858631045152) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 94567328989228))) (node (node (node (lf 1335443) (lf 105563585773596) (lf 1335443) (lf 1335443)) (node (lf 4228259887) (lf 1035933475868033088) (lf 4228259887) (lf 4228259887)) (node (lf 6107603027) (lf 738665109437841416) (lf 6107603027) (lf 6107603027)) (node (lf 991345) (lf 999907975907491910) (lf 991345) (lf 991345))) (node (node (lf 1302667) (lf 136352327729216) (lf 1302667) (lf 1302667)) (node (lf 1107989974220161174) (lf 1130480481410842632) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 14564384969) (lf 909804095509053452) (lf 14564384969) (lf 14564384969)) (lf 3440955)) (node (node (lf 85232590831888008332066826) (lf 9150422815860589019164) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1613893) (lf 138003608223770) (lf 1613893) (lf 1613893)) (node (lf 61029808136231) (lf 7969903248337021779988) (lf 61029808136231) (lf 61029808136231)) (lf 3539321)) (node (node (lf 3691372583) (lf 1116991672091082804) (lf 3691372583) (lf 3691372583)) (node (lf 50032947060803) (lf 138004682096696) (lf 50032947060803) (lf 50032947060803)) (node (lf 974947) (lf 7453250308979743342630) (lf 974947) (lf 974947)) (lf 1026920779659116598))) (node (node (node (lf 581639) (lf 117659287601196) (lf 581639) (lf 581639)) (node (lf 91882494649641645491191824) (lf 8855473093253559795784) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1531272257522516036) (lf 792708308187611144) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3260681)) (node (node (lf 11879456905) (lf 126457528238156) (lf 11879456905) (lf 11879456905)) (node (lf 1414164371814629418) (lf 1103500665089097736) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1810651) (lf 765688909446594572) (lf 1810651) (lf 1810651)) (lf 3408201)) (node (node (lf 4228128799) (lf 1080949679992946716) (lf 4228128799) (lf 4228128799)) (node (lf 125908377247941) (lf 1130496975964553252) (lf 125908377247941) (lf 125908377247941)) (node (lf 62129454243913) (lf 747680008495218710) (lf 62129454243913) (lf 62129454243913)) (lf 13691347020)) (node (node (lf 7046897703) (lf 8486484158687564480566) (lf 7046897703) (lf 7046897703)) (node (lf 182524098199620) (lf 1130522267014070342) (lf 182524098199620) (lf 182524098199620)) (node (lf 2056403) (lf 855775195645329446) (lf 2056403) (lf 2056403)) (lf 963875882433953856))) (node (node (node (lf 106507) (lf 131953475846196) (lf 106507) (lf 106507)) (node (lf 12148170915) (lf 1035944470984310868) (lf 12148170915) (lf 12148170915)) (node (lf 52232775721031) (lf 8191246156226359771144) (lf 52232775721031) (lf 52232775721031)) (lf 3162391)) (node (node (lf 10182981046450943836164) (lf 131955757547606) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 96114251527134608856825886) (lf 1130511268005314572) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 14967038111) (lf 81367618764820) (lf 14967038111) (lf 14967038111)) (lf 3359063)) (node (node (lf 1297071879269629968) (lf 9150485875051465343020) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 127007083520195) (lf 1130511269750145062) (lf 127007083520195) (lf 127007083520195)) (node (lf 16175177933) (lf 765703198936973338) (lf 16175177933) (lf 16175177933)) (lf 837755301926486044)) (node (node (lf 58827831894059) (lf 864793390150582330) (lf 58827831894059) (lf 58827831894059)) (node (lf 6375989323) (lf 630578716770140168) (lf 6375989323) (lf 6375989323)) (node (lf 8523800663) (lf 7969876242132420296752) (lf 8523800663) (lf 8523800663)) (lf 981896878281670732)))) (node (node (node (node (lf 155659) (lf 1117019160754192486) (lf 155659) (lf 155659)) (node (lf 130303739125925) (lf 1080966173606936634) (lf 130303739125925) (lf 130303739125925)) (node (lf 16174915785) (lf 7969669054559328321544) (lf 16174915785) (lf 16174915785)) (node (lf 2056379) (lf 891817186803892286) (lf 2056379) (lf 2056379))) (node (node (lf 918828891648401546) (lf 119859250413626) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 34638441930775) (lf 1117018059967381604) (lf 34638441930775) (lf 34638441930775)) (node (lf 1777753) (lf 7969660049559096819724) (lf 1777753) (lf 1777753)) (lf 3260715)) (node (node (lf 963857191810515078) (lf 16644030584) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4765294659) (lf 1130534358420930582) (lf 4765294659) (lf 4765294659)) (node (lf 1603336999258325028) (lf 882786895388934164) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3457383)) (node (node (lf 55528894341157) (lf 9150485879449511854132) (lf 55528894341157) (lf 55528894341157)) (node (lf 12101532535098123517960) (lf 1130511270421233712) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 16108085478) (lf 8781397866791225835556) (lf 16108085478) (lf 16108085478)) (lf 819754097288069172))) (node (node (node (lf 872488965) (lf 117658213859356) (lf 872488965) (lf 872488965)) (node (lf 7449468971) (lf 9150666030031676768320) (lf 7449468971) (lf 7449468971)) (node (lf 14430150867) (lf 6494001586253917896712) (lf 14430150867) (lf 14430150867)) (lf 3187075)) (node (node (lf 1695903) (lf 117661166649416) (lf 1695903) (lf 1695903)) (node (lf 35737953558581) (lf 137997836353544) (lf 35737953558581) (lf 35737953558581)) (node (lf 16711885013) (lf 765688905285763084) (lf 16711885013) (lf 16711885013)) (lf 3350935)) (node (node (lf 18143888236565) (lf 7896107269240841109532) (lf 18143888236565) (lf 18143888236565)) (node (lf 55531042086981) (lf 137999849668640) (lf 55531042086981) (lf 55531042086981)) (node (lf 127008828350631) (lf 8781623037976501747732) (lf 127008828350631) (lf 127008828350631)) (lf 3383707)) (node (node (lf 100066766635142) (lf 837769593363054646) (lf 100066766635142) (lf 100066766635142)) (node (lf 99739700883462732043010058) (lf 1130522266477199422) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 811059) (lf 792724800862027814) (lf 811059) (lf 811059)) (lf 1116992772475125814))) (node (node (node (lf 1630343) (lf 131952938975276) (lf 1630343) (lf 1630343)) (node (lf 132504104607889) (lf 9150666034429723279432) (lf 132504104607889) (lf 132504104607889)) (node (lf 119311307530437) (lf 972852292208754696) (lf 119311307530437) (lf 119311307530437)) (lf 3244301)) (node (node (lf 1543675923) (lf 13691240524) (lf 1543675923) (lf 1543675923)) (node (lf 137451705688242) (lf 1130534357481406472) (lf 137451705688242) (lf 137451705688242)) (node (lf 1810637) (lf 882782499758440460) (lf 1810637) (lf 1810637)) (lf 3244363)) (node (node (lf 6375596059) (lf 810742499382820908) (lf 6375596059) (lf 6375596059)) (node (lf 1026937276964839618) (lf 1130511269615927332) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 62129454227529) (lf 8191210135125922136086) (lf 62129454227529) (lf 62129454227529)) (lf 15301959780)) (node (node (lf 7046832165) (lf 1035927976967716918) (lf 7046832165) (lf 7046832165)) (node (lf 112713566560397) (lf 1130534361642156102) (lf 112713566560397) (lf 112713566560397)) (node (lf 1728691) (lf 7969885243834116915238) (lf 1728691) (lf 1728691)) (lf 1035933476740448320))) (node (node (node (lf 1155211) (lf 105565330604086) (lf 1155211) (lf 1155211)) (node (lf 12282388627) (lf 1117009264277127252) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038939215151174) (lf 8191327221019652587528) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3293463)) (node (node (lf 117110136283283) (lf 126458467762266) (lf 117110136283283) (lf 117110136283283)) (node (lf 105015911309471) (lf 137998105378828) (lf 105015911309471) (lf 105015911309471)) (node (lf 1827033) (lf 972858889278275604) (lf 1827033) (lf 1827033)) (lf 3277145)) (node (node (lf 2886000675) (lf 954857687458938924) (lf 2886000675) (lf 2886000675)) (node (lf 8486430125394151096454) (lf 1130522264866586662) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906480301) (lf 909818389160312858) (lf 15906480301) (lf 15906480301)) (lf 954848892238331932)) (node (node (lf 90068884532267570048622602) (lf 900822188511789114) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7449862223) (lf 5534689829625983565832) (lf 7449862223) (lf 7449862223)) (node (lf 16712130775) (lf 1071953475720249392) (lf 16712130775) (lf 16712130775)) (lf 112159515197516)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1117024658312331376) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130303739076749) (lf 918839885556187200) (lf 130303739076749) (lf 130303739076749)) (node (lf 16174915729) (lf 765686706262458376) (lf 16174915729) (lf 16174915729)) (node (lf 137455329968348) (lf 8191327254005001420868) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 385041) (lf 136351925076026) (lf 385041) (lf 385041)) (node (lf 93696104703966975552176150) (lf 1080990361923174502) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 66526426865737) (lf 6124994649384040972300) (lf 66526426865737) (lf 66526426865737)) (lf 3309873)) (node (node (lf 32437673631771) (lf 8486313007608072929308) (lf 32437673631771) (lf 32437673631771)) (node (lf 13624713411) (lf 138000118136858) (lf 13624713411) (lf 13624713411)) (node (lf 1099008066820260004) (lf 7305766418486741418004) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3285391)) (node (node (lf 125906229502117) (lf 954862085505450036) (lf 125906229502117) (lf 125906229502117)) (node (lf 13490512009) (lf 138000521297968) (lf 13490512009) (lf 13490512009)) (node (lf 16040902862) (lf 972867685371543588) (lf 16040902862) (lf 16040902862)) (lf 1116991672695062580))) (node (node (node (lf 1409392645) (lf 10469851164) (lf 1409392645) (lf 1409392645)) (node (lf 1450033) (lf 954873079279550536) (lf 1450033) (lf 1450033)) (node (lf 14698602707) (lf 7453232278088559411208) (lf 14698602707) (lf 14698602707)) (lf 3252619)) (node (node (lf 2214731789) (lf 13422641224) (lf 2214731789) (lf 2214731789)) (node (lf 66524816023607) (lf 1130500272620437512) (lf 66524816023607) (lf 66524816023607)) (node (lf 52232909840411) (lf 909804095509102604) (lf 52232909840411) (lf 52232909840411)) (lf 3227973)) (node (node (lf 10537304204) (lf 900805695837372444) (lf 10537304204) (lf 10537304204)) (node (lf 117111478853827) (lf 138001460477984) (lf 117111478853827) (lf 117111478853827)) (node (lf 1108016365720846534) (lf 855766396733440022) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 10470121500)) (node (node (lf 3288653861) (lf 864791191127326774) (lf 3288653861) (lf 3288653861)) (node (lf 113813212455107) (lf 1130512371275055172) (lf 113813212455107) (lf 113813212455107)) (node (lf 2056437) (lf 909818389160460326) (lf 2056437) (lf 2056437)) (lf 1035930178205564986))) (node (node (node (lf 9740205138888510980100) (lf 105565196386356) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1080969475564863632) (lf 954875279644983372) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 119311307415701) (lf 855758702970912776) (lf 119311307415701) (lf 119311307415701)) (lf 3244303)) (node (node (lf 10134659219) (lf 126458065109076) (lf 10134659219) (lf 10134659219)) (node (lf 35738356244535) (lf 137998104739852) (lf 35738356244535) (lf 35738356244535)) (node (lf 14832738461) (lf 675621309711040532) (lf 14832738461) (lf 14832738461)) (lf 3457357)) (node (node (lf 12819095703) (lf 8043618180232095678508) (lf 12819095703) (lf 12819095703)) (node (lf 47834058006599) (lf 1130525563267301412) (lf 47834058006599) (lf 47834058006599)) (node (lf 7047258185) (lf 90162369658906) (lf 7047258185) (lf 7047258185)) (lf 16107233392)) (node (node (lf 3825606665) (lf 100064014712886) (lf 3825606665) (lf 3825606665)) (node (lf 15906480325) (lf 1130534361910591562) (lf 15906480325) (lf 15906480325)) (node (lf 2007253) (lf 972868785957175334) (lf 2007253) (lf 2007253)) (lf 105562176995392))) (node (node (node (lf 24740152582149) (lf 117659958689846) (lf 24740152582149) (lf 24740152582149)) (node (lf 1482805) (lf 1080981566769725526) (lf 1482805) (lf 1482805)) (node (lf 135804250415255) (lf 5534689831825006821388) (lf 135804250415255) (lf 135804250415255)) (lf 3244315)) (node (node (lf 116560313360530) (lf 14630764634) (lf 116560313360530) (lf 116560313360530)) (node (lf 105565935550622) (lf 1130493676490096662) (lf 105565935550622) (lf 105565935550622)) (node (lf 7181475939) (lf 747678904554356756) (lf 7181475939) (lf 7181475939)) (lf 3162463)) (node (node (lf 15235063971) (lf 981879285223211052) (lf 15235063971) (lf 15235063971)) (node (lf 1646665) (lf 1130500274902138922) (lf 1646665) (lf 1646665)) (node (lf 69826572574827) (lf 6979780634) (lf 69826572574827) (lf 69826572574827)) (lf 85771235967004)) (node (node (lf 102266125508746) (lf 963872581952913466) (lf 102266125508746) (lf 102266125508746)) (node (lf 1958095) (lf 666607515399782408) (lf 1958095) (lf 1958095)) (node (lf 16577650871) (lf 104460584468536) (lf 16577650871) (lf 16577650871)) (lf 1026940571136852058)))) (node (node (node (node (lf 1597575) (lf 136348771008632) (lf 1597575) (lf 1597575)) (node (lf 1062944631225090188) (lf 963875881829974080) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1974417) (lf 972852292208508936) (lf 1974417) (lf 1974417)) (node (lf 69826438225983) (lf 909835983359918150) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1187979) (lf 117660629778496) (lf 1187979) (lf 1187979)) (node (lf 135802505322647) (lf 1117024657037197418) (lf 135802505322647) (lf 135802505322647)) (node (lf 1549304248486494280) (lf 765688905285713932) (lf 1549304248486494280) (lf 1549304248486494280)) (lf 3473717)) (node (node (lf 50031738724379) (lf 819740901202378780) (lf 50031738724379) (lf 50031738724379)) (node (lf 14161600707) (lf 138001863180314) (lf 14161600707) (lf 14161600707)) (node (lf 1892455) (lf 7453376399873705295892) (lf 1892455) (lf 1892455)) (lf 3252619)) (node (node (lf 1026919682631049378) (lf 1035926878798266420) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 972888033719779464) (lf 138003205521464) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16175194349) (lf 972867686445547556) (lf 16175194349) (lf 16175194349)) (lf 837769595577647158))) (node (node (node (lf 1105927) (lf 98967589650476) (lf 1105927) (lf 1105927)) (node (lf 7583703085) (lf 981894678385999944) (lf 7583703085) (lf 7583703085)) (node (lf 14698569875) (lf 7305676339897124077576) (lf 14698569875) (lf 14698569875)) (lf 3350935)) (node (node (lf 3288604689) (lf 116561923440716) (lf 3288604689) (lf 3288604689)) (node (lf 8120639541) (lf 1130511267736879112) (lf 8120639541) (lf 8120639541)) (node (lf 1126021967399051474) (lf 738667311682322444) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3227975)) (node (node (lf 120956816359564) (lf 9150566931048665137180) (lf 120956816359564) (lf 120956816359564)) (node (lf 125908377182403) (lf 138003608223776) (lf 125908377182403) (lf 125908377182403)) (node (lf 1108016365720617126) (lf 82470351618070) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 12483387450)) (node (node (lf 3825606695) (lf 8486421108292781178934) (lf 3825606695) (lf 3825606695)) (node (lf 981896882577490058) (lf 1130525565414785092) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2023651) (lf 1071947978161717286) (lf 2023651) (lf 2023651)) (lf 102263642112058))) (node (node (node (lf 13422895238) (lf 117659824472116) (lf 13422895238) (lf 13422895238)) (node (lf 3959857203) (lf 1080976069211586636) (lf 3959857203) (lf 3959857203)) (node (lf 9002984002601856041108) (lf 8191237149027105013768) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3178773)) (node (node (lf 14161207443) (lf 119861129461846) (lf 14161207443) (lf 14161207443)) (node (lf 69823350956079) (lf 1130496974353940492) (lf 69823350956079) (lf 69823350956079)) (node (lf 12913288357382577569822) (lf 675621314945531924) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3424597)) (node (node (lf 10625612834976808796176) (lf 8043645201829859950636) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 98531217821732469624815622) (lf 1130500274633703462) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 61030076604459) (lf 107756703186970) (lf 61030076604459) (lf 61030076604459)) (lf 1106046)) (node (node (lf 1400875) (lf 7527136375461634375738) (lf 1400875) (lf 1400875)) (node (lf 121509793800333) (lf 138004682096744) (lf 121509793800333) (lf 121509793800333)) (node (lf 8121147495) (lf 972870984980430890) (lf 8121147495) (lf 8121147495)) (lf 981894679258415176))) (node (node (node (lf 81000833945388945089052676) (lf 12214681654) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1387139475112755220) (lf 8855473103149164445786) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 135804653068487) (lf 6124985642184786214924) (lf 135804653068487) (lf 135804653068487)) (lf 3244321)) (node (node (lf 10256632915856606773254) (lf 15301853284) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 35738356162593) (lf 137998776074262) (lf 35738356162593) (lf 35738356162593)) (node (lf 15369789603) (lf 891794094777696276) (lf 15369789603) (lf 15369789603)) (lf 3514795)) (node (node (lf 12013887651) (lf 9150666019036560490540) (lf 12013887651) (lf 12013887651)) (node (lf 57730333745223) (lf 1130512369530224682) (lf 57730333745223) (lf 57730333745223)) (node (lf 61030076833871) (lf 91263223513120) (lf 61030076833871) (lf 61030076833871)) (lf 837764098019508268)) (node (node (lf 26941055131685) (lf 981886981804605498) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966972615) (lf 7453151213295266594824) (lf 14966972615) (lf 14966972615)) (node (lf 8120901689) (lf 972886377069330488) (lf 8120901689) (lf 8120901689)) (lf 1117012563684425818))))) (node (node (node (node (node (lf 286725) (lf 1117018061242564708) (lf 286725) (lf 286725)) (node (lf 97318390292645) (lf 1080966172667363386) (lf 97318390292645) (lf 97318390292645)) (node (lf 16174932169) (lf 6124994647185017716744) (lf 16174932169) (lf 16174932169)) (node (lf 136905708437720) (lf 111057654333496) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 112711552966797) (lf 109963645616186) (lf 112711552966797) (lf 112711552966797)) (node (lf 134152566636692) (lf 1035953265735155812) (lf 134152566636692) (lf 134152566636692)) (node (lf 9076770979996205891734) (lf 7231790286609372577804) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3309863)) (node (node (lf 118209782145171) (lf 16643981418) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953567408) (lf 1130514567211335702) (lf 12953567408) (lf 12953567408)) (node (lf 57731139018789) (lf 7305676346494193844244) (lf 57731139018789) (lf 57731139018789)) (lf 3506533)) (node (node (lf 3557138469) (lf 819754096684089396) (lf 3557138469) (lf 3557138469)) (node (lf 57729259970569) (lf 1130534359763107882) (lf 57729259970569) (lf 57729259970569)) (node (lf 110621361578709332299202606) (lf 6494001601647080685604) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 1116987274648551468))) (node (node (node (lf 1597587) (lf 109961632350236) (lf 1597587) (lf 1597587)) (node (lf 7449485359) (lf 1080969471202246720) (lf 7449485359) (lf 7449485359)) (node (lf 5704933443) (lf 738665112659066888) (lf 5704933443) (lf 5704933443)) (node (lf 991297) (lf 1071967769371410506) (lf 991297) (lf 991297))) (node (node (lf 1695883) (lf 12885934144) (lf 1695883) (lf 1695883)) (node (lf 1107986125593821334) (lf 1130484879457419272) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 16711885015) (lf 972854491231764492) (lf 16711885015) (lf 16711885015)) (lf 3244351)) (node (node (lf 85232590957989897477251082) (lf 8043645193033766928412) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 46734412161093) (lf 16845176858) (lf 46734412161093) (lf 46734412161093)) (node (lf 108203214782563847118798886) (lf 8191264177221939052564) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3187075)) (node (node (lf 6912663591) (lf 7084387493895012302902) (lf 6912663591) (lf 6912663591)) (node (lf 58829979623499) (lf 1130511271360757822) (lf 58829979623499) (lf 58829979623499)) (node (lf 974931) (lf 8191120071929467584550) (lf 974931) (lf 974931)) (lf 1035927979182309430))) (node (node (node (lf 1122439) (lf 119858310889516) (lf 1122439) (lf 1122439)) (node (lf 106114751766673) (lf 9150620998433449492552) (lf 106114751766673) (lf 106114751766673)) (node (lf 1531272257522515988) (lf 855758700152291336) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3326217)) (node (node (lf 1187977) (lf 13691076684) (lf 1187977) (lf 1187977)) (node (lf 1414164371814629402) (lf 1130522262853320712) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14832853205) (lf 792710507210866700) (lf 14832853205) (lf 14832853205)) (lf 3457353)) (node (node (lf 6375612447) (lf 1116978477548781596) (lf 6375612447) (lf 6375612447)) (node (lf 954875284611965122) (lf 1130500274499485732) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 7584161895) (lf 855766396733685782) (lf 7584161895) (lf 7584161895)) (lf 14228217940)) (node (node (lf 7046750217) (lf 981884781439172662) (lf 7046750217) (lf 7046750217)) (node (lf 1495237412451287052) (lf 1130525565549002822) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2056371) (lf 7305793449980110340134) (lf 2056371) (lf 2056371)) (lf 981890281211904064))) (node (node (node (lf 221195) (lf 136351522422836) (lf 221195) (lf 221195)) (node (lf 12148170899) (lf 116556689129556) (lf 12148170899) (lf 12148170899)) (node (lf 52232775720983) (lf 891787499989942280) (lf 52232775720983) (lf 52232775720983)) (lf 3211543)) (node (node (lf 10182981059645553156100) (lf 136353804124246) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 106115691405495) (lf 1130512367516958732) (lf 106115691405495) (lf 106115691405495)) (node (lf 1004422578034032798) (lf 882786895388688404) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3424599)) (node (node (lf 1297071879269613584) (lf 900814491930394668) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 127008023060679) (lf 1103490771497566246) (lf 127008023060679) (lf 127008023060679)) (node (lf 16175177901) (lf 91263223513114) (lf 16175177901) (lf 16175177901)) (lf 864776899690758172)) (node (node (lf 58827831861283) (lf 864793391492759610) (lf 58827831861283) (lf 58827831861283)) (node (lf 7449731147) (lf 6124949611188743929864) (lf 7449731147) (lf 7449731147)) (node (lf 8523800631) (lf 882802290967740464) (lf 8523800631) (lf 8523800631)) (lf 1026932874555457612)))) (node (node (node (node (lf 286739) (lf 126453166358630) (lf 286739) (lf 286739)) (node (lf 97318390243469) (lf 1116994970625966138) (lf 97318390243469) (lf 97318390243469)) (node (lf 13758963857) (lf 675614717875765256) (lf 13758963857) (lf 13758963857)) (node (lf 2056429) (lf 7969885260326791331908) (lf 2056429) (lf 2056429))) (node (node (lf 7527046286980976582794) (lf 125356808634426) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 31339772698647) (lf 9150666049822886068324) (lf 31339772698647) (lf 31339772698647)) (node (lf 48934106603593) (lf 8191020978444014092300) (lf 48934106603593) (lf 48934106603593)) (lf 3309867)) (node (node (lf 963870385950048390) (lf 6715389547731715719196) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 5033730115) (lf 16844587034) (lf 5033730115) (lf 5033730115)) (node (lf 1603338648727093284) (lf 891794094777892884) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3359083)) (node (node (lf 99517413499043) (lf 900818889976905780) (lf 99517413499043) (lf 99517413499043)) (node (lf 13490512069) (lf 1130512369932877872) (lf 13490512069) (lf 13490512069)) (node (lf 131957436235982) (lf 765702103586127908) (lf 131957436235982) (lf 131957436235982)) (lf 918833289358835764))) (node (node (node (lf 1409359877) (lf 119857237147676) (lf 1409359877) (lf 1409359877)) (node (lf 4228243495) (lf 1080969472141819968) (lf 4228243495) (lf 4228243495)) (node (lf 14698586323) (lf 747672308692598792) (lf 14698586323) (lf 14698586323)) (lf 3195139)) (node (node (lf 927828394321723526) (lf 119860189937736) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 3825655861) (lf 1130493675550572552) (lf 3825655861) (lf 3825655861)) (node (lf 16711885001) (lf 76969572302860) (lf 16711885001) (lf 16711885001)) (lf 3547567)) (node (node (lf 18143888236557) (lf 8043681221830785957916) (lf 18143888236557) (lf 18143888236557)) (node (lf 97926090784102505085681668) (lf 138000118136864) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 135805726941351) (lf 999880488116797460) (lf 135805726941351) (lf 135805726941351)) (lf 85771235328007)) (node (node (lf 126455045701766) (lf 837769594705231926) (lf 126455045701766) (lf 126455045701766)) (node (lf 99740291179273090748661770) (lf 1130525565012131902) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 679987) (lf 855775192826708006) (lf 679987) (lf 679987)) (lf 864793392365174842))) (node (node (node (lf 1122313) (lf 136350985551916) (lf 1122313) (lf 1122313)) (node (lf 105564995944592) (lf 1080973870188331080) (lf 105564995944592) (lf 105564995944592)) (node (lf 121510330785989) (lf 74773770469384) (lf 121510330785989) (lf 121510330785989)) (lf 3260685)) (node (node (lf 1812111379) (lf 117661971955796) (lf 1812111379) (lf 1812111379)) (node (lf 137451705688234) (lf 1103463281961631756) (lf 137451705688234) (lf 137451705688234)) (node (lf 1810589) (lf 7969885229540465754124) (lf 1810589) (lf 1810589)) (lf 3342667)) (node (node (lf 4228112407) (lf 819749698637578284) (lf 4228112407) (lf 4228112407)) (node (lf 1026937276964864197) (lf 1103490771363348516) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 7584161893) (lf 855766399552307222) (lf 7584161893) (lf 7584161893)) (lf 15436144742)) (node (node (lf 3825508361) (lf 8855473083357955145782) (lf 3825508361) (lf 3825508361)) (node (lf 121509793849485) (lf 1130522267282505802) (lf 121509793849485) (lf 121509793849485)) (node (lf 9224480056518695862450) (lf 891803992664358950) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 105562445267008))) (node (node (node (lf 1400971) (lf 109963377180726) (lf 1400971) (lf 1400971)) (node (lf 12550824099) (lf 981902373625217110) (lf 12550824099) (lf 12550824099)) (node (lf 119311441748119) (lf 972852293282758664) (lf 119311441748119) (lf 119311441748119)) (lf 3326231)) (node (node (lf 117110136348821) (lf 14630600794) (lf 117110136348821) (lf 117110136348821)) (node (lf 864796144299327646) (lf 1130534357749841932) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1810649) (lf 999880487445151764) (lf 1810649) (lf 1810649)) (lf 3342681)) (node (node (lf 11208532131) (lf 963864886713696300) (lf 11208532131) (lf 11208532131)) (node (lf 8486466154191170060422) (lf 1130525563401519142) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1080994217999302828) (lf 999890383049900058) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 981870490002604060)) (node (node (lf 90068884532267569981440010) (lf 8043699252721969889338) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1695947) (lf 666607513386516488) (lf 1695947) (lf 1695947)) (node (lf 16712130743) (lf 882809985133166648) (lf 16712130743) (lf 16712130743)) (lf 1035944471856726100)))) (node (node (node (node (lf 1138823) (lf 131950456062064) (lf 1138823) (lf 1138823)) (node (lf 792728653582860428) (lf 9150539929242110165056) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1974473) (lf 792708304429334536) (lf 1974473) (lf 1974473)) (node (lf 8523735135) (lf 972885278631592004) (lf 8523735135) (lf 8523735135))) (node (node (lf 647185) (lf 12483280954) (lf 647185) (lf 647185)) (node (lf 105015642841255) (lf 1117019159479009382) (lf 105015642841255) (lf 105015642841255)) (node (lf 1549287205854937160) (lf 675616916899020812) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 3375413)) (node (node (lf 50029859676187) (lf 810733703289798684) (lf 50029859676187) (lf 50029859676187)) (node (lf 14161584323) (lf 138000520839194) (lf 14161584323) (lf 14161584323)) (node (lf 1099004218327990436) (lf 855765300040679444) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3309935)) (node (node (lf 98967590576290) (lf 963869284760207412) (lf 98967590576290) (lf 98967590576290)) (node (lf 14564270277) (lf 1130534360165761072) (lf 14564270277) (lf 14564270277)) (node (lf 1974385) (lf 90166933258276) (lf 1974385) (lf 1974385)) (lf 1116991672963498036))) (node (node (node (lf 2483134469) (lf 131951865233436) (lf 2483134469) (lf 2483134469)) (node (lf 3288719405) (lf 9150539933640156676168) (lf 3288719405) (lf 3288719405)) (node (lf 14430134467) (lf 747672311913824264) (lf 14430134467) (lf 14430134467)) (lf 3260675)) (node (node (lf 3288473613) (lf 131954818023496) (lf 3288473613) (lf 3288473613)) (node (lf 8120639543) (lf 134699301666824) (lf 8120639543) (lf 8120639543)) (node (lf 1558297154224275530) (lf 972854491231813644) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3260741)) (node (node (lf 14765236372) (lf 954848891365916700) (lf 14765236372) (lf 14765236372)) (node (lf 125907571876035) (lf 138001863180320) (lf 125907571876035) (lf 125907571876035)) (node (lf 1108016365720846502) (lf 891795194289274902) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 12080701492)) (node (node (lf 3825524773) (lf 9150449851752004452406) (lf 3825524773) (lf 3825524773)) (node (lf 8043708269824413548682) (lf 1130514570298343492) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2007251) (lf 972868784883171366) (lf 2007251) (lf 2007251)) (lf 102263641948218))) (node (node (node (lf 9664798854) (lf 109963242962996) (lf 9664798854) (lf 9664798854)) (node (lf 131954281685136) (lf 9150611993433217990732) (lf 131954281685136) (lf 131954281685136)) (node (lf 121510330671253) (lf 8781505937789120135176) (lf 121510330671253) (lf 121510330671253)) (lf 3260687)) (node (node (lf 12013707411) (lf 131955623329876) (lf 12013707411) (lf 12013707411)) (node (lf 35738356244527) (lf 137998104789004) (lf 35738356244527) (lf 35738356244527)) (node (lf 1826911) (lf 675621310113693716) (lf 1826911) (lf 1826911)) (lf 3490125)) (node (node (lf 14966579351) (lf 837764095804915756) (lf 14966579351) (lf 14966579351)) (node (lf 56630687899719) (lf 137999715991588) (lf 56630687899719) (lf 56630687899719)) (node (lf 8121098345) (lf 91262015504410) (lf 8121098345) (lf 8121098345)) (lf 16107266160)) (node (node (lf 7046897713) (lf 1080963974583681078) (lf 7046897713) (lf 7046897713)) (node (lf 13758931085) (lf 1130534362850115672) (lf 13758931085) (lf 13758931085)) (node (lf 2007221) (lf 1071947978162110502) (lf 2007221) (lf 2007221)) (lf 105562445430848))) (node (node (node (lf 42333143932933) (lf 119858981978166) (lf 42333143932933) (lf 42333143932933)) (node (lf 1387139475112869924) (lf 1117010363788755030) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 122609976631495) (lf 666609712409772044) (lf 122609976631495) (lf 122609976631495)) (lf 3277083)) (node (node (lf 954862087519248530) (lf 126459138850916) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 105015844192414) (lf 1130494776001740822) (lf 105015844192414) (lf 105015844192414)) (node (lf 7181492323) (lf 765693303332274196) (lf 7181492323) (lf 7181492323)) (lf 3211615)) (node (node (lf 11476983971) (lf 1026915281496997932) (lf 11476983971) (lf 11476983971)) (node (lf 48933166964805) (lf 138000118251562) (lf 48933166964805) (lf 48933166964805)) (node (lf 62129856929871) (lf 999903577189629978) (lf 62129856929871) (lf 62129856929871)) (lf 1080949681804935196)) (node (node (lf 837764100167843978) (lf 963872583295090746) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 13893198023) (lf 7010429355525432049672) (lf 13893198023) (lf 13893198023)) (node (lf 1117028512710705334) (lf 891820483057057848) (lf 1117028512710705334) (lf 1117028512710705334)) (lf 1035947770123173978)))) (node (node (node (node (lf 1204363) (lf 94568469331996) (lf 1204363) (lf 1204363)) (node (lf 1062946280693858444) (lf 981890280339488832) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1080977173958426768) (lf 792708304429383688) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 1040505) (lf 8781560015069509140550) (lf 1040505) (lf 1040505))) (node (node (lf 1187975) (lf 125357211287616) (lf 1187975) (lf 1187975)) (node (lf 135801968320663) (lf 131949851967594) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564384981) (lf 76969572253708) (lf 14564384981) (lf 14564384981)) (lf 3522869)) (node (node (lf 50031738740763) (lf 7379535384781250838556) (lf 50031738740763) (lf 50031738740763)) (node (lf 15235342531) (lf 134703462531098) (lf 15235342531) (lf 15235342531)) (node (lf 61029942616135) (lf 7969885233938512265236) (lf 61029942616135) (lf 61029942616135)) (lf 3408249)) (node (node (lf 125356406571173) (lf 1116991671688314932) (lf 125356406571173) (lf 125356406571173)) (node (lf 1663051) (lf 138003608223800) (lf 1663051) (lf 1663051)) (node (lf 16175194289) (lf 1071946878650482724) (lf 16175194289) (lf 16175194289)) (lf 864791193073483830))) (node (node (node (lf 73735) (lf 109962706092076) (lf 73735) (lf 73735)) (node (lf 62126769446957) (lf 8486529204579442917448) (lf 62126769446957) (lf 62126769446957)) (node (lf 8043744303020015894674) (lf 765686710423339016) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3178761)) (node (node (lf 9731940489) (lf 117661435084876) (lf 9731940489) (lf 9731940489)) (node (lf 8120705081) (lf 1103490769484300296) (lf 8120705081) (lf 8120705081)) (node (lf 1126021967399051466) (lf 747674507715854348) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 3260743)) (node (node (lf 1302559) (lf 981870489130188828) (lf 1302559) (lf 1302559)) (node (lf 117111747322053) (lf 16845176864) (lf 117111747322053) (lf 117111747322053)) (node (lf 9076870067985174806694) (lf 747680005273993238) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 13422878792)) (node (node (lf 3288653833) (lf 918834387998048310) (lf 3288653833) (lf 3288653833)) (node (lf 981897982089117834) (lf 1130534361507938372) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2023635) (lf 7305766428382346068006) (lf 2023635) (lf 2023635)) (lf 102263910547514))) (node (node (node (lf 109960827576454) (lf 125356405981236) (lf 109960827576454) (lf 109960827576454)) (node (lf 3959873587) (lf 9150548947436481200212) (lf 3959873587) (lf 3959873587)) (node (lf 9003002017000365523092) (lf 882780300735184904) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3195157)) (node (node (lf 945853788350218387) (lf 125358687682646) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 69823216705591) (lf 1130500272888872972) (lf 69823216705591) (lf 69823216705591)) (node (lf 14967070935) (lf 738671705165348884) (lf 14967070935) (lf 14967070935)) (lf 3473749)) (node (node (lf 1297054836638056464) (lf 8486367059599694495788) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 98531217821735768226848774) (lf 134701314932774) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1630363545429098570) (lf 108856349032474) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 1138814)) (node (node (lf 25841543503907) (lf 7896071256936496496698) (lf 25841543503907) (lf 25841543503907)) (node (lf 8707854107422429315212) (lf 5460866824533992112136) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8121147479) (lf 855780690384846896) (lf 8121147479) (lf 8121147479)) (lf 109960491778120))) (node (node (node (lf 81000834017446539126980612) (lf 131953610063926) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 99517816152213) (lf 1035947769519194202) (lf 99517816152213) (lf 99517816152213)) (node (lf 122609976533143) (lf 6272559594774731063308) (lf 122609976533143) (lf 122609976533143)) (lf 3277089)) (node (node (lf 10256777031044682629126) (lf 15435907174) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4362592289) (lf 1130507970141470742) (lf 4362592289) (lf 4362592289)) (node (lf 15504007363) (lf 909808493555613716) (lf 15504007363) (lf 15504007363)) (lf 3375461)) (node (node (lf 15235113123) (lf 1080958477025542188) (lf 15235113123) (lf 15235113123)) (node (lf 48933166964745) (lf 1130514568553513002) (lf 48933166964745) (lf 48933166964745)) (node (lf 61030076833839) (lf 891803990382395424) (lf 61030076833839) (lf 61030076833839)) (lf 864785695783780396)) (node (node (lf 26941055131661) (lf 8486529196882861523002) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040714439) (lf 7969660047360073564168) (lf 16040714439) (lf 16040714439)) (node (lf 66527500640313) (lf 999907975236206648) (lf 66527500640313) (lf 66527500640313)) (lf 119855828156506))))) (node (node (node (node (node (lf 548869) (lf 126453166194790) (lf 548869) (lf 548869)) (node (lf 97318390292621) (lf 102263037968442) (lf 97318390292621) (lf 97318390292621)) (node (lf 1974479) (lf 7010438362724686807048) (lf 1974479) (lf 1974479)) (node (lf 16712106200) (lf 118754235842616) (lf 16712106200) (lf 16712106200))) (node (node (lf 774704907479523466) (lf 116560715481146) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1499191) (lf 8855473108646722584676) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061472918) (lf 7305577262904345001996) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3195179)) (node (node (lf 118209782210711) (lf 136355548954736) (lf 118209782210711) (lf 118209782210711)) (node (lf 1581232) (lf 1130525562327777302) (lf 1581232) (lf 1581232)) (node (lf 1603338648727339076) (lf 8191147083631627206676) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3539301)) (node (node (lf 6778363941) (lf 9150422829054728552500) (lf 6778363941) (lf 6778363941)) (node (lf 57730333745161) (lf 138000520904752) (lf 57730333745161) (lf 57730333745161)) (node (lf 132507192058063) (lf 747687701855387684) (lf 132507192058063) (lf 132507192058063)) (lf 1116987274916986924))) (node (node (node (lf 1597603) (lf 112160655638556) (lf 1597603) (lf 1597603)) (node (lf 3154468903) (lf 1116998268758081600) (lf 3154468903) (lf 3154468903)) (node (lf 5704933395) (lf 8781388844198808289288) (lf 5704933395) (lf 5704933395)) (node (lf 925761) (lf 999917871512141912) (lf 925761) (lf 925761))) (node (node (lf 1302663) (lf 112163608428616) (lf 1302663) (lf 1302663)) (node (lf 1107989974220062870) (lf 1130485978969063432) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 136903762043081) (lf 738667307118886924) (lf 136903762043081) (lf 136903762043081)) (lf 3277119)) (node (node (lf 85232590957989897410068490) (lf 864776897476165660) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 55530505183301) (lf 138004682096666) (lf 55530505183301) (lf 55530505183301)) (node (lf 108203214755541699262988326) (lf 909808495569223700) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3219847)) (node (node (lf 88859811120685952352403462) (lf 8043618185729653817398) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 58829979639883) (lf 1130512370872401982) (lf 58829979639883) (lf 58829979639883)) (node (lf 974899) (lf 765703203097755686) (lf 974899) (lf 974899)) (lf 100064887128118))) (node (node (node (lf 1237127) (lf 125355869110316) (lf 1237127) (lf 1237127)) (node (lf 132504104607917) (lf 1035937873914544200) (lf 132504104607917) (lf 132504104607917)) (node (lf 1531270608053633044) (lf 882780298319167496) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3178765)) (node (node (lf 1450129) (lf 131955086458956) (lf 1450129) (lf 1450129)) (node (lf 105015911276715) (lf 1130525561388253192) (lf 105015911276715) (lf 105015911276715)) (node (lf 14832853149) (lf 76972793724940) (lf 14832853149) (lf 14832853149)) (lf 3162443)) (node (node (lf 2080595991) (lf 85770363551772) (lf 2080595991) (lf 2080595991)) (node (lf 1026932878649893058) (lf 137999715598372) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 8121032807) (lf 82470351863830) (lf 8121032807) (lf 8121032807)) (lf 14362402902)) (node (node (lf 3825606693) (lf 8855419040162426601526) (lf 3825606693) (lf 3825606693)) (node (lf 13758980293) (lf 134703462809670) (lf 13758980293) (lf 13758980293)) (node (lf 1859795) (lf 882796793409601574) (lf 1859795) (lf 1859795)) (lf 1026926277485690944))) (node (node (node (lf 352267) (lf 12080627764) (lf 352267) (lf 352267)) (node (lf 12550856883) (lf 9150666041026793046100) (lf 12550856883) (lf 12550856883)) (node (lf 48934106488855) (lf 8781541966586139164680) (lf 48934106488855) (lf 48934106488855)) (lf 3227927)) (node (node (lf 99516339626131) (lf 14362329174) (lf 99516339626131) (lf 99516339626131)) (node (lf 106115691405471) (lf 1130514566540247052) (lf 106115691405471) (lf 106115691405471)) (node (lf 14967087321) (lf 891794094777647124) (lf 14967087321) (lf 14967087321)) (lf 3178841)) (node (node (lf 1335331) (lf 9150503889449974857772) (lf 1335331) (lf 1335331)) (node (lf 127008023044291) (lf 1130512369261789222) (lf 127008023044291) (lf 127008023044291)) (node (lf 15906676941) (lf 855775192826560538) (lf 15906676941) (lf 15906676941)) (lf 900805696709787676)) (node (node (lf 90067113590792198824411146) (lf 8855337977568157040698) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6375989319) (lf 6493884492663606050824) (lf 6375989319) (lf 6375989319)) (node (lf 7986798647) (lf 7969885249331675054128) (lf 7986798647) (lf 7986798647)) (lf 112159515033676)))) (node (node (node (node (lf 548883) (lf 136348770959466) (lf 548883) (lf 548883)) (node (lf 130304007577765) (lf 9150485886046581620800) (lf 130304007577765) (lf 130304007577765)) (node (lf 1974477) (lf 74768938385416) (lf 1974477) (lf 1974477)) (node (lf 2056413) (lf 8191246189211708604484) (lf 2056413) (lf 2056413))) (node (node (lf 918828892453707914) (lf 126456320278586) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 34638307581975) (lf 1080989263351119972) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426882133) (lf 666609717644263436) (lf 66526426882133) (lf 66526426882133)) (lf 3375405)) (node (node (lf 963870386419851398) (lf 7084324429206577840156) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 5033746499) (lf 137999715434522) (lf 5033746499) (lf 5033746499)) (node (lf 125909316706469) (lf 999880487445397524) (lf 125909316706469) (lf 125909316706469)) (lf 3441003)) (node (node (lf 125905692565667) (lf 9150503893848021368884) (lf 125905692565667) (lf 125905692565667)) (node (lf 110514274869385) (lf 1130514568956166192) (lf 110514274869385) (lf 110514274869385)) (node (lf 16108085454) (lf 792723698129174564) (lf 16108085454) (lf 16108085454)) (lf 981883684142137396))) (node (node (node (lf 2483101701) (lf 125354795368476) (lf 2483101701) (lf 2483101701)) (node (lf 7449468967) (lf 1116998269160849472) (lf 7449468967) (lf 7449468967)) (node (lf 14295916739) (lf 7010510420318724866056) (lf 14295916739) (lf 14295916739)) (lf 3219847)) (node (node (lf 1187857) (lf 125357748158536) (lf 1187857) (lf 1187857)) (node (lf 66524279136309) (lf 1130494775062216712) (lf 66524279136309) (lf 66524279136309)) (node (lf 1117012018962530504) (lf 882782497342226444) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3178821)) (node (node (lf 15944730714125) (lf 8855337961075482624028) (lf 15944730714125) (lf 15944730714125)) (node (lf 97926681079912863791333380) (lf 138000520839200) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407143297191) (lf 747680004065935382) (lf 131407143297191) (lf 131407143297191)) (lf 136348770959367)) (node (node (lf 1035927981061849222) (lf 8043645207327418089526) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99740291233317385855918090) (lf 138001460822078) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1666396739890462770) (lf 882796790993584166) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 918836587893719098))) (node (node (node (lf 4899020805) (lf 11543756844) (lf 4899020805) (lf 4899020805)) (node (lf 131954281685164) (lf 1117002667207360584) (lf 131954281685164) (lf 131954281685164)) (node (lf 117112149942421) (lf 7305766411889671651336) (lf 117112149942421) (lf 117112149942421)) (lf 3162383)) (node (node (lf 3422724115) (lf 119860995244116) (lf 3422724115) (lf 3422724115)) (node (lf 137451504287914) (lf 1130484879725854732) (lf 137451504287914) (lf 137451504287914)) (node (lf 14832804045) (lf 891789699013197836) (lf 14832804045) (lf 14832804045)) (lf 3375437)) (node (node (lf 6375596055) (lf 7084387488397454164012) (lf 6375596055) (lf 6375596055)) (node (lf 1630279) (lf 1130512369127571492) (lf 1630279) (lf 1630279)) (node (lf 66527500738633) (lf 882787997316579350) (lf 66527500738633) (lf 66527500738633)) (lf 15436177510)) (node (node (lf 7046897701) (lf 1035927978309894198) (lf 7046897701) (lf 7046897701)) (node (lf 130305886871693) (lf 1130525565817438282) (lf 130305886871693) (lf 130305886871693)) (node (lf 2040053) (lf 909818391173873702) (lf 2040053) (lf 2040053)) (lf 1116998269764829248))) (node (node (node (lf 1663115) (lf 112162400469046) (lf 1663115) (lf 1663115)) (node (lf 12550824083) (lf 9150566962934502342742) (lf 12550824083) (lf 12550824083)) (node (lf 122610110881991) (lf 999873891047030792) (lf 122610110881991) (lf 122610110881991)) (lf 3162395)) (node (node (lf 98966516703378) (lf 131956025983066) (lf 98966516703378) (lf 98966516703378)) (node (lf 105565935583414) (lf 137998775828502) (lf 105565935583414) (lf 105565935583414)) (node (lf 14899970264) (lf 81370839990292) (lf 14899970264) (lf 14899970264)) (lf 3359067)) (node (node (lf 11476967587) (lf 981879283881033772) (lf 11476967587) (lf 11476967587)) (node (lf 8486466157489772093574) (lf 137999850209318) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1957999) (lf 104457765847066) (lf 1957999) (lf 1957999)) (lf 1026906486276390940)) (node (node (lf 102815948431523) (lf 918836585679126586) (lf 102815948431523) (lf 102815948431523)) (node (lf 1695943) (lf 666607513789169672) (lf 1695943) (lf 1695943)) (node (lf 16577781975) (lf 891817184522125368) (lf 16577781975) (lf 16577781975)) (lf 981902375571374166)))) (node (node (node (node (lf 1204359) (lf 131950724497520) (lf 1204359) (lf 1204359)) (node (lf 1062946280693907620) (lf 954868682575216704) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1646737) (lf 855758700152045576) (lf 1646737) (lf 1646737)) (node (lf 8523735103) (lf 999906876395864132) (lf 8523735103) (lf 8523735103))) (node (node (lf 647215) (lf 109964048269376) (lf 647215) (lf 647215)) (node (lf 105015642841239) (lf 9150666050922397696102) (lf 105015642841239) (lf 105015642841239)) (node (lf 1549304248486510676) (lf 738667307118837772) (lf 1549304248486510676) (lf 1549304248486510676)) (lf 3391797)) (node (node (lf 32437539397651) (lf 8043600157037493141532) (lf 32437539397651) (lf 32437539397651)) (node (lf 15235326147) (lf 16844783642) (lf 15235326147) (lf 15235326147)) (node (lf 9003074083391570215076) (lf 7305793440084505690132) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3482023)) (node (node (lf 125355869642914) (lf 9150566944242804670516) (lf 125355869642914) (lf 125355869642914)) (node (lf 13490495625) (lf 138001997414456) (lf 13490495625) (lf 13490495625)) (node (lf 62129856913457) (lf 882795693897973796) (lf 62129856913457) (lf 62129856913457)) (lf 98965375664180))) (node (node (node (lf 4630683653) (lf 136349911810076) (lf 4630683653) (lf 4630683653)) (node (lf 4362477615) (lf 963880279876485192) (lf 4362477615) (lf 4362477615)) (node (lf 14430134419) (lf 8781397851398063046664) (lf 14430134419) (lf 14430134419)) (lf 3293443)) (node (node (lf 2214731785) (lf 136352864600136) (lf 2214731785) (lf 2214731785)) (node (lf 4362543157) (lf 137997836550152) (lf 4362543157) (lf 4362543157)) (node (lf 122610245066955) (lf 6125057699778824273932) (lf 122610245066955) (lf 122610245066955)) (lf 3162439)) (node (node (lf 14765236364) (lf 8043744272225569259548) (lf 14765236364) (lf 14765236364)) (node (lf 117111747289283) (lf 138001997414432) (lf 117111747289283) (lf 117111747289283)) (node (lf 1071983720075411622) (lf 972859988789903382) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 12080734260)) (node (node (lf 2617548809) (lf 864791192469504054) (lf 2617548809) (lf 2617548809)) (node (lf 927853687049044106) (lf 1103500669115629636) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2007219) (lf 999890383050047526) (lf 2007219) (lf 2007219)) (lf 102263910383674))) (node (node (node (lf 109960827576454) (lf 112162266251316) (lf 109960827576454) (lf 109960827576454)) (node (lf 1466419) (lf 1080976068272013388) (lf 1466419) (lf 1466419)) (node (lf 9003002018649834406084) (lf 7305793433487435923464) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3293455)) (node (node (lf 14161191059) (lf 136353669906516) (lf 14161191059) (lf 14161191059)) (node (lf 69823350956091) (lf 1130493675819008012) (lf 69823350956091) (lf 69823350956091)) (node (lf 69825364451415) (lf 675621311724306452) (lf 69825364451415) (lf 69825364451415)) (lf 3375445)) (node (node (lf 14966841503) (lf 837764097147093036) (lf 14966841503) (lf 14966841503)) (node (lf 98530627489893313900199942) (lf 1130534359360454692) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7584161865) (lf 93461307195418) (lf 7584161865) (lf 7584161865)) (lf 16644104312)) (node (node (lf 7046832137) (lf 1116992771602710582) (lf 7046832137) (lf 7046832137)) (node (lf 14832738445) (lf 138003608305758) (lf 14832738445) (lf 14832738445)) (node (lf 2023543) (lf 792726999885283370) (lf 2023543) (lf 2023543)) (lf 918844284475113544))) (node (node (node (lf 42334217805837) (lf 125356540198966) (lf 42334217805837) (lf 42334217805837)) (node (lf 1387139475112869908) (lf 9150612001129799385178) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 122609976631447) (lf 666609712812425228) (lf 122609976631447) (lf 122609976631447)) (lf 3178785)) (node (node (lf 116560313417877) (lf 131956697071716) (lf 116560313417877) (lf 116560313417877)) (node (lf 1581121) (lf 1130496975025029142) (lf 1581121) (lf 1581121)) (node (lf 15504023779) (lf 81367618813972) (lf 15504023779) (lf 15504023779)) (lf 3277151)) (node (node (lf 12013854883) (lf 1116987273641803820) (lf 12013854883) (lf 12013854883)) (node (lf 57729259987013) (lf 1130507971483648042) (lf 57729259987013) (lf 57729259987013)) (node (lf 69826572574823) (lf 104460584468506) (lf 69826572574823) (lf 69826572574823)) (lf 1116978478823964700)) (node (node (lf 102266058326154) (lf 8486484160886587736122) (lf 102266058326154) (lf 102266058326154)) (node (lf 14966972619) (lf 7231790284410349322248) (lf 14966972619) (lf 14966972619)) (node (lf 2039929) (lf 972885277557686328) (lf 2039929) (lf 2039929)) (lf 1035947770391609434)))) (node (node (node (node (lf 1335435) (lf 100066027552796) (lf 1335435) (lf 1335435)) (node (lf 3288719403) (lf 1035933474525855808) (lf 3288719403) (lf 3288719403)) (node (lf 1728595) (lf 6125057697579801018376) (lf 1728595) (lf 1728595)) (node (lf 1040497) (lf 8191327255104513048646) (lf 1040497) (lf 1040497))) (node (node (lf 1302673) (lf 126456722931776) (lf 1302673) (lf 1302673)) (node (lf 855784546461073558) (lf 136347898544234) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 119311441764553) (lf 882782497342177292) (lf 119311441764553) (lf 119311441764553)) (lf 3359031)) (node (node (lf 50031738707987) (lf 8043618171436002656284) (lf 50031738707987) (lf 50031738707987)) (node (lf 14161633475) (lf 138001997414426) (lf 14161633475) (lf 14161633475)) (node (lf 61029942616103) (lf 8191246162823429537812) (lf 61029942616103) (lf 61029942616103)) (lf 3449251)) (node (node (lf 3154436131) (lf 9150666023434607001652) (lf 3154436131) (lf 3154436131)) (node (lf 50033081294923) (lf 16442523704) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175177905) (lf 765703199876530214) (lf 16175177905) (lf 16175177905)) (lf 963870384875814966))) (node (node (node (lf 188423) (lf 112161729380396) (lf 188423) (lf 188423)) (node (lf 4362477585) (lf 8855464086054305038408) (lf 4362477585) (lf 4362477585)) (node (lf 1744981) (lf 792708304966385672) (lf 1744981) (lf 1744981)) (lf 3211529)) (node (node (lf 11879456909) (lf 119860458373196) (lf 11879456909) (lf 11879456909)) (node (lf 1531963) (lf 1130512367248523272) (lf 1531963) (lf 1531963)) (node (lf 1126020867820241098) (lf 747674510937079820) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3293511)) (node (node (lf 2214846491) (lf 1035913683316555804) (lf 2214846491) (lf 2214846491)) (node (lf 125907840344261) (lf 138004682096672) (lf 125907840344261) (lf 125907840344261)) (node (lf 57731273498697) (lf 7010510428015306260502) (lf 57731273498697) (lf 57731273498697)) (lf 13422362635)) (node (node (lf 7046832167) (lf 954863185017077814) (lf 7046832167) (lf 7046832167)) (node (lf 1679437) (lf 1130514570432561222) (lf 1679437) (lf 1679437)) (node (lf 2023603) (lf 7453340380972290916390) (lf 2023603) (lf 2023603)) (lf 900825487650652224))) (node (node (node (lf 13422952585) (lf 126455917625396) (lf 13422952585) (lf 13422952585)) (node (lf 12282405043) (lf 9150566961834990714964) (lf 12282405043) (lf 12282405043)) (node (lf 9003002018649834291348) (lf 7453376393276635529224) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3227925)) (node (node (lf 1220629) (lf 126458199326806) (lf 1220629) (lf 1220629)) (node (lf 69823216705583) (lf 137998104985612) (lf 69823216705583) (lf 69823216705583)) (node (lf 14967070927) (lf 747678904554307604) (lf 14967070927) (lf 14967070927)) (lf 3490133)) (node (node (lf 1297071879269629980) (lf 9150449846254446313516) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 98531217821735768159698950) (lf 137999849816102) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1630363545429098538) (lf 111055640723482) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 774704907143184412)) (node (node (lf 32438747504683) (lf 8043645209526441345082) (lf 32438747504683) (lf 32438747504683)) (node (lf 1695823) (lf 5534653800828964536328) (lf 1695823) (lf 1695823)) (node (lf 8121147447) (lf 96764003024944) (lf 8121147447) (lf 8121147447)) (lf 1117002667811340360))) (node (node (node (lf 81000834017453136398098442) (lf 136351656640566) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 134152566751396) (lf 1080983764853407834) (lf 134152566751396) (lf 134152566751396)) (node (lf 9076798002144061571270) (lf 6493920523659648335884) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3211559)) (node (node (lf 10256777044239291965446) (lf 131956831289446) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 35737953509409) (lf 1130511268676403222) (lf 35737953509409) (lf 35737953509409)) (node (lf 15504007331) (lf 972858889278324756) (lf 15504007331) (lf 15504007331)) (lf 3391845)) (node (node (lf 8338730055520019054755) (lf 1116987274044571692) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57729259986953) (lf 1130522265135022122) (lf 57729259986953) (lf 57729259986953)) (node (lf 69826438324303) (lf 104457765847072) (lf 69826438324303) (lf 69826438324303)) (lf 981879286095626284)) (node (node (lf 24741897609229) (lf 1035930175990972474) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040845519) (lf 8191020976244990836744) (lf 16040845519) (lf 16040845519)) (node (lf 13872496543862660726840) (lf 108858631045176) (lf 13872496543862660726840) (lf 13872496543862660726840)) (lf 119856096591962))))))
set_option maxRecDepth 524288 in
private def p28240 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11f42724ad38c120f941f4896f971e39a45c6490f8ab60c3c25983b08c5f39a45e240ff92de3bb475e8ba301fe18bc56d463381a22c4a317cb73016a018c112860b060e2cb417782f1053204f40ab8af717023bd458940ff974625bc776860f0c16019c1158f05060e0bbc1788287053204f40ab813715a607f431983eb166202d40fe80ff15e22bbc17f862e8c672cec5918eb30c5f04b448740ff807e08ac03380990ca618cc33380fb01fe034459140ff807e182407d80ff001a0344234862f163e39a45904ad395aa2b445748ad3017600fc1f58f1181a23c22121c24301313c165d1896f1e0a2b72787c06f1e1b0fb40564f058456019c3058307165e0bbc17880b3053204f40ab8af917222c5477ac3eb025a3bea4b7c96f1746182c77a8693027a055c0a9830705de0a1c7824f099e120262512c71b0ccd28865168a250af22882785cb3705fe2e5a759cb3b05fe2e72598c22515f62cc458b803f01a202ec07d8eb31e0f199c38d86529e0b01ac774816d009206b47838f049e13195472e80fa9e0f015431c8ab703aa2b22782cefd0b8216e45978b1516e62be45c8822b007e03441f580fb0cce18cc3298099016e2acc02c83930a651a4e3058e968c73074c0eb8ba08487195c12186390d253c0e7818b23029e2bba781c14702962c1a780c5c10b7214cc0d64eff8ab62c1277ec06500ce2c4a4b7c60b12de3a5a77bc7250cc525be306806b1dd2085c0248ba3013e04f40ab815312de019c1158efd00aa3bda77ecb4515e62ca45a980bb07d63bec0358129010d3bee01f8ecc9df3012402a4eb181323ac431e4eb395f62e7401f83eb013125be0a98157027a182c5b98b1315ee2e04596822500ca034401f83eb0176026432986330cce0c1c75982ee8ceb1c4c33a462f8456019c30483e50ab625bc0f486870c5e194404c80bb161a12cc59d4ef79dee2acc0e68b869def07240e38ab69deb182c04f8e9696972d2c5568379169d3ba6305817503ed3b861c683469d2b05a403383d507922ef45e98039061a004a5d1ce951dc22e8c0248b571dd2073402a8aca9dc33a545ab8ee916e206dc7704eef85ee0a1c1774eb3850e03ea74aceb31d2a08345ca8ba303a63bbc5654ef3828e03ea777c0451dd20152770ce5115953ace75980a31de53ace5768b3f0166018c7778b851dc23bcc053815702a62f645858b27025a034401f8eab1d663b2c04c822716e206ac14380fb1d933b243314ef39d2a3bb459f8aed03f2182c17882f71de604b45934ef381663acc031815b0cf218bc3248079005639ac5654ee18c1a3a54777821b170a2bb459f80b31d66018c774801902da2dc45938041044e04b476c8aed1d2a2cfc593812d1dde2e14306821b02da2dc41138041004e02cc75980630c1202ac0ab8153077a2f645858bd31d5603442598ee09de31c9c3384eef9d2a3bb4305820503ee05d45b88b57036a2e8a776c60d1dd7182c10c821d1dcb01b47724ee99d2a1834305809b013e0bc412280c104323b9e10e8ee582de07da771c7250d6d3b8609180990ce23b7e39386509dbb048476dcec90cdd3a663058e989db3182c17880ad05ee0f7c76bc15b01323ac433b4eaf9d5e04b40358aec9dab182c17a4ed38b8a16e40238049054a3a9a768c2f11d9f027c1264ecd81323b2e3278ec98c5619dc0ae4ec7837a2dc2762c0bd00a93b0e06981089d8319e475fc7270cb93a5674a8ba31d7e06745ab81cf17b53afe5d18e950b8a16cc13f819702da2dc40dd81c1159639ac5ca4ebd8c163aee03681f29d730f241dc4e5580de395275bc6390d093ad630582f09d6704fc5934eb18e4a193a757c129025a3ab60438aec9d5718241f383e31d532f2c7348bd29d4f182c05382f49d4b3a7c5ab4ea38c16027c17a4ea180923a7e0b681aa9d3b054c084405b808a016a74dc04902da06b274cc0c31d2f0c1c1784e958b8216cc306851117b638ec56581d917453a4e01381949d2302f402c4e8f8c1e170c2d9834108ad3a361fd84e49d17188c4be4e898b8216e429a4e878c16164c742c0ab05e13a0e2e9833d099e115a302c5d3094218120bbc17702f21732740c71d0d2f1ca434b4e7f8baa097c1404e7d8bda1b8a73dce5900511a7e395869e8db71c7c36d46038b9e180a377c72b0ddd1b8e2e786008daf11ac36b872b0dc539e630582cb059a09b40f846998e3e1a62125c24b015939de01180250a01020e2698083026d39d62f282d9052139ce2468e718842110a737c025068939b6167806d02de07c2735c04501860152243c319090d39a603783f506320ef2733c0d301dd39960778e6380460662167c60b059d3986025836b0bde0da272fc6bd1cbb1c4c3344e5b84c209fa72cc17102e6173272bc04b07ea0da272ac3f70779394e1ff80ac887b035c21e4e51808a0152379c7250de5393e06980f08c0f12b43034e4d8ad6184a725c5cf0c0d39263058a069c8f01140618058890f01bc1fa83b48903121c2de84809c8b13a43094e43958212cc5634e41890612042f78e3e9c7301bc1898e389c7f0fbc025838d06220daa71ec04507de0e4c1b54e3b808a03141cb80569c730f1c1f683b49c6f0fbc1c983689c6b06440144e3389a6184a718c71d0dff1ca437f45b58b8616d42b58e2f8996184a20bc403082e02b2716c42f086200a2715c4290969) (q (ReplayFast.packedGroup 6 0x2dc09e803d00a618f432087250e3618a433d801302ba0c347e48ba49c93028c305816702d639227cdc0f902b20dcc7cd8ba507062eae2758baa9f372c6406880f902b202dc09e803d1f3603f433187250cee05747e4c09f014604b45708fc787aa02227cdc0ab014e11842758bab08ce3e6c5d34f718c160a1c177828f1632034407c8159016e04f405580a7007a04a40ae867b0e3619043338f7101fa0dcc23084eb1756119c1c18ba7174a3e6e18883689ee3183c09b81290c160a1c177828f163203e40ac84d5016e00f4029802f037a3dc47cf42d585ee182c11b828705de2d8416982d9112908de17b80b701f204f401e82d516aa2c440328f7f0cc619a439287130c8e19547cd8099046e2d040e88b6e846f2c4403282f7016e027c11b8b5b1ede093456c81f91f8700ac7e14f9b815618242e285c10b723cec79c8b7116da164c0ab82a916c23e9c4d983a716d239a429c4b558d1a04f40de80b7007a01947bf86690e2619543418b55036e2d2a5aacf9b16a93f1628d859296ab06dc0e28b549f8704b403c4f9d970a3e1c5ab4f9b807a04f47bf86690e261a2c341865500ca02dc055809f02d6089c04c81a70a3609342c981f903d2079c7ce857b0582055c5d84b4b827a02ac5a2816b044e02640d38ad30a362c3e2c98b9485ab0bdc307813705aa2c3c032860f026e00f409e8b0f1efe06dc0de86670e3619cc06881291696048c09084b31ee22d145c881db02ae3e327b8cf931ee22d4c5a181571f362d22587c1bd036e2c3a5a5c129016e04f45a58f998e2619f40ae4b4b8c1e04dc09480b701f204f401e86431f8606f40db8b0f169603447cc4b0f961e2c527e1c60f026e3ae40178b51037a3f0a5a5c60f026e00f40268053037a06dc5a58b511f873dc45c74b4b8156028c304860b1cd20ee41e58b4b010a3dc40f98ef51f190b563078137025202dc07c813d007a2c4403280d11efe19a433387130e361954339812102460b5475c8b6885ab019409e85c50b7212cc5b6815705522d844d982d5074e02627e0ceb916f93efe114821f17113ef605583e107ca2f145ec8fbb8a5e164a7dcc55b179d3ede01e8031070a014a79cc6091e713ed61188b849f6702ac051803d009a18245a88e69077a2d3c184831308d22d2c1ab4fb1968607445c14ea5850e029c7524faf8a5e2d3c0e88bc89f5b0de41ac4fab8a3606b27d4c3eb1d553e9e304860b13920b5c4d34fa5967239a459b4b5596aa3e1c5c14fa38e261a9a7d0cb2d1f0e2ca27cfcb89051e2be27cec22702d6019c32a86830132069c28d857b0b263aac5ec4f9b81a2051c03382c1051e3e660908f7f144a19ca772c9b313c53b7e00980991dbe18b25a2c60b168a3b945b94f979f2e2c9a7c3c16f1f0d3e5e1608b849f2b0ef45c746b38e361aca360c6ab0d813e4e035860b040e07ca7c8c16f03293e3e32880989f1b2dcc1608b889f1701b47744f89825204b47b78ade9f0f182c036820503e92a3e30e8a8e9d3b034c0238e9c9f0b0b040904f83807a02c403c80531f033cfc3254f7f81a203ea7bec06703cd3db67b680989ef7161c2e085b907de14ca7bcc03d016e05040ad80fb1eef289433d4f759eea2c547a38aa903a62c5a7bace6b1ee72aa458b81d916492c3e5878f71817e08341264f6f80d602fc10680868d1b071459246378d1a004c37c86369edb1c4c32a4f6b8c1e13ba7b4c09f014e01527b3c3f31ecb16742c747298cae026236cc7290db13c2e1de8ba89c9307dc5bb49b385ee182c4d98f0b1c913d8e30589e3136726cc16982dd145126ce4e982d713653c2e16c89aa9d67188c54e4e9984b609d2162cba907ca2ec212ec25d05ba0b12721c3d50115197632e87270c7d08fe119823f01fe390c0dd81d516dd390e119823f01fe2d7c0df8ba092b7027c74c49599c862aa211fc60b047e0bc41198306847f3af411985b90c16170c055813d02a6055c2c98efd060e3bd429782ef09120a1c4ac8f0b1d660f9c11b823f12b62bec58b846901a23cda4adc1d505fe2cf24acc60912c2256c4ac84d7173a07545eb4f6187e602b27afc21f04422d627aec1d716dd3ce61f383e31e713d6e0e48b409eb3027c05180869e573cac577813f15e13d5e04c8edf0d0d3d560df8bd09ea70fb41de4f51808a031402b4e9187d20f941ef80451e5e3c7457383931d213d3e3048b7d1cd22dea7a6c60907723cbc1df802b00f53d2e0b58523034d3d260d981bd15593d1e0228f45818a01527a1c1b316513d0633d8f3f8e361902315c62b0cee058279ec06516213cd679a803f0c1603ec14382ef05ee058a79dc60907ca0fa479ccb691cd22d9a79bc03f01323c1c0804f3581a22c42350c72b0d413cce28f852317913cc605582f49e5f18240378e6907720f245724a938a3a2a4a796c0bb01722aaa795c141028e2c324e8c9d313a215dc4e54f2996d2148c5df46498e4e192230ac61515013c9e06080868cff19fc792c7270d0d015e1c98056963f0fec58f4f23827e04b404c807b0c9e1c943234f2180d6021a78fc60b140615cc4ff4eb987da3ae278ec3e507d22efa31dc6c1013218ec32c4f1b8ca6026278cc71b0d753c5e34286f90d7d3c56020804316cd3c4e0b381f69e0b148c187835e9d7301ac3048eb89deb182c2e285b9054a0c1c1774b31861e11a41af4b1f8c12) (ReplayFast.packedGroup 6 0xf431c8b15161e2e240a9815701fe2be45c885931f76034428d8b93171a0dfc1f3846901fa397c1ae4b0f80023e2c31c8b73162a02ac051860f0c12182c1608b0f15a62e542c78fbb17262e341bf83e1171e0ee475c8b2f081604dc56e891d825a2472587c0011f1618e45b98b15058202ac304860b161e2e347348b8f1f762e547d0c55b0c2e281a7cac2290582003c0088127075207b2587c0011f163bf431c8b73045204f401e80990ca61c6c35d80ab014618245c9837f161e0d64184830f1f292c3e055851b0a3a2c3a7c4ce69179d3c2e0008f8b16ee3bf405580a3007a18240178169002607a4184855b1e153c7678e8bcb07c22f4a7b8cbad02aa2bf27aec64f01313d3675c8ba897073e2c0eb8b829d57075c5e84e4983ae2eba4a7c2fb0582253a5a2cfbf04462dda000cb451eba02ac7b28000977702e42ce8b2e968b00040de81c50d4a2e4a027ce69174d00060008153009e2c36586822f04622d82586cb71045a2ec2027cb0d0002054c72480a30c16013c5b88b3f17622f645a28b8503ee05bc0db8b56968b2c9c032813d007a3aac04c86510e4e1a1c33880ab013e028c30482c102d6079c0fc8eaf0242049400184b317a60ee41df8f230c2b3ae4576404f961a00040a98e490c12013c5b68bad164618545c082c1168a0f941f4862f8c5e2f3a5a2c615170205ac5918065027a02ac051803d0c12026432886530e4e1c6c34386bb03da156c5e78e69077a2f1418483130a463eb45dd46158146182c1f5c1f702de06dc5a9404f961a00040a9813d007a18241f58f4d060a013c7b880650132194c38d86bb0c2a2d145958b6116d22d6c30d8f88968b06f40db8b449f130bec2598a1c809f3d340278f71962206f458a4f4d9eea013c7a68b2b036e3e827a6c3eb161a04f401e80650132194c38d86bb009e185432a87130dee193c39286470002054c051860b1ee2186c7a684b316fa07cc7c981f91f862b9a7b8c0650146182c5bb81f31f2607e47e18ae09e9b04f426d4f358c3612cc26d4edd8c122ddc5be861b096629f230ac0ab014600f4304860b073a0ef40138309062607dc5bc8b591dba3d3a027c3eb161a04f401e80650132195438986a70ca61c6c35d864f0e4a191c00081530156028c30486151cd20ee41de83bf06120c4c75c8f351e7a013c572812d1e993cf60328b6315b200c4096807a809f019401e852306b2013c1bc8f2315c53cd601e8b2b166e2cd476ec5231f59185609e860916aa3b7430a8ba89dbb186c16082fd05c52d56304860b16aa2cca765c55b13f12c3600081531c92182430580b7017202c45868b3316762cfc5978ad51f263ae45968b5596720b042ad84b313f100060008b548c2b12cc2ad86149c9300040aa8b5595ea07145844b4b8c120f941f48fa4968f07e40f94b3d8ab62dda2bac157166500062ba8001135d271e0fc81e6935f071459e457580022caa16ac6090c163e9c16982d913f508de304860b135e287416e89de800304f401e80b7046e0b540ab800116da3ce42ba8b5f0d4a2dc44e38adf96b23e1c0e68b40938f3cf411580990c9e194c392871b0cee199c79a46a581563d92341c7250cee058a2bac2d5046e3d74000c157016e04f405580a3007a18242ba86830d4a19ec33e871b0e2618c43338655000206f40d181a1162a2e4403280d10132004c1f183091f29000605b813d015600f40008003005603f40de81a31722026423483e31e5e2e3a352c0b7027a058a346c1bd038a2e4a341c575051a055c5ce8683036e2d1a341cb1700ca02dc09e80ab014600f47c38f8916ea056c76582270cfa026438983e307ce19347a68b988aeb1a3409e81bd016e00f403280d11efe3de43348129025a1c4c32a8683036e2d2c2ba81c115bd15d67b781c1168d0b5611b80b7027a00f416a8e49037a15d458c8b8901a23dfc7bc8663025204b43928f9b15c218f40298f6f005e2d222bac13d05aa392411b80a3007a182c11681b7038a15d40f98b2501a23dfc7bc8667025204b438d8b550d4a0c1417082c115b63dbc5a145759c920b5407c85c50b720aa411b8f75027a02dc11681b7015600f4304806501a23dfc7bc86690cce1c4c38d8b550caa1a94182824701320b842c782c102363e744e28575138d392616a8237027a00f45888b6101a23dfc7248f790cce2b64094871b0d4a3d6476e8b590452390e16082e085ab08dc05b803d0c160b545888b611c922b647b881291eb23b745ac82c11eba390c4414f5d9eba2d6a76ecf9304123b727b8ce4915b22c4405b813d0146182c31482c116b207dc7c9816f1dbb3d6c5ad4e499622019411b80b7027a028c305812d02b618a433e82c10e262d6432681f303f200ac03c4e4380ca04f40558f931ede2d645a08229058205a47ac81f9048e079c2c7868716e21c9c79d8f8e8c5303440328edc85ab02dc09e80ab014e00f4307828f1632392403280d105aa04a409b8f7102b60c1433d867d1f261c6c3898b770c6219043338655044e03f404c84610c52014c009837306a60c241b48ba68c53027c051802f00622d245d2820d1c850b561478628846f182c17b8237050e0bbc16a828f1ee218a67248f9b1632034403280b70156028c01e86091f96014c31e87250c52004c18483bd1f922ea27e5c09f014600ac0188ae11f8e2e927e4cb1900ca))) (q (q (ReplayFast.packedGroup 6 0x4c029832f06120dcc230836883d704b404b81190236182c57f8eaf15da0e9c1cf81f9041a27bc0f58b571d2a1a24487c71b0c6115d67a783e5170900160ac815700023e2c4878005075b2c6c7e7400582b2055c487811b0252047c31c80011f163bf409e809f014600f430480990c9e194432987250e4e1c6c31e86770ce21a1c36486671df6271c7348005167e15d459c8f950ab60eb40f583bf00ee07e40468ad4800b046c094815502ae18e40008f8b1dfa04f401e812d15a23dfc143816315c600142ad82fd175100160008f8b1dfa00f40f689b3000a3e6c0294ae385fa2ec2568cad11ede2b8a4e3c129166e04b45728f6f1eb2271c5a74efb80023e2c77e813d007a0264329871b0cce193c3928677023e18e45bb8f4f170a3eac7b78fb0921f04a408f8639000202ac2c98fbb166e04b45728f6f1f5d056608f863900023e2c77e813d007a182c0c18f71121e05643528ba30456026432786530e4a1c6c33b86671e163bec5838eef16753bee78580011f16047c0c1890f02b21a945d1822b0c723dc477e813d0c1212cc7d68e6916723bec5824fad823e00047c58efd027a2cdc77d8b029e1700047c58efd0c72047c7b8813d007a060c48781590d4a2e8c11580990ca21c9c34386090252046c7d68f0b17893eb608d812900023e2c77e8639023e3dc409e803d0306243c0ac86a5174608ac04c86530e361aec32887270d0e18242598fb31cd22ce4582812d15ce3dbc7ac81f91f593ece25980ab166e2efc754c12d1e5d243e0008639023e3dc47c581831dfa04f401e860902a6243c160822901323aa432887270ce21a1c3528121001a079c0f681f91f662f145ec8e691f713ece0008f8b1dfa04f401e80990caa1c4c353811f0c72027c2598aff0c363f0c1714f71815618247b28fa9178a3ef47c44ea9825200047c5811f0306054c487822905823bf409e803d0c12026432887270d0e1a947548bc517b23c2e59d8e69025a2f3c574855b1eb207e40f54ea9921e0b042598aff161f186c305889495ff1824754490f8c122e9c5d68e6909662ea20c1cf4f09662e0208fcf7503061a940008f8b0c12182c08f8aff13f2243c0ab8b7717623f342ad8ba8921f182408f860b15fe27e44fd890f0d4a0d3c2e085b902b22e8c2bc853313ed2bfe08f890f030604f47858aff02ae15d43148afc95ff243c58786a500023e2c77e813d007a05645d18aff013208ac7d980d115ed2bfe7858f7101a22bfa785c90f161e1a9408c8f0b02ae3ecc7e3411f9f96243c0c18b0f0d4a00047c58efd027a00f408f8fd301323f441a786090b72170c24481591f922e8a7e9c90f00023e2c77e813d007a193c32887250e4e18f4338812300060344029837f1611047e7e5890f03062c3c35280011f163bf409e803d023e3dc404c8fb31fa3055c7e7cb7704562ec27d9c0011f1604f405580a3007a18240ac8ba304562bdc5c0846909660cbc5be8669077a1c4c18483130d7a0d5c1bc8b789ee3060c09e864f0e4a19dc7b8815d0ae93dc6329871b0cce193c3928677121e060c09e803d0c1605647d98aff1ddf056c7778f7e95ff243c58780010156029c0518609160e12cc58283bd164e0c4c57f490f83062c3c35280011f163bf409e803d01f2054c7b88b77176208ac04c86510e4e1b247e6890f17513f360008f8b1dfa2c3c09e803d03061a945d88b770456026405580a7014618241de8b2706262e927e5c11b022e3c2c0ab86a51e162e8c0a9834f00023e2c30485b90b8612247e38fc984562bdc5c0846914da16045384fc79e16054c31c80010252060c5878f8b1dfa04f401e80990ca61c6c3338fb3025a2bec1978469173a2ba47b781cd16a52bee57d8ad11ede07345794fb3827a00f457c8af108d203f2785c12903062c3c352863900023e2c77e813d007a2ddc5d88b33045604b404c8ae10ca23dbc7ac8727169207e431686871e153eb60008f8b1dfa079c0f5816916ae2d4c2ad8fb29e6b186c26d4f01877e0ee2571caf715a22bcc7ac89c782d2271a197c03d01f9060e0008f8b1dfa2c3c09e803d0d4a2c6c04c86550e261bdc329871b0cce193c392867715c63dd47808b8516fa2cb47d58f35061e194439386c90c5a193c39286af161e18e40008f8b1dfa027c051803d02523dbc5a1802f1f5a02245bc83bf06f20eac19781190306004a780c6a51eea00047c58efd161e04f401e8b1b01321944393868705823c040f381f91f8d3c063528001069e029c0b38f009f8f1a947ba82c100023e2c77e8b0f027a00f458d80990caa1c4c353834f0c72027c05385c10b7214cc0d8824d050e0bdc1704fc385ee09327dacae715da12cc1d8c55b07613eb604f80a31f8d3cd67d38f3517013e9e0008f8b162604f401e8fa69f5700047c58b2d162604f401e860f15b604dc0968fa517023e9e0aa8af71efe18a4169815a9f4b182430d84b312792c6e1148fb495c72c3c35280011f163bf409e80ab014e028c01e860907720ef41e38eb9077e2b8c5c28b7904622c9c04c4ae3961e00047c58efd027a029c01e822901322c9c58d8ae300563c8c59a4b278ca61c6c35d8309004e00f41bc8fab06b12c3e352834f00023e2c09e83e907ce3c745938b8517462f6475c8bb102aa2bb41608b3f161604b431446a58d4a18e257cc575167518e6000813d0156) (ReplayFast.packedGroup 6 0x47c0fb80191e1916565dd82d1161a18242c2806f1f52052c032803d0c16026432787250c8e165432b8b3583ee009c7a947bb805601f232bc61b17763ea4032814b05a22c3401e80990c9e1c9432385b90c12161473485c10a7a01bc305818316b2148c501811b023e0fb40158f0100f5165603780650c12182c5c281f303ee07e4013816f07762d5c1df83c9005e01f45764585977612cc5e98fa902960194000803d0c162f5c5be822b0b0a195c5d482f5050e165404c86530e36199c74f465796fa182c160861b0f7a1eec05680c7166916165dd84b317a62f5c5be822b1f52052c032803d0b0a02642cac0b7167116165dd84b317ae2df40a58001007a182c329871b0cce16147548ba88b0b195c37c87150caa1c4c3538bd304563ea40a582c10c360b8c17b8585171e0bec59c458587de2efc0508bd304aa16542c28eaf8a3a2f42755cbd30b8216e43058eaa97af12cc5eb4eab8a7a3ca45014bd78c1601b45eb4ea985ea0a1c74fcea91d3e2da2754c1c117312f5e77481f716d205bc0db8b508d4b01bc1fc8609077a006c352858e97770fcc5dd858f0b3a2e440eb8bd69d4b04fc59d4e9f85323dfc0ac4e95817202c456e4b63807a1aec1ac837916c606f45c54b558c122d525ddc4b3000218241f9858f16862d5603783bd00361a925a1c3f30b1e16747558b8e8d13182c03681f700321a2259acb8f16fa0b44306860b01822ce41828b2995ce08644a7c1fd129d1a96304806f0d4a0ee2344c60d0c1601b40f981f7015a05bc3444af9803602b2476c3f30b8216e430582f50b260a6429c46a5882602b2344c0c1043919061f985c10b7201b477486398a72164a000c0011ee918de2c78fbb0b3a2e32319ceb915d118a65d68ae109663d3208fcb8115b612cc7e040058b3a2dca000c005016202dc0008f8b0c122cb456a8eb91672047c59f855b0c520b4457c84b311d918a600280b701622b5475c8b3900023e2c596811f167e156c304860b166618a4160830d13f22cd41d183d513dd18a600280b701622b5475c8b3900023e2c596811f167e156c0498efd014e17142dc8b3316aa0b0459d815515e203443148b2905463a7a314c03d005e05a431b81ec823f001405b80ab1776163a002c0051ee9025e1608126800b001408f80011f163bf409e80ab007a1824305863302ae05544d986a50c72025c73486410d1219c4393865101322b8c16282c113f627e4314857f167d1a26091812501a20b0457e46418156000408f815713663e2c77e813d007a15d432080988c731a94319815502ae001408f80011f163bf409e80ab007a182430581290d1218e44e38e6915c60b1406882c113f627e4093857f0ce62cfc57f871b025a0e84318866715da3dfc4f68e951d49271e59b8ea91e3918e609486890d4a02ac000811f0c66055c4d98155000a18e47c58efd027a027c01e86090132193c32887250e4e18f433886870d923abc4e38e6915f6034409382c116662ea47cd83b1000e014a57dcafd160a3e541d849c7974e0b044e346898d4a02ac000811f0c66055c4d98f8b0aea3bea319c005023e00047c58efd027a02ac01e860b0d4a1a244d98153174608ac5968af70c662bec09186730ce21c6c39386670cf23bba57dc0011f161a2435280ab023e26cc5d1822b165a18e45ba812916851a2635280010c72047c7b880051f163bf409e803d0c12026432887270ce21b24344815317462bec091800f01a22c0c57b8e691eb12bee0008f8b1dfa04f401e80990ca21c9c36480050c72182477f8f0b1cd22bec00780d11eb30ec45824afb8c123c2c73486391dfe00047c58efd027a00f404c86530e36199c32887270d92193c392863d000a2bec5788b39076203f42308f5895f71824734812900023e2c77e813d007a0264329871b0cce194439386c90c9e1c9431e80050c7204b457d832f08c23d641d88b9915ce3dbc0e68b509eb302ac053803d0612001c1b4837300a53c2e094811f0c722cdc5cb812d15ca3dbc0e68b4e9dff04a40008f8b165a2dd45a1c12d15b63dbc0e68b428d13195438986f70ca21c9c36486870ce23bf409e86091dfe0494091800f0d120b045d38bb11cd20ec45d446898caa1c4c37b86889dff04f404f80a30c1204a43448eaf1dfe2e9c5998e69025a2ea4570855b075e0efc0444eff8c12182c16089c713f627e47348edb8c363ee2757cb3f17623abc16081f9024e00340f3468996ee2e0479a8b848cb3196404c41eb8582182c7d04159960e12cc5824005823e000409e80ab0c1205640ab8155000a26cc3448ad1012e39a47dd82c505822b8c31481ea95c72c2c1f28b04812f05540ab811f00023e2c77e813d166e3b6c04b4ad19f162dec7dd8574936726cc114822b174e3eec5d849b39f162ddc5bd8fbb16351a26002815902aa055c08f80011f163bf409e80ab007a182404c86510e4e19c434380971cd23eec32086890242003406881ed1dfe2c2a344c159000a190432787250cee055c09e82c102ba2cca320c6530e36199c32787250cee055c0008f8b16ee3e9c596409796062dec5d380d11f0900160ac8155000a1a9404b81eb96962cfa04bc0011f16047c2ba80970232046c09486391dfa04f4055809f014e00f409681eb07ca3cbc5828ae7177e3dbc7ac8b5103f200bc0b481e70d121c6c31886410cce)) (q (ReplayFast.packedGroup 6 0x2b9c5c7806b1d3d1ed608c868d00020f7c160860b073e0e9c4f787b50f6e10440564f0185a2182c5c68b37060a3bfe17d89e29d53103c2c74bc98b8216e42c98e9f0a712c6e1a783e116863c72346c1190452052408f8065000200f430480990ca61c6c3338b1b0d1a07ac5df8b1f07f63aa4582468d963604641148065029200f404c86530e36199c08f8bcd1df61a347dd8f65171a075c5e44efb8c1200045e684e508c200f47578bd581a203f2346c11f023208a40328149007a0264329871b0cce0b047778bd50d193abe5e58b1f16150fae0a4806507d52f565e682d1000217142dc860b1eca2f2c0258b1f1d3e0aa4585828f0f352f361fd83ff17952c6e08c822900ca052401e80990ca61c6c35d811f0002182458d81eb166a13942308b7f1d5e0d725bfc37d09d62f3259ac3f1023d2c6e58d8b4317a52c6e08c822900ca052401e80990ca61c6c35d86510e4e1a1c338811f1f2a0b8a57cc37d17a90b8e000803d0c120fc4272846106ae0d7c1be851b0b262be208cc149023e0194304860b023201bc1fb83bd004e0b8c0fb865780020e747a783e90d4a2e12171c60907ee01bc1de80270c1607dc304800107ee01bc1de8309073a00f47a782e30d761c6c32980990d4a2c6a08cc11f0002001432b811907d23c741f28575009601b47748f3b037a3a7c5c741198cae08c40a4811f00ca000401e86090132194c38d86bb0cce04647c58b7d160e2dec58f83fb1d522bda583cf8b061e0fc4171c001007a1824272846106ae0df458341198cae08c40a4811f16fe0464171811f029208c4032803d0132194c38d8667166a3bbe000803d0c122d9c58f83fb15ea3aa627280d108c203f259ac001166a0fec34442e3846205241718b69037a2e3a171c06505c63a545ad4b6b89d62daa74ac06d0c1607dc0b78f5a85c70c3c01e80990ca61c6c35d80010c123a5208cc06d00ca00f404c811f0002182c7c38f9303e607dc0fc801902ce046474f82e3177d3a7e1fd8ad7818e02b2171c6510e4e18b432787250c8e019401e8b4f15ca00bc171411980ca00f404c86510e4e18b432787250c8e2b5c01781b716d22b64187811895af1944393862d0c9e1c943238065007a2d4456b830f0056046608c807896ff08c40328149007a0264329871b0d7600043048b7d16b23a7c5bd8b1f07f62dfc57b4e9f800200f4304830f1d2b148c1af846117770fc42724657823e00145c2806d1dd22dc4320865696ff1394068828f08c23cda57cc4eb17a919065c2806d1dd22dc40db8f9c800b0524032803d07fe2dfc7c58fbb0b1e2dec3208af90d761c6c3298099044600125bfc00107fe18a43448b59037a2dca320c6330c822dea319c34f07c218ca587c223045a2d6a57cc60900020ffc2728461007a2be41878fc506bd2c1e2758b7e95f30d3c319c64116f918a61ff8f6487d703441478f36823f18245dd811f07d639a45e286290c6616545d68ea50f772f6411583e900ca000401e860b0132194c38d86670f762db417a828705323dfc58345958c6601940a485948c6702c4319459597b208ac3048e69178a0fa4037803d0132193c39286470b2a2e4475c83ed081a2ba2314c11f07d62e040378ee916da165431443eb823e0fac05b8b3a93eb14744ff49f396da2f642e085b90c162f1429e85858a4627fa1f5cbbb023e2f645e783e500ca000401e860b0b0a2eb41f58b81045627cc5b682f5050e0a647818f1102b127ce08f87bb83822e721f5c60b00da3ba41f58b6c8b0b2eec08f8bd90b0a3e2c0f58b808b0b2eec08f8bd907ca01940a4803d0462026432887270d0e2db42c28b810ab60b040b581ec8b0b047c5b68bbb17b20f940328149007a08c404c85850c5306f45c8458580da1944393862d0c9e1c94323811f00ca00f43058f9303e607dc57481f902ce00ac171c7bb00f20e8c08cc1190025047e5dd80010b0a047c4f982e313ea02c4314818301fd27d608f8bbb0b0a27cc1718bb1045601bc7d4814b00ca00f430480990c9e1c943238af901fe2e2474f8628881b07f474a42e38296019416082e301622c3c30a42e3845201240ed86091cd201bc7d48001007a183430580990caa1c4c35385951d52186c1718eb91c720fb44fa8219077202b45058957081a08f45c589eb06f22e32754cfa9045200f404c864f0e4a191c5ca806f0c12185474fc1fd07da3a5678087ba97af028412a4b7996ce2d8e28e8b6e93e7161400089f303062de24f9c11f177627cc5d8822b0c121614734806f1f52052c032803d0132193c32987250e36191c57c8b551d7238e41f683b9077a0efc1848b630a463cf45954b5596ce2cd60de8b8c95f316542c2418380de18240c149f3977616e430485851cd2170429e811f0002182c16089f30c36280c5038571141627d61f68b5493e72c9c2cac60900de00040c1c3ed018e2be41de411f8c1216147348bbb1f52052c03280010b72182c2e1859517622cd47c5818316ee0bd4178811f050e0a6417b8af709122cb406884691ef23cdc08d89f30b0227d259acbd70b0a01bc304860b166924fe2b985771e3e046c49f4bb197462ec25ebcb5903822dd25bcceb91d292c9e5b88657837a2e522cac58500de2eec7d4814b00ca00f4304811f0b2a01247c581831636026471c83ed16f22c9c1de411f80de000430580af0162) (ReplayFast.packedGroup 6 0xfbc1f98ba9174e2c345d8830f0a460264329871b0d760d641bf8bae80fb001c00086090b8a16e40a4807d0e7618a43fe89c71cd22c7c1548ae305aa198c79d828f139215fc4e246639df6198c3418b3e938f18241ef80070c1e3c7403783b91d7238e42758409026e2ecc4e38bc3070624b23fec001069e060c78e473b87be18241ae8fa917b20fa41f28f890e750d761ef8f6480fb0524032803d06ba0fc43148b0d0132194c38d86bb0cce01f44f78eef06ba0fc40a48065007a00040038629161a0264329871b0d76199c03e89ef0c9e1c9433b860909ca11842e285b907d61ff458f82a915e20b540b147fd966e05740db8129025a2d3c7b78ae480fb182400084e508c200f477d84eb15f201f231cc24703e50d7600380010c120d747b2863916da2dc430d80c70ffa1a063ff80ac8c730524032803d06ba3d9458680990caa1c4c37b80070c12182c31c834f1cd21a045aa82c113f23b6c4fd4b55809600045aa8b8116c7031c5004b558292001c79a4aff825a3e92340c14900ca00f404c86510e4e1b243438671000e1824305864115fe031c160816b1f2a0eac3d8812503ce0efc03b812903f202345764639800e000430485c10b72182c29e873b16aa148c3fa8a7913ee29f4160861b0ae62e0431c8a7a86bb0fcc586868107de0d72340c0070c1217042dc834f0a7a1a045b68b710c362d8c53e46818292019401e80990ca61c6c34080a5000e18243058b550a4627dc53e82c105ba186c5c08f13034d2d5600386090c162f643208619858218644fd4b358e4e1b22500c06d01591ed603783b88e7718242e085b90c162f145e5853d0c3629f44fd8a810ffa15c41608a8316f618e6305806d03e6092612480ac86bb001c304860b178a2d9c5e5861b13f60b045bd8f87036e2d3a0f6cb591f262b6208fcb710a422f6a03ec34f06ae0d74184830f16d63ca45e940078002047c03e8007015e02dc0588b3315aa01ac1f88a00800f0004305873b1d2e1cec0f68f8b000e2cd403e8609174e2e247348fbb168a0b1431c473b83da000459a860f0c16031c346806b0e7604dc08d873283db001c08f800103da1ed45aa8b1f1de92486068832e8f6b07b40038609023e000459a84e50c1e17142dc860b018e0bd476982a5015a11f40358b3715ca04dc096873283db07b42b7800700fa18245d387b51cd20b120f6c11f166a01f45d881ed1762164c2c780010c160bd42e085b909d6106c73e8539009602b4476c75d0c3a1d620f6c11f00fa2cd4304800109ca3d94003846100ca2d845d38b89166639a458f86891ebe04fc5d48afd16ee18e41d380d102d60cbc33186690e4a1c4c33b868b02ba046c0f647b5961a18e6003811f0c12000459a84e508c201f4032803d174e2c7c57e80d1028e045604c8f0701f9001e08f860900022cd4272846100fa019401e81150c721ed45d880ff07d22e245d58b33044a0df409f80990c9e194c392871b0c7a1aec029800706ad1ed61a78609023e0004272807d0b72170c275848511da39245c44639822a2cd403e811f00ca00f431c8bb107d227bc3da86bb0e36194c04c813f165e06f45954639869e2cd408c4115869e182408f8001166a139403e8065007a16e430585c3022a060c7b28bb11e3a1adc1158b8b0132248431c8ba89717182c09f8f2b1666281614c82f492430c3c0248461000200f4329871b0d760d7c28d81ad003e031c34646b79f16182427285b90c16170c5bb863989d60bd414c8484822b0d3c59a807d023e0194000803d02322ec41f48a0513de1aec38d8653013204fc08a81831671045603e834f166a04645d883e900ca0004502803d023e27bc35d871b0ca6026408a811d027e1adc39286470c1e182c1ce86390c2a01c4015807b074a04dc49049ef87d20d3c304800109ca118401e89ef06120c3c5b58f2916fe0d725b5c609077b01bc1de4a05845608bc5868b5900da031c500ced3015927be1f4860900021394230803d06ae0d7c1be852316d5279e4f38a070aee28124f3c60b1e3e28023dac225045e2d6a03ec11f000217142dc860b05a201f405780b7017202c4597861505822b5403587b507e21a347978b39166e2cac0258b1f17920aa45788b3f12af0a3c4a8c55b13551ed603e80b701622b5403580b9165e185416080af00022cd43468eb90c711a3602480ac8c730d3c2e085b90c16046429e8b39167e2cac2ad85848c2b2cb47c98ad4823317042dc863880fb047c00086090c1a182c08c81db05821a341ce806f1cd20fdc1dc807d0c2a060c5c68f2f1d523c0403881fd15fe15fc10c89568c2b01f4000868d02320b041f486a50c2908f6037860907ee0ef4189801b00020ee416081db05a218343058bc91d7213ac207840904320c143da891d13ce254411e89d8923b0df41bc8bb88f6b183c09b860b17162b745978379123918560378609023e0fdc1de83130772183c3058bbd079218541bc8409167e04dc48e407d8c12047c000868d07ee1394230806f077a0c4c18483b9077e39a408c82290292019401e80990c9e194c392871b0c8e1aec3da8bb30062060c5c68f2f03fa01f23dac03d06ae0df41bc84eb17711a3608c82c10292047c0328001007a182434683df09ca118458d87b5177e012c58f8b0501a203f433186670e4a1c6c33b867302422ce40b1812d05f6)))) (q (q (q (ReplayFast.packedGroup 6 0x8da1d7c011009e0f841f38b8f047a2e42002c011009e001c00086090b8a16e40028fa906ba0ebc1f483e50aea01b477483b1138e0c145a58e69163e0aa45d482fb046d0ec6304862e875f2e140368ee91d8d0d765698b94800b0044027800106ba2ddc1d78f4f073a0f8c0028b80875f195c319435d87be1a22008c011010f013c000869280231904027800700ca000401e86090d020d747c58b450132194439386710d0e1b243148663010e10345d88ba71cd22ea4341855b07620ebc0078011077e048c0f4812903f207f457080c1011910362c08b450d020194304860b058227e43d88127024a0034068812903ce07e40fe8f2f0e762bec1d6855b0fee2c7c5df40878cc618a43408065007a1904027835d1f162d1404c86510e4e1b2432787250c8e001c304808717621eec5d4806f1d720fb42068ae0810f198c314868100ca00f4320804f06ba3e2c5a280990ca61c6c35d86510e4e1b243438671000e0004304860b058227e44fd87b1024e0494007800d0252079c0fc81fd010e1cec1d685790b2a0d7c23084e48e773c9c57640878c16182400382c10f62019405083f107da16540438fb48cc719045c1835c8c531a04032803d0c82013c1ae8f8b168a026432887270d0e19c45c18e490092001c03280010c12182c16087b1024e00340f381fd07e602b406081d715d50d7632086f70e761a04032803d06ba2c3404c86530e36199c02780070c1a198c5b88eef0c522db239dc35d0c820d3c39d87f505821bda3fac5b90b8214f402780070c12182c4fc89fb13ee15e4593473b8c82198c74a8b588cc706f4320435d8d021904027835d1f7e198c37bc1bd16c1198e032803d0132194439386870ce2190400386090c160b043d88127024a003409481e703f207f40de866286bb0fcc320804f06ba06f45ac46b787e6163a340c149027e2cca331cf2715b119060278b9303b22e1a314c61b0b42182454085c10b722a0c2b8853514f91866304896e86bb000434442e38c36148c53e40978c122a0c53f857914f5013e00380010c1208cc02780491f16025c1ef82e315a218dc1ae8bb1018e02b43ff857f0ff10d767d480070002182430587f70582271c3d88e9e85c70f7c1a781831eca3c7204bc04f000218a40278f8b009208cc00380010c1e182430580970c320bc417a82f7050e0a64171863717460d740638183015a01ac3fc81370ab61db459c812d15cd0d760008b2d15ee031c06880ad1ef201ac0968ada85c7019401e82e306ba08ac04c86530e36199c1f787f48c33025c0278f8b009208cc0038065000200f42c0863713660264329871b0cce198c3fe86410c31198e5d880c703061cea320c6090c16248230cc609170a2ddc30d80c70d0116061f883f305c60d742c083ad0fed16061f78ba6875b182430582c10c3627ea1aec3f307de2f2a171c3ef16f5025e0278f8b000e019400086090c160d3c04b82d105ea0a1c14c83ad1eca2e8c1ae80d105c6198c27286b708c208ac79b43ad812e013c000860b05ea0a641438f8b000e0fcc5d1835d05c60fc433142e3869e16e42e184d509120b8a1aec097009e000430582f505323e2c0038065007a2bdc0c1822b160a02643dd8b350ca10b8e032860901a211a45368a710b023cda04bc04f1f16001c0328001007a18647b283ad0132194432987270e361b2435d86f70c82025c2ca818306ba2dfc18787bb05c51906032803d009e3e2c30c8f65075a0264024800700021824305864112430b043d88ad68c33013c7c58065007a18641f983ad013224841f88bac9243194439386c907e6013c7c583f10b2918660278f8b000e0194000803d07e60eb404c86510e4e1b2430c86f796ee2ec40c187bb17511866032803d0132001c304860b0c32190632a87130dee001c79a86408ffb3e2c02480070002182430587f709ca3bec0c187fd058227e43d8855b1d3e2efa3fec461007a2dec23e8bd515ed1fde304860b178a2e045ec8e6905823b2c5e740978ca61c6c35d86510e4e1b24338804f1f16001c0328001007a18242ca84e508c2060c1ab835d001e025a2cac00700ca2f645c085950f762f3a3facf7f16051eee18783b08cc71eec5c0462982922e2a1aec6530e361aec7c58b0716f901f60a4814b1759013e00085c50b72182c02782f5054a01f41ae8ba31f520f940c18f1d163e2f3a03ec04f00023b4c003860900fa18a406381831eca02b45b48ba300da1fe42ad8b588c53013c003807d1eca2e8c0008ed30c1218a40e08b971cd2031c5cc80ad00da1fe42ad8b748c5301f402780011da6001c30485c10b720d3c08c8ba30a7a148c3fb8ad680fb18a41f8807c8c5318a433181c107de2d9a331c3ef172d18a602783f3174600043148b5f03062da4187866304562b7a331c04f165600041f98ba301420294769800700ca00f404c8ed90ca204b43938ad90d923e4c1d88b588c5307140e08ba080fb052c752404f800e0004304807d018e18a41ef8f65058a198c027462980fa031c0038065000200f43048629175a2ccc1f8813f1eca1394586866308c202645d38653163e1c6c57e8667124118a603e80c7000e0004304814b0c523d945d88663174e012c734873b975202b4341c60900da2cf43fc466397622d8430485c10b720d3c291853d0fea1fdc056462980fa2d84032803d07da) (ReplayFast.packedGroup 6 0x276c1d6ce3b07b90b56000860b1556253c551423d80023d1c55941ed829201943048b7315b62cb409680b505f6058449389250cfa0e9c7b641198caa026204ac005060a01f4008860f0c1a182c10c8137012a0b0408c811d09662cec4a78ae8823b182430589df12a60bec0fe8ad4823318243058b2f15ba2e4409684b3123d02563048b7315b62cb45c0812d05f612cc492407d800218243058ab115662aac4ac82c105a900d629c85888023011476240059eea00d400280011572004404f80a70726000402c8ab8806b00d400880011ea22b0201acf67161a004400280a30c1e17142e085b90c1601f415481191f0e3e4c0fb8137004e025403280010c122abc5538acb15562ab45518041051e0f9401a812d0166246c79183a5122d0466002807d1ece17142dc82a91ed2047204ac5351c7901f67b38011000a055403e8393013e029c02c407d8002183c5658959158e2aac1d68ab11f2604dc57f8aa280ab027c053800100aa2ac2008c005002200047b48ab8802316e400280ab0232170429e80a30b8a182c0088b6917a63ca42c280ab02322f4c79485b90b8214f4307860902aa2f3c30d8eab14fa0b0408d8b7d12823e4c09b4011800a02ac08c85b90b8214f478a80650146183c2e2860b00220aa42ca809503b63e1c7c981f303ee04dc0fc8167047a18545b38af5165607b45a0830f01a204b401a80b3002601f403c4615851e2bcc0dc8b08847b08f45bc8f33047b182430589a91386046c48c40958b72170429e860b012a08f45b38b5916de0b042ad89f48b2b16e42e0853d0c1e18243058b7116162f2c1478bdb0a4226a44e18f9702363e4c09b89188b0b0aa4582828f1352272c4e782c105ae15cc5be89b10c72273211ec28f0b0a0b0457b40958c16025408fc2c112a104760008ab105821852008c00501560464051860b02aa047408f80110b2a2e02002c0050002186455c40058c16001403681f7003218a411e45818b0227442bc857113a918a606383ef01591866002806d0c16004600881f68b0318244e189cb074a26ea2bac623150508f6305800500da07dc00c823d0773031c171c3f1015908f67b3860b000a01b40fb811d0023030c008411d8b72170429e80010c122abc5658abf12b20b8c563407d921e192a008c01900a900162e085b90c1600440028f750292051c03e8ba916c22ddc5d88afd163e156c29e8ba7047a148c08e89fe800b15d458c814d000a0ee457745758292051c03e8afd07732c7c1dc40119dfa00042ba8f671eea1604314804b00222ae41d4c0c300ad01ce0258056802317142dc82a90022182430582c100e62da45828bd3008205ac068828f135a26ac30d8579179e069c1fd84e50d0a118437c866b020101ce2e285b9055200441a782c10c2a030c0398619051e07ac58540738582182430587990f36269c4d583a70966060c2ad83a901a22dc45ec8bcd02d6139423083eb020219a433387130e3618d434586730026079c090807303f204a47564629800218a47358ab88c5316e47b385c10a7a16047ba85c50aea0aa430582c10c522da45828bd31e520a3c4d446298b023d9c7ba82c10b8a16e42ba82a9023e18541f880c3008a18242dc85c309ca121402ec4a300b91616305828f16062c2c0c185848c3307ac5b846158002182c5578aa712ae2b2a2c0cf670b8a16e42ba82a900022ac45bb8b5915ee0114061828f00ae02565c285c10b722dec29e80950c2e273a2bac5811ece3dd42ba8614823f0b04305811f0ab6281c30d89f2823f16e42e0853d17962f6425986090c160b041d6811f13ed185600086090b8216e43058aaf15722b0456582c10ab627e44ac8b1f0a7a161455f4595970a17042dc8b7b0a7a025476e458180022ac42bac0c30827011c02a4011802208a41138b60802300445bb440d8e2619821dcc3ff02310ec61ef83e11f762e9a1d7c2fb02b5060e0c18b0a87432e3c5b9855b17290d761478100858b3efc5a28b72800300047ba41838ab62bda04acb850a462d62008c22d16b1001e771863c800b05445914001800a02dc05c8b2f0022001405880b7012a0244057800700ca000401e860b03060bd459c8ad5050e01ac7c98ed3015a2cb41f783f3166e2e8c3dd86cb0e36199c4d78b2b05323dfc5784011800a02dc0088b32847b2d845d886090b8216e429e8ba7010f148c53c40118022001405c80b7165e001405880b70c29013e77886b880230b0400386090c16222a002c0870022013c00386090c16001411e835d058a0b044fc89fb0afe0c1459f82d585f6277a162c011047a3ea430482c517622eb473483e9138d08f6002801107be000411e80491f761a9416a8ba707c22ea216ac3df0b1e000435280070c12182c1608b4313f21ec41d080ad082627b211ec2d50dee08f416a8005009e001c00086090b8a16e430582c1075e0c1411b89df05520bec58f8b36875f0ebc16a81bd16d90ebe00882d5037a3ce211ec2d5000a00441ef80070c1e18241f083e7047a2eb45d48b3300de3ae471c83b909d6102409b8ae1123a04b4496423d80220f9c1f0804f000e0b041d7823d16350ebe0ed86090c1a182c5e78eb904322ba40fe895285ab00441ef804f00020b5431b86a507c22e3a16ac04f171200140088007000217142dc83af171a18641f18b91163e0c14154823785aa)) (q (ReplayFast.packedGroup 6 0xbd405582ef00ae3af4123858f1d122e8c3048055000a182c04382f501560bbc02b8ebd048e163c5d18f931f0e055c0a9800112b20254744858103ce2c44577828d162d015e043805702b2001430582f502a618244e281ed02ae3a9c751805907323daa0f6c001154e2adc1468aae82b3015c7ba80050c16021c17a815302ae05642598b6d173a0a3443d4057810e001430582f51ed2015a0f3c4b316da2e740da8b52812f182404b81e70236251c49f894283cf182c4f340979502025c2bb8a7881f71aac3664055812e15cc02a40879cd6000455b8aaf010e3e1c0da8aac810f00142dc85c5054a054c769805701f601ac7b383b9000a2e8c0008aaf0c1217042dc89590c522afc29e808681f700045558aa90c1e04dc55180fb025a25643b983b881f700045558f750c1e182409b8aa3025a24e204cc7250cdd015e0008056812b183c30683ac80fb032c07d405795623d9c2ad8aca806b182c0fb40059eea00147c58efd0092000401a805715722ea45bb807d1762156c062805917622e240008ab90b8216e430683930b422ebc2998ba70b2e2a4a03ecb89166602ec09f800115723e2c162809507622e9c021830f0132194c38d86bb07e6164c28d8baf06b20ddc71d8ba480af0014000805700fa2b020c1c16d032d015e0028035060a015c03ec0491e89015e7c580010c12182c5588ab3155601f40f382c100ae0bec1ff809513c6277c2c78abf074a276c564840b07aa27641bb8aba806b00147c58049000216cc2e085b90c1a3d9c01a8ab917522ddc5d8855b07522e9c2998baf035a14740b68e3b1692144c5d28505150900d67b380051f16012400085b30b8216e4306860b006a2b045be8bd305820ea45df853317a206b428e816d1c762d442898bb50a0a27f201acf67000a00d40c141eb86ca12120c1cf8b00022b2c0f58ab0812b0ff47dd403581863be2002c005006a2c4458a81bf164900d601a8005012a2d8208fc04500b104761ff858e812b2e240df8bae80ab15c453e4035806a0014587814900ca17142dc860b060a0154051809516d22e3c5e98b3900820bec05d82e3179e05541548b051ec60a3c4d289b7058215fc2b98b7d168e090a04ac0550146001418280350c1602540aa811d03e607b4104811f16563d0c597411f83f217142dc82a9046e2c3c0a48065023e0bec05d8f63074e060c11e8af5007e1664121423d9ec601041218573036626dc1478af283072dc40d98b56823f17142dc82a916b62e547cf82fd07d504762e285b905520c14587860b023a060c5958b2d167e2bc4147811e830708dc0a4806505f602ec7b183a7030600fc04c86550e261a9c11e855b0c2a2d6211ec14916e22e141478e42823b182c1d08f8d1dc902560028035012a0b545ca811d172101560028305006a2c3c0a48065000201545608b69171e2f4c59c804105f602ec11e806d06ba01c42ca867d0e261954748809886bb2e3c59c80bb00ca183c5738137025a24a4493857f1dad0b8e59c8bd302920194304860b1f52186c04c8a1d13ca193c08d862a847b2e3c59c82fb00022b04022830516fa1614160806b017a0b8c2c44055800a00d402a823d05aa07b41ae800100222aaa30ac28f07d7185c4db435d80da2c3c0a4806500020bec05d835d16e22abc79d85950cfa1c4c32a8099007e3c5458f8af486bb02ec17d806d02920194020835d07ca026432787250cee16540a48065017601041f280990ca61c6c35d80010c120fc4272846107d62a9c58f8f05157d0d7602080bb05f601b40a480650002182456583f109ca11842ca867b0cfa1c6c38986670caa02641f08eaf01a20d722cac0bd008a0584094859501110b560028305006a07b400880010c122b2c5558959158e0bec30d8a1c847b08f40f6c06d0c1a182c77381f2823b1824259861b11e501560028305006a015404a8057008a047403580bd05c504760028035060a0154307860d0c16086409b81ed05aa00141828b0f023907b65878b59008207b202bc0010c162b2c5588aab0ab60b0477f405596e607ac5ca4035800a00d4036860b03ee05bc00c85c10b72015404f80ab0b26186402b86148c33006400085c10b72015c55940558c1a01b430581f303ee05bc10e801900aa3b1430ac0011e922aba02ac001156602f47b04035800a00d45b48f55171d00d601a80ab0b26027c05380050b8a17042dc8305012a055415480550582185402bc0570a711856000860b155e2acc5558aa705f60a3c4d242d59656253c56c41e78c1a08640008ab105aa2aca01ac00503ce2df41608001158201145c7830516720bec2c280bd0b120ffc02c85c10b720e4c20a803480bb011402e45898c12182c4ef89e500022b04022860f179e135c4ee805d09dd16165be8b8f0c1a182c59441e7800a0004304860b060a079c5578b5916b62cac02280c505820bec4f189df074a16544ed41e7800a0c141f98b0f0c1202542728461023a079c1608585002216222cac40900b1162627580010c12182c5558ac51e5a0bec4f189df074a0e9c4ed83eb07aa10245538abb13b22c7c1ba8abe8b0b00145878305023a08f600080111565079e000801115610476020814900ca183c306860b043204dc0f682c102d608f408e858515aa07f405a895503ce0e9c7ab458585aa0b0408e860f0c1a182c17d89e3074a) (ReplayFast.packedGroup 6 0xe9465c4aa3899212743fe4a9399e204b463c4a8581363942541c187150313cc2844a7f85ea0c124fcc06d13f229fc096812f19e929fe4fc806b00da31f40958caa94fb0e9425a4a1d80de1d162628a1c8e6f1ccc39b80e10e8929ee6698c73025a335253cc4cd00d604da538c445149b09dc516c6330dc11c06035801d0e0204ca50ec42d097d27fe30881368def028c37b49fd8aca08624fdc6150a0d255e0c3895693f301ac0368c9b1aae04c467049f7813609424fac20f04a127ce2ea861293df17ac37149ed825e32d24f3c175035905ee0bd817d0b99278e0eb81d31b71081e05f82070115277e71c84ed097527760b781f493b700944db8e2d01e1074e0e98c43038236aa0e9c1d50376074c61a49d98c3a189451149d18c46187452649cd939a274430f8621145527465508627145d2736311861d0c4a28b24e5c3610051271602389c4939313cc28549c794020b3a322c5eb094a1b8a2d9c5b30c8927160258480938712cc1d54121828e03440904685806e1a124ddc441092919761c1844100a619740714115807e04524dbc4fd136717c42e649af87d214741ac49ad893a128c1a249ab8422269e05f808a934b0b9413382c892df134c042813a92b31b2c183495789e214224aac6010df9254e264861292a3132422b494f8bda180a4a3c4330975250e26f83b6927f13ec0c78512927303040454927879624961898344924318cc13a491f898a10b422c491d84c20b3a2d4c6d90dfe141c2d48442923710b422e49178be61222487c5f3054523ce215845a91170d0422f487b8db6110a3ffc5c70a220c541a247fd885611623fbc4fb09f200a23fac24706091eee30c86f08f330fc420d80ac87cb01a41f2863682a305440a3879882a30544699814f1ae905460a6814902a234e23ccc14b0292352a39dc03f08d2195472f81008e5717542e881988e4f133409d472580620de41ac800700a51c7e38f8de70706378238fc37906fa378a2c6c59d07e6163238dc56b07b91ac635882508e3310cc26184dd09711c5e0ce819704c60a02352c31108fa1a9238ac399023d1c4e28085cc8e231344309470d8812047a385c31d06361732384c31706891c0e1f7836a8e0303cc37dc4d1026d19c610886708df3097c13f46f7803a0422376c04702a602b2375c02301dd1ba67c0807a8dcb055408446d38da60bc236fc59f0c251b561158f1a8da70bcc366c267059d0b9e17380ac8d97055c1dc46c982ae394a363c0f101ee035413f46c5893e10ac74146bb86160d5a358c5630c251ab60a980471ec11aae0ae807b0c9219e214dc31706910a5e14d82970b991aa61fd847d06dd192e31c864a8d4f04b40ae46a587f60da234ec15709c9199e79f8639144a199c029469387de0da2348c09f05e11a2e01383468d1339640cb46878b9e184a342c44101c51a0e1438f368d03133c309467d8b0a1a52338c3d9011519be03c8f990c9919ae06083d5011519a618883488ccf038c24680fc862f0c5c18a85cc8cc7084c309466184ea0a44153c69f0d290a7e14f85bf054d197e0598f228caf010c7a5465587c62cc2329c0631f0501f60a0807c8c53012c314432f82820cba303c00112b10d7e2e7860680a700f4029412180ca04820f4c06703d1048e0328122824f0194093435b80860d6a1acc04306b101e6031807886af010c1ab41a780860d7a092c0650249010602081a6820300fc08040fd807e03f21d5c069075501ee031807a80ff018c03f40978b9e025a328c71f0dc9193e38f870080271c6c00946418e361ba231cc71b0cbd18de3928f5c8c6b1c9436346338d5a1a72318c6ad0d2118be37d86de8c5b1bec36a462b8e2e1c4230dc7170e15186638b86d28c2f1c5c36246158e2e1c0a2c2c72b0b091816395870c8c031cac38445b38d561bb22d7c6f90e29166638986ea8b2b1c4c33e45818e4e16022c4c7270d61161638c85ae802718c400945818c5a004a170c2c1029208a4170457f81a200fc7794159827e056229ec5eb0c0914660258e36876b01bc1da408f80d6023a045c06b0115144e2e885128507175414141ab809206aa1dbc06f076d0eee03783ba835f01240d741ad809206b20d8c049036107de03681f683e301b40f841f580da07d2165c60b059511662e984588977182425d44bd8c1212f225fc609097d12e630484b886d7012c1b54109808e0422087c047021d04460238110811301ac044408d80d60232086c0470219042e023810a8a23174428845178ba2146228ac5d10a2913062e8851688bf174c22f445b8ba6116a22bc5d308ad11762e9845c8503175414042858baa0a1213fc5d504fd0b3630582cc8593182c16443ff8c1213021b6c04b06d90dbe025836e86d3012c1b44055873a015201ac06d00690fae2f486e28763175472d43ad8632395a1d4c00115950e9e0008ac687430004562437180022b021aec001157d0bf60008aba85f7000455b42e380022aca16ac00115610b160008aae85530004555424380022a9a11ec001154908de0008aa283e7000455c41ed80022b220f3c0471d85056603280cd0256048204bc4a70bd6180204ac095025a04ac6444095996604bc67e408780960dc202bc6f90d510156002860f0c16021c17a82ef0156015c7c98ebd026e091c2c78ba31d12015402cc0971ee9015600280870c16))) (q (q (ReplayFast.packedGroup 6 0x32c016803b00d20f84187819f0cca360403e81410e56068c78d419f808e351c0248db9007616040d0819f1e1205046c04b1d89da184a580c14f08d203f23f7c3c71c721d1e48f83448e3f1d1c38f87ee93eb13343094815887e0d123f7c049009635f40e28d828e6310fc071471f8e3e0504023804b028a35445808451008a0d7406f83731c8a13a45ad881502761cc2395ca25019601f40d080128e3f1d1c2288b610cf62d9c58e80b7005a012c022835d06e60124023871f1a822d94065866713ea372a38fcb1d009601141ae80df06e602a404e81bd036e1cac4fa87310e3e13343f7471f813a012c4b7840f07aa094438f49f589da27d2395c04b00321cac5a64b6788a2037c3938b5b0e612d863a380b702ba2d6e0258451164e2c760958129013a0224265804b008a0d741b98b1d13e92d5e09880b300f50f5e1eb861296ab13443fe4b4f806604bc0714b3d8c7219ca596c01b09922cf2561c1310d551d1e022804b1891192e01980b30c9511463a384510096011459d8c4893eb184c40ac0a9013a0f643f7cb4f0839181e26a80a90096011c022801b0b8616e4304824316d6122423486070fdd1d1e02580490e8e20541c28dcd102a0e143a38b2d13ea13b4000804b178e184a4fac815070a1d1c04e804b037a06dc6f48d990b3e27d240ac04b08a21d1c0248dc5038a205255ec56115b120562288747009638423a3c45106f20dfc3a3804b0092371c0de8de50b3a14dc5618e188e8f11441bc837f157a2cb45aa84690e8e129440a875696ab011c6a74b4397d60dfc66d445186e62d0c02282fb08a22d52370c6e10c6609ea40ac61d0c462052228c37300362cb42288b3c96932d2462483831be92d261be8375188d2cb659683730036005c26584cd09920d145ab80f116912d5e00b80f1009601145ab8bf90706345a5abc37d06ea2fda5a4c04b008a2ff468e83791a312cd659a8bfc968f0dfc1be8d28965b2cb455e4b37966e38341c38e10966f0e0c59b4b3386f20dfc1be8e14965b13542774abd86e62ccc5968abd16920de41be8b57168e13a47094b57965a2af45ab8b4896b32aa42864b5786e60de41be8b5716862eda5abc37d06fe0de400083730c262d4c70a4b49965a2af45a4800106e6012c2748b57178238841c28b551c192d5e55e838707062cb45a484e900020dcc0258e11178e2d563098b53815202741e98b2508392d461e986129693012c70f83871c452d1e00d8455167b132c1a24ac38a461d3255ecb2d167a0dcc054809d009601145a4841d15862d441bd838118ae2c945a3804500962af47224b5195862d445a3837316860274054841d164a39125a8c04b008a31941ba8c5c958702741b980a9083a2d1c27480451586012c63083730c2631b4592837718b12d3e49c8b4b8aca184a5a4cb2d1692012c0228b4b16732ce46304b4b809601145a58c57070231925a5c04506ea0dec62e4b49965a2cf45a3837307a62d0c7224b478152029c02580470b8616e4304848509c92d060228b4105c52d160a081629687006c2e985d106912cf6022804b18c631ac1bd8c6e965b2ccc1b9804b008a006c59e84eb074e318c6378377165a316a5a0c0a90092011400d8b6b167f01541b84b3d967a0de41c2804b09d6388a59ecb3309d62cf2596c45316592cf60258dfd06e60dfc59e84531c2d2cf670b800100362cb259dcc4d06ee311a59ccc5906ee31b2596c349068a159c5964b37870a3882599cb33008a012c5fc8d1f1a420e1c2758d1c96672ccc1bf837d1a5213ac6964b33808a2ffc0228b33166b0dec6004b33808a13ac5fe400b8d7a3c6472e8f1b001603f2598c4f70a252cbe2e385bb09092c3e5878c34965b005c07980f10baa38ca32fc0650cbd14ee30e875a8a6f14ec2dd853696572cac1c3837d1bfd2cae6fd837f1c0d2ca6594838506f237fa594cdf506fe37e2325c1310c952c9e5938d5d025e32c2593c13102563282592c01b0ac615841a348038152006c58d47858f0a1e4c0c588029647062474c4b1f963e2fbc5ee812d17d92c7e58f8be3025e303a58fc13102562f82325c07b0c96038a58dc563076d2c662b08510962f13c42834b15848e0c1a588c5690c251c9618587248cfb19f413a4b0f8366310a586c1bf18412c2e102824c96131d3439e83550e8d2c1e1238196960b06f40db8d8e8e6b1ce41568734960713dc29c4aff86160dd41ab4afd89a2115a22dc01b0042009c716845a95f702842c94af986260ed257bc1770355049e25981268203051c068810095eb035413180ee8083089c0204af3817a047a4e2c4a3138a105a378c62b0de12bc6302869495df217441780e111a12bb6023810b003a02b2575c60b0c252ba62158ae58be61732571c32914e313cc28345a58b4a169c5384ae1864e153c2834adf8b162e8a56ec611011604da56cc4f70a2118b63168704924b24942884ad58be611fa569c26501d60a0a568c56b010a086219ac33500512b2e6168daf06f236c2564c2b5034a36e2563c4f30a1224864908706958b01ac03685690326086a560cdd9198e07f46ef4abf8bd2180a55dc01f03552ae60518ab785ea0c0a559c62f08852ac62b08612955f33dc671812d1901205e30e8816955b12a422b4aab8a122aa630a869a93fb01ac036824713f92a9e12c827683d717bc0f54aa580ee) (ReplayFast.packedGroup 6 0x2b7404f82f29cbf09bc25589cc9cb713346f3c60b1bcd263e26684ee92cf259c0c5898e9caf0c441b649c7880e106c4e34e2389e6157234ccc231b0e06f46c7413b84de174c266860b01da27cc09d86991c4615b234cc699099a24e409d4e498e3a17fa721c6231c7b18744844e3786ca128c1cd4e3184b235426f3ce23026d35f61958de684df09bc6be4e23899a0f64309426f84c209bc710c4cd19c1355e6ab84be949f10a42c24a0f949e187c52547df949e188450747938fbe1e4a70cc5ed1779384e2078e119216383630f89069beb17a45de4d7d9afa37d247fc53f11fd37f620084e49beb13346718ce08e0b0ca42a587049bd302842724de7865228c23efc7df0f9d2976211842914b9379601d87be9bc7104420080ac9bc3134422c45ad8b5a2f8a3ddc7bb04e92ec60c58bb11391092e12583069b9b0d9c2994921924214226e5c5ef0b9a2cae27e8b2a9b8f2f3c0144dc5868e36660138196945f0adc5174baf893e1ff24f6c32b175e27b2323c435136d18d631a86468cfb0964157867c978f158c5e34d83974627b23ddcaa913910f0e3dd83c29afb008c0f84d758312252a6b0c4d31ac1311e15b8c469ac3158c3434d5d89e6157a6abc3cf026d35460c58ac69a9f06942924d4b804603ca378c6f10ab929c62238ba314e134e61d283c29a670c5c1a34d1d97461432671c26119c5346649c81369a2f10d471a47b587ee1ed267ec4350b9933d675f86b899c739b413f4ce181e604d25e4c259030a2f2266dc2f3059533561fb83b6996b0c947394cb389ee1452658c561166132ae2b085168c33186436e4ca5804e0d124d9c5d109ee26ca650ce6908fd26d612c85df05210ace4da885110a60acc4324ad981462b62637c03b0e79316e00a8c5a98c70da429b4c439172187445b4c21803e07c24dacc21188626d2630c5d90bbe176c4e74c5d817e09424c4c2bd1311316e16582cd00da312262cc06d05993126136826f005104e60358138988f0ab44354c4385720aac43f49b5855a26d2470c8e1074a22f2610c2af057221aa607c0e31d820572558c5d1156130061a18bf786260eda5f7c5610d0d2f8e0c2827487fb14e429a83fd06d12b660ab8e78956b159c56c49a5934a0b9455a4be186260eea490c5a712412f6e2b28aea86430fb419083b6944f0adc5134bd9804a03ba5e7c5f109fe17320f8c1f1059d1a662e98563099e2baa327c6990c9e09e45e7850a97ab38c42ff4bd3942601dc4b04bd18bde17325e7c32301be1172571c5bf0a711c163828a7095670ca4571870595661c125e6c32b0c5d29be2108a6e979716fc30145af8b5e1afa5e4c2ad04e92f1e3058e328b530cac2d44bc5814209325d6c40f175a2e12526ca4d089118be070862f13912ebe5d787048dc3060419186e0978709642f385849783096413a4b818be20a9255acab517012efe12c82ab04e918b61e2862d0a152ef625686e2977309641578274976f18745324bb58c3a264a5d9c26705ca0b2a5d8caa904f12e563128b948c5f1c1438386330c5e09e42d68446975f18bc2244bad881e0fb41db831f1757130c25d4ba98c16099c4db4ba786320fd41db4b8380de38b422b8459062603a40144a6b80de00a40778b8294d302ac17947df8fbe1ea4155803a94cf29a430f861d14cd29a6534862314d528565d3862114292e9e50b862514d52d5e3128b56974b10d40144ba38c5e1c12190c321062614420bec17d02de144a56cc33f15b109de38e86970db209dc2d68444973b13dc5ce4ba1818e09525cec5e90a652e660708838972f10dc2e64b958c3a24a25c9c437020a245a411c0e110452e462d88612971f091410e4b8d865239ca5c5c2ab154d2e265c4861f0c3a2a6a5c4ceb3153d268630e8623134121ee43d861f0c46268a370c6e10891285630e8a14933f05d40fb487b934218744cf470f884221ec3874b878c3a219a5b0c5d90bbe26125abc61d13112d3e266813693c701344f1466f816619ba228c0b308a12b262a38ac8968302dc0ae473b829e1cea59bc5c905952cce0358b60960b03345a74ae983822c12556cb33166d049e0a58126940b174c57446578456195a32ac0430ca9194e01586528d071324556467180662d5a303c153140902a606086708037182c00c81f7014e3bf4023804504863dcc068804b06ba006c30480a9077a0dc41f08b4100920b141108607074e13942308147000a3cb434182f4970b0fb43da4b83862611725c0c26705412dfe24f845692af15044ab4b7b82da06ba5bcc5c90a7101060b5804096ef3814704855b1bb127b619589c8833f067c4f68d6096eb132422c4b7391ee231c19588d496e317cc2f8836c96df17c427b853296db15542a28a4496d30b3c1028e6c96cf155c2aa8a4096cb11d47464b61808a02f47294b5b87322bca5a9c0bd01112d360b781969697130c21684ba9677173418b8b2b89fe00a2594c3110d252c264408867055e242a561c2cf05e92ad60ba81f08e5709342b282548e3f13345a54665899e1172228c033158506860a080bb0229067e098812b194901f62e385388077011401d871f1676011401d837305f62ad45a98b2d0c2500ee028804b16520dcc38f837f01520274025804900362cac6dc81bd1bbe00ec70283c7083a26b42ce8537161100ee38f837f08a201246dc80471a8e)) (q (ReplayFast.packedGroup 6 0x3c9432483ab1efa046c03f447588f611d40bd4de9805a033409580b7024637a40294aff87ce2bfa744c3e1061e0d5a64ac38d0d49324e066813f02451976016865c97bf32545ef81c519251b0e36c86c29d0f1af472e80fc82b702dc0ad8e839e82014a736cd5d0302076c10b4e5f8aca091c2d04803810a200a599c1571665251e2618946927f15a449f49db804e276a72dc03f1e11002e01f800a96b305045ac4e31848a02b2713ce6f01e1387e37f850c971f12a4277408181022e3a59cc06b00de0f72556caad167138360828485031e120a635c1050549316e7138e1f06fe31aa56cca3715b11b4e03680a30da6316a05ec0bd0115380e27c833b0a212b8657085169bfb18843e847d58c3a18943ea4de99de218fa296c52d0b99108e21184469bcf0b5c4344dd382ae0bc26cdc5f10a7105f610d817d1aa1364e27d8c0099fb17cc67e4d579b3631b40db8dd29aa307dc10d4d3380b60e8268bc2b510d52bc612f89b684070784101494789ba251a56ec1e115ba2bc42af4ce19d82038a11fc2e3047e08da631c6330e4617fa5cbc5ef172d30fe04d824c813b0274126426f84de318a610ce9306892bee57d824c9803158428940ff81fe2d3a11fcebd047e07f416a4bd58c3a2db20b8c17103292f1e13082809763008c0ca4b838b92144a5b6c2bb10cd2dae1dd84f9062613025acc0cb01f92c96123821c95d317443098ae58b82144a07fc0ff162a0ae2570c34509f2144a0f4c55b03d129be5b5800494bf0c7c1da4a5d854a0a840a9810a93af17440b585d115b2345a07fcae101fe0ae233fc09f1bd10ae62078938831f0fec1b5416b84be2b9207fc18f157a2bcc2b085d103f2021415c84cd13ea170430484c10776082410689d706e2001416a82e307520bbc07f821f0e06156c14382c506ba05ac32b867f03d1250e263843b1286131c25d499d94ba29bc52f42b9810a063c55e8af30ac2174427c84c10326082426689f50c120b5417d82b9170a275c1b883a90ab618744ce4ae18ac21744493c60b13e9063e03585610ba2249c59884cd0cd6063c3318ae100360cec01480e902692b8604281931cde3382513ce351486289a514c5f1146e1732513c0e7050127962a38a4692e727940f08a288d3325cc34c499d944e267256ec1851d31249e493866a95b317cc5cb4ad38a26172413f4a4f81ce00a2521c26304ca00a251bc269149d275e521861288e711cc23685cc92d30ae430e896892e728dc4b9492793ae249c1f68c00949f09ac01449d78ba215844eb820d13ea1684521ce870009275e04289d694772b4c1418263005128de0e481b3185928be076828493af15842e885130b8213e4388834493a731344d1cddf037a36e24cbc5f3086e09ac2e6498989a238b401480e908b10ae645282b9145e268a15cc2b9131125de169889492e736a45748c3e92d3219415b88a292cf228c158887e92cb041c48b41d383a607640ea81c31855233626686869143035406b85cc860b0c146d481c5187d200e269871a8f0b2db45218547149519f60408136882302b40408b4e8803138c0838488860b06fc0eb8c2c8277133409d848b09de2b642008411060a16dc6f346278c3e242a2bac5750c4e188448445759142187c452425784ae235a2b6c493119914d6421849110790c160f88e6d059d09be2f7853484cf22d430f88b884af22dc24688e482771334305826f0ba604ec12b861312ca0c142b685751766099a2bac60b099a174c3098a790856127420a84ef08ae101c20d8ad9164a02b2133c575170e3a2425482bb0c3a099c52c89d312f2292419382590316153c5ac827484cf13cc13389bd13821e144dc426789e6177c12c867d12e6099c4b68a4f0df919f612c85df09e6062c6a8867d0a9e28dc2148a3a8aeb182c26685d30c2629e42168b4b09be12fc56c880304950c1613785d304ae2f1c2ba82e5060a10441284575899a09bc30585d30c2625a44b3849d178e259409d857512ed25fe30e88808aeb17dc5c484f30c3a15d4745897f0c4627524bfc18b0bbe19f4311842914e525de5e389a092d310b46ab496584ae182c266826f0ba6184c4b289690ada106c56e4971855a21fa4b4cbb312ce12ac48284ab0ba62f1c4b48e0d055a275a4b4c4ab0952174c5e38a0f1c1a25fc55089d70a9638c24b2c60b099a09bc2e982570c2604ec4b2856d099a182c36f830692cb25944b3c60b099a174c30984ef07a62b6422b842d085637f24b2c5d3178e12ac43d4799890a1b9423f425784ae1e4e30e862511491e162ee854f17aa2b82136c5d90bbe2752133c96915c2259212bc13b04de174c2668e5f1cb62f1c3c985cb04ae16fc136826708b2115c06f83230dc6066c1598d930f0a259c5c18e03097e1e644bb818b13391e661d28997176225c23c9c26f0ba6396c5e38e5f099a182c741842b08ae1e4c2f98317082a0d1a3c9c13b0c1609bc2e98e5b178e3a0c2668e5f0856115c6998c21082a13bc3c98ad90f3134ce04b85eb1a653a0e13785d31cb62f1c7418e5f1d1313342778ad9080e139272dce5b13993a0e21681f1004e3a0a6fecdfd131d39b600c8a009cb709bc266860b0d0e15b42e98e5a9cbf397c7368267059607c41758019138d3a0e2668e799696250e4a184be9cdb39b409d87011cf139b6137860b099a174c72f8613178e) (ReplayFast.packedGroup 6 0x114c27783f10ba61834689413d80420d1a067c071026d000e30e88fa8003132403881370ba6000c000815b06221324009845309de0fc4730844f1c7e02cc09e82f702ca19e4324802b00f60efc1a384f70b9a228402580ef0e66290a001c01308a6056c594846105ee04f405981650cf6190451280cf1c7610fc0018a790ef2077430e849680071324009845309de056c59484611c7e0c441f88e6102c20bdc09e80b302ca19e4324867b0c822894067844f1c7601c42e9843f026e077424b80030192035411a814101f908d612185cd09ee30342a7882e800701c409b8b2906220fc4730804b016600a411a8141000508d6188804b005238fc1f88e6104862bd459d400388c203f400180d100f23dcc23a8e59182607fc60841dd9816306c0a0816781a203f20b0c13d02b601c426481371049056e17b813d0166059433d8f3f019e004c2298e3b00e20dcc1a0838d14f610fc17b81650cf619041b9815b0992105409b882f0a9a20d20adcc0d18da3aa46324125878e28c2072c8a101dd033e009813d1c76132422980cf09de055402384c908a613bc1f885d30c260c1c1e983b90dda1b7c53c877506be188c3bb40cf8c16182471c80050c0e2cfc1834013816638ec09e80710e4e004c019843f05ee3a7c092815b154620ac0b288370cf619e431c864901c62c140728079019e058425481211049058626484ef1276300a0adcaa305ee132421f84ab1cfa13bc7558c03027e03346704125887e0bdc05980131d3e00cc71d80710e4e2a8c09e84c91056059433d86791e7e18e43248a7b01c62c14072807906e6033c0908837095639f42778b291d561e22090c4910bba156415d85ff1d022f8a009ce3b00e21c9c09e8013024200ac092815b027e0514676415b816638ec09e80710e4e004c09084c90056049427784a9095624c4551892b08960bdc01e823d00c6174c0b086790cee192403d80790c4624bc2038b4b13be24b40ad8d2509360e7c68382350c6d056e26b8932824b0bdc092893b19a604fc0ad41258282056a090caa3024213ac49d835317f20e344124121899213bc5ff84a908962fb45a589df1a2a24b2009caa306e62ca40598e3b00e21c9c09e806305ee13244b1813f02c219ec33c86771de21924379812517f200ac03d8079002613bc5a58d1f095638e468d83e309b5004e0fc83bf007a04fc26484eb07e224ec22c891f19b2297c09080d11a3620b415f83a3073e004c31b816703ba07d46824125824a04f426480710e4e0b7c27784ab106e187441c42df954613ac1f88157123e1392092c2f7016604f471d8aa312c604fc0b086791de2049416f435397fa2fac233882a85bf2d0c0688123096238e45a284eb168e2cd2092c04305ee02cc09e8e3b1546258c09f81610cf23bc433b8373165201c4393806312762d2c71c8bf5168a24dc09283530c6e0b7c49e4b45968a0dfc5ff8d1589662fea5a2cd2d0966349a49dcaa3099213ac0aa84590862042a26dc4b31276187426d496386e62ca45a2413d9a6204f41b98d1515462ca4096813112c534c668a8e3b025a04c45f64d158992114c27785d3027a0dcc71d812d1ee60fc4689c49b060d2fd65fa8d1306fe34525a2cbed12c7339c1bf8cee8fd72f641a34789980634dc1be8d348937184c1e986ec827b0c0c09e8d6f07a61834264845309de0fc42e9849b060e1bb636f85fd818e10722d9c61d1171126e264813d08a61bb40758d6f07a638ec21f838d09de04b405982f70bfa1e244b18b45180629ec2d9849a8f13055c023810906be0c1c37c86cb041e1fa403b87868bfb13bc0ab812d0c3a17f40238109060e1be4365820f0fd601dc3c445fd85ee258c5a28d3b0bfa34c25a2c0b316891bb618380b31c7604f42298e83099213bc1f8812d0252031c7338a7b0c86166421f86ed1a6e34ec69885fd09351bb63768d7103b235e2733ce6718053a0e09e84531c760bdc21f8e829d53119c24a4e83828203e409680b312c6058c33d8f3f0c8229ec24a846108ce30646bbc38d165135be264812d1c76174c7b98612968b2d1433d8f3f0c8229ec24a846718311bb617b843f0b2a16640b1849b092a050c2308d6f02aa3aa43764d6f9ade17f46bb4a7b8056014a4b1c0b3183634dc01581411d06058a09ec1311c7613242e9823d0c2604f45ba84a907a6258c53d856513a12fde04f80ab083929ee4538077107904f60598e3b154604c4096807105ee10c45f6802b00a6190c2ca8b4502c629ec09e810a92c72a8c098812d0992258c2558e7d09de116475583150d26339c6698ceb08ce22aa518c3ed17ed258e50785650ac6258c03b8a309d5b01dc4264eab82aa043a754c0a5143a139274fc0cb1d3d3a9e012834684e3009c01282709d4b20dc31188349d3f0504098803319c333840b1427184e20c5a74bce971b620a3c6f74e97851a0a2c6de4715818a1c520bac1750355335606380728b5f0c4c66a45838b5e160a74ac565042d2efe0a9810e89bf137c1f684b8954f038455349218b462482153c2a7177d3a460d481949d1b2f2c13f4e8b81da39fa578c5cb0b7e120a37ac5d515e1136626c81231de21bd2736ce2d08ad395621b8484994313cc30a862b1cda14224d1ce5519411966026830513450eae2598d6481f7148c28f8dfe80ff0c3c1f0804300d2051c32c8f8f01f6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1324254888a85231ec43d783a50f6d09362548b7483cb00542aa875482b7195455c4151943a01ac00e80f1098e04da08cc3a50de212d200ac015014a00843ac864506d237d4043407f8592046203ac56b1c65005603a807f129e005208bca9319b901866538d53025e33c200ac0a3022e0bcc62c801517fe20145fe401580de12f408b80150146029404d815b038a0794179806f00da01846b18da31b4212cc3d887c505a61e82030c117002a028c052809b02b607140f286f705e6054401e806f00d601841268d6b1ad232646978d6707c60dfc0588469045218ec744424d8dee045c05182f3038a0054052809b02b601bc3cd8dbf1a7e36f4259846906fe1f6c04b87f083cb028c179806d1b4a37043cd8d6c822f253c55c80a3129e01b462c8bcb1585044e0e281d703a2361203fca7902261ee43668075038a07440ec81130f72195408b80a50146005404d815b0cb21cac126829100fe316208bc6550f2a2ecc62c87ab05a2206c12c85e50cc1044e407807503b207440eb81c5003e044c0d681ab0fc22dbc2b787b3022e1e1c0f082030d1e1a84302855f0b56078e16182d10605045e05289fd0b1d044e3bb8075007a01bc035806100da36cc65e8d651b62367c058802b0226045c1f0830f03c6079476f42c993fa1eca159c7b103c21fe2153c12f195101d603a894f0eb10a3e2ce8b6e80eb1d3c03a80a50146005404d815b160601fc2f482c9161901d603a874f051e026c036801f04a209342b08ab90caa0b3c0ca8b82851f2a14036828f15720b3c40385bf0c06202a147c74f0ad22b1454280a50522180c1478593100e2f8a148c06b00da1eac405879505661f442f381a505da096462c82d104360a440c082a685db028c176801f035e1eac3e887950f72202c15582d30c6d01d654280748233204c30f881a816b2c9c1bd407580ea02d40518ab905d902d632a80b50e9e02940358593100e2f8c24b8701037e1dc45f38c15025a307205ac075003e06ac03fc0a300da2b8c561407580de01ac030806d17ea2a143d2872f0f56203c3e88c590dee1ee45f682d3182e30e45f48c511882301c0f181e103ca02d41f0830f028e034403f81191dbe0e9433a807502451e963a78a8517ea1e9459b88070f951e963a78a85014a2cdc2c988070f4a15842d04807814a164c00f81af16f22faa3d2c0a50b26202440687a5100e15cc16c8c54966f02945ce8b370ac2163a5f6c06d18762fe460c4b798a42125a59bc4f70bd214e47508b308f671ecc3e84ae38b7e2de2164c06d05922cdc5714b0d9036028c17a8bf51bf9201603785bd0f7b130c25f474f950a1d3a3d9c62110351d3e3a78c030f66253c40547b38e9e15044a788048d9b01b436647a7961a307a3a7cc0317da125c290874e892f02942c984968f370b043d6879b05b21ef224bc01f035e01bc619806d181e30dc28e8806851f16fc00f81af014601b456182c9051e1e9c40388110f6e148416e8c2e851f1bdc00f81af014a01b42c9828f092e303c29087a5101a0b743d94c0f9852156c61b44979872156c62a428f803e06bc0378c51181230cc24b828f0f49303616782f09817114c1a44c03957e1f825ffc0a5014619142724bfd89d61b8a5facc5915711f864028bf50aa610543f0465580da2472027c655009e049a5fac54d102512f626184bc97db2fb455f8bf497f30b046274bf5901e01b461d806f18be156c6338805014a163c20784150fd22fd43f0832718ad2fb63a78bed0a8220125fac0210fd20d2c1d28a1d0ff52fb630180a5003e17b42c981af17d7319c28f8c3097c701b461d806f18be319c2ad880f173a201a5bfc5bf04fd2d1e2b38510968b15943434b4384362cee05f8088966b18744c64b0f9cd60c1a582c6211215207e428887101c2207a57ac5ab04e92b6677186e6800f001c7444abb90c6187c4334a878c9219c253ec0c107aa022253ac4e11389297e432818b11f128c63108a74943f179c6a749f19b72351c1478df28e23174c38849e183120ab412c8ac688df11bc1d644b7863e12dc1de49df83de0b3a4d8c56903262cc24b1c5690a252576267834308ad24f656c80289277257450f81e113c124de49b8b0f184924de49b81bd036e364249bcd89039236aa497c03d0172087c08c492d8ba6182426286129257032c0a08c0e8f131344736477994de0c4c00246d79ce2108436b46ed885229f216fc6ed05be04bc6ac47758ace145a25dc0d709751bce2158b7e8ddb04c416f4641826204ac64c46379bde14846d646079446278416e89b0859b119c5ac41c783b60b0416689f083770fbc1b741b3838e181c0dd8ddf036636e2303c607039606e46d446079b1e06fc6c341c7838e07540e781c31b09071e0dd81b5038e36aa0ddcd911b1206ec6ca4545899e117a283c3270a0d136e25586e28937125c6e78e1b0a46389224bc4971b9214746e844978a42147c70e447588ea04bc0958cae88eb327c0988d5a86f70dec643435386a631ea1d1cc8b19d604b467f437b99f604b4673435399be04b467942df995a04ac64e42359a02323c0968cee83bb07742a385510aaa2a1a0eec1dd151a151454441dd8a82153454b41618aa62a320adcabb015900be017805280272ec4077400182b638ec00981610002132422985d30c260e841ae837b03d9056e0ad84c90026) (ReplayFast.packedGroup 6 0x8be0f08dda8443030479042018b9216ec15041d78746131c16c82dd1105072e0e58dd703fe36420e5c20103fa36320b6c261050505260b685f8809f013c64740af883a02bc7264127878e1072027c04f0c75036e0bb81ac809f0314647804f1922005402286751ec1013e647804f0a3a3d44643404f809e31ec2c786f0809f013c4f38e9b01b5013e7a88c8f0ade0054022804f0a6e049c0b6802909fa14cc2f88ea0824f323c63c8e6b0395036e6478e3b18f2016c7a88c8707d232141bb830b06b21ae479280c5002a19d463e85ab02d21a341f68405191209440fc81e8815f132c20e405786fe26ba027cc75024e31ec0eb8017003a19d456b804f07e63242027c0db190e049c63d852300ae31cc0278149015d075e2c78c7e809f015c639812718f6013c0a4c28d1901013e06d8c8707d2013a057c0db190e015c63980c9002e007433a80af015a0fc41f68c8d0e763222093c22101b6321c02b8017003a008c33a812703560a1c13580dd087610dc02783df07ce02b433f8c8c809f015c639814700ca013c0648e5a824f146c06d8c8700ae31cc0648017003a008c33a80af015a0fc41f681ab191a3224143873a81b7049c06d805b17b9049e1c98bdd01b7036c0eb8c7e81b7007433a862880af0074093805701b631ea093c0a100ae31ec37b8e5117b9036e6478675037e071463f857f17b9015e63a806501b603640278acf159a049c1438299190632040a4829d190e010c110822f192214a44cf83e918fa0b94394805705c20be463b42e5815e39443038bdc853b049c06c80db159e2b3414e85cd004614ac0d642278a5614c42e64221804606b2093c0230355013e1108023035608840278c91045631f44cf8231190631d4012801d002e312415f80c90cea0a6406e843b05ca321c5b28e69191a32240938673144a089a172c025003a005c110804f192208ac63e899f189208c4641829901ba10ec172822518fe0ee464483bd096e2f5a1dcc025003a005c110804f192208ac63e899f189208c4641829901ba10dc21d8c73050e31d41128c7f019219d429683b9191914b625984690e7615f4536404f87e6013a294c26b05320b2a027c01d004619d402781f718fa087c63f857f0cc1013e00e8017044200940118acf159a312402781ad045f14a4296404f804a0afc11080c90cea036c21d843718e60ef463a8c890b26146c2978c87009e1394646422198f6005c1178c910cea0fcc11046fb816e014a0f4c22b03d11bde0e28c8e8de339ac63f46e182f607da33acf690cc3323c31dc63b17b91966264845c8c77076464041d783ae323a2bfc045018602b2113c287053215fc63942218442089c63f8b6318f9146638585188c6f0c6428c460783b2323a2fcc3170051179e0aa810a8b5731e40e5c1cb18fd12de5d683f7096d163e0df8c8e8abf0834335454f81e239fa16fc2df155d0b4e3038a0305a6273a16bc60705b20b5c4d444c7874625dc45243a3874622021bdc37b11b112f651b890e896b041c241c5f3090504662148118892f0c2c4d7440b87922e9a0e7c00f06ad06e60dc8d951b7206dc62641b9839e07140dc8c22839f361c0e88c2c839b07346c481d9183d07360e681cf18690c160e9830513a50e8e6f3886a86f72e6443342ed837207146134113926e0bb408987a685db24dc0e581d1037230aa161c8b90567188444b41e5924a0d3209cc0ed09a204e20a8c61d102102563118816802b079453c80950586005430e8796812b005404a81510c4a0bb43b282b313f10bb673f815a856719543d682b3158a1f340f0877c856719543d683a306f607843e64095802a103c04a82b30caa18941d1837b08160bb43b2440b803e056c0cb86f885db1f343e287c105da1eb21d1c01513fa15443e3437b802a15443c042ed83c20e8a159c40f058600741594095881e0b0c00e8095056703bc1764095812a15842078ac50566102c3b48773074a01b40378ac50ebe1dcc32a876303c22df42b0837a88171954037840b107e1e0c3bd83a502362c841bd440b8caa01bc035840b092e01dc25a87b7074a2b9c1bd44b582363dd41bd44978f5e07843f3440b8caa01b41d187af02362c4c1bd43a380de01ac03680771982326c1d2811b0f6d0ace32a806b00da1db43f1877f00ee0acc56d837b899227ca04ac40f003a03c4399849701290bb63c787610f1a1e441d28094833f067c1d142c383ca09cc00a801d06f62874161812901de025424b856305da102c3a5854f0e81125e3a48743074a1d4204ac06f00d6025424b8d5f0262328a161c37b002a01ac25a84bd02660b0c2ac8766897b0dec139806b003a1bec07744b586f601ac37d84bd00290dee139801500d60074079813306f612d425ec5510edd12d600a85f904e601ac00e80f302661cdc1d1837b03ca09cc00e80f300d604cc39b8497096a00542fb840f082a1f7425787d7128e0e943ed44b5802a17dc1b9854f095e200420789470fca0e943f9437b86f617e400a437b802a151c1bd449780de01ac04a8ce886f709cc035801d01e604cc39b81e5002a026c15d8e51092e0054139801f06f61fb4658819513fa1f521bdc015057609cc035801f06f612d431287cb06a627f40dc81c5032a2fc225ac01f06f606b224bc7710ed60dee55e86e119610bb6267834316710b261a086f28587)) (q (ReplayFast.packedGroup 6 0x16cc3ef47cd89921f323e7c49d0ec51f3624e84ee8f97133458a840f1a311f2604287c789a604da3e2c4cb0cfd1c2e4e88a0e8c5729e4385898e8b5309d434d862b0b52397a3e1c5650de1151e2a38a3c8f83189444b443188561eda022c45d008a10c4217818d00511cd639a88248eff148c14140bf817e023200bc0170efd1e8600b87a08877005c21d4439802e10e23cbc0170f2d1efe00b8e7a8e67005c399470b802e1c2a1f9c01707e51ee600b8b2a8f6f005c6e544fd802e13f2297c0170a5d073600b81cc8787005c1e147b3802e3c3a2fcc0170bf112f600b84bc8f63005c51447ad802e1fda3c4c0170f111ea600b8e308f47005c51345b1802e16c2173c01705cd1e7e00b89888f3b005c521478b802e378a3bec017138d1db600b8a3a8eb7005c51b4411802e1042125c01704951d5e00b8c488ea7005c5354335802e0cd2353c0170d4d1d3600b8a008493005c12446c9802e1b22365c0170d951cf600b8e34815b005c0564417802e105a014c01700511ce600b8e2c8e6b038442a46ed8656229a33fc56b13e504ee380813a8b5315bc71145638b5239222a6c56b0d0d0a2e1458a808a7715ac042821a851715343834289946a35f45204165866e19fa0afc017149d029e069810a8123064c2b48ad28097159c024c4cb13e5011e2b18680808b012c141403b8ac627ca00dc1650122057a00cccbf03b22f9200bc2890516011c00b8019056a1d5a00cc01b00760124022801903a62c1c0da401b80362fbc3018b2d0b762c6200bc53b008e0a2c01d80a70dda1ea439a8ab707622f1c39c85610c0e005a39cc03b00322c540cb46ed929e1d5a179c4210e090ade19484f10dd90a2e6378289882a011a04ec4c51235012e2e5845c808f1d4c30f875a807700ec3b6879c8077253c01d40178036005c46680f080770d7c05382f300960124023873d00760274144877d05160dfc74b8d48851701240238045185e0a3460342898076012c0248047008a1eb41458289180a0dfc6a0409d8f3a029c179873d00761ce402480450f460adc0da83050f16064c04e47398e7a180c2f485eb0e9a14fc3cf87ad0e711e7e025877d1c160d543cf47af8aca27ca3d6c2d10092011c4f8828b0512350a3cec7ad0f391df6024804713e21df46e147ad8c3a1f4a3cec0a70096012402387cf0f5a37943df86450f861ebc2f485ed05e61f243ce83551d2e35241448d408f5f180c3e747ad86be1f3a3d5c7ab1512154c52247ab8a92150452047a79b4e070461e46318b9216fc2e285cb15ee14e208bc4d108bd018608b8061026204ac64b454d8c62080a0b0c1610aa22d9c2ac8a3e82c315340b08a4a8a9b15345b347a58146195417847a18be6121459785c30b961e5a120c239048225ea2ecc5dd0bb11e6e264845e8f2f33f449e47919522187c546478f88821252198c441006e0cc237ac61d0c46296a21dc6090b9a10e621d843900510c7e18f86f4887b113c21e478d87b602223c1c49111c51e0624788d48eff01b472946818ba61a023bec28d1a991dce0c38d748d8720d407088628d63054c1818ece8ae31ac42b84389891a39cc361838887f30fe457c45078a7e13c4283477186d625923b7c4f5143d1db63108625103112d627184b4842b01ac10a476b926a124c4994769820a03723b3c67b144a059a3b2ce6f01e91d8e21589508ec310ac7208950845b235c41b80e110c908a611682291b3d1d7e1ca8e3f165d1d46516827888d716fc2db85c50b961b82214c42909ae11aa2ecc5df0bb227020d1c13f034514962f085248e9f04fc6f4456d80ce24ba26fc4c309bd04ee281813a837b06f42b643b989960ee21acc5ef06b108fe776823e8e9302c453d4743848e3a523a0c46315fd1cee0958c928da7008436947378aca2c92353c02113b5199e06586668adb08cc4f1416b8baa05aa200c5f30801095e2b68256855f0abc4da41a784d22f3a0d1c0b30d4d059e0a38166801711a400581a5034d002e0d1800a824f0fb4093449786ee125a399c0e916551cbe1888ee08e231594388472989a21bca0bfc1a902fd1bb63768b8c8e172564181447f86ca17bc215847e8e0315ac57546f7899212ac27746f18ba6254a376c9fb0db9112607084488a131424554863a8d631ac454b857915351ac62b98577152915c654c8aa10ae22a7a346c5ef0909079e0a9829903cd149627a85790a4915b634684910ad91a36454848f115519fe26784568ceb13dc5e84661890a034c3cc465d88a639bc079463b84b609e2314c0db0549181e2558e4a8b63097c4eb45ab817e1ac22c7c18b0dfe1a5c0dccaf50a1106d60dc81b48aff0ac4429457d82820572298ce7701dd14be2418ad5020a272a296c86d0562225a294c70b06d1148e01180f089fb039c59541a787ce11a40d3449587ce118c1ab8ad90929131e066865c89830f8c4e144b7865629c21f9c0d717490f7e27083ef09010f0e12f86f51b8d0ef62b2892c839b17545218a6f0b9906e60dc81c3039906d60dc81cd038206d461243b98b6216e472643a38046065a176c5631c5d07460e88dd51b3a06dc63841d185da30dc0e88d8a86b313f46e642c19be637641608d7283f70d9458141cb8396331465d81fb19850cf62e88b1085f315942b5841c85cb0e941e186ec829301240a442dd867a151214ec5690981) (ReplayFast.packedGroup 6 0xf6e183819301221754123820f157e05840f68952858f0b1c28f85211c010b1e6d8851d1b75067e0cf8c5b105620b426b88388123016c048877f0df206ac0da424b8e861fd4163827e8123016c048422f92fe21fa048c24b01222c541838303178e0a047b782c70b7e180c2578257033e20dc4198821103a1564117424b8122175413e8307162a03c4499801d004a092c75083d31c96103c12b8e27157a0db455683da84970c0c174840704950f6e45888b7159221b21e9c40f0b3e2c743048b85167d0a163d38b7683ff02c405b8cac82db361c65e81ff1b3d0246048816d1c962e220b6c4af1d1a12bc2ea8603129e16e42df8a268123016c14288f3012217dc12b8641095e0e842ea83d30df21c140258e27050605b42df85c907b611aa382ccb3035e355a1e9c285032628a2142c0910bee12bc12b83a1050a0d341e98048850b02442fb8257095e1c144e88aad0d26009407882848e0b02442fb84af04ae0e84382834d06921f146cc4705812217dc257864104ae38541d089d1155a1a4c01381970f8a271c3828b7291a30094078470591a21c1446e43db853a15a41ed86128d8f188c30e897c88d720145fb8a7e87b735441ed8b3b08d61c22179cbf705e902463638a1f095e095c179809103e2277445b8907109a224c2ab822e85e7287c12b88b7120e0bcc46b4a1f8baa253c72586030b7216fc513827e8f4f1e9c50f4a27963a0c1c5b4820f013d287e50f81c3144d1e9e0ec81c10f4e37542ad8dce945320141834a27981e30ca0b1c0b702c50c0611f8300943f31a461e855b18e1000666380011b01250622983371281202637c825f05d220223f3c6f904be17b41748e9b0fcd283e3f0828085e7239417988f893e327c46fb470588421c1430f88fa9407187c4734a018c3e23624fdce4f050114ae29582a493f338046dd85211c1127c662583791bf5276e1948d1d17191b1e3638284813f0c1c181809f05e91ee63d6875b140912fe21689db062612fa3d8c9b70f721ec2370c6e10a752796036806b0435278e27a8579143d276e2168e78936b26d445a4491917a124445349d79056124441249d38f6a00124e7c189178109d613a85a70bfd07c6479826103e1208e411889892cb182426187ae88d711ac10b46c38d8623524a1c61d14251f962df896506c21e723d5c05b0ec30de462645e38b761f9209dc4d30275151e2a387aa887b12743b044298bc610a218ac31508790f0e0128942858f0b1c23540358c1a00d410d400b87ce002a168c5d50785071e16881c689b3052c26c4667805a199a3d1c7a312b1082e1058aea8e8b159c28943f78e8a0fdc1db46318c4618c24e5c3170695271e19483271175093612686829387124c46c49c18922239a3dbc5d508562a8c07587b6936b124c46a424d86661f8439c824c934f12a43154973899225ca4c4c4d1131123ce0c8877e8f0308344d3447f893e11fa320c6230ab238f2318c78111c516de24f88f285af159440b42d385ae0b4a1a9c5b70c610a9e1a98641054e35524d7c5c904c609944d4c335163126260768bae92f738ec11f49738bde0d9424f842b0cc22eba4b0c97312c125de358830302ae12224b2c5cb04ca1e624acc79d04fd251e0af89418f3a0a0249ec15702a6120249bc2b5110124ce13f8281074603c23bfc2630efd156620a855883f717bc0fd46198c320f1226ec4dd0f9924be30e89408b67038452645598ab216ca48dc05b05f51a062b58680911718744ea434389ee0d0a435c4e30f9910c62e9843090a737ec1bf8c4a907f03dc02748198d2a1a7c73a481181a6179a225c5d10a1e112a3eac8a101e10e6e245839b04ad0ff627b8b0306220ff227dc33b09f50d0e1a18b468aab1ce422b4515866a14520e6c1cd0aaa38f238cc3030d9613ba26fc71909be0eda100c5150a2e171c3ea409f813e0942085c5bb0b9217042e385d10c52034c08581530401201606382508b0f0aec43144fb89ee1fca25ac5f712d10a3e3128bd31729073620a8805051e073420785f701fe106c0448811080e106c2b08015127e1ce4701875b136602b477683390b3a0da45b741cd881e17dc40280ff011e0a3c40884070836158470180150be22af465884f71c7602b419c836907fa2dbc0d4859d0e7206543f9823f03990ce6215849d09690a3e2fb880501fe0ce42078811100a15843ff893f0ba22af427b8819175207dc1478a7d04310a3e4028abd06220a3a19cc5f7100a03fc40885d1002a2af465884fb004a0ce418a831106263a4c0478ba916de0f0c7a38587000a08fc76882e9049513ee27b840f1031080627d81ad0401206e2f98e0c90330d1458c444b8896173240bc0890431204e2f9842b1001204630e855913c91e7e199879e901b130c30943f796960fdc3a24551804e07d22a3c5510ab2151a405c25f054520260c187e78fce0a92402c61d1009040e2f882a302062bb2403c2bb10b920162a888fa9003174c2e6860f08b11fe62e98609085a17323fbcb3f047d1fce2e987390f611fc6008821a8fdb0a043eb854e8fcf097c08580d305011f962e3852b0911168630885a08ec712741a387628fb70a843ed82a48fc7055c05647e181d600a23efc623151d1f760d48d9a8fb70ba408547d781a60a923a8c2e90159111621080e10ea211123eac61108ad1f4e21a87b68fa3))) (q (q (ReplayFast.packedGroup 6 0xa4c30e808f14a624d44b5821d14c50a4e41980e5176a05361498493029a390c30e841513710a4e7218cb11b2606bc3c98425052605347218cb10c820abc1918caa84ef169413b85fe855f0abc38e85ff0b4e176c2d98918855f1a5c36c8449088616b44864293829a20cc30e8984829b053472182af106632c448981a50bbe190443082930bfe1c8430d852512290abe41987931c8605346c98cb1035e0abc212c2470e6e2d4c34c42af811e18744c8894b133601dc0d28cbc852720cc24984151669053672180e50c82053430e85df0bfe1c7434b8aa7107105360a684150c3a1daa0a6c49319621904553869b0d2a187430d841514921a7c247849304b2177c52381a509ea1dbc5e18527055e0a4c2bd8425084e0d5c0a68e86928f188c15d82b5130508760d2818500ee32da061c0c3043924de2ef8c631791080615a898081cb03941a084a90401039626480e50f0715a4572833c81cb20740724723856a09b615d885081cb188c41986410ba224dc723894509ee32c413682fb128e18cc39185ff0f062a8c2f780e4928f212c4318bc910f925160d881b4800300046554941830a2a9249bc3070f250fde5ec83f6924717dc58447838f0622d2488c1f7042d23fe31189b491e700ec4e648dd8c3a23364e188b8857b0af4452489d882a390a419c7931043188c30e87ad1211207630e8936901b06d473581b29007242c30f8415120d0c7e073825f0baa06340af85f9063e200a404c2bd113910e618b871285a310e416847e7882a016a3edc01f0042140210cc5d50d1100460088e6b04311f4e47883a51191090615e8d1684770904515824104751f1e52a8a77074a2a2a3dec32506aa3322389ce590e2508ee11d895e8f5b105401d446b84fe063423547ab83221eb44d446df9bfe1eac6fc45e38dbe1ef2144c5e30511142e28589c909e22a523d4c33b0fc11e9e6e9890e88ef11dc277477f88a61c123aec8f90652235a3aac5d50bf11bb645486ed115d1c1646883488dbf2f842d78b4a8d63152c47f42179686085a2f1c5e314c20c941948a548bc70c9c1948a508a3f1ce4126436b8c12203217acb0511450bce74e82ca854f1d7430f87548497187c46342058e721f5205ac5e3012100ee02d803b016a1be453c84cd060e0c0c17481370f161e020f8c46d054902d601d8307016a171413f8ea10f4e2cfa05ac03b06060c1c2ea89f50dbe02d43e2820f07620bca05ac5d5060e1b7c402405592b206344a3403b8076191405a85c504fe07c402a80b5007619143e94055816a171413f803b0c8a01540f8c193162a1c9a02ac0b50b8a09fc30485b90b8600ec28f80551cd20c0418189771da902d618380b50076175418182e903e217cc12f8e7f0df217542a787d513f600741528e9b09ee178c3e384e10f5107c626487cf16a21c1205ac307040a0a9c558824b0076091c0ad87db06061f9c05a836b03e20bd21b5c2810076091c0ad87db01e200943588ea10baa02ac271836b0efe12023f3c2470076056c3ed86b10606098417a84e309da2bc2358c9fb0d62099408442a7840a091c2ea824b1d4200ec0ad87db060624cc13082f50d62138c3bf8af0840b0c1c01d8645049628a475087c5040a3dbc153827d06060b3c17942a7854e3a923edc49d09921c62382c49d09921c123e9c60b0b8a09fc4ee82d50a3e08dc7b982a9025a07b40e68945122207844914055800a0dc411f8ea100a91f1e12f8932816b175405a42a7854e0b7a295c25f0baa1f544fd852a854f2c7c0e082a686a70d9c1a947a78c1e3ae409b472782c207b236fc4cd0dbd1c1627780c70dbe134e1f8841c88eb133409a43d39cd21e6401289a2857323dc19488d48273103c128410b88a6389a030c061163d02d60c884f70121020e05a8b1f06f211d40278083025a3392048cb970fa600a2041ccf906f233ea023c025069100ee02d80910076011c04183070216083462e410b81221f1c0234083860e29e44ac83b1004e07dc29d808304a1011e0488047060e13340858781026d042e183827f0b8a23344d589fe808f0ae43d3404589ee042a01dc09100760ae402285610c0616e44664045808a024401d82b9157e011c1a68349060e0c0c6b0802706262cfc3f381ae808f011c09c80ed145e25041408dc50b8a2d1215cc091095e03b426881348077392c01d404789a2134c1a6403b808a024438280ff007603b402384588077024407f804504ae0d341d0803a808b1e9c2ea8705008a2afc18383030fce06c41e94045812212bc09c80ed0e4e011415c47a78c560242382c4cd0121011e2e1842f008e0d1a0dbcbe1000a3bb4751808880c301840db82a68123016c04843db80de0c4c235409181221be4125c27f0b8a16fc2e581b50baa2bda048c24b0f4e056c38280910fb60f6c2078dc48fb71e9c7508705012213242ea87db12a2170c36f83048fb71c143d385d51d421dfa3d3c705012213241258e7f01d61e9c2078dc515620cec0f680150e791e9e0488e7f01d6097c38284c90f4e2ac455e85b91d361f6a3d3c24b01221e9c4a885bd10120c0a3d3c705049617540c1877f87a60c1a382c24b1451156647288f109ae242a28fcf6f060d0f6e0c8833b08d5092e1ed86f904fe0ec412585c50f8a0bcc18143db81220f6c0c985d50c0e151c0f68953041e0c1a235c79d141d) (ReplayFast.packedGroup 6 0x8ec12782028bbf39fc0ea45b383aa16b601d85ab8a6a0c0a11fc541120108ce07584308407162c10140958be20252101c5711bd5078e58a818283c3022c11f41d5929e01242d581d503c2154c20a898a83c3253c4b485ab162a253c0ea8969176601244a78949030e25a44c3823310c107562d5894f12d201242d68b15031215040ea884d120217c44d2890511260784101825b0d1e1a840f145ad8b56253c4b48b15129e25a40248189109a2ecc4828893046708cc18345ab8092253c708428b85162182141c25f050639fc2bd818d0df10a0e12f85a50a460a0c1d185a79d3629722d2c25f0df239fc073818314b9148e291857b835a1f5c52e456385d2041c14f454b830e152a236c46d052d152e0c4883a897f283430f8a08891b09ac6354447893e12fa219c4ab1cf909b624e862b086609b21eec8e71172242446c82af12050aee6c18446851710842468ab284a328c450c4217875a2ca41ee41cb82f6085a0b9c9311472046c4f44049809205cc281801f032e1be40b985030092007c0cb809b00d601b40e682bb084e103c12881ca846708cc14541738bf60af4024850317aa1be40c183a30076097c2ea817312660c1c31584cd094629745a785b90b561e020b9c50300920af45ea86f9032e05cc0c183a3161e00ec12f84c909520e84502814d053e14d6174841685770aec41d444d818e02b42038250812b2e040698a5c8093012415e8b150129012622681cd0a6a15ac15e8049161e07b229ac535089a097c2ea81cd0a060af401d8b0f03da152c2f984a3139618ac71b84d28a9739fc58a86310df2060406f85f70dea299c4f68b888a6b113437c818d0a3e14be01d82bc85a31824168452586f6187c36144b5886e1da2226c4b5162a113228bc2bb10bd137e1788dd301561dc21edc4cd060e083409b43398aca1be40c685d506721f3c26486f107b62f6c178800489a717cc12f827f13f63a6c15241e787e61e8429781e713a5131608287a7172508560368214897f1e7c3c443bd8f2605fe41080848277102401d40858c821c8c0db85f70a060ef40bf85d3027615ac0428409097d021604282470e6e2b440b78198827706dc3e5813a897f27d402d8726827705fc0db85d3077a04ec04f44918b722e420bfc1b7077a1f240bf4201810a04da0bfc491077a17dc100840902fe2742100c491040212444d0420184021c742c786c68923103c1de42018c3a17fc2ef820112990ef624884bf0c3a0ef225fc4911341124e331813689232c542818273833a08da0dbc1b7081e390a100c18b124106de28187931c861eb432081b7040209cc0db84270302124412c861d158e2962248c61d137909ce0db861d132106de32087930c3a248c30e8491084e09cc0db83bd8c4617dc4ea89e1171106de0ce8247077a159437885c3036e399432c419b8d16066a139c427030209cc4df89e114c9124630e8427030217dc0ce849110c22a0430a872110f6091c5b08565077a17fc378848b0b8606dc4a844918bee21ec5b089930ac610544c6849313250af630e82bc888f0cac2234427884e1e4a100c2bb0401123e03b83a519a111662b78e5e889b0aec4d04427884e08dc37c8bd48887271c37644338952132443587fd01de007420b4427903a08da212c4590fd6115a13ec27d0339100e2648b8e87ef131425f433b855a273a0b2c42f02c9053e3048409170a0014201869c8017053c005410384d6040a16bc43309bd09f613e8716856b091c16b42af8a960ada149c61d06f508de11b8b151c8509ce139832b0a1a1c1c3198292813b10b42f1809c853b048420a890885270dec13d42378c8208da13bc36509461a32122c32b0a1908de419805f0c3a23ec3b98d9483df245403b899082ff124c533417d820a18a20a6c5e709dd017e02f879280c329e420b405f913a0006000848b060e017c2fb80ff029a263a02fc30700c209142b480890ba205f44a9860b00bd05f6000830700c2091c47f40e586761ee2030c061060e2014723883301ca132405f8001091617442b08cb1043a275c29a849100ee08dc3094121938222e2030c8dd0001017e2b4817c8003000403084d10f06017a030c0011066017c2b485171cde388202fc3070bee000407f880480030c1c072800102420914044805f00c215a410d806d09ee0a742f885d1067607bc3ad8d51133e1fe45b58b3f02f61134309412180c2039400084f7060e2ecc75d817f196220cc5d989f71c8e04843e7849d074213ea0a6c0c709a501863208833000232c45ea814c80030c1c07280010ad20914044893f04362ecc0fb40019c860c1c0308833017e190430e8b6d00010186030856915c101861838805195632944198765060e016c05f81ad00c107be30581ef0fe502761fb809c824317dc30e862310f61b1c3858a731416096c090417f84d205fa10ec42b043a1ff2136caa30856127410ecbd9103603ba030c61d00c220e20a6c5f70c4621ec53386c304ed039641980e5029a251a072c0e5029a188c44540e581ca08742b485d113ea17044b1421d81ca1e4c0a6826d0c821b1c10e893684db053441989a0843b122c315414d81ca15842e889f50b823002072c14d01ca20cc136414d856a0396072814d043a18744df421d8f26390c10e873716a6091c6588d93035e1a6210ec0e51c8632c46c981af029a)) (q (ReplayFast.packedGroup 6 0x74c17f82a883a7182c4b0893b0aee28820cbc6f90322097c2f981c70c163aec2e08461050e00ec74d8b0f06e608fc10282a1058a0b5458c873d15be0c241b0835d07d20d5c78b865682fb0124025804502061be208ec0450be6180a081c19102fa16c206ec1dd03d9012e02580450be600443018172809701141428048808b0124025804501ba040c0e38abd023a182c7bd87791da219ac4bd411d809617c408184f70092097c2ea80dd19622af40c8843b13660c54140410380220114073c94f02e50376022804b0be2180c4e64045809239fc01d86f90096097c04a804503c61eac20c84050ea2040a022c04b0092097c73f8095035200ec022815f06c6037435b8b6e808b012c024825f1cfe02540d48f47007617c406e89b1008a2ad40f0808f100a0c0206ec011000600440258abf0f21012e024804b0df2097c73f80e70b4e17b406e811d032e1eac07f41978092012c37c825f1cfe039c2d385ed01ba2732025c19700960af20cbc94f05ea012e2d58049032e071c025808f0076080c0e981cd03aa187431281bb041507560478e570c3a18940ea41d3832e01240e3894f03a6012c101808f11a2095c257884d06da09b446442038092065c11e81d3129e14bc0c8825f0af616e401d81c704060a0e2b086f08407093c11d89070406155c3c2404b8506065c0e9804904be148c2dc804a8507065c2b381d3009208f40c8825f099e12442bd426d916e2394480883706aa01dc666423d8df201220eac1d51445082e50b8a23143624a45088bd30f7a284a0e9ce7f0091071e0c986f8832f012406e811d802204740b9c80911f1047612f85ed050639fc07585a70df103762d6804983a6065c0248e19162a2f547084049832e004402481730c8a082c4b4856916620f6c00881730c8a082c0cb804912d22c5402d893f09ee037407b81c7086a0d9c1ac823d023a2b5206ecaa301ba0814077423d81ee19144b48011041615a42e8823d0c26139c181846d122d08f6128823c82e701240cb8011129e082c4b4856916620f6c008894f041601242f881970ad213dc28883fd12d2016c2e880dd04ae12bc0b983a10e120a5418140dd8ad213dc28885d106d624fc26489531c060d0c39c8be10b8a00a4002829901ba0c1c085871882e715a42e884cb1a66184a024c197051e17442b481730c8a25a4136893f00b62c540d6820502fa00a428884350622388413685f30606012430982970912139c2424173832e0a3c2b485d100b6253c4b48b15052612bc315894f04ae12bc144858b02e60734714429392a60a242c583a8851f00444a7820a847f08fc19a42898ae2161c28b857716d9071e0e3802882fb17442e385c109f205f2128c293045905f62f9875b02fa00a211fc1ad0409082e40388f8840b17cc24641d58c4a1f041478a1b06aa333a0cbc19703a7253c4b440ad94ea02b20e3c26b0969065e18182e9089a0c1a0b9c4af045a095c07b85710b1634aa03fc5f1157a32c474883fc80b30094082843709be12f2024c0f7047a2b7c1bd86c30ae60162008c1d50a06004400f8049129e1be403f81968023075412f894f0baa012428181d302e6081474586f9041601540c684350c8e0d9c5d4860d08020f6c0fb801105aa3dcc1788411000a07cc27083b30626071c4e28d7d05f9082e73f84fd01ce1be42f8825f0baa36640c18b810542041c1058eb5099a17c423987be8417018401d420582e6074c0ea825f129e012428182051cfe1be40c683f3044227ec7a382770e0a02d439382fd081e0a2205ac6f91cfe06341f9825f13f609dc01d8b810a9e17c42ea852b016a131434682cf09ce082a110c6f9031a097c3db851f1e8e00ec19c8726840b05cc0e981d504be140c49985f104be1edc215849d09ba3d1c37c8d990306268c15082210fed05ce0e985f103aa253c024850302e63a2c37c8e7f01ce16940c0818d01be0b447a3899d120a0814204831f081e1c9a102c2bb11ad05ce0e985f103aa097c4a78049040a3d1c0b989fb0546241411f860b0c12374c2ac83a6847f01244a788d703aa17c473f88d10df206047a380df0a0614ac11f834b11920e6c4f6423f8baa0bb4708417383aa08fc12f81d31cfe02547a381a9040a253c02485d50a0611ac075851f0e721a9c5d482d10e4e3dcc20788c904a20bf4193817284a313242298311029a0e841ae825108ce090a1dbc6b70a650aee15d88c8847f074c0ea825f0a0639fc37c8183012908160e985f103aa097c01d8e7f012a06a428f89fb0a6a202a0f0c5d504be17341028e7e83a7075412f894f0baa01240e985f3050a0edc74586f91cfe037c0f0818d047e273438f81ad03da0a844ad8e5083c317cc0ea825f129e175402485030ac6060c150823f120a235c20f860b0d223b442078e5103c1107e281868905da107c25b88c8876f07540e983b709a511ce23984768ac707742f143b783aa074c142894f076e0ce44e643b783a6137424e842b03aa0a142f9825f0a061be46718d990432060c4d182a11e8e1a4479087f6850b1be401d8e9b0ac6105a0e9c5b3129e01242ef823f129e01240ea80df04be17540e986f9031a15ec2dc89cd0aca259417686f1133a241446484b71429074e4a7804903aa097c2ea85030bc61be41d18d990fce060c5a68a5d0b720bb448281d3178a2bec1db82848bc7) (ReplayFast.packedGroup 6 0xe401780d701e20da43e78e4e81e300bc0158039014e36c418d895101520aa206bc1bd005e10240448cbd0c8616546bd80d183463592054c0a71b6200ac6da802f037a02a40128d6501a20a1416e863d0c863bdc2ca8167053210240448d7b034632f2068c0391b5e00ac6da80c9870236e2054c0391b5e00ac6da81bd01520dcc1c1811f185902a66b282d51af600e46d7802b005e06f401886430b2a068c65e806b1e42022407880ef02ca1e74235403180621bea053c0391b5e00ac6da8375014e10fc0548d3d08ce3aa43738ef702ce3592054c0a7099200e4015845701ae1f3c21f8daf061636d41ba8495051d029e01781bd16be02a40538cbd1e42032469e80d30f8a03d2064c0a9005636d401c8daf06ea119c06484091155032601580f9015206f401780a7197a3c842b5834f16ba2d7c7228480815306f40178089197a029e0158db500e634f42338d7b00f735943b381a280e700bc727403980e6130c01c8db1014e38e46d9403980e6132c22a8611005e0c4401c834b01ea2b4c6dc801500f5029e0de8295005e06f4039878d197a00ac6da828708c613a46db4073805636d401780731b6229f465e81251b6638ec6168297050d01ee39e80f480e700e4015802f1aee0e3432280f1089e01cc207895d057901ce1c683ef037a2d7c3978ab1083900e6017803900cb29f465e403986220e340698d3d1aca051c064802b1b6a0a6407e8a250cf60b8a015c02f16ba2d7c01c8065014e00ac6d78453062203c4334834501aa132c2b382170e0613dc5cb402b837a39446168065197a00ac05884eb1af636dc0398db31aca04b403d407389d600e405381bd005e394461683ad08e210f407b803b0486029c03981bd005e019465e8825107a225c03b8239114e04e46d440a7872200e2039c1bd00722d745af83ef07220be458e4065837a00bc5ae8b5f1e4202242b58b1c807300e40328daf005e29f465e845309d636dc6bd84ed021603c41e38d65097636cc09684b3105901966bd84eb1b6e05140de8e51185a02dc02080391b62010c1bc803100a618f43218f3f1dc604042ca86bb1a7a058c23080a70e7e36b478d82db117100e66d881bd1ca230b41ca84eb082a35ec6d780411b7202dc392851b0b160b1a017c02f1b5e35ec6b2813f025200e461680b705a100e60de8073037a36c4386802f1b5e0c2c38a8db500860bf465e8d7b1aca04fc0328129037a2d745af808b022602a410682071c8a361c6cf8db7007205a43a086b90b02104c068411396ba2d7c6d480bb02ba19ec78c87411b6e044c0d9402f85fa32f46bd8d65027e04a40de83d505fe00bc0e4ce3b185900be6d88b5d16be02dc0ae867b0b2a3cfc1048d87005e07241be8da91b6a02a458e42098cd60f545ae8b5f0abe08240898da91b3e01042b642ff871a35dc1f786450e5e03fc20e42fd80e22d3a178ce3b1b5d0b460ae82d10cf50b8e0d18d7a85c31d2405886e885bb30b43a48305036a3dbc65e429788c20a5a16ac28518590b4679f82c59f6e36e215ec1611b710aee12c881917150aa67278d3c85331184232836907f636da14bc46308ce36dc4088d3c852b3944616429391c2236a147c5e71b6d0a2656c8498850f0df40038748850b06f47284277873206f408f40d181a234f2136c74f1ac9093e0988ec916b1090e1c28db884830e1c6dc423f89d636da0dec0c71b5203140de8c2c847b105407f423b8bd217bc25742218b8215a44b18511067e0f541108e471dd508861e38213800a1fdc750801105f5082e0ee8e0883f7004443981fb056200ec44d42038e6a22a20fdc2ad10b507de0548e4480f70c341e084c10c6a01ea0f9c71f17ed07be1f887e283cf187c431406780ce1b520f0c05b03d9024601083530121074e0e9803b10aa0756156801110d9074e008852c839f13cc07082790d2a16142108645115507162bf8850824304843e788cc832f263474c89ea8323070c0ec8c2e82fb31146d681c51be505d60f7894a82e7010c03483e11e35054e008824112cd039e07384a700b5029e0a980a682bf12a416e411d86ca17bc33041139272084c72241019dee3b8c23483e7039e2c02073cf69021d02d6473861f11c501f602d811280b305d4167405585da0d32025cb4913e1012645c890306aa239a022ca5f109901066d883e71b6d0046008894f11d9004602485d504be01142f9804b00aa183c14086f90022180c0c8804103aa016455e80ff081e389a02cc049008a01542f9825f0502012c00886f903221754020803b0c06071c7a3824f05c608ec0e681ec8083182455a836503f6128c0f340118022039c024825f008a015437c85c305023d1c305804b0a36118401d8abf06ca0d7402c818d03ee0b54110804113f609da020c03b06e60bdc143815f06123dcc1ad86bd0d7e39747d18eb702020b8412181f305320104162405980760d942f986f90b82060c29c405580960114024805509ee16c437c40558022015408e817280ab012c02285f300921be401d836500aa08640c1807c80ab0124025804504be39fc11985d50c8e015405a404b8092011402581c702fa182c2e08ebb0df206440cb8f4703a6016411f8b1880b3012c02481c7008a39fc0be860b1d76065c37c8f4703a6253c0c8860f00b203fc2a781d58f5212742aa41d3849e162c16a82e30752)))) (q (q (q (ReplayFast.packedGroup 6 0x442007c02b1a0636d422080391b6634f40658af300ba32f2006cdb5048230b471d80c91b5d002611f8db50012090461682f1047e36d40648009801236ec0078dad028636dc01c8db300d200ac68181bd001a30b401680b70df600c432182290b2a005a006c00f1b5a00cc01e800d044639ac6d4403d847e36dc0218db1007e34f423e8db50056340c64a83930d2636bc22d84410fb100ce6db8b5d16be02cc05d8cbd03ee36a2006c00f1b5a00ac6818067028600e46d980691d9900260078dad028600e46d980690056340c11880091b5e003465e80330166015c0e48031807a00c202bc02b1a06003465e8131016600246d7800f1b5a08c40a1823f1b6a36dc01c8db300d20dcc02b8c2d007a0df478d8db10cce1a9469e405786e6016a006c0091b5e08fc6da800d00e6015c6164073837a0df46d88a7d07aa0bfa006c00f1b5a08c40a180391b6601a40158d03001a30b401e802d016e00c675886fa801b00246d78db7037a2d745af83f10cd60e5c17c8e448013003c6d68231028608fc6da80391b6601a40158d03064611040188c2d001a00240218db100ba32f402b8073077e2d4c08b83930fb101ce01c8db3061a00ac6818037065a1ad420680e300cf04ac6b2405d8782192a006c0391b6601a411f8db5001e36b40a18231006230b40158d03001a015c65e80b307822a1c7c7400d807236cc034823f1b6a003c6d68143046200c4616800d016602ec65e8da91b7201743578ee3092e33546d8405d807236cc186802b1a06110401b8331065a14141df87811b0d003601c8db300d2050c1188031185a0c340158d03088200dc78d8f8f07ca18e43598f250cee0cb41df83c1197a2d4c05e812903f2029c3428da9001a081c0f48d9e806300f41c180b71d6200c2007c23f1b6a36dc01c8db30056340c0de815707e21d346cf800f1b5e00dc220830d00ba30b401e8383016e00c431f8f3f0b120cb41e08cbd00d61b246dd8067027e359202ec02b1a0608fc6da800f1b5e11046db80391b6601746dd8b33197a0f0432580cd1ac901760158d03001e36bc01b8db702ae06f41f8874d1b3e08fc01c8db304560174365806b1aca04cc16f8cbd0e5a0f0432f405d9b52367c11580391b66156c2b7802b1a0636d46d784411b720e042cb805d1b620e4c45a85a108be28ca02ec4970a3a160a007c1c9047e36d412080b70056340c0168db702ae06f41f8874d0df618fc324805d197a04c403c816d001e36e202ec1bd00d607ba02bc37315e500be05980b7197a2bcc6164017805e005a01cc03900ba0e4402b846f1b6d01766bd803901a203e202bcd7b028a017465e802b1a0602cc01c805708c211c41278d3c80bb01741e783cd16ba2d7c309405d8072102c07c405780720e741d6805d024d010658084690cda1b0435d4039805602c465e8057007201046d783cb071e044a020c041025200e418c83f51aca02a46db814b0056340c06680b1197a36d4342865b0132048c25883c9076901060588cbd037a010201cc0b1197a06f401c80418792022201cc0a91b6e36d46d88463008200ac6818d65019a02c465e8129007236bc04583cb09b212c46dc83f9058e14dc46f4057815236dc6b280b1197a36d41ce8c2d00ae02e46d483c9025a1e046d8837d01ae04a403940d788c600ac6818a7d084e36bc22082890e8102a605480b1079232f2054c0b1197a06f404481291af636d40548d64816335946bd80b11b6e00ac68181311b6a02a6054815501e102c61ce80b10056340c0198db50166051409886ab02ba0efc06b867b1b5e3c6409240b1985a02c402b412d9af602cc2058cbc80bb06f41c883ad1af602dc02e8c2c824f0e441c9805780ae36ca031c02b1a0609b46bd40579b6a00ac6818c2d00ae10241e385451b5e0e0c22088a880af0fb4616802b037a04b471c891f00ae049c18281b5071a1e046d88cbd00c63592096cdb50056340c0168daf0706014c31e8ee3024b1d045d38db080af0c4c20a8b1b03ca0d3428781b4800f001c029400f801e072200dc3d109920d32007c02b1a0600cc17087490ca60efc31e863f0c863b8c75f8595025a36a40fc802b1a06006c6dd81250e5e36c402b8309001e1cc41a541259b76143c0928db3025e36c41c6831107de09bc71f412f861e015a00dc1bd0b3a094c17b801b1af504b60fc802b03fa367c7c8816f178e07d2089c3130e8e121a07ec1410066114449583bf1029022e07e83cb037a02240158b5507960c4c1a58b5d16be06f41e5808b0ad2042e4fa808881fb0f2c18989ac81eb0b1c6dc40d1879203d465e864d0b2a034207ccdb11aca00ac0de84eb1b6e13b40318cbd026a022207ac02b1a060efc1e48671197903c60de87b281af0c4c1cb87ee815304fc0158d03019a34f40548c2d016e199c26386731b5e048c2588e38815300ac69e8d03019a38ec6d786850cb63bdc16681671b62118431b40a781760eba031c02b1a0600cc03183e7008603340a5812f1af602cc0d1866f1d9a19e40fc8ef10246056425882bf03be0eec2a88d9e80e700ac68180cd07ce118c26c84b11c7236bc01cc74119ea1a12017c02b1a06055469e8d7b1aca04ac2be402b814e36c401c802b005e2d745af83ef01ae01cc26487cf08ae16f42e585190a520dcc16e4073815201cc69e40d7814e36c41f780a91a7a) (ReplayFast.packedGroup 6 0x25043c34043814a028c27240419eee15f201fc74d102d00e630e8120806f00543c38777101e1fa424787fa806323247568836805f174433a402d8ee625d40c28998801b152c00640198022054c43f803b0109003e0088031001e21fc322835f1c96181c30185e9110221cc436848b10e216f42dd85d710f20d5400c86d70c3e135426b887d10ea00b443b853f071100b626184b90ac22c641e3892480330c8c194832510ee2d1c437400f805a003c00c88390c3e103c41a4019805a003c018883706be209430185e91062191441583550bae16ec2de86071052392c2458839104e32d419286dd0c3e1b5c30a883509aa135c283882d006e20ba007c00f003219141af8e4b0c0e180c2f4848b0b7a16ec2eb802f114e230c46588bd117600e401f83231632092a01fc8a706aa22ec30f86d7118e135426b8561117e24941ff4039918214fc15b402f8032180c2dc84cb0a9a006430185bb1c96122c3038645005e00e412c803f081e212c46a88e3088a06040c5874511ed00fe00c802f005a00e430380f70c06392c24585e906be1914501803f0c3e240a01fca0103a60d542a1825901c20abc2228d210302395c30f877511f500e6433840f03cd00be00c835f0076103c2ba4019801e00c40a988c9027600ca007c019001e00c40a98b15120e187c01f400f803200bc3018b150b72392c27687af001d00be00c80390c0616f472585e90c0e0d7c32280b509da13ac01783dd11f500be1df81bb03a60d34017841d07da12e402084d700860d5430f82b91c1d010e46988f5064a1ac470b404191b623ac46788ef055e23a201cc6030b72392c2b484ed0d0d00661df803100322134322835f1c96181c30185e9109e210c41e848b108216f42dd85d7109232d41aa83250dba1b5c30f861509aa135c4258507108a211c01bc4c30ac2249425c401980ee00fc30f8041007e188430f83bf006200b4156804302a621943ac89070076006413189af006e00e405f8306807300e413e8cba8073070c0ec8b0f17c9006601d802d002209fc140808f161e3a8401c8bdf051a0062021c3bf005a0044322835f0c0e180c2f481fb009a00ec44f852d00862262026c3bf10be216442a804386aa0c942a4808f199e395c665404183020ab40c380410c0616ec5bf885d1802218a020c03102a621943ac803b04fe23e42e4826304ca145201fc03105620ab4485835f10ce00ec452403d845a20fa01cc01101a627ec3728402806f00440d5403180222072007c011001d00be06380c5005d00b6266802d006e054c1af8603092204dc060803080670044019403786060c1c53c862b005a133400880c70e2a0b9c3e5809f026e1f241068211083a2ba4248839106be00dc2e080dd1ece14ca01bc01113e600ce391897110c900b601680110156029420b803b0e46101c70884cd005a004405583031daa0c1c052844d0066173c55f8493128900b60198407014200440a986030bd209540164033814a02ac20b80a1023d00be008802d83620c12015c5c70a1e117200bcb0b1239003e62381c4801b211c0c2885c8013001c07d89f8800f35ec0048145007236cc0158d03001a36bc01b8007001e005c1b98399072230b46d880b700a63cfc0b94017801a36bc0048145007236cc0158d03005a005c65e402d801e00340178db1005a2d6c565402f837a2d745af8032805b001c0158d03001a36bc01b8009028a00e46d9802f02e63c6479f80531d1200b4616403387de00c41eb83ef021600c61ec82f91271005e1e08450801f00e46d9800d1b5e00240158d031b6a3594066812b09661a1459e873a800f00240de8007001e30b400b811e805b002423182771b69005e1c983991b62118c6da400f8012005c1b9800e802f00346d78243001a0134019800708c200ac6d78009002e36c41f7869306de0c6c32c823b0cb2180c25740178056340c01b809300a618f401c8db307c60d3c39281010a3634f400b8da90b1a03d2007c0391b660eac0314007812600ac681800d1b5e00dc01c8db3001e34f40168c2d006200cc01e8db11596001a01ec471048622aa019cc2d1b5e00ac6818db508820e0c3cd88a8806300ac681800d1b5e00dc01c8db300120f8c1b980530c7a190c77185990d7636c41c889bb1b6900b601c8db3001a36bc18680090056340c016837307260e646d8878f1b6900b60078d3d002e391c6d44017837a088c10f82251b5a367c6dd806d0d59003e0068daf0056340c0048b59001e30b403d8cbd15e600ac68180cb007236cc1f18373072601046d8400f9cba190c049800d058a36ba006c0090056340c006802d1a7a005c5ac8a250cf6003c049857c801f00240168d3d002e00ac68180cb001e0dcc01c8db307c605140348115034202dc6d48e471859005e2308469002d00b60078e3b185a36e41c3837f1b6a36c42388d76802f35dc6d8400f801a072400481450056340c01686fb1e822d02006c02b1a0604a40988064801300e46d9802b1a0636dc11f8db500120f846d8800d001e30b401686fb0c7a3bdc00b8daf071a1a941888d3d05322d6200bc23f007236cc004800d1b6a00ac681800f185a00b437d863f0b121104186832d073e09b2007cdb7047e00e46d9800907c236c40068db50056340c1c98e3b1b5e1104007815508fa1aa434983eb004a116c6dc8a35039a)) (q (ReplayFast.packedGroup 6 0x7ac23f804d0c121ed400282fb12b6104a026c02f093e10ac0f581050146174c4db81a7009a00bc24f842b03d6041c08286f900c203ba026cbaf0c222794014402f954602cc05185f30856174c017860d140a01340bb807d0a020c5c3e7404d809a01f6017856b016610ac051860d0ba626dc3b1404d80fa00bc052856b0aca004402d80a1046e0132050c58b0ae20742017c0a10f9e279405980a30be610ac229848509060c441fd818f068e00bc53781570f1500be21585d3140a1ec4399802e8143279405980a30be6004421585d3020a1f3c05082fb062e0d1c014817b0a7629f410d40b389920cf424e860f05920884304842b08ae2f84002801101630bec4ad811e815300bc07740a78a021c4c0e540a5894217cc37140a38f9e09a413580a300d600a419983370b8a039412f842b0ba6127426484250c561c7c32289cc814709ac12f8aa3169e03ba050caf30186047a04fc3330b6d026625181050be6027a017c1050be600bc04c809f871a395204cc4a3005f009401783491d4e302c07581050be6174c72a84cf043a016c049c43704d6004410282fb044d00be02d843704d617cc00885d1040a0bec01780da80db0054035806d05822b043bd4091802a01bc03682c105223812046c2e7059501d607b80f31762398c11080748113188c044408b8df22652044c61d053902160c9827e810710ac330405390c21904540404f80a6013c44186211129013e44a861f11221054041888d157e223c2a08039007600dc0278189110e276c3228888809f013c44680838002224430f8894809f013c029c8930c3a2252027c037095610cc1f58869111e13c419d81890a822aaa01cc8b304ce00e462188b90af22afc458403991720acc0278565000222e44578c430b9e00ec01b818900722214305894f124e1bc44368825115209642f281ce8073310c2e7804f0aca0dac00088af007600dc0c481d504b616a42078038809f000445784f31172310c41e804f058600ec01b81d515ba2214305894f10da096402987bb116217a42e782ed09b6110a03fc10309ee16c203dc2ab057501e62cf8ba080ef13fc3ee407386e61b7a034c0d30299019e12f87e480cb0d7c01d406382fa064462981c11b85017e0f8868880a715044ab895513c5013e4578187107901365eb85fc808709ec13c801104b221fa01fc271068d00de55d840f0086216443388570002217401f885f006e216c026841510a901365c68ba30a0d010e2078857082a2154433800110ba00fc5c3885f10ca178427885070a7e14f437e885b0c020d542198527034a214201fcb8710ca0fac01f84ab10b100fe42e8b8710ca0fac2f484a5177a216c42a8553051500de42e8b8710ca025c42a85070dfa180429f84a51cfa21444f188608027132c38040018ba215841b5800100261bdc2078415002600dc6528abf035a105400980370fce19142078be1009a013c55f803f008622ac1bf829311be1484619404f807e010c207803717c20c8c00987e7157e013c1bf835511fa23ac46182e5074a11a4604404f882a004c01b8abf081e00fc0218323007222c445688a91166229c27a851d02321574231870e807f1f9c0f6803e809b39bc322894f0219010e0098abf0026191420a81bb0fce0d7401fc01300a6392a01cc8ad11660e9445340378ac2174400985110b761b8c2e08b1c8027105407f8013081e00ac2b0840f0642004c01f87e7000200e401b87cd01ee08b45fd40378ac2103c1908013007e105401b822d04ae013201bc7e70ac2103c1908371006d00e62078001082a00fc00980430071013607b84af1a45010e45b8905119223c441b886512160e141bf83871a721b4436d8651089210a446b87cd11c900e62b0840f0642004c0078e0500571f4c482401380262c543c94013881e017c01f841501fe004c01c804318c21054207805f030200fc0078001009a1f342fa802a809b237432085ff045e1c7434b8bb9170d00ae207805f0fce19040f680010ac2132401584ef0a2205c422540438072103c02f841501fe023c2b08641030200fc00780010ba22af419180430992380c3e684ef15d61764245865d0bfe1c7439086970c2e01341c5804f176204346c08cc705be07fc07e8d46809f1874027827b02e9013630e819680872af4207805f082a00fc6104039882a03fc3f3864103da103c02f803f0ac2174401c84f7157a01fc4cb80ef008500e620a80ff007e1584207805f0fce003c0008039002601342b087ff00be03fc047864103da06042e88e9302e21c0c03185f30b9a143c0328083040608d2032c641125e176c2ff871d0d2e18741bd827b1229018e2578d29033e080a026c7e70c820132021caa3008500e624584ef099200e43ff82571c7e2b5201fc03f00bb105402bc03b0f25014e2b085d1163901360f68282807f105401d82f4806f17444a9400189d2103c00087b51776055c0028ab0800315842e880010b823912000c41b081e000401f8645082a03fc04687b50ac21744289811f006d010e27b85d1068a1ffc6528e9302d6024201fc41b0c8a13842718249047a103c2b0803e8003103c3da85610ba201b4035809b082a047c000821b006f084c7224001881e1ed40218645082a000407f806b0f2600da000c0ff013601b415a806b003e00ec0ca80010ff61fa440787950eee) (ReplayFast.packedGroup 6 0x5413f8755003a0a6a013cdff189a0df47038c0b0501006e00d894f11e5006e73f805b0baa253c000854703da006c07680548037016c0f6801b0002097c3bf870508aa103c034813d0d1617cc2ea83170fc20a6a00dc25f0076006c2f88b8105461e9413f894f035217c4008805b05f6001412f85d50292009c023807f04ae12bc4298e06804f097c27d801c8037097c00d82a3053e3a6c5bf401b929e097c13f825f00360bac3be88f28037097c74d805b002200ec3488e8500363b44182401b80b60bec04282f9003627ca010c1cd0a922402002c029004e009412f80210636175418c802b000a1ec418e8797037500ae014831d06360094010802704be175400880b10f2e1ec40dd402980622dc438186930022016c17d802b00761e942ea8093035200a2018cb710e061a4c008805b05f600ac01d87a50baa024c12f8b8108f21efc13f402b84be175448782a108f2089a00cc0591c26007c02780310032023c01e401980c20164709801f00861324037804f006200ac00c8045011e32e2027ce13008600ac478801f106e0064035804f0aca3842037c3bb004e00942178752809f13242e986f115d6013c08d8f7316422d4c1dd80271aa101ae035806111f101ae46b801f00b2384c4648837120a00dc0c48bcc8087016401b8627120e000447c81890c4e241c00088f900b200dc00f88371c2623244828bcd013a235a00fc0611c26232447c8081003e010c2168e1307ee2eac2758afc803f010c48288f909e6133470988c900b223c4015813700e218b41e280450d9e007c37788e50ab238aa021c4cd019e11d4709805911f2232446b832b01be010c1e180f280872324478802b0c32108a00cc05900fa010c06f806f0ad625bc11680190ba601ac027401980b200dc12d807d00de16d42b584cb0086037c482806111f213cc0c08837045a057c332892d0c9e0c8c48588f10d461eec08d825d003101be0c08059006e020c383863300de010c03e80590c16023411687c31c210236021804d81be11d2021c18100b200dc02680830e0e18cc021404d811a013c305807d120a018447c818100b200dc34088d7009a20dc317875d081222da026c4cb009a25ba046c18100b200dc31d869b0c2a020c2078059006e0604482806111f213cc284863b0d361854041840902c1020e03088f9120a06044e488c901030c9c40188b680fb018402c819c80df013c0198e9880d7182c02c8aeb13ea1324116406784be17cc0f187ec80c3000470840599216187c48386210f5a228a026c681040203da01fc94f1202105401d89d8803b0074012846b074500d61308058805f073400885ff04ea168c555401f9546018424e801f09a200d4074802f0ba619f401f816503e602bc08483de807f00bc24e804d14f213442158afd006a03b4074801f0ba6019c3df86e1067a00fa033c03509a2007c19e83b90ec50136215849d15fa03a4268802f00ce19f40358a79009901ae2158afd01d2008418887990b7e0bcc04684e10901019e369804d06221e642df82cb127a336a030c711006b00bc215849d0c1216e430583d3000a18ac177401f805e25cc2648baf003e1f3c03380ef01aa00bc04b806100d605fc1a08323006a1b142e98531114201bc1678bdb03b615c403e86051aba2e2203ec17f12021bf40ee8b1680df1bac06f807d030224442b2806e80fb142c38386330922159425f863b10f501be2b8858b0066082a035c061162a1b143e78341012e007c1998035093e00bc2e98aa309920b5c277806701de14c4450847b00d61f7c480406b8dd62f842c581af09361f7c3e34067934e018604b80350f86273200fc7cf068200bc4c4801f0c8a1d640db874a803f007c0c6842b0499007e3e78333005e01843b6802f00c21f3c199801f0fc1018604d821513ca056c395401f803e127c033827e809b00a43ab89de806b127c017860b0d8a182430786f317c2001417789ef1e6216e421585c50b822004747811d0106164c1c78e5f01b900be01780111e8e0bea017c02f0ba6028c05980350f9e17cc2158e59093e10e40f581050bf2105415340358ba610ac2f980a3016600bc01a80a5009a10e43e7404d8a8e078201ac4c9014600d42e985f3005e10ac72c80b30022066401d804d08ba08cc035806f143a1b343d2871b0121013601a85d30be600bc2158e590166066405189b70cfe0d1a01ac011123500be05980a30be610ac2e9804d005e007c03587db006a1732017c04d005e02043948333085601f407485f30022174c014806113ce05dc30687f105f50186215802f01021ca424f8061071a2b52030c0a30be60a9401786c501021ca42d7842b066601f4074802900c2028c2f980110ba6041c04c817b0be6303415040998c160bec002869108250206017807d093e10ac26484570df202a203ec49f0d8a02cc05185f30856174c5d7809f0b6e204c6f086110c1e02644f28431014d0186017849f0d8a02cc05185f30856174c0268061140a01f45d7809f1bc21844053407d80c2013405980a3140a00bc37c85310e521d7c2e980610be600bc051842b009a02cc50287db0df214c4223817b0e8605e426880a5002219f420986c5046e0282030c6f9005e127c36280a30be610ac30685c10c12183c4f2880108ae2f84054800501020ba4056404d805e127c36280110856))) (q (q (ReplayFast.packedGroup 5 0x12bc11d8602805f0d4401c402d80a200e2015c37f007100862a9803880370ddc01c4019870a00e200ac5570071004e28184428007000c00c4011837e37ca001c0030002390a001c003002600441de4013877a073400a871d0dfe004c2138181150200ac016842f0b96006c010815108d500861de81cd002a1c7437f8013084e0604010402d877a004c21380150e3a1bfc0e6802d03021434191802b064e1a0c01c40218d2e0082016c6230c4a004c00d802d003e250a016c013036e109c0e6801503021c7437f8a8114ae004c00d8625162a250a015c3bd005617dc50a81cd002a1c7437f802d030200ac12286250026250a016c013084d00ae0098237002a1c7437f81cd03022a045db81810026073400a871d1c3e0cac37f8a811189004e00983bd002a1c7434b802b164600ac0c483bd039a005438e86ff1502187450340138026006a015c02b0812015a015c3bd002a1c840e6801b0ad621845ab89a1048e1164650401b8c3a006c4bc802b00ba1e4c0bf801b039a004400a871d0b1e218200dc79302fe005438e86ff039a140c54081810df2006a015c6c70f2605fc0e680150e3a1bfc30e862315062a72010c1b900a5007e5a78021099a1e0c00f4021841a0c1a00fcf47060e00ac1af8247003e16e42e080dd00420e441db402194f2263c20b84e3029d007e01584cd0042083c1af87c9001e007a015c05b001e2d3c266830705f60844010401f846e007a00ec01d00e900a600e82ec804f00744934021803a184a009c013003b00742e785d5006619045cf401d8b9e006200dc61d005900563c98e43002a27f420d84070ea21fd200ac0010036004400e84a3000a005200ec0110c3a006c01080010be618ac5cd840f084e0074033842b043100862078001084e1054002819b02410076008827280372c5400881cd0036000430e80890bfe175c2ee896d003a022c4ca825f03060e8c52e401d831600ba00dc001000500562078272800b001401d894f0fa1001600280010041001600a805b002200140258e7f003a03b400d894f095d006e37c80150022001402d804b05f6175432280270e3e006a013c5f304be17540c1805e803b1be473f80150022001402d804b05f617542768b1d003a009c010c6b70041009e00280150df2004402d82fb1cfe012c27685d5163a00744a7801a8043004400a800500e6253c5b78020803b097c00880010b361ebc499818300121f3c04a803e803705846fc87611bfd005601d805b0036005427b85f104be004417d89b31cfe097c2ea8317038e004422787d50f4619543d28c3f00d9005600d85f100b6001412f85d5002201dc17d8317004e) (ReplayFast.packedGroup 4 0xdec40f82d9007600da006c0150066016c00a801f002e00cc00c8027006206c400683048033003c094801d006a008400a80330032311200ec01509d600840078017006635dc00e8035188a35146f88d091bde35fc01680cb08d20104197401d802a007c0028d4b0066197400e8007035e2032001c0e7000500360068078807b0034534403b801a208a01cc00d05a500d600681d6806712b4001402b8bd2000a014c00d1135008600682ee803f12ac001400d80060d7c0018abf0006180c2f5801f004200cc006800f01ee004a00fc01f060e1f2c40240199bda00646f94007957e000a002c00306be001c0108011000a075a003c0070043019400140078006004400382ef06be0012003c0110042001c7508e6b00c500464a78002800f0084001800f1bba2afc5bd8011000d00867468002802f1914001400580b600141d8803b006a0c1406380168037180c00140159c96000a009cd110026342c72b8d0d0056016c5f94013803606ec686400d807a00e458a803900020134019801500520d3401d819d001a2bbc01080131b2d00e6019803b009a149200ac04d006600e401f80151c8e0c1a01fc35f009a171401980df0502094201cc039007b0d7c00140398002013401987e700762bbc01081ec802b00ec361801503d900ce30380028063)) (q (ReplayFast.packedGroup 2 0xe403140038016000c00a400b802a00cc00b801f0062003c00a801f000a0034005837b006e188401d400b802a1c540028015003e003407b80131a1233dc00b8033007a0dbc6868cd717e602dc01b804909d6343c234802911be21cc03d802f0015004e0028015003e003407b80170066006400780128033) (ReplayFast.packedGroup 1 0x11002e000c000800500160434731800703622032001c0170016043406c80250046043c0558bbf0006006c01581af0b22021c165800f0012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28240 : (runProg 6 (evenMask 217) (s28240,get4 s28240 0) p28240).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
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
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h64 h66 h76 h77 h80 h84 h87 h92 h94 h104 h112 h116 h117 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u40 := (R u104 Z2030 104)
  have u48 := (R u112 Z2454 112)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s28240 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4680 u117 117),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1088,Z5578,Z1088,Z1088⟩,⟨(R u112 (R u104 Z2058 104) 112),(R Z6746 u116 116),(R u112 (R u104 Z2058 104) 112),(R u112 (R u104 Z2058 104) 112)⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z7753 u92 92),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z287,(R (R (R Z4812 u12 12) u76 76) u127 127),Z287,Z287⟩,⟨(R (R Z1337 u92 92) u94 94),(R (R Z5834 u117 117) u127 127),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2237,(R Z6891 u92 92),Z2237,Z2237⟩,Z3501⟩,⟨⟨Z519,(R (R Z4896 u12 12) u76 76),Z519,Z519⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z6206,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R Z2556 u117 117),(R (R Z7080 u80 80) u116 116),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3778⟩,⟨⟨Z864,Z5316,Z864,Z864⟩,⟨Z1832,Z6484,Z1832,Z1832⟩,⟨Z2840,(R (R (R Z7451 u80 80) u92 92) u116 116),Z2840,Z2840⟩,Z4232⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4737 u12 12) u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z1135 7),Z5644,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2086 57),Z6795,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u64 (R u62 Z3268 62) 64),(R Z7828 u116 116),(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4835 u12 12) u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1389 u92 92),(R Z5872 u127 127),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2271,(R Z6925 u77 77),Z2271,Z2271⟩,Z3589⟩,⟨⟨Z620,(R Z4975 u117 117),Z620,Z620⟩,⟨(R u65 Z1704 65),(R Z6272 u77 77),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2623,(R Z7156 u116 116),Z2623,Z2623⟩,Z3862⟩,⟨⟨(R u20 Z919 20),(R Z5416 u127 127),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1874,(R (R Z6564 u92 92) u116 116),Z1874,Z1874⟩,⟨(R (R Z2926 u116 116) u128 128),Z7569,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,Z4340⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4774 u12 12) u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u20 Z1200 20),Z5696,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2151,Z6830,Z2151,Z2151⟩,Z3353⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z4853 u12 12) u76 76),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1461,Z6008,Z1461,Z1461⟩,⟨(R Z2347 u77 77),Z6976,(R Z2347 u77 77),(R Z2347 u77 77)⟩,Z3651⟩,⟨⟨(R u7 Z710 7),(R Z5050 u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1752,Z6352,Z1752,Z1752⟩,⟨(R u20 Z2670 20),Z7220,(R u20 Z2670 20),(R u20 Z2670 20)⟩,(R (R Z4004 u12 12) u76 76)⟩,⟨⟨(R u20 Z978 20),(R Z5480 u127 127),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1931,Z6638,Z1931,Z1931⟩,⟨(R u121 Z2958 121),Z7602,(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4428⟩⟩,⟨⟨⟨Z194,(R (R (R Z4795 u12 12) u76 76) u117 117),Z194,Z194⟩,⟨(R u121 Z1268 121),Z5777,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2189,Z6865,Z2189,Z2189⟩,Z3417⟩,⟨⟨Z459,(R (R (R Z4872 u12 12) u76 76) u117 117),Z459,Z459⟩,⟨Z1574,Z6068,Z1574,Z1574⟩,⟨(R u112 Z2432 112),(R Z7056 u77 77),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3715⟩,⟨⟨(R Z782 u48 48),(R Z5246 u127 127),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1793,Z6416,Z1793,Z1793⟩,⟨(R u126 Z2809 126),(R (R Z7303 u77 77) u80 80),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4060⟩,⟨⟨Z1032,Z5516,Z1032,Z1032⟩,⟨(R u7 Z1990 7),(R Z6715 u77 77),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3029 57),Z7705,(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4508⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4700,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1108,Z5584,Z1108,Z1108⟩,⟨(R u112 (R u104 Z2067 104) 112),Z6758,(R u112 (R u104 Z2067 104) 112),(R u112 (R u104 Z2067 104) 112)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z7768 u92 92) u116 116),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z295 u66 66),(R (R Z4817 u12 12) u76 76),(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1346,Z5855,Z1346,Z1346⟩,⟨Z2241,Z6895,Z2241,Z2241⟩,Z3521⟩,⟨⟨(R Z540 u76 76),(R (R (R Z4902 u12 12) u76 76) u127 127),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1659,(R Z6228 u116 116),Z1659,Z1659⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z7128 u92 92),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3784⟩,⟨⟨(R u20 Z879 20),(R Z5351 u127 127),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R Z1839 u40 40),Z6500,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z7499 u116 116),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,(R Z4252 u127 127)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R (R Z4741 u12 12) u76 76),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨(R u7 Z1143 7),(R (R Z5649 u117 117) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2095 57),Z6806,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3317,(R Z7851 u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4839 u12 12) u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1393,(R Z5968 u77 77),Z1393,Z1393⟩,⟨(R u112 Z2279 112),(R Z6933 u80 80),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3611⟩,⟨⟨Z652,(R Z4990 u127 127),Z652,Z652⟩,⟨Z1726,(R Z6296 u80 80),Z1726,Z1726⟩,⟨Z2652,(R Z7168 u116 116),Z2652,Z2652⟩,Z3875⟩,⟨⟨Z958,Z5426,Z958,Z958⟩,⟨Z1888,Z6580,Z1888,Z1888⟩,⟨(R u57 Z2945 57),(R Z7578 u92 92),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4362⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4779 u12 12) u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1224,(R (R Z5704 u117 117) u127 127),Z1224,Z1224⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6841 u92 92),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3373⟩,⟨⟨Z387,(R (R Z4857 u12 12) u76 76),Z387,Z387⟩,⟨(R Z1495 u94 94),(R Z6024 u116 116),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u126 (R u112 Z2386 112) 126),Z7009,(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,Z3663⟩,⟨⟨(R u7 Z719 7),Z5206,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1762 u66 66),Z6368,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R u20 Z2676 20),Z7258,(R u20 Z2676 20),(R u20 Z2676 20)⟩,(R (R Z4020 u12 12) u76 76)⟩,⟨⟨(R u20 Z982 20),(R Z5487 u127 127),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u104 Z1954 104),(R Z6648 u116 116),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u121 Z2962 121),Z7612,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4450⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4799 u12 12) u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1276 121),(R Z5787 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2207,(R Z6872 u116 116),Z2207,Z2207⟩,Z3427⟩,⟨⟨Z473,(R (R Z4877 u12 12) u76 76),Z473,Z473⟩,⟨Z1585,Z6092,Z1585,Z1585⟩,⟨(R u112 (R u104 Z2482 104) 112),(R Z7062 u77 77),(R u112 (R u104 Z2482 104) 112),(R u112 (R u104 Z2482 104) 112)⟩,Z3727⟩,⟨⟨(R u1 Z817 1),(R Z5267 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1813,Z6428,Z1813,Z1813⟩,⟨(R u126 Z2816 126),(R Z7325 u77 77),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4080⟩,⟨⟨Z1046,Z5530,Z1046,Z1046⟩,⟨(R u7 Z1996 7),Z6722,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3046 121),(R Z7716 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4548⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4720 u117 117) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1118,(R Z5597 u127 127),Z1118,Z1118⟩,⟨(R u112 (R u104 Z2071 104) 112),(R Z6765 u77 77),(R u112 (R u104 Z2071 104) 112),(R u112 (R u104 Z2071 104) 112)⟩,⟨(R u126 Z3207 126),(R Z7801 u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4823 u12 12) u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1363,(R Z5862 u127 127),Z1363,Z1363⟩,⟨Z2250,Z6900,Z2250,Z2250⟩,Z3534⟩,⟨⟨Z545,Z4935,Z545,Z545⟩,⟨(R u65 Z1689 65),(R Z6244 u77 77),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2607 u116 116),(R (R Z7135 u92 92) u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3806⟩,⟨⟨Z899,(R Z5372 u127 127),Z899,Z899⟩,⟨(R u104 Z1849 104),Z6524,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R (R Z2876 u87 87) u127 127),(R Z7520 u116 116),(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩,(R Z4300 u117 117)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4746 u12 12) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1149 7),Z5661,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2119 121),Z6811,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3321⟩,⟨⟨(R u7 Z335 7),(R (R Z4844 u12 12) u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u20 Z1399 20),Z5984,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2295,(R Z6939 u80 80),Z2295,Z2295⟩,Z3633⟩,⟨⟨Z663,Z5000,Z663,Z663⟩,⟨Z1736,(R (R Z6312 u80 80) u92 92),Z1736,Z1736⟩,⟨Z2659,(R (R Z7178 u77 77) u92 92),Z2659,Z2659⟩,(R (R Z3974 u12 12) u76 76)⟩,⟨⟨(R (R Z968 u84 84) u87 87),Z5438,(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z1897,Z6600,Z1897,Z1897⟩,⟨(R u121 Z2949 121),(R Z7590 u92 92),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4392⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z4784 u12 12) u76 76),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R (R Z1231 u84 84) u87 87),Z5715,(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨Z2173,Z6850,Z2173,Z2173⟩,Z3384⟩,⟨⟨(R u1 Z398 1),(R (R Z4862 u12 12) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1553,Z6036,Z1553,Z1553⟩,⟨(R u126 Z2393 126),(R Z7025 u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3674⟩,⟨⟨(R u7 Z725 7),Z5223,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1768,Z6380,Z1768,Z1768⟩,⟨(R u20 Z2681 20),Z7275,(R u20 Z2681 20),(R u20 Z2681 20)⟩,(R (R (R Z4036 u12 12) u76 76) u117 117)⟩,⟨⟨(R u20 Z986 20),(R Z5503 u117 117),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u104 Z1961 104),(R Z6668 u116 116),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7622,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4464⟩⟩,⟨⟨⟨Z247,(R (R Z4803 u12 12) u76 76),Z247,Z247⟩,⟨Z1282,(R Z5795 u127 127),Z1282,Z1282⟩,⟨Z2224,(R Z6883 u116 116),Z2224,Z2224⟩,Z3443⟩,⟨⟨(R (R Z488 u66 66) u76 76),(R (R Z4881 u12 12) u76 76),(R (R Z488 u66 66) u76 76),(R (R Z488 u66 66) u76 76)⟩,⟨(R (R Z1603 u87 87) u127 127),(R Z6176 u80 80),(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨(R u57 Z2509 57),(R Z7068 u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3738⟩,⟨⟨(R u65 Z845 65),Z5290,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1817,Z6448,Z1817,Z1817⟩,⟨Z2826,(R (R Z7358 u77 77) u92 92),Z2826,Z2826⟩,Z4104⟩,⟨⟨(R (R Z1072 u87 87) u117 117),Z5549,(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6734,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u121 Z3059 121),(R Z7738 u92 92),(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4592⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4730 u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1126 u94 94),Z5623,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u104 Z2075 104),(R Z6772 u77 77),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u64 Z3221 64),(R Z7817 u116 116),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4828 u12 12) u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1384,(R Z5868 u127 127),Z1384,Z1384⟩,⟨(R Z2266 u12 12),(R Z6919 u77 77),(R Z2266 u12 12),(R Z2266 u12 12)⟩,Z3566⟩,⟨⟨Z606,Z4961,Z606,Z606⟩,⟨(R u65 Z1698 65),(R Z6260 u77 77),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2612 u116 116),Z7148,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3833⟩,⟨⟨(R (R Z914 u66 66) u84 84),(R Z5407 u127 127),(R (R Z914 u66 66) u84 84),(R (R Z914 u66 66) u84 84)⟩,⟨(R u104 Z1862 104),(R Z6548 u92 92),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u64 Z2887 64),(R Z7550 u116 116),(R u64 Z2887 64),(R u64 Z2887 64)⟩,Z4313⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4750 u12 12) u76 76) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u20 Z1193 20),Z5685,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u121 Z2126 121),Z6820,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3326⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4848 u12 12) u76 76) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1407,Z5996,Z1407,Z1407⟩,⟨Z2342,Z6953,Z2342,Z2342⟩,Z3644⟩,⟨⟨(R (R Z703 u77 77) u94 94),(R Z5032 u117 117),(R (R Z703 u77 77) u94 94),(R (R Z703 u77 77) u94 94)⟩,⟨Z1744,(R Z6328 u80 80),Z1744,Z1744⟩,⟨(R Z2663 u116 116),(R Z7185 u77 77),(R Z2663 u116 116),(R Z2663 u116 116)⟩,(R (R Z3990 u12 12) u76 76)⟩,⟨⟨(R u20 Z974 20),(R Z5453 u127 127),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R Z1921 u117 117),Z6616,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2954 121),(R (R Z7595 u92 92) u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4416⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),(R (R Z4789 u12 12) u76 76),(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,⟨(R u57 Z1239 57),(R (R Z5749 u117 117) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2185,Z6859,Z2185,Z2185⟩,Z3390⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4867 u12 12) u76 76) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1560,Z6052,Z1560,Z1560⟩,⟨(R Z2423 u48 48),Z7046,(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3708⟩,⟨⟨(R (R Z754 u77 77) u80 80),Z5238,(R (R Z754 u77 77) u80 80),(R (R Z754 u77 77) u80 80)⟩,⟨Z1788,Z6404,Z1788,Z1788⟩,⟨(R u20 Z2686 20),(R (R (R Z7297 u77 77) u80 80) u92 92),(R u20 Z2686 20),(R u20 Z2686 20)⟩,(R (R Z4044 u12 12) u76 76)⟩,⟨⟨(R u20 Z990 20),Z5509,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u104 Z1966 104),Z6708,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u57 Z3019 57),(R (R Z7650 u92 92) u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4473⟩⟩,⟨⟨⟨Z268,(R (R Z4808 u12 12) u76 76),Z268,Z268⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5828 u117 117),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2230,Z6887,Z2230,Z2230⟩,Z3470⟩,⟨⟨Z493,(R (R Z4892 u12 12) u76 76),Z493,Z493⟩,⟨Z1612,Z6192,Z1612,Z1612⟩,⟨(R u121 Z2541 121),(R Z7074 u80 80),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3756⟩,⟨⟨(R u65 Z853 65),(R (R Z5309 u117 117) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1822,Z6464,Z1822,Z1822⟩,⟨Z2836,(R (R Z7393 u77 77) u116 116),Z2836,Z2836⟩,(R Z4120 u127 127)⟩,⟨⟨Z1076,(R Z5562 u117 117),Z1076,Z1076⟩,⟨(R u71 Z2019 71),Z6741,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u64 Z3088 64),(R (R Z7746 u92 92) u116 116),(R u64 Z3088 64),(R u64 Z3088 64)⟩,(R Z4636 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4686,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5580 u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u112 (R u104 Z2061 104) 112),(R Z6748 u77 77),(R u112 (R u104 Z2061 104) 112),(R u112 (R u104 Z2061 104) 112)⟩,⟨(R (R (R Z3119 u92 92) u116 116) u128 128),(R Z7755 u92 92),(R (R (R Z3119 u92 92) u116 116) u128 128),(R (R (R Z3119 u92 92) u116 116) u128 128)⟩⟩,⟨⟨Z288,(R (R Z4813 u12 12) u76 76),Z288,Z288⟩,⟨(R Z1339 u94 94),(R Z5836 u127 127),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2238,Z6892,Z2238,Z2238⟩,Z3503⟩,⟨⟨Z531,(R (R (R Z4897 u12 12) u76 76) u127 127),Z531,Z531⟩,⟨(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),Z6208,(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128)⟩,⟨Z2560,(R Z7097 u92 92),Z2560,Z2560⟩,Z3780⟩,⟨⟨(R u20 Z868 20),Z5324,(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z1833,(R Z6488 u116 116),Z1833,Z1833⟩,⟨Z2848,(R (R Z7472 u80 80) u116 116),Z2848,Z2848⟩,(R Z4240 u117 117)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4738 u12 12) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1137 7),(R Z5646 u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2089 57),(R Z6796 u92 92),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u64 (R u62 Z3275 62) 64),(R Z7830 u116 116),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4836 u12 12) u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1390 u92 92),Z5956,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u112 Z2273 112),(R Z6926 u77 77),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3593⟩,⟨⟨Z621,Z4977,Z621,Z621⟩,⟨Z1712,(R Z6284 u77 77),Z1712,Z1712⟩,⟨Z2632,Z7159,Z2632,Z2632⟩,Z3864⟩,⟨⟨(R u20 Z922 20),(R Z5417 u127 127),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1876,(R Z6568 u92 92),Z1876,Z1876⟩,⟨(R u57 Z2939 57),Z7572,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4346⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4775 u12 12) u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1206,Z5699,Z1206,Z1206⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6837 u116 116),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3355⟩,⟨⟨(R u71 Z366 71),(R (R Z4854 u12 12) u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6014,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u126 (R u112 Z2377 112) 126),(R Z6980 u116 116),(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,Z3653⟩,⟨⟨(R u7 Z713 7),(R Z5051 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1755,Z6356,Z1755,Z1755⟩,⟨Z2672,(R Z7225 u116 116),Z2672,Z2672⟩,(R (R Z4008 u12 12) u76 76)⟩,⟨⟨(R u20 Z979 20),Z5483,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z6640,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2959 121),(R Z7603 u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4434⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4796 u12 12) u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 Z1270 121),(R Z5782 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2194,Z6866,Z2194,Z2194⟩,Z3422⟩,⟨⟨(R Z462 u12 12),(R (R Z4873 u12 12) u76 76),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1577,Z6072,Z1577,Z1577⟩,⟨(R u112 Z2434 112),(R (R Z7058 u77 77) u92 92),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3716⟩,⟨⟨(R (R Z783 u12 12) u48 48),Z5256,(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨Z1794,Z6420,Z1794,Z1794⟩,⟨(R u126 Z2812 126),(R Z7320 u77 77),(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z4068⟩,⟨⟨Z1038,(R Z5517 u117 117),Z1038,Z1038⟩,⟨(R u7 Z1992 7),(R Z6716 u80 80),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3030 57),Z7708,(R u57 Z3030 57),(R u57 Z3030 57)⟩,Z4524⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4704,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1109,(R Z5585 u127 127),Z1109,Z1109⟩,⟨(R u104 Z2068 104),Z6760,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7780 u116 116),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R Z296 u66 66),(R (R Z4818 u12 12) u76 76),(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1347,(R Z5858 u117 117),Z1347,Z1347⟩,⟨Z2242,Z6897,Z2242,Z2242⟩,Z3522⟩,⟨⟨(R Z541 u76 76),(R (R (R Z4903 u12 12) u76 76) u127 127),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u1 Z1663 1),Z6232,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7129 u92 92),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3789⟩,⟨⟨Z882,Z5361,Z882,Z882⟩,⟨(R Z1844 u40 40),Z6504,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),Z7500,(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩,Z4254⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4742 u12 12) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1145 7),Z5650,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2112 121),Z6807,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3318⟩,⟨⟨(R u71 Z331 71),(R (R Z4840 u12 12) u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1395,(R Z5972 u80 80),Z1395,Z1395⟩,⟨(R u112 Z2280 112),(R Z6934 u80 80),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3613⟩,⟨⟨Z653,Z4993,Z653,Z653⟩,⟨Z1729,(R Z6300 u80 80),Z1729,Z1729⟩,⟨Z2655,Z7169,Z2655,Z2655⟩,Z3881⟩,⟨⟨(R (R Z964 u84 84) u87 87),(R Z5427 u117 117),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z1893,Z6588,Z1893,Z1893⟩,⟨(R u57 Z2946 57),(R Z7586 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4364⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4781 u12 12) u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1228,Z5705,Z1228,Z1228⟩,⟨Z2164,(R Z6844 u92 92),Z2164,Z2164⟩,Z3375⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4858 u12 12) u76 76) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1496 u77 77) u94 94),Z6028,(R (R Z1496 u77 77) u94 94),(R (R Z1496 u77 77) u94 94)⟩,⟨(R u126 (R u112 Z2388 112) 126),(R Z7014 u116 116),(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,Z3665⟩,⟨⟨(R u7 Z720 7),(R Z5207 u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1763 u66 66),Z6372,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨Z2678,Z7262,Z2678,Z2678⟩,(R (R Z4028 u12 12) u76 76)⟩,⟨⟨(R u20 Z983 20),(R Z5499 u117 117),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1957,Z6652,Z1957,Z1957⟩,⟨(R u121 Z2963 121),Z7614,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4452⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4800 u12 12) u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 Z1277 121),(R Z5788 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2210,Z6878,Z2210,Z2210⟩,Z3428⟩,⟨⟨Z476,(R (R Z4878 u12 12) u76 76),Z476,Z476⟩,⟨Z1591,(R Z6096 u116 116),Z1591,Z1591⟩,⟨(R u112 (R u104 Z2485 104) 112),(R Z7064 u77 77),(R u112 (R u104 Z2485 104) 112),(R u112 (R u104 Z2485 104) 112)⟩,Z3729⟩,⟨⟨(R u1 Z823 1),(R Z5276 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1814,Z6436,Z1814,Z1814⟩,⟨(R u126 Z2818 126),(R Z7326 u77 77),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4084⟩,⟨⟨Z1047,(R Z5531 u127 127),Z1047,Z1047⟩,⟨(R u7 Z1997 7),Z6731,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3047 121),(R Z7732 u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R Z4552 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4724,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1121,(R Z5607 u127 127),Z1121,Z1121⟩,⟨(R u104 Z2072 104),(R Z6767 u77 77),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z7812,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4824 u12 12) u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1365,(R Z5863 u117 117),Z1365,Z1365⟩,⟨Z2256,Z6904,Z2256,Z2256⟩,Z3550⟩,⟨⟨Z602,Z4947,Z602,Z602⟩,⟨(R u65 Z1692 65),(R Z6248 u77 77),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2608 u116 116),Z7138,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3823⟩,⟨⟨Z908,(R Z5381 u127 127),Z908,Z908⟩,⟨(R u104 Z1851 104),(R Z6528 u116 116),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),(R Z7527 u92 92),(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,Z4306⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4747 u12 12) u76 76) u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1182,(R Z5668 u117 117),Z1182,Z1182⟩,⟨(R u121 Z2121 121),Z6812,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3322⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4845 u12 12) u76 76) u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1401,Z5988,Z1401,Z1401⟩,⟨Z2310,(R Z6940 u80 80),Z2310,Z2310⟩,Z3635⟩,⟨⟨(R (R (R Z699 u77 77) u80 80) u94 94),(R Z5001 u127 127),(R (R (R Z699 u77 77) u80 80) u94 94),(R (R (R Z699 u77 77) u80 80) u94 94)⟩,⟨Z1740,(R Z6316 u80 80),Z1740,Z1740⟩,⟨(R Z2660 u116 116),(R Z7179 u77 77),(R Z2660 u116 116),(R Z2660 u116 116)⟩,(R (R Z3976 u12 12) u76 76)⟩,⟨⟨(R u20 Z971 20),(R Z5439 u117 117),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1898,Z6604,Z1898,Z1898⟩,⟨(R u121 Z2950 121),(R Z7591 u92 92),(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4404⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4786 u12 12) u76 76),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1232 u87 87),(R Z5716 u127 127),(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨Z2177,(R Z6854 u116 116),Z2177,Z2177⟩,Z3385⟩,⟨⟨(R u65 Z415 65),(R (R Z4863 u12 12) u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1554,(R Z6040 u77 77),Z1554,Z1554⟩,⟨(R u126 Z2394 126),(R Z7037 u77 77),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3675⟩,⟨⟨(R u71 Z748 71),Z5227,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1770,Z6392,Z1770,Z1770⟩,⟨(R u20 Z2682 20),(R (R Z7293 u77 77) u80 80),(R u20 Z2682 20),(R u20 Z2682 20)⟩,(R (R Z4038 u12 12) u76 76)⟩,⟨⟨(R u20 Z987 20),(R (R Z5505 u117 117) u127 127),(R u20 Z987 20),(R u20 Z987 20)⟩,⟨(R u104 Z1962 104),Z6672,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7628 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4466 u127 127)⟩⟩,⟨⟨⟨Z259,(R (R Z4804 u12 12) u76 76),Z259,Z259⟩,⟨Z1288,(R Z5815 u127 127),Z1288,Z1288⟩,⟨Z2225,Z6884,Z2225,Z2225⟩,Z3445⟩,⟨⟨(R (R Z490 u66 66) u76 76),(R (R (R Z4882 u12 12) u76 76) u127 127),(R (R Z490 u66 66) u76 76),(R (R Z490 u66 66) u76 76)⟩,⟨(R (R Z1604 u87 87) u127 127),Z6180,(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R u57 Z2512 57),(R Z7069 u80 80),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3750⟩,⟨⟨(R u65 Z847 65),(R Z5291 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1818,Z6452,Z1818,Z1818⟩,⟨Z2827,(R (R (R Z7360 u77 77) u92 92) u116 116),Z2827,Z2827⟩,(R Z4108 u117 117)⟩,⟨⟨(R (R Z1073 u87 87) u117 117),(R Z5555 u117 117),(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z6738 u92 92),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u121 Z3060 121),(R (R Z7739 u92 92) u116 116),(R u121 Z3060 121),(R u121 Z3060 121)⟩,Z4628⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4732 u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1127 u94 94),(R Z5624 u127 127),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u112 (R u104 Z2076 104) 112),(R Z6775 u77 77),(R u112 (R u104 Z2076 104) 112),(R u112 (R u104 Z2076 104) 112)⟩,⟨Z3231,(R Z7821 u116 116),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4829 u12 12) u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1386,(R Z5869 u117 117),Z1386,Z1386⟩,⟨(R (R Z2268 u12 12) u48 48),(R Z6920 u77 77),(R (R Z2268 u12 12) u48 48),(R (R Z2268 u12 12) u48 48)⟩,Z3568⟩,⟨⟨Z609,(R Z4962 u117 117),Z609,Z609⟩,⟨(R u65 Z1700 65),(R Z6264 u77 77),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2613,Z7152,Z2613,Z2613⟩,Z3854⟩,⟨⟨(R Z915 u66 66),(R Z5411 u127 127),(R Z915 u66 66),(R Z915 u66 66)⟩,⟨(R Z1868 u116 116),(R Z6556 u92 92),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u104 Z2907 104),(R Z7562 u116 116),(R u104 Z2907 104),(R u104 Z2907 104)⟩,Z4316⟩⟩,⟨⟨⟨Z88,(R (R Z4768 u12 12) u76 76),Z88,Z88⟩,⟨(R u20 Z1195 20),(R Z5686 u127 127),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R u121 Z2128 121),Z6822,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3328⟩,⟨⟨(R u7 Z342 7),(R (R Z4849 u12 12) u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u20 Z1409 20),Z6000,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R Z2344 u77 77),(R Z6957 u116 116),(R Z2344 u77 77),(R Z2344 u77 77)⟩,Z3645⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z5034,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1746,(R Z6340 u80 80),Z1746,Z1746⟩,⟨(R Z2664 u116 116),(R (R Z7186 u77 77) u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,(R (R Z3996 u12 12) u76 76)⟩,⟨⟨(R u20 Z975 20),Z5459,(R u20 Z975 20),(R u20 Z975 20)⟩,⟨(R Z1922 u117 117),Z6620,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2955 121),(R Z7596 u92 92),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4418 u127 127)⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u76 76) u84 84),(R (R Z4790 u12 12) u76 76),(R (R (R Z191 u66 66) u76 76) u84 84),(R (R (R Z191 u66 66) u76 76) u84 84)⟩,⟨(R u57 Z1242 57),(R Z5751 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2186,Z6860,Z2186,Z2186⟩,Z3412⟩,⟨⟨(R u65 Z428 65),(R (R Z4868 u12 12) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1562,Z6056,Z1562,Z1562⟩,⟨(R Z2425 u48 48),(R Z7051 u116 116),(R Z2425 u48 48),(R Z2425 u48 48)⟩,Z3710⟩,⟨⟨(R Z779 u12 12),Z5239,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1789,Z6408,Z1789,Z1789⟩,⟨Z2735,(R (R Z7299 u77 77) u80 80),Z2735,Z2735⟩,(R (R (R Z4046 u12 12) u76 76) u127 127)⟩,⟨⟨Z1023,Z5510,Z1023,Z1023⟩,⟨Z1968,(R Z6712 u116 116),Z1968,Z1968⟩,⟨(R u57 Z3020 57),(R Z7683 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4484⟩⟩,⟨⟨⟨Z269,(R (R (R Z4809 u12 12) u76 76) u117 117),Z269,Z269⟩,⟨(R (R Z1314 u30 30) u58 58),Z5829,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2232,Z6888,Z2232,Z2232⟩,Z3471⟩,⟨⟨(R Z514 u12 12),(R (R (R Z4893 u12 12) u76 76) u127 127),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1614,(R Z6196 u92 92),Z1614,Z1614⟩,⟨(R u121 Z2542 121),(R Z7075 u80 80),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3763⟩,⟨⟨(R u65 Z854 65),Z5310,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1826,Z6468,Z1826,Z1826⟩,⟨Z2837,(R (R Z7413 u80 80) u92 92),Z2837,Z2837⟩,Z4200⟩,⟨⟨Z1077,(R Z5565 u127 127),Z1077,Z1077⟩,⟨(R u71 Z2021 71),Z6742,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u64 Z3090 64),(R Z7750 u92 92),(R u64 Z3090 64),(R u64 Z3090 64)⟩,Z4644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4688,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1103,(R Z5581 u117 117),Z1103,Z1103⟩,⟨(R u104 Z2062 104),Z6751,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R (R Z3120 u92 92) u128 128),(R (R Z7757 u92 92) u116 116),(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨Z293,(R (R Z4814 u12 12) u76 76),Z293,Z293⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5853 u117 117),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2239,Z6893,Z2239,Z2239⟩,Z3505⟩,⟨⟨Z535,(R (R (R Z4899 u12 12) u76 76) u117 117),Z535,Z535⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),Z6212,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨Z2576,Z7111,Z2576,Z2576⟩,Z3782⟩,⟨⟨(R u20 Z875 20),(R Z5326 u127 127),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1834,Z6492,Z1834,Z1834⟩,⟨Z2850,Z7490,Z2850,Z2850⟩,Z4246⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4739 u12 12) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1139 7),(R Z5647 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2091 57),(R Z6804 u116 116),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u64 (R u62 Z3277 62) 64),(R Z7842 u116 116),(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4837 u12 12) u76 76) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1391 u92 92),Z5960,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u112 Z2274 112),(R Z6928 u77 77),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3609⟩,⟨⟨Z623,Z4983,Z623,Z623⟩,⟨Z1723,(R (R Z6288 u77 77) u116 116),Z1723,Z1723⟩,⟨Z2635,Z7160,Z2635,Z2635⟩,Z3866⟩,⟨⟨(R u20 Z926 20),Z5418,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1879,Z6572,Z1879,Z1879⟩,⟨(R u57 Z2940 57),Z7575,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4352⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4776 u12 12) u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1222,Z5700,Z1222,Z1222⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6839 u92 92),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3359⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R (R Z4855 u12 12) u76 76) u117 117),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6016,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 Z2380 126),(R Z6990 u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3656⟩,⟨⟨(R u7 Z714 7),(R Z5052 u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1760 u66 66),Z6360,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u20 Z2673 20),(R Z7248 u92 92),(R u20 Z2673 20),(R u20 Z2673 20)⟩,(R (R Z4012 u12 12) u76 76)⟩,⟨⟨(R u20 Z980 20),(R Z5484 u117 117),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6644,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2960 121),Z7605,(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4440⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4797 u12 12) u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1271 121),(R (R Z5785 u117 117) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2196,(R Z6867 u116 116),Z2196,Z2196⟩,Z3424⟩,⟨⟨(R Z466 u12 12),(R (R Z4874 u12 12) u76 76),(R Z466 u12 12),(R Z466 u12 12)⟩,⟨Z1580,Z6076,Z1580,Z1580⟩,⟨(R Z2453 u127 127),(R Z7060 u77 77),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3719⟩,⟨⟨(R (R Z784 u12 12) u48 48),(R Z5257 u127 127),(R (R Z784 u12 12) u48 48),(R (R Z784 u12 12) u48 48)⟩,⟨Z1799,Z6422,Z1799,Z1799⟩,⟨(R u126 Z2813 126),(R (R Z7322 u77 77) u92 92),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4072⟩,⟨⟨Z1041,(R Z5520 u127 127),Z1041,Z1041⟩,⟨(R u7 Z1993 7),Z6718,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3031 57),(R Z7710 u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4532⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4708 u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1114,(R Z5586 u127 127),Z1114,Z1114⟩,⟨(R u104 Z2069 104),(R Z6762 u116 116),(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u126 Z3197 126),Z7799,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z297,(R (R Z4820 u12 12) u76 76),Z297,Z297⟩,⟨Z1349,Z5860,Z1349,Z1349⟩,⟨Z2244,Z6898,Z2244,Z2244⟩,Z3524⟩,⟨⟨(R Z543 u76 76),Z4922,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u1 Z1666 1),(R (R Z6236 u77 77) u80 80),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z7130 u92 92),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3801⟩,⟨⟨Z895,(R Z5362 u127 127),Z895,Z895⟩,⟨(R u104 Z1845 104),Z6508,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R (R Z2874 u87 87) u117 117),(R Z7510 u116 116),(R (R Z2874 u87 87) u117 117),(R (R Z2874 u87 87) u117 117)⟩,Z4272⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4743 u12 12) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1146 7),(R Z5651 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2115 121),(R Z6808 u92 92),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3319⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R (R Z4841 u12 12) u76 76),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R u20 Z1396 20),Z5976,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u112 Z2285 112),(R (R Z6936 u80 80) u92 92),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3620⟩,⟨⟨Z654,Z4994,Z654,Z654⟩,⟨Z1734,(R Z6304 u80 80),Z1734,Z1734⟩,⟨Z2657,(R Z7170 u116 116),Z2657,Z2657⟩,Z3898⟩,⟨⟨(R (R Z966 u84 84) u87 87),(R Z5430 u127 127),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z1894,Z6592,Z1894,Z1894⟩,⟨(R u57 Z2947 57),(R Z7588 u92 92),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4372⟩⟩,⟨⟨⟨Z141,(R (R Z4782 u12 12) u76 76),Z141,Z141⟩,⟨(R (R Z1229 u84 84) u87 87),(R Z5706 u127 127),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2167,(R (R Z6846 u92 92) u116 116),Z2167,Z2167⟩,Z3376⟩,⟨⟨(R u1 Z392 1),(R (R Z4859 u12 12) u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1497 u77 77) u94 94),Z6030,(R (R Z1497 u77 77) u94 94),(R (R Z1497 u77 77) u94 94)⟩,⟨(R u126 (R u112 Z2390 112) 126),Z7018,(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,Z3670⟩,⟨⟨(R u7 Z722 7),(R Z5221 u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1764 u66 66),Z6374,(R Z1764 u66 66),(R Z1764 u66 66)⟩,⟨(R u20 Z2679 20),(R Z7263 u116 116),(R u20 Z2679 20),(R u20 Z2679 20)⟩,(R (R Z4030 u12 12) u76 76)⟩,⟨⟨(R u20 Z984 20),Z5500,(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z1959,Z6660,Z1959,Z1959⟩,⟨(R u121 Z2964 121),(R Z7616 u116 116),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4456 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4801 u12 12) u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u121 Z1279 121),(R Z5792 u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2219,(R Z6879 u116 116),Z2219,Z2219⟩,Z3430⟩,⟨⟨Z485,(R (R (R Z4879 u12 12) u76 76) u117 117),Z485,Z485⟩,⟨(R Z1600 u87 87),Z6100,(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨(R u112 (R u104 Z2491 104) 112),(R Z7065 u77 77),(R u112 (R u104 Z2491 104) 112),(R u112 (R u104 Z2491 104) 112)⟩,Z3732⟩,⟨⟨(R u65 Z840 65),(R Z5284 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1815,Z6440,Z1815,Z1815⟩,⟨(R Z2821 u117 117),(R Z7329 u77 77),(R Z2821 u117 117),(R Z2821 u117 117)⟩,Z4092⟩,⟨⟨Z1049,Z5534,Z1049,Z1049⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z6732 u77 77),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u121 Z3048 121),(R Z7733 u92 92),(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4726 u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1123 u94 94),Z5615,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u112 (R u104 Z2073 104) 112),(R Z6768 u77 77),(R u112 (R u104 Z2073 104) 112),(R u112 (R u104 Z2073 104) 112)⟩,⟨(R u64 Z3219 64),(R Z7813 u116 116),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4825 u12 12) u76 76) u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1378,(R Z5864 u117 117),Z1378,Z1378⟩,⟨(R (R Z2264 u12 12) u48 48),(R Z6915 u116 116),(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,Z3563⟩,⟨⟨Z603,(R Z4951 u127 127),Z603,Z603⟩,⟨(R u65 Z1694 65),(R Z6252 u77 77),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2610 u116 116),(R Z7143 u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3824⟩,⟨⟨(R (R Z911 u66 66) u84 84),(R Z5389 u127 127),(R (R Z911 u66 66) u84 84),(R (R Z911 u66 66) u84 84)⟩,⟨(R u104 Z1855 104),Z6532,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2878,(R (R Z7529 u92 92) u116 116),Z2878,Z2878⟩,Z4308⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4748 u12 12) u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u20 Z1183 20),Z5670,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R u121 Z2123 121),(R Z6816 u116 116),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3323⟩,⟨⟨(R u7 Z337 7),(R (R Z4846 u12 12) u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u20 Z1403 20),(R Z5990 u92 92),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6942 u80 80),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3637⟩,⟨⟨(R (R (R Z701 u77 77) u80 80) u94 94),(R Z5020 u127 127),(R (R (R Z701 u77 77) u80 80) u94 94),(R (R (R Z701 u77 77) u80 80) u94 94)⟩,⟨Z1741,(R Z6320 u80 80),Z1741,Z1741⟩,⟨(R Z2661 u116 116),(R Z7181 u77 77),(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R (R Z3986 u12 12) u76 76)⟩,⟨⟨(R u20 Z972 20),Z5441,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1919,Z6608,Z1919,Z1919⟩,⟨(R u121 Z2952 121),(R Z7593 u92 92),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4406 u117 117)⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u76 76) u84 84),(R (R Z4787 u12 12) u76 76),(R (R (R Z188 u66 66) u76 76) u84 84),(R (R (R Z188 u66 66) u76 76) u84 84)⟩,⟨(R (R Z1233 u84 84) u87 87),Z5741,(R (R Z1233 u84 84) u87 87),(R (R Z1233 u84 84) u87 87)⟩,⟨Z2180,Z6855,Z2180,Z2180⟩,Z3386⟩,⟨⟨(R u65 Z421 65),(R (R Z4865 u12 12) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1555,(R Z6044 u80 80),Z1555,Z1555⟩,⟨Z2401,(R Z7038 u80 80),Z2401,Z2401⟩,Z3677⟩,⟨⟨(R u71 Z749 71),(R Z5231 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1773,(R Z6396 u116 116),Z1773,Z1773⟩,⟨(R u20 Z2684 20),(R (R Z7294 u77 77) u80 80),(R u20 Z2684 20),(R u20 Z2684 20)⟩,(R (R Z4040 u12 12) u76 76)⟩,⟨⟨(R u20 Z988 20),(R Z5507 u127 127),(R u20 Z988 20),(R u20 Z988 20)⟩,⟨(R u104 Z1963 104),Z6700,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7632 u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R Z4468 u127 127)⟩⟩,⟨⟨⟨Z265,(R (R Z4805 u12 12) u76 76),Z265,Z265⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5816 u127 127),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2226,(R Z6885 u77 77),Z2226,Z2226⟩,Z3446⟩,⟨⟨(R Z491 u66 66),(R (R Z4889 u12 12) u76 76),(R Z491 u66 66),(R Z491 u66 66)⟩,⟨(R (R Z1605 u87 87) u127 127),Z6184,(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨(R u57 Z2518 57),(R Z7070 u80 80),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3752⟩,⟨⟨(R u65 Z849 65),(R Z5302 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1820,(R Z6456 u92 92),Z1820,Z1820⟩,⟨Z2828,(R Z7367 u77 77),Z2828,Z2828⟩,Z4112⟩,⟨⟨(R Z1074 u117 117),(R Z5558 u127 127),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u71 Z2016 71),Z6739,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z3069 u127 127),(R Z7741 u92 92),(R Z3069 u127 127),(R Z3069 u127 127)⟩,Z4630⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4734 u12 12) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1128 u94 94),(R Z5631 u127 127),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u104 Z2079 104),(R Z6782 u80 80),(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨(R u64 (R u62 Z3265 62) 64),Z7822,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4832 u12 12) u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1387,(R (R Z5870 u117 117) u127 127),Z1387,Z1387⟩,⟨(R u112 Z2269 112),(R (R Z6922 u77 77) u92 92),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3570⟩,⟨⟨Z615,Z4967,Z615,Z615⟩,⟨(R u65 Z1701 65),(R Z6266 u77 77),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2619,Z7154,Z2619,Z2619⟩,Z3859⟩,⟨⟨(R (R Z916 u66 66) u84 84),(R Z5413 u117 117),(R (R Z916 u66 66) u84 84),(R (R Z916 u66 66) u84 84)⟩,⟨Z1871,(R Z6560 u92 92),Z1871,Z1871⟩,⟨(R u104 Z2914 104),(R Z7566 u116 116),(R u104 Z2914 104),(R u104 Z2914 104)⟩,Z4318⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4772 u12 12) u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1197,Z5693,Z1197,Z1197⟩,⟨Z2131,(R Z6827 u116 116),Z2131,Z2131⟩,Z3351⟩,⟨⟨(R u71 Z361 71),(R (R Z4850 u12 12) u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u20 Z1412 20),Z6002,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R Z2345 u77 77),(R Z6961 u92 92),(R Z2345 u77 77),(R Z2345 u77 77)⟩,Z3647⟩,⟨⟨Z705,(R Z5035 u127 127),Z705,Z705⟩,⟨Z1749,(R (R Z6344 u80 80) u116 116),Z1749,Z1749⟩,⟨Z2665,(R Z7217 u92 92),Z2665,Z2665⟩,(R (R Z4002 u12 12) u76 76)⟩,⟨⟨(R u20 Z976 20),(R Z5463 u127 127),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R Z1923 u117 117),Z6628,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2956 121),Z7598,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4420 u127 127)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4793 u12 12) u76 76),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u57 Z1248 57),Z5759,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2187,(R Z6861 u116 116),Z2187,Z2187⟩,Z3413⟩,⟨⟨(R Z436 u77 77),(R (R Z4870 u12 12) u76 76),(R Z436 u77 77),(R Z436 u77 77)⟩,⟨Z1566,Z6060,Z1566,Z1566⟩,⟨(R u112 Z2428 112),(R Z7054 u77 77),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3712⟩,⟨⟨(R (R Z780 u12 12) u48 48),Z5242,(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨Z1790,(R Z6410 u92 92),Z1790,Z1790⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z7300 u77 77) u80 80),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R (R (R Z4048 u12 12) u76 76) u127 127)⟩,⟨⟨Z1024,Z5512,Z1024,Z1024⟩,⟨Z1975,Z6713,Z1975,Z1975⟩,⟨(R u57 Z3021 57),(R Z7688 u92 92),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4500 u117 117)⟩⟩,⟨⟨⟨Z270,(R (R Z4810 u12 12) u76 76),Z270,Z270⟩,⟨Z1322,(R Z5831 u127 127),Z1322,Z1322⟩,⟨Z2233,Z6889,Z2233,Z2233⟩,Z3472⟩,⟨⟨(R Z515 u12 12),(R (R (R Z4894 u12 12) u76 76) u117 117),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u64 Z1616 64),Z6200,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u121 Z2547 121),(R Z7076 u80 80),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3775⟩,⟨⟨(R u65 Z856 65),(R Z5311 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1827,Z6472,Z1827,Z1827⟩,⟨Z2838,(R Z7416 u80 80),Z2838,Z2838⟩,Z4204⟩,⟨⟨Z1079,Z5572,Z1079,Z1079⟩,⟨(R u71 Z2022 71),Z6744,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3091,(R Z7751 u92 92),Z3091,Z3091⟩,(R Z4646 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4696 u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1105,(R (R Z5583 u117 117) u127 127),Z1105,Z1105⟩,⟨(R u112 (R u104 Z2064 104) 112),Z6755,(R u112 (R u104 Z2064 104) 112),(R u112 (R u104 Z2064 104) 112)⟩,⟨(R (R (R Z3123 u92 92) u116 116) u128 128),(R (R Z7764 u92 92) u116 116),(R (R (R Z3123 u92 92) u116 116) u128 128),(R (R (R Z3123 u92 92) u116 116) u128 128)⟩⟩,⟨⟨(R Z294 u66 66),(R (R Z4816 u12 12) u76 76),(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1341,Z5854,Z1341,Z1341⟩,⟨Z2240,Z6894,Z2240,Z2240⟩,Z3519⟩,⟨⟨Z538,(R (R Z4901 u12 12) u76 76),Z538,Z538⟩,⟨(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),Z6224,(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R (R Z2581 u54 54) u58 58),Z7125,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3783⟩,⟨⟨(R u20 Z877 20),Z5338,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1838,(R Z6496 u92 92),Z1838,Z1838⟩,⟨Z2857,(R Z7491 u92 92),Z2857,Z2857⟩,Z4248⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4740 u12 12) u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1141 7),(R Z5648 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2093 57),Z6805,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u64 (R u62 Z3279 62) 64),(R Z7849 u116 116),(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4838 u12 12) u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1392 u92 92),Z5964,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2276,(R Z6932 u80 80),Z2276,Z2276⟩,Z3610⟩,⟨⟨Z625,(R Z4987 u117 117),Z625,Z625⟩,⟨Z1724,(R Z6292 u77 77),Z1724,Z1724⟩,⟨Z2637,(R Z7161 u116 116),Z2637,Z2637⟩,Z3868⟩,⟨⟨Z943,Z5423,Z943,Z943⟩,⟨Z1885,Z6576,Z1885,Z1885⟩,⟨(R u57 Z2941 57),(R Z7576 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4356 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4778 u12 12) u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1223,(R Z5701 u127 127),Z1223,Z1223⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6840 u92 92),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3372⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z4856 u12 12) u76 76),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1484,Z6020,Z1484,Z1484⟩,⟨(R u126 Z2384 126),(R (R Z6999 u92 92) u116 116),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3661⟩,⟨⟨(R u7 Z716 7),(R (R Z5053 u117 117) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1761 u66 66),(R Z6364 u92 92),(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u20 Z2675 20),(R (R Z7255 u92 92) u116 116),(R u20 Z2675 20),(R u20 Z2675 20)⟩,(R (R Z4014 u12 12) u76 76)⟩,⟨⟨(R u20 Z981 20),Z5485,(R u20 Z981 20),(R u20 Z981 20)⟩,⟨(R u104 Z1951 104),(R Z6646 u116 116),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u121 Z2961 121),(R Z7610 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4448⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4798 u12 12) u76 76) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1274 121),Z5786,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2198,Z6868,Z2198,Z2198⟩,Z3425⟩,⟨⟨Z472,(R (R (R Z4875 u12 12) u76 76) u127 127),Z472,Z472⟩,⟨Z1582,Z6080,Z1582,Z1582⟩,⟨(R u112 Z2481 112),(R Z7061 u77 77),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3725⟩,⟨⟨Z811,Z5266,Z811,Z811⟩,⟨Z1805,Z6424,Z1805,Z1805⟩,⟨(R u126 Z2815 126),(R Z7323 u77 77),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4076⟩,⟨⟨Z1044,Z5529,Z1044,Z1044⟩,⟨(R u7 Z1995 7),Z6720,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3033 57),Z7714,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4540 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4716 u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1115,Z5596,Z1115,Z1115⟩,⟨(R u112 (R u104 Z2070 104) 112),(R (R Z6764 u77 77) u80 80),(R u112 (R u104 Z2070 104) 112),(R u112 (R u104 Z2070 104) 112)⟩,⟨(R u126 Z3198 126),Z7800,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z298 u66 66),(R (R Z4821 u12 12) u76 76),(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1358,(R Z5861 u127 127),Z1358,Z1358⟩,⟨Z2245,(R Z6899 u116 116),Z2245,Z2245⟩,Z3527⟩,⟨⟨(R Z544 u76 76),Z4924,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u1 Z1672 1),(R Z6240 u77 77),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2596,(R Z7134 u92 92),Z2596,Z2596⟩,Z3805⟩,⟨⟨Z897,Z5371,Z897,Z897⟩,⟨Z1848,Z6512,Z1848,Z1848⟩,⟨(R (R (R Z2875 u87 87) u117 117) u127 127),(R Z7512 u92 92),(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R (R Z2875 u87 87) u117 117) u127 127)⟩,Z4284⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4745 u12 12) u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1148 7),(R Z5652 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2117 121),Z6809,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3320⟩,⟨⟨Z334,(R (R Z4843 u12 12) u76 76),Z334,Z334⟩,⟨Z1398,Z5980,Z1398,Z1398⟩,⟨(R Z2292 u76 76),(R Z6938 u80 80),(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3632⟩,⟨⟨Z657,Z4999,Z657,Z657⟩,⟨Z1735,(R Z6308 u80 80),Z1735,Z1735⟩,⟨Z2658,(R Z7175 u77 77),Z2658,Z2658⟩,Z3966⟩,⟨⟨(R Z967 u84 84),Z5435,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1895,(R Z6596 u116 116),Z1895,Z1895⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7589 u92 92),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4380⟩⟩,⟨⟨⟨(R u20 Z157 20),(R (R (R Z4783 u12 12) u76 76) u127 127),(R u20 Z157 20),(R u20 Z157 20)⟩,⟨(R (R Z1230 u84 84) u87 87),(R Z5707 u127 127),(R (R Z1230 u84 84) u87 87),(R (R Z1230 u84 84) u87 87)⟩,⟨Z2171,Z6849,Z2171,Z2171⟩,Z3382⟩,⟨⟨(R u1 Z395 1),(R (R Z4860 u12 12) u76 76),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R Z1498 u77 77) u94 94),Z6032,(R (R Z1498 u77 77) u94 94),(R (R Z1498 u77 77) u94 94)⟩,⟨(R u126 Z2391 126),(R Z7020 u116 116),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3671⟩,⟨⟨(R u7 Z723 7),Z5222,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1765,Z6376,Z1765,Z1765⟩,⟨Z2680,(R Z7270 u116 116),Z2680,Z2680⟩,(R (R Z4032 u12 12) u76 76)⟩,⟨⟨(R u20 Z985 20),(R Z5502 u127 127),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z1960,Z6664,Z1960,Z1960⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7621 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4462⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4802 u12 12) u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 Z1280 121),Z5794,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2220,(R Z6881 u116 116),Z2220,Z2220⟩,Z3441⟩,⟨⟨(R (R Z487 u66 66) u76 76),(R (R Z4880 u12 12) u76 76),(R (R Z487 u66 66) u76 76),(R (R Z487 u66 66) u76 76)⟩,⟨(R (R Z1601 u87 87) u127 127),(R Z6172 u77 77),(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨(R (R u112 (R Z2503 u80 80) 112) u128 128),(R (R Z7066 u77 77) u116 116),(R (R u112 (R Z2503 u80 80) 112) u128 128),(R (R u112 (R Z2503 u80 80) 112) u128 128)⟩,Z3733⟩,⟨⟨(R u65 Z843 65),(R Z5288 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1816,(R Z6444 u116 116),Z1816,Z1816⟩,⟨Z2825,(R (R Z7353 u77 77) u92 92),Z2825,Z2825⟩,Z4100⟩,⟨⟨Z1054,(R Z5538 u117 117),Z1054,Z1054⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z6733 u80 80),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u121 Z3058 121),(R Z7734 u92 92),(R u121 Z3058 121),(R u121 Z3058 121)⟩,Z4590⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4728 u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1124 u94 94),(R Z5616 u127 127),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u112 (R u104 Z2074 104) 112),(R Z6770 u77 77),(R u112 (R u104 Z2074 104) 112),(R u112 (R u104 Z2074 104) 112)⟩,⟨(R u64 Z3220 64),(R Z7815 u116 116),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4826 u12 12) u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1379,Z5866,Z1379,Z1379⟩,⟨(R (R Z2265 u12 12) u48 48),(R Z6918 u77 77),(R (R Z2265 u12 12) u48 48),(R (R Z2265 u12 12) u48 48)⟩,Z3564⟩,⟨⟨Z605,Z4958,Z605,Z605⟩,⟨(R u65 Z1695 65),(R (R Z6256 u77 77) u92 92),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2611,Z7145,Z2611,Z2611⟩,Z3830⟩,⟨⟨(R (R Z913 u66 66) u84 84),Z5395,(R (R Z913 u66 66) u84 84),(R (R Z913 u66 66) u84 84)⟩,⟨(R u104 Z1857 104),(R Z6544 u92 92),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2885,(R Z7544 u116 116),Z2885,Z2885⟩,(R Z4312 u127 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4749 u12 12) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z1187 20),(R Z5679 u127 127),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u121 Z2125 121),Z6817,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3325⟩,⟨⟨(R u7 Z339 7),(R (R Z4847 u12 12) u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u20 Z1405 20),(R Z5992 u92 92),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨Z2332,Z6946,Z2332,Z2332⟩,Z3642⟩,⟨⟨(R (R (R Z702 u77 77) u80 80) u94 94),Z5021,(R (R (R Z702 u77 77) u80 80) u94 94),(R (R (R Z702 u77 77) u80 80) u94 94)⟩,⟨Z1743,(R Z6324 u80 80),Z1743,Z1743⟩,⟨(R Z2662 u116 116),(R Z7184 u77 77),(R Z2662 u116 116),(R Z2662 u116 116)⟩,(R (R Z3988 u12 12) u76 76)⟩,⟨⟨(R u20 Z973 20),(R Z5442 u127 127),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R Z1920 u117 117),Z6614,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2953 121),(R Z7594 u92 92),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4408 u117 117)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u76 76),(R (R Z4788 u12 12) u76 76),(R (R Z189 u66 66) u76 76),(R (R Z189 u66 66) u76 76)⟩,⟨Z1235,(R Z5747 u117 117),Z1235,Z1235⟩,⟨Z2183,Z6856,Z2183,Z2183⟩,Z3388⟩,⟨⟨(R u65 Z422 65),(R (R Z4866 u12 12) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1557,Z6048,Z1557,Z1557⟩,⟨Z2413,(R Z7043 u92 92),Z2413,Z2413⟩,Z3707⟩,⟨⟨(R u71 Z751 71),(R Z5234 u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1787,Z6400,Z1787,Z1787⟩,⟨(R u20 Z2685 20),(R (R Z7295 u77 77) u80 80),(R u20 Z2685 20),(R u20 Z2685 20)⟩,(R (R Z4042 u12 12) u76 76)⟩,⟨⟨(R u20 Z989 20),(R Z5508 u127 127),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u104 Z1965 104),(R Z6704 u116 116),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z3018,(R Z7641 u116 116),Z3018,Z3018⟩,Z4472⟩⟩,⟨⟨⟨Z267,(R (R Z4807 u12 12) u76 76),Z267,Z267⟩,⟨(R (R Z1311 u30 30) u58 58),Z5826,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2228,(R Z6886 u80 80),Z2228,Z2228⟩,Z3469⟩,⟨⟨(R (R Z492 u66 66) u76 76),(R (R Z4891 u12 12) u76 76),(R (R Z492 u66 66) u76 76),(R (R Z492 u66 66) u76 76)⟩,⟨Z1606,Z6188,Z1606,Z1606⟩,⟨(R u121 Z2535 121),(R (R Z7072 u80 80) u92 92),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3754⟩,⟨⟨(R u65 Z851 65),(R Z5308 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1821,Z6460,Z1821,Z1821⟩,⟨Z2830,(R (R Z7368 u77 77) u116 116),Z2830,Z2830⟩,Z4116⟩,⟨⟨(R (R Z1075 u87 87) u117 117),Z5561,(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨(R u71 Z2018 71),Z6740,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3071,(R Z7744 u92 92),Z3071,Z3071⟩,Z4632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4736 u12 12) u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z1132 7),(R Z5643 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2083,Z6793,Z2083,Z2083⟩,⟨(R u64 (R u62 Z3266 62) 64),Z7827,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4833 u12 12) u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1388 u92 92),(R (R Z5871 u117 117) u127 127),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2270,(R Z6924 u77 77),Z2270,Z2270⟩,Z3572⟩,⟨⟨Z618,Z4971,Z618,Z618⟩,⟨(R u65 Z1703 65),(R Z6268 u77 77),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2620,Z7155,Z2620,Z2620⟩,Z3861⟩,⟨⟨(R u20 Z918 20),Z5415,(R u20 Z918 20),(R u20 Z918 20)⟩,⟨Z1873,(R (R Z6562 u92 92) u116 116),Z1873,Z1873⟩,⟨(R u104 Z2920 104),(R Z7568 u92 92),(R u104 Z2920 104),(R u104 Z2920 104)⟩,Z4334⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4773 u12 12) u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z1199 20),Z5695,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2136,(R Z6829 u92 92),Z2136,Z2136⟩,Z3352⟩,⟨⟨(R u71 Z363 71),(R (R Z4851 u12 12) u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1447,Z6004,Z1447,Z1447⟩,⟨(R Z2346 u77 77),(R Z6969 u116 116),(R Z2346 u77 77),(R Z2346 u77 77)⟩,Z3649⟩,⟨⟨(R u7 Z707 7),(R Z5047 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1750,(R Z6348 u80 80),Z1750,Z1750⟩,⟨Z2669,Z7218,Z2669,Z2669⟩,(R (R Z4003 u12 12) u76 76)⟩,⟨⟨(R u20 Z977 20),(R Z5472 u127 127),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1924,Z6632,Z1924,Z1924⟩,⟨(R u121 Z2957 121),Z7599,(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4422⟩⟩,⟨⟨⟨(R (R (R Z193 u66 66) u76 76) u84 84),(R (R Z4794 u12 12) u76 76),(R (R (R Z193 u66 66) u76 76) u84 84),(R (R (R Z193 u66 66) u76 76) u84 84)⟩,⟨(R u121 Z1265 121),Z5766,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2188,Z6863,Z2188,Z2188⟩,Z3415⟩,⟨⟨Z440,(R (R Z4871 u12 12) u76 76),Z440,Z440⟩,⟨Z1568,(R Z6064 u92 92),Z1568,Z1568⟩,⟨(R u112 Z2429 112),(R Z7055 u77 77),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3713⟩,⟨⟨(R (R Z781 u12 12) u48 48),Z5245,(R (R Z781 u12 12) u48 48),(R (R Z781 u12 12) u48 48)⟩,⟨Z1791,(R Z6412 u92 92),Z1791,Z1791⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z7301 u77 77) u80 80),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4056⟩,⟨⟨Z1025,Z5513,Z1025,Z1025⟩,⟨Z1977,Z6714,Z1977,Z1977⟩,⟨(R u57 Z3022 57),(R (R Z7695 u92 92) u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4506⟩⟩,⟨⟨⟨Z271,(R (R Z4811 u12 12) u76 76),Z271,Z271⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5832 u117 117),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2236,Z6890,Z2236,Z2236⟩,Z3500⟩,⟨⟨(R Z518 u12 12),(R (R Z4895 u12 12) u76 76),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1623,Z6204,Z1623,Z1623⟩,⟨(R u121 Z2548 121),(R Z7078 u80 80),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3776⟩,⟨⟨Z859,(R Z5312 u127 127),Z859,Z859⟩,⟨Z1828,Z6480,Z1828,Z1828⟩,⟨Z2839,(R (R Z7444 u80 80) u92 92),Z2839,Z2839⟩,Z4224⟩,⟨⟨Z1082,(R Z5577 u117 117),Z1082,Z1082⟩,⟨(R u71 Z2023 71),Z6745,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z3095 u58 58),(R (R Z7752 u92 92) u116 116),(R Z3095 u58 58),(R Z3095 u58 58)⟩,(R Z4648 u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28240 ok28240)
