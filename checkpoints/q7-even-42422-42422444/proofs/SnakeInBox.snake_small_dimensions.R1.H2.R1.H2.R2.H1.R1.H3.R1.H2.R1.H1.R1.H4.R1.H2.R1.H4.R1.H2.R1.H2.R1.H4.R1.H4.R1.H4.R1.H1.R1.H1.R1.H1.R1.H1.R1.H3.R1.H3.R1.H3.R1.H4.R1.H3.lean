import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1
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
private def s20328 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 1035922479141093420) (lf 155655) (lf 155655)) (node (lf 7449600047) (lf 7231844327605877866504) (lf 7449600047) (lf 7449600047)) (lf 15504007331) (lf 3490139)) (node (node (lf 11610988677) (lf 100061330079798) (lf 11610988677) (lf 11610988677)) (node (lf 172627486720026) (lf 7305658327697637818380) (lf 172627486720026) (lf 172627486720026)) (lf 130857655943338) (lf 9328918552)) (node (node (lf 87971266199692) (lf 1053962166686400584) (lf 87971266199692) (lf 87971266199692)) (node (lf 98531217821735768159698950) (lf 972878684648833046) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1693419988264583256) (lf 1035944471588290644)) (node (node (lf 819750800901554310) (lf 1103509462390210586) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 52232641372183) (lf 855785095410728998) (lf 52232641372183) (lf 52232641372183)) (lf 3178785) (lf 6443155480))) (node (node (node (lf 1335443) (lf 1053942375476805684) (lf 1335443) (lf 1335443)) (node (lf 3288702993) (lf 7231871349203642138632) (lf 3288702993) (lf 3288702993)) (lf 1099005867797004452) (lf 3359079)) (node (node (lf 3288473609) (lf 1053942375477149750) (lf 3288473609) (lf 3288473609)) (node (lf 864796144030826654) (lf 828750302298767380) (lf 864796144030826654) (lf 864796144030826654)) (lf 16040943847) (lf 1053936880133685292)) (node (node (lf 12819112095) (lf 8486484175180238897236) (lf 12819112095) (lf 12819112095)) (node (lf 99135754527523827993837576) (lf 7969732118148251156512) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 16510730462) (lf 1117018060974129252)) (node (node (lf 1333122666856742920) (lf 134704671424600) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 66526963769429) (lf 828759099868315690) (lf 66526963769429) (lf 66526963769429)) (lf 3391797) (lf 94563771777068))) (node (node (node (lf 11074117765) (lf 136347495497780) (lf 11074117765) (lf 11074117765)) (node (lf 1387172460461703188) (lf 8560081958509419560968) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 9076870068535266394310) (lf 3252619)) (node (node (lf 116558232961156) (lf 8486457142587358347328) (lf 116558232961156) (lf 116558232961156)) (node (lf 869299194305052832) (lf 8781442893991406600212) (lf 869299194305052832) (lf 869299194305052832)) (lf 2007251) (lf 128651921014836)) (node (node (lf 2617548835) (lf 1117018059967332438) (lf 2617548835) (lf 2617548835)) (node (lf 7449731143) (lf 7969885240535582031904) (lf 7449731143) (lf 7449731143)) (lf 3227913) (lf 100059182432280)) (node (node (lf 26941055131685) (lf 7969624018563054534664) (lf 26941055131685) (lf 26941055131685)) (node (lf 52232909840411) (lf 8560181059691454447664) (lf 52232909840411) (lf 52232909840411)) (lf 3506497) (lf 864785691287486508))) (node (node (node (lf 79791760533807327459983364) (lf 1117012562409111604) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 105015642841239) (lf 8781532959386884407304) (lf 105015642841239) (lf 105015642841239)) (lf 8121032777) (lf 3539325)) (node (node (lf 48929945346057) (lf 9150620994035402981440) (lf 48929945346057) (lf 48929945346057)) (node (lf 11953868501719538221060) (lf 7969732112650693017622) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 2023543) (lf 1035933476740448320)) (node (node (lf 6778429477) (lf 1117021358502264928) (lf 6778429477) (lf 6778429477)) (node (lf 102762974726248130400632852) (lf 8560081973902582349860) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3195157) (lf 105558888153112)) (node (node (lf 103915460010125) (lf 7305586267904576503816) (lf 103915460010125) (lf 103915460010125)) (node (lf 14967062686) (lf 7305793463174249873470) (lf 14967062686) (lf 14967062686)) (lf 3162443) (lf 8043735273822407524396)))) (node (node (node (node (lf 1106053) (lf 8634103141776224976940) (lf 1106053) (lf 1106053)) (node (lf 16040468655) (lf 8560009900915381501960) (lf 16040468655) (lf 16040468655)) (lf 59930430971941) (lf 3375457)) (node (node (lf 385041) (lf 1116992771199664182) (lf 385041) (lf 385041)) (node (lf 1581245) (lf 828759097855049740) (lf 1581245) (lf 1581245)) (lf 7315742765) (lf 128651921014808)) (node (node (lf 103364831641740) (lf 128649974775880) (lf 103364831641740) (lf 103364831641740)) (node (lf 126457193447558) (lf 7305793441184017317910) (lf 126457193447558) (lf 126457193447558)) (lf 1121531563521933528) (lf 126452897726550)) (node (node (lf 8486322024707295297670) (lf 1103489671851704356) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1777753) (lf 972878685722574886) (lf 1777753) (lf 1777753)) (lf 3211559) (lf 1117012562409111576))) (node (node (node (lf 872488965) (lf 105558888153140) (lf 872488965) (lf 872488965)) (node (lf 11879702701) (lf 8191102041038283653128) (lf 11879702701) (lf 11879702701)) (lf 57731273482311) (lf 3359083)) (node (node (lf 1812127763) (lf 9150620988537844842550) (lf 1812127763) (lf 1812127763)) (node (lf 175926223028256) (lf 6494001592850987663380) (lf 175926223028256) (lf 175926223028256)) (lf 1958065) (lf 105562176487476)) (node (node (lf 14966579355) (lf 1053958868151566420) (lf 14966579355) (lf 14966579355)) (node (lf 12175328513094792527882) (lf 7305658338692754096160) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 3195139) (lf 1117019160485757030)) (node (node (lf 7181033515) (lf 1103500669115629636) (lf 7181033515) (lf 7181033515)) (node (lf 66526426865689) (lf 972878685991010346) (lf 66526426865689) (lf 66526426865689)) (lf 3522869) (lf 1053936877918650412))) (node (node (node (lf 13221798021) (lf 1026937269984591924) (lf 13221798021) (lf 13221798021)) (node (lf 30239992635415) (lf 972878683709308936) (lf 30239992635415) (lf 30239992635415)) (lf 9076870068535266164902) (lf 3449251)) (node (node (lf 84023517546408279848181766) (lf 1026926274868330560) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 5033730115) (lf 8560181044298291658772) (lf 5033730115) (lf 5033730115)) (lf 2023603) (lf 864791193073483830)) (node (node (lf 11476967587) (lf 1117012562409160794) (lf 11476967587) (lf 11476967587)) (node (lf 6107603027) (lf 6494001601647080685604) (lf 6107603027) (lf 6107603027)) (lf 3195149) (lf 5771788312)) (node (node (lf 59926672416805) (lf 7305577260705321746440) (lf 59926672416805) (lf 59926672416805)) (node (lf 122060489244874) (lf 1044939579503476798) (lf 122060489244874) (lf 122060489244874)) (lf 3227973) (lf 8412580083304722071596))) (node (node (node (lf 106507) (lf 136347495694388) (lf 106507) (lf 106507)) (node (lf 9076626847213796245654) (lf 8560181037701221892104) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 16712016101) (lf 126452897726475)) (node (node (lf 10330573015638421438472) (lf 116554675683400) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 15369543875) (lf 7010510428015306260502) (lf 15369543875) (lf 15369543875)) (lf 7986798679) (lf 9060401224)) (node (node (lf 125355869642914) (lf 1103463281693196296) (lf 125355869642914) (lf 125355869642914)) (node (lf 119311307530389) (lf 1071957877390688292) (lf 119311307530389) (lf 119311307530389)) (lf 3162391) (lf 116553870278680)) (node (node (lf 846771849111306380) (lf 8559964864919107715080) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1585320401457315872) (lf 7969885260326791331908) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3293515) (lf 8634031084182186917932)))) (node (node (node (node (lf 1597573) (lf 9150638997438796218412) (lf 1597573) (lf 1597573)) (node (lf 12819226791) (lf 828752500516749320) (lf 12819226791) (lf 12819226791)) (lf 107598678076773038304280612) (lf 3514795)) (node (node (lf 1302663) (lf 8634031089679745056822) (lf 1302663) (lf 1302663)) (node (lf 4362592303) (lf 7969885229540465754124) (lf 4362592303) (lf 4362592303)) (lf 13503516619794991923246) (lf 94567328710700)) (node (node (lf 4228128799) (lf 1117018059967332424) (lf 4228128799) (lf 4228128799)) (node (lf 57730333745223) (lf 8191246163922941165590) (lf 57730333745223) (lf 57730333745223)) (lf 1121530463204868280) (lf 125353386082400)) (node (node (lf 3288653833) (lf 1103512761596231716) (lf 3288653833) (lf 3288653833)) (node (lf 48934106603545) (lf 7305766428382346068006) (lf 48934106603545) (lf 48934106603545)) (lf 3522857) (lf 1117018059967332376))) (node (node (node (lf 4630618117) (lf 1053947873035026484) (lf 4630618117) (lf 4630618117)) (node (lf 3691421747) (lf 7305676339897124077576) (lf 3691421747) (lf 3691421747)) (lf 56631493189671) (lf 3285391)) (node (node (lf 12013723795) (lf 981890277923422272) (lf 12013723795) (lf 12013723795)) (node (lf 106115691389105) (lf 7453232284685629177876) (lf 106115691389105) (lf 106115691389105)) (lf 974931) (lf 9060401204)) (node (node (lf 1318945) (lf 9150611997831264501844) (lf 1318945) (lf 1318945)) (node (lf 1663173) (lf 7305703374689027883040) (lf 1663173) (lf 1663173)) (lf 3285391) (lf 819749693805658136)) (node (node (lf 129204361732267) (lf 1103512763877933126) (lf 129204361732267) (lf 129204361732267)) (node (lf 66526426767385) (lf 891813893100847152) (lf 66526426767385) (lf 66526426767385)) (lf 3359035) (lf 7822239236948668891180))) (node (node (node (lf 319495) (lf 6443155508) (lf 319495) (lf 319495)) (node (lf 11437512784544503578646) (lf 7231979435594699227144) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 57731273498697) (lf 3187075)) (node (node (lf 100065692762246) (lf 9150566950839874437184) (lf 100065692762246) (lf 100065692762246)) (node (lf 13356277955) (lf 7305604289999667413014) (lf 13356277955) (lf 13356277955)) (lf 1108019663920054450) (lf 1035927979182309430)) (node (node (lf 12013854883) (lf 8634112174264247173210) (lf 12013854883) (lf 12013854883)) (node (lf 14295916739) (lf 8560036937906308562980) (lf 14295916739) (lf 14295916739)) (lf 3326221) (lf 126450682724376)) (node (node (lf 97318390292645) (lf 5682272789415183171592) (lf 97318390292645) (lf 97318390292645)) (node (lf 6241869909) (lf 1071964475802632260) (lf 6241869909) (lf 6241869909)) (lf 3227975) (lf 94563771940908))) (node (node (node (lf 1155211) (lf 1117019159478976564) (lf 1155211) (lf 1155211)) (node (lf 12886417590) (lf 8560262102494514708488) (lf 12886417590) (lf 12886417590)) (lf 61030076801099) (lf 100064618266648)) (node (node (lf 14698111123) (lf 6443155528) (lf 14698111123) (lf 14698111123)) (node (lf 15369543813) (lf 8560036930209727168534) (lf 15369543813) (lf 15369543813)) (lf 16712130791) (lf 9328918600)) (node (node (lf 1368103) (lf 1103490769484300296) (lf 1368103) (lf 1368103)) (node (lf 1098997070630109332) (lf 8781695104366632828964) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3293463) (lf 126450682888216)) (node (node (lf 3288719399) (lf 828747002958528520) (lf 3288719399) (lf 3288719399)) (node (lf 7181475939) (lf 7969903275824812474438) (lf 7181475939) (lf 7181475939)) (lf 3473749) (lf 1026915279752052780)))) (node (node (node (node (lf 1597575) (lf 100061329932340) (lf 1597575) (lf 1597575)) (node (lf 3288719405) (lf 6272640657369000624136) (lf 3288719405) (lf 3288719405)) (lf 128108474425541) (lf 3424613)) (node (node (lf 1140957193) (lf 981884780768084022) (lf 1140957193) (lf 1140957193)) (node (lf 12953575599) (lf 6493929535256949604372) (lf 12953575599) (lf 12953575599)) (lf 1958123) (lf 94567328907308)) (node (node (lf 6375596055) (lf 116554675699796) (lf 6375596055) (lf 6375596055)) (node (lf 48933166948361) (lf 8560262110191096102934) (lf 48933166948361) (lf 48933166948361)) (lf 1999036) (lf 136348502524000)) (node (node (lf 7046832165) (lf 1103509463195516966) (lf 7046832165) (lf 7046832165)) (node (lf 66526426882121) (lf 7969885243834116915238) (lf 66526426882121) (lf 66526426882121)) (lf 3457325) (lf 819749693805723692))) (node (node (node (lf 9463472261) (lf 6443040820) (lf 9463472261) (lf 9463472261)) (node (lf 417811) (lf 7231916385199915925512) (lf 417811) (lf 417811)) (lf 108203214755541699262988326) (lf 3391859)) (node (node (lf 10182836929063844724740) (lf 1116998268757803072) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 106115557171361) (lf 7231916391796985692180) (lf 106115557171361) (lf 106115557171361)) (lf 679987) (lf 9328918580)) (node (node (lf 10625612834976808763408) (lf 1026940568519524438) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 5302214727) (lf 999900283084193824) (lf 5302214727) (lf 5302214727)) (lf 3547567) (lf 1026915279751708696)) (node (node (lf 1053937981860438154) (lf 6124949611188743929864) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 16644776148) (lf 1071957878195994672) (lf 16644776148) (lf 16644776148)) (lf 3350935) (lf 8412535047308448284716))) (node (node (node (lf 1368199) (lf 119853210615860) (lf 1368199) (lf 1368199)) (node (lf 105015777091751) (lf 7305793433487435923464) (lf 105015777091751) (lf 105015777091751)) (lf 7047274569) (lf 3416479)) (node (node (lf 13745439023113) (lf 1116998268757999680) (lf 13745439023113) (lf 13745439023113)) (node (lf 14161600707) (lf 8191075027137100775446) (lf 14161600707) (lf 14161600707)) (lf 958517) (lf 954868683447631936)) (node (node (lf 8338730055520019054755) (lf 1053967664244621408) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 981901281160872082) (lf 7010555471708161441828) (lf 981901281160872082) (lf 981901281160872082)) (lf 3260687) (lf 1026920777309929496)) (node (node (lf 103915460059277) (lf 6272568599774962565128) (lf 103915460059277) (lf 103915460059277)) (node (lf 53332690034767) (lf 1071965575314260038) (lf 53332690034767) (lf 53332690034767)) (lf 3408201) (lf 1035922479140896812))) (node (node (node (lf 1155085) (lf 864791190456238134) (lf 1155085) (lf 1155085)) (node (lf 136352328261814) (lf 828752500785184780) (lf 136352328261814) (lf 136352328261814)) (lf 13355929156955920744490) (lf 116557292929048)) (node (node (lf 12684845197) (lf 136347495612488) (lf 12684845197) (lf 12684845197)) (node (lf 47834058006599) (lf 8560081966206000955414) (lf 47834058006599) (lf 47834058006599)) (lf 16577781943) (lf 136348502523976)) (node (node (lf 6912663591) (lf 1103489670777962516) (lf 6912663591) (lf 6912663591)) (node (lf 52232775721031) (lf 828759099599880230) (lf 52232775721031) (lf 52232775721031)) (lf 3195163) (lf 116554675683352)) (node (node (lf 4228243499) (lf 6051252706886319079432) (lf 4228243499) (lf 4228243499)) (node (lf 15369789635) (lf 8560289168072744091736) (lf 15369789635) (lf 15369789635)) (lf 3424599) (lf 8486484153190006341676))))) (node (node (node (node (node (lf 548871) (lf 1053936877919010860) (lf 548871) (lf 548871)) (node (lf 11879702699) (lf 7305631303900850290696) (lf 11879702699) (lf 11879702699)) (lf 15772442819) (lf 3211615)) (node (node (lf 1155205) (lf 981884780365283382) (lf 1155205) (lf 1155205)) (node (lf 172627486654490) (lf 8560036924712169029644) (lf 172627486654490) (lf 172627486654490)) (lf 129207784521898) (lf 125353386082328)) (node (node (lf 103364831690900) (lf 1117012562409111624) (lf 103364831690900) (lf 103364831690900)) (node (lf 13356253318) (lf 999900282413105174) (lf 13356253318) (lf 13356253318)) (lf 1693419988130267224) (lf 9060483158)) (node (node (lf 1035923583015338118) (lf 1103473179177041956) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 65426780905495) (lf 882806693175001126) (lf 65426780905495) (lf 65426780905495)) (lf 3211553) (lf 125351037157400))) (node (node (node (lf 1597587) (lf 1116992771199516724) (lf 1597587) (lf 1597587)) (node (lf 35737416605713) (lf 7305658325498614562824) (lf 35737416605713) (lf 35737416605713)) (lf 1099004218327990436) (lf 3408231)) (node (node (lf 3288604689) (lf 8486529194683838267446) (lf 3288604689) (lf 3288604689)) (node (lf 1581121) (lf 8191075026037589147668) (lf 1581121) (lf 1581121)) (lf 16040943791) (lf 1116987274648551468)) (node (node (lf 14966595743) (lf 9150566961834990714964) (lf 14966595743) (lf 14966595743)) (node (lf 12101532535098123517960) (lf 8560027928508030550048) (lf 12101532535098123517960) (lf 12101532535098123517960)) (lf 16510730430) (lf 1117018061242564708)) (node (node (lf 1333122667527831560) (lf 134705745166440) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 53332287332377) (lf 7010555475006696325162) (lf 53332287332377) (lf 53332287332377)) (lf 3424565) (lf 981879282806980652))) (node (node (node (lf 13221601413) (lf 116554004594740) (lf 13221601413) (lf 13221601413)) (node (lf 11363716796102272647188) (lf 882806691161735176) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 9076870068535266394278) (lf 3375481)) (node (node (lf 47832447000599) (lf 8634031095177303195712) (lf 47832447000599) (lf 47832447000599)) (node (lf 869299194036617376) (lf 972878684514615316) (lf 869299194036617376) (lf 869299194036617376)) (lf 2007219) (lf 128652189450292)) (node (node (lf 2885984291) (lf 1117021358502264918) (lf 2885984291) (lf 2885984291)) (node (lf 7449862223) (lf 8560181050895361425440) (lf 7449862223) (lf 7449862223)) (lf 3260681) (lf 105557411659800)) (node (node (lf 26941055131661) (lf 8559919828922833928200) (lf 26941055131661) (lf 26941055131661)) (node (lf 12765570287955625001034) (lf 8560262124484747264048) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3522881) (lf 7822284272944942678060))) (node (node (node (lf 9195012228) (lf 125351037239348) (lf 9195012228) (lf 9195012228)) (node (lf 7010591510958326464662) (lf 7453376393276635529224) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 15638257893) (lf 3383707)) (node (node (lf 18143619751945) (lf 9150639008433912496192) (lf 18143619751945) (lf 18143619751945)) (node (lf 11953940559313576148996) (lf 8560027923010472411158) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 8121147495) (lf 1116998269764829248)) (node (node (lf 29140078338053) (lf 9150621013826612281444) (lf 29140078338053) (lf 29140078338053)) (node (lf 102762974708232082422267924) (lf 891813892295540772) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 3227925) (lf 981890277923356696)) (node (node (lf 846773498580123812) (lf 7453160220494521352200) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 53332690018337) (lf 8560172060188781084734) (lf 53332690018337) (lf 53332690018337)) (lf 3195211) (lf 954857685445673004)))) (node (node (node (node (lf 1138821) (lf 9150611975841031946284) (lf 1138821) (lf 1138821)) (node (lf 11745452199) (lf 6125057697579801018376) (lf 11745452199) (lf 11745452199)) (lf 57731139018789) (lf 3408225)) (node (node (lf 81605370723245044590002182) (lf 8043735279319965663286) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1548461) (lf 7305703363693911605260) (lf 1548461) (lf 1548461)) (lf 7315693613) (lf 136348502523928)) (node (node (lf 1302559) (lf 136347495694408) (lf 1302559) (lf 1302559)) (node (lf 48933166964805) (lf 8560172038198548529174) (lf 48933166964805) (lf 48933166964805)) (lf 1121531563521933496) (lf 126453166162006)) (node (node (lf 3288653861) (lf 1103490771363348516) (lf 3288653861) (lf 3288653861)) (node (lf 53332287348821) (lf 999900283486847014) (lf 53332287348821) (lf 53332287348821)) (lf 3309863) (lf 125351037239320))) (node (node (node (lf 1409359877) (lf 981890277923356724) (lf 1409359877) (lf 1409359877)) (node (lf 12953460911) (lf 8560036922513145774088) (lf 12953460911) (lf 12953460911)) (lf 61029942616135) (lf 3391851)) (node (node (lf 10134659219) (lf 9150639002936354357302) (lf 10134659219) (lf 10134659219)) (node (lf 1441187619047604256) (lf 828753600833699860) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 1908913) (lf 9060286516)) (node (node (lf 12819095703) (lf 1117009263874277460) (lf 12819095703) (lf 12819095703)) (node (lf 15772246211) (lf 7969741125347505913888) (lf 15772246211) (lf 15772246211)) (lf 3219847) (lf 1117019160754192486)) (node (node (lf 7181000739) (lf 1103509465208782916) (lf 7181000739) (lf 7181000739)) (node (lf 66526963769417) (lf 1044936280029069354) (lf 66526963769417) (lf 66526963769417)) (lf 3359031) (lf 1116987273641361452))) (node (node (node (lf 1105927) (lf 1035944469373550644) (lf 1105927) (lf 1105927)) (node (lf 34638307581975) (lf 999900281473581064) (lf 34638307581975) (lf 34638307581975)) (lf 9076870067985174806694) (lf 3473785)) (node (node (lf 84023517546408279781031942) (lf 981890278326222912) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 5033746499) (lf 8560199058696801173524) (lf 5033746499) (lf 5033746499)) (lf 1859795) (lf 100064618414134)) (node (node (lf 12013838499) (lf 8486529214475047567450) (lf 12013838499) (lf 12013838499)) (node (lf 6107619411) (lf 828753601907441700) (lf 6107619411) (lf 6107619411)) (lf 3244301) (lf 119852807651352)) (node (node (lf 11068532859376786292772) (lf 7969660047360073564168) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 122060489244826) (lf 1071961177267748926) (lf 122060489244826) (lf 122060489244826)) (lf 3260741) (lf 8486367059599694495788))) (node (node (node (lf 221195) (lf 1053967664244621364) (lf 221195) (lf 221195)) (node (lf 9076653869361651826838) (lf 8781541966586139164680) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 136355080093924) (lf 94567060045848)) (node (node (lf 1269787) (lf 1026937269984591944) (lf 1269787) (lf 1269787)) (node (lf 125908377182403) (lf 7231871356900223533078) (lf 125908377182403) (lf 125908377182403)) (lf 7986798647) (lf 9328836680)) (node (node (lf 1026915284114751620) (lf 1103464381204840456) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 117112149942421) (lf 8560145024297365651492) (lf 117112149942421) (lf 117112149942421)) (lf 3211543) (lf 5771952152)) (node (node (lf 846773498580074636) (lf 8781325793804024987656) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1585320401323098144) (lf 8560181070686570725444) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3342667) (lf 9150539918246993887276)))) (node (node (node (node (lf 1138823) (lf 864791188308672564) (lf 1138823) (lf 1138823)) (node (lf 16040452263) (lf 7305649318299359805448) (lf 16040452263) (lf 16040452263)) (lf 107598678058756990325784612) (lf 3539297)) (node (node (lf 1433735) (lf 9150539923744552026166) (lf 1433735) (lf 1433735)) (node (lf 4362592287) (lf 8560181039900245147660) (lf 4362592287) (lf 4362592287)) (lf 1648378493358686254) (lf 954857688331354156)) (node (node (lf 6375612447) (lf 1053968763756265544) (lf 6375612447) (lf 6375612447)) (node (lf 48933166964745) (lf 8560181045397803286550) (lf 48933166964745) (lf 48933166964745)) (lf 893021) (lf 125353654517856)) (node (node (lf 7046832167) (lf 134702523793446) (lf 7046832167) (lf 7046832167)) (node (lf 53332287348809) (lf 7453340380972290916390) (lf 53332287348809) (lf 53332287348809)) (lf 3326251) (lf 1053968763756265496))) (node (node (node (lf 2483200005) (lf 116553870278708) (lf 2483200005) (lf 2483200005)) (node (lf 434227) (lf 7969759126551875895304) (lf 434227) (lf 434227)) (lf 61029808136231) (lf 3309935)) (node (node (lf 14161207443) (lf 1026926274868215872) (lf 14161207443) (lf 14161207443)) (node (lf 106115691389089) (lf 8560036929110215540756) (lf 106115691389089) (lf 106115691389089)) (lf 974899) (lf 119855827861556)) (node (node (lf 53328528744465) (lf 8634112170965712289876) (lf 53328528744465) (lf 53328528744465)) (node (lf 1663117) (lf 8560081971703559094304) (lf 1663117) (lf 1663117)) (lf 3318163) (lf 864785690750451736)) (node (node (lf 129204227498147) (lf 1103509466550960216) (lf 129204227498147) (lf 129204227498147)) (node (lf 16644776148) (lf 909828291610361904) (lf 16644776148) (lf 16644776148)) (lf 3391803) (lf 819749695953223724))) (node (node (node (lf 581639) (lf 125351037157428) (lf 581639) (lf 581639)) (node (lf 11437512780695877238806) (lf 7305766411889671651336) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 7047274597) (lf 3219847)) (node (node (lf 100066162565254) (lf 1026926274868412480) (lf 100066162565254) (lf 100066162565254)) (node (lf 14161584323) (lf 6125039690877872898070) (lf 14161584323) (lf 14161584323)) (lf 991349) (lf 1116992772206690358)) (node (node (lf 15235080355) (lf 9150621008329054142554) (lf 15235080355) (lf 15235080355)) (node (lf 14295916691) (lf 6494019616045590200356) (lf 14295916691) (lf 14295916691)) (lf 3162383) (lf 128649974415384)) (node (node (lf 97318390292621) (lf 5903633718300100444168) (lf 97318390292621) (lf 97318390292621)) (node (lf 6510321749) (lf 972886383511928902) (lf 6510321749) (lf 6510321749)) (lf 3260743) (lf 981879282807144492))) (node (node (node (lf 1269899) (lf 1117021358502264884) (lf 1269899) (lf 1269899)) (node (lf 136352328261814) (lf 8781623031379431981064) (lf 136352328261814) (lf 136352328261814)) (lf 61030076604459) (lf 105562176487448)) (node (node (lf 981871590588432522) (lf 125351037157448) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1026937276495052932) (lf 7305676347593705472022) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 16712130743) (lf 125353654517832)) (node (node (lf 3154436131) (lf 972852294155173896) (lf 3154436131) (lf 3154436131)) (node (lf 9002984002601856041108) (lf 6494019617145101828134) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3326231) (lf 128649974579224)) (node (node (lf 4228259887) (lf 7305604282303086018568) (lf 4228259887) (lf 4228259887)) (node (lf 7181492323) (lf 8191327255104513048646) (lf 7181492323) (lf 7181492323)) (lf 3490133) (lf 1116987273641639980)))) (node (node (node (node (lf 1204363) (lf 981884780365135924) (lf 1204363) (lf 1204363)) (node (lf 35737416622125) (lf 6494001586253917896712) (lf 35737416622125) (lf 35737416622125)) (lf 125909316706469) (lf 3457381)) (node (node (lf 2214731789) (lf 8412697182392592056374) (lf 2214731789) (lf 2214731789)) (node (lf 12953575583) (lf 828744804740546580) (lf 12953575583) (lf 12953575583)) (lf 16040943791) (lf 1026915282369413164)) (node (node (lf 6375858207) (lf 1026937269984608340) (lf 6375858207) (lf 6375858207)) (node (lf 57729259970569) (lf 6493992588950267789338) (lf 57729259970569) (lf 57729259970569)) (lf 16577847519) (lf 136348770959456)) (node (node (lf 7046733833) (lf 1103512761730449446) (lf 7046733833) (lf 7046733833)) (node (lf 48934106505241) (lf 8560181054193896308774) (lf 48934106505241) (lf 48934106505241)) (lf 3522861) (lf 864785690750517292))) (node (node (node (lf 10000343173) (lf 125351037042740) (lf 10000343173) (lf 10000343173)) (node (lf 12282388643) (lf 7305703361494888349704) (lf 12282388643) (lf 12282388643)) (lf 108203214782563297027211302) (lf 3424627)) (node (node (lf 10182981044251920580612) (lf 8043735284817523802176) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 106115288670369) (lf 7305703368091958116372) (lf 106115288670369) (lf 106115288670369)) (lf 13651122103079349665842) (lf 125353654517812)) (node (node (lf 10625756950164884619280) (lf 1117012562409111638) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 6375989323) (lf 1044936279357980704) (lf 6375989323) (lf 6375989323)) (lf 3383707) (lf 1035922479140667416)) (node (node (lf 1053936882281627786) (lf 6493884492663606050824) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 2031833) (lf 7305793455477668479024) (lf 2031833) (lf 2031833)) (lf 3375425) (lf 8486322023603420708908))) (node (node (node (lf 1630343) (lf 1026940568519524404) (lf 1630343) (lf 1630343)) (node (lf 105015777091735) (lf 7969876220142187741192) (lf 105015777091735) (lf 105015777091735)) (lf 66527500738633) (lf 3441021)) (node (node (lf 48929945346069) (lf 8634103152771341254720) (lf 48929945346069) (lf 48929945346069)) (node (lf 15235342531) (lf 8560009908611962896406) (lf 15235342531) (lf 15235342531)) (lf 2040053) (lf 105562176667712)) (node (node (lf 1351717) (lf 1117018059967332448) (lf 1351717) (lf 1351717)) (node (lf 1744981) (lf 7231916400593078714404) (lf 1744981) (lf 1744981)) (lf 3293455) (lf 1053942375476805656)) (node (node (lf 103915728511141) (lf 6493929528659879837704) (lf 103915728511141) (lf 103915728511141)) (node (lf 52232909938767) (lf 1044946176573243466) (lf 52232909938767) (lf 52232909938767)) (lf 3424585) (lf 1053936877918814252))) (node (node (node (lf 9887652990688889487364) (lf 8412580088802280210486) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 16644571321) (lf 6494001588452941152268) (lf 16644571321) (lf 16644571321)) (lf 131407411765419) (lf 9060401176)) (node (node (lf 12684894357) (lf 119853210615880) (lf 12684894357) (lf 12684894357)) (node (lf 56630687899719) (lf 855785094336987158) (lf 56630687899719) (lf 56630687899719)) (lf 2039929) (lf 136348770959432)) (node (node (lf 30239724199971) (lf 134702523662358) (lf 30239724199971) (lf 30239724199971)) (node (lf 52232775720983) (lf 7305703377987562766374) (lf 52232775720983) (lf 52232775720983)) (lf 3244315) (lf 1026937269984591896)) (node (node (lf 7449468971) (lf 6125039683181291503624) (lf 7449468971) (lf 7449468971)) (node (lf 15369789603) (lf 8781695132953935151192) (lf 15369789603) (lf 15369789603)) (lf 3490135) (lf 8634058105779951190060))))) (node (node (node (node (node (lf 548883) (lf 1116987273641721900) (lf 548883) (lf 548883)) (node (lf 11879702695) (lf 7969714090555602108424) (lf 11879702695) (lf 11879702695)) (lf 15772442787) (lf 3318163)) (node (node (lf 1417357) (lf 1026920777310076982) (lf 1417357) (lf 1417357)) (node (lf 172626681348122) (lf 6494019602851450667020) (lf 172626681348122) (lf 172626681348122)) (lf 1071985919098699946) (lf 126452897726488)) (node (node (lf 103364831690892) (lf 125351037239368) (lf 103364831690892) (lf 103364831690892)) (node (lf 126457193447558) (lf 1044936278686892054) (lf 126457193447558) (lf 126457193447558)) (lf 136905775325369) (lf 125353386082390)) (node (node (lf 1035927981061849222) (lf 1103475378200330276) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 103367511432038939215151174) (lf 891813892429758502) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3244321) (lf 136347495612440))) (node (node (node (lf 1597603) (lf 105557948629044) (lf 1597603) (lf 1597603)) (node (lf 11215908654132681342992) (lf 7453232278088559411208) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 1099005867796758692) (lf 3424615)) (node (node (lf 1543675923) (lf 8634103147273783115830) (lf 1543675923) (lf 1543675923)) (node (lf 35738356162593) (lf 8560009907512451268628) (lf 35738356162593) (lf 35738356162593)) (lf 1958121) (lf 1116987274916986924)) (node (node (lf 10671579287) (lf 1026937269984690260) (lf 10671579287) (lf 10671579287)) (node (lf 1663051) (lf 6494001599448057430048) (lf 1663051) (lf 1663051)) (lf 16510599358) (lf 1053968765702455398)) (node (node (lf 1400875) (lf 1103509464806129726) (lf 1400875) (lf 1400875)) (node (lf 66526426865737) (lf 7305703380186586021930) (lf 66526426865737) (lf 66526426865737)) (lf 3473717) (lf 94564442865708))) (node (node (node (lf 11074183301) (lf 981901273039798324) (lf 11074183301) (lf 11074183301)) (node (lf 1387172460461588500) (lf 891813890416492552) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 8781695141208057757862) (lf 3408249)) (node (node (lf 84022336846697872777953286) (lf 9150539929242110165056) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1597507) (lf 8560172037099036901396) (lf 1597507) (lf 1597507)) (lf 2023651) (lf 136348502523956)) (node (node (lf 2886000675) (lf 1026940568519573594) (lf 2886000675) (lf 2886000675)) (node (lf 1728595) (lf 8191327234213792120864) (lf 1728595) (lf 1728595)) (lf 3326217) (lf 4832264216)) (node (node (lf 24741897609229) (lf 6493920521460625080328) (lf 24741897609229) (lf 24741897609229)) (node (lf 12765570287955625000986) (lf 891817192172601406) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3547567) (lf 864785692227010604))) (node (node (node (lf 1122438) (lf 126450683084852) (lf 1122438) (lf 1122438)) (node (lf 9076653869361651925158) (lf 7969885227341442498568) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 136904835916005) (lf 9059893259)) (node (node (lf 48930482233365) (lf 116554004594760) (lf 48930482233365) (lf 48930482233365)) (node (lf 97926681115941660810297348) (lf 6494001593950499291158) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 8121147479) (lf 1116998270033264704)) (node (node (lf 55528894341157) (lf 9150639028225121796196) (lf 55528894341157) (lf 55528894341157)) (node (lf 102762974726248130400518164) (lf 972878685588357156) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3277077) (lf 1026926274868150296)) (node (node (lf 792728653582860428) (lf 7969669054559328321544) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1585320401457348696) (lf 8560181067388035842110) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3244363) (lf 8412670155297269645356)))) (node (node (node (node (lf 1204357) (lf 8634112148975479734316) (lf 1204357) (lf 1204357)) (node (lf 12819226795) (lf 6272631650169745866760) (lf 12819226795) (lf 12819226795)) (lf 59930162274341) (lf 3440993)) (node (node (lf 1302667) (lf 954863183003811894) (lf 1302667) (lf 1302667)) (node (lf 1564735) (lf 8560081960708442816524) (lf 1564735) (lf 1564735)) (lf 1957999) (lf 136348770959384)) (node (node (lf 2214846491) (lf 1035953265466703944) (lf 2214846491) (lf 2214846491)) (node (lf 57729259987013) (lf 7453376400973216923670) (lf 57729259987013) (lf 57729259987013)) (lf 1121531563521802424) (lf 136348502523990)) (node (node (lf 2617548809) (lf 1103492970386636836) (lf 2617548809) (lf 2617548809)) (node (lf 48934106603593) (lf 1044936279760633894) (lf 48934106603593) (lf 48934106603593)) (lf 3408169) (lf 136347495694360))) (node (node (node (lf 4630585349) (lf 105559559241780) (lf 4630585349) (lf 4630585349)) (node (lf 12953460909) (lf 8781397851398063046664) (lf 12953460909) (lf 12953460909)) (lf 61029942616103) (lf 3441003)) (node (node (lf 10403094675) (lf 954868679756546112) (lf 10403094675) (lf 10403094675)) (node (lf 175926222913568) (lf 7231871355800711905300) (lf 175926222913568) (lf 175926222913568)) (lf 15973810352) (lf 9328721972)) (node (node (lf 14966579351) (lf 8486529211176512684116) (lf 14966579351) (lf 14966579351)) (node (lf 15772377291) (lf 8191102054232423186464) (lf 15772377291) (lf 15772377291)) (lf 3227907) (lf 1117021359777448042)) (node (node (lf 90068884478223274941366282) (lf 1103500669249847366) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 53332287234073) (lf 8560181056392919564330) (lf 53332287234073) (lf 53332287234073)) (lf 3408183) (lf 7084369473998944649260))) (node (node (node (lf 73735) (lf 1053958868151468084) (lf 73735) (lf 73735)) (node (lf 65424633159703) (lf 1044936277747367944) (lf 65424633159703) (lf 65424633159703)) (lf 1908841) (lf 3506553)) (node (node (lf 100615985488019) (lf 8412697187890150195264) (lf 100615985488019) (lf 100615985488019)) (node (lf 5570617411) (lf 8560262109091584475156) (lf 5570617411) (lf 5570617411)) (lf 1859763) (lf 100064618528822)) (node (node (lf 15235063971) (lf 8634103167064992415834) (lf 15235063971) (lf 15235063971)) (node (lf 5839151123) (lf 7305658340891777351716) (lf 5839151123) (lf 5839151123)) (lf 3260685) (lf 6442876952)) (node (node (lf 11068532857727317475340) (lf 8191020976244990836744) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 120410617757850) (lf 891820490707484740) (lf 120410617757850) (lf 120410617757850)) (lf 3342661) (lf 8633941012189639344172))) (node (node (node (lf 352267) (lf 1117018059967332404) (lf 352267) (lf 352267)) (node (lf 9076653868811560468630) (lf 7969903241739952013320) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1925227) (lf 9060122648)) (node (node (lf 10404368998033136959498) (lf 1035944469373550664) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 15369674949) (lf 7305658333195195957270) (lf 15369674949) (lf 15369674949)) (lf 7986667575) (lf 119856096297032)) (node (node (lf 125355399856260) (lf 134702523547656) (lf 125355399856260) (lf 125355399856260)) (node (lf 119311307415701) (lf 7969885242734605287460) (lf 119311307415701) (lf 119311307415701)) (lf 3227927) (lf 6443040792)) (node (node (lf 1433647) (lf 6051225685288554807304) (lf 1433647) (lf 1433647)) (node (lf 1859683) (lf 8560262135479863541828) (lf 1859683) (lf 1859683)) (lf 3375445) (lf 981879282807259180)))) (node (node (node (node (lf 1204359) (lf 100060390408244) (lf 1204359) (lf 1204359)) (node (lf 16040583343) (lf 7969732104954111623176) (lf 16040583343) (lf 16040583343)) (lf 107598678076771388835266596) (lf 3375461)) (node (node (lf 1433759) (lf 1026920777310191670) (lf 1433759) (lf 1433759)) (node (lf 35738356211759) (lf 8191327223218675843084) (lf 35738356211759) (lf 35738356211759)) (lf 13503516619794991923246) (lf 981879286095626284)) (node (node (lf 2080595991) (lf 1117019159478976584) (lf 2080595991) (lf 2080595991)) (node (lf 57729259986953) (lf 8781541974282720559126) (lf 57729259986953) (lf 57729259986953)) (lf 208914994790492) (lf 126452897726560)) (node (node (lf 7046750217) (lf 1103490771497566246) (lf 7046750217) (lf 7046750217)) (node (lf 66526963769431) (lf 7305793449980110340134) (lf 66526963769431) (lf 66526963769431)) (lf 3391789) (lf 1117019159478976536))) (node (node (node (lf 4630683653) (lf 5771952180) (lf 4630683653) (lf 4630683653)) (node (lf 3557187603) (lf 828759097586614280) (lf 3557187603) (lf 3557187603)) (lf 108203214782563847118798918) (lf 3482023)) (node (node (lf 1220629) (lf 1035933474257174592) (lf 1220629) (lf 1220629)) (node (lf 106115691323553) (lf 8781397857995132813332) (lf 106115691323553) (lf 106115691323553)) (lf 811091) (lf 119856096297012)) (node (node (lf 53330676293657) (lf 9150621005030519259220) (lf 53330676293657) (lf 53330676293657)) (node (lf 1613965) (lf 891813892027105312) (lf 1613965) (lf 1613965)) (lf 3449251) (lf 94562832187416)) (node (node (lf 783720904639398026) (lf 1103512766159634536) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1777876) (lf 972878686393663536) (lf 1777876) (lf 1777876)) (lf 3473723) (lf 8043600165833586163756))) (node (node (node (lf 1122439) (lf 128649974693940) (lf 1122439) (lf 1122439)) (node (lf 105015777091763) (lf 7969849198544423469064) (lf 105015777091763) (lf 105015777091763)) (lf 66527500755017) (lf 3375485)) (node (node (lf 819742003734659206) (lf 1035933474257371200) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 15235326147) (lf 828750302432985110) (lf 15235326147) (lf 15235326147)) (lf 958565) (lf 1116992772475125814)) (node (node (lf 12013887651) (lf 9150639022727563657306) (lf 12013887651) (lf 12013887651)) (node (lf 14698569923) (lf 828755800930730020) (lf 14698569923) (lf 14698569923)) (lf 3211535) (lf 136347495333912)) (node (node (lf 103915460059301) (lf 6051207670890045292552) (lf 103915460059301) (lf 103915460059301)) (node (lf 1826911) (lf 999907981276201030) (lf 1826911) (lf 1826911)) (lf 3293511) (lf 94564443029548))) (node (node (node (lf 1400971) (lf 864791188845625398) (lf 1400971) (lf 1400971)) (node (lf 136352328261814) (lf 8781695088973470040072) (lf 136352328261814) (lf 136352328261814)) (lf 13355938164705535475786) (lf 9060286488)) (node (node (lf 12684894363) (lf 126450683002952) (lf 12684894363) (lf 12684894363)) (node (lf 1630279) (lf 7231916392896497319958) (lf 1630279) (lf 1630279)) (lf 2023655) (lf 126452897726536)) (node (node (lf 3691307043) (lf 1103500665089097736) (lf 3691307043) (lf 3691307043)) (node (lf 1098995421161226388) (lf 828755801064947750) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3424537) (lf 136347495497752)) (node (node (lf 7449485359) (lf 7969687068957837836296) (lf 7449485359) (lf 7449485359)) (node (lf 15504023779) (lf 8560262136579375169606) (lf 15504023779) (lf 15504023779)) (lf 3539285) (lf 981879283209945132)))) (node (node (node (node (lf 1335435) (lf 100062001020980) (lf 1335435) (lf 1335435)) (node (lf 4362477615) (lf 828753600028393480) (lf 4362477615) (lf 4362477615)) (lf 128108474179749) (lf 3506533)) (node (node (lf 3288473613) (lf 9150566945342316298294) (lf 3288473613) (lf 3288473613)) (node (lf 12819292335) (lf 8191029990041315360788) (lf 12819292335) (lf 12819292335)) (lf 1958119) (lf 1035922481624170540)) (node (node (lf 10805829787) (lf 1117009263874195540) (lf 10805829787) (lf 10805829787)) (node (lf 57730333745161) (lf 828753601236353050) (lf 57730333745161) (lf 57730333745161)) (lf 16577716415) (lf 1035953267681312868)) (node (node (lf 7046832137) (lf 1103509463463952426) (lf 7046832137) (lf 7046832137)) (node (lf 66526426882073) (lf 8191327237512327004198) (lf 66526426882073) (lf 66526426882073)) (lf 3309873) (lf 94562832252972))) (node (node (node (lf 11074084997) (lf 126450682888244) (lf 11074084997) (lf 11074084997)) (node (lf 12282388627) (lf 7969786148149640167432) (lf 12282388627) (lf 12282388627)) (lf 131407277777095) (lf 3506547)) (node (node (lf 14295408787) (lf 954868680561950784) (lf 14295408787) (lf 14295408787)) (node (lf 869299194305118384) (lf 7453277320681902964756) (lf 869299194305118384) (lf 869299194305118384)) (lf 2023669) (lf 126452897726516)) (node (node (lf 12953329823) (lf 136347495694422) (lf 12953329823) (lf 12953329823)) (node (lf 7449731147) (lf 7305793446681575456800) (lf 7449731147) (lf 7449731147)) (lf 3178761) (lf 1053936877918584856)) (node (node (lf 1053937981793255562) (lf 828739306377019400) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 16644776148) (lf 7969876242132420296752) (lf 16644776148) (lf 16644776148)) (lf 3408193) (lf 8633895976193365557292))) (node (node (node (lf 1122313) (lf 1035947767908483124) (lf 1122313) (lf 1122313)) (node (lf 101717107859607) (lf 8191237149027105013768) (lf 101717107859607) (lf 101717107859607)) (lf 8121032805) (lf 3473789)) (node (node (lf 18143619768329) (lf 9150611986836148224064) (lf 18143619768329) (lf 18143619768329)) (node (lf 1613893) (lf 6125057705276382412822) (lf 1613893) (lf 1613893)) (lf 2007269) (lf 1026926277217255488)) (node (node (lf 3557138469) (lf 1053968763756265568) (lf 3557138469) (lf 3557138469)) (node (lf 48933972254741) (lf 7305703376888051138596) (lf 48933972254741) (lf 48933972254741)) (lf 3326223) (lf 1116992771199516696)) (node (node (lf 97318390243469) (lf 828744803935240200) (lf 97318390243469) (lf 97318390243469)) (node (lf 12913148743045081579550) (lf 999917876880851032) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3457353) (lf 1116987273641525292))) (node (node (node (lf 1206973497100812292) (lf 8633941017687197483062) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 4228210715) (lf 828753600296828940) (lf 4228210715) (lf 4228210715)) (lf 130857656139978) (lf 119855827861528)) (node (node (lf 12684894349) (lf 1026940568519524424) (lf 12684894349) (lf 12684894349)) (node (lf 98530627489893313900199942) (lf 882806692101259286) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 13872496543863466164312) (lf 116557293027412)) (node (node (lf 88859811120685952352403462) (lf 1103489670912180246) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48934106488855) (lf 7969786164642314584102) (lf 48934106488855) (lf 48934106488855)) (lf 3277083) (lf 1117009263874179096)) (node (node (lf 4228243495) (lf 6493974564656153624584) (lf 4228243495) (lf 4228243495)) (lf 15772475619) (lf 3391835) (lf 9150566939844758159404))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 8486529189186280128556) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12819243183) (lf 8191075019440519381000) (lf 12819243183) (lf 12819243183)) (lf 1876069) (lf 3342687)) (node (node (lf 253969) (lf 1035927976699035702) (lf 253969) (lf 253969)) (node (lf 12953559213) (lf 828755799320117260) (lf 12953559213) (lf 12953559213)) (lf 7315742821) (lf 126453166161944)) (node (node (lf 103364428988556) (lf 126450683084872) (lf 103364428988556) (lf 103364428988556)) (node (lf 15436669062) (lf 7305766419586253045782) (lf 15436669062) (lf 15436669062)) (lf 136904835801273) (lf 125353654517846)) (node (node (lf 1035927981531652230) (lf 134702523777060) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 103367511432038939215151126) (lf 909828290939273254) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3277089) (lf 1026940568519524376))) (node (node (node (lf 7158066364012550996100) (lf 954868679756480564) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 106114751783085) (lf 7969741112153366380552) (lf 106114751783085) (lf 106114751783085)) (lf 1892455) (lf 3457383)) (node (node (lf 1812111379) (lf 9150611981338590085174) (lf 1812111379) (lf 1812111379)) (node (lf 175926223028272) (lf 6272640663966070390804) (lf 175926223028272) (lf 175926223028272)) (lf 16040927409) (lf 100064618266676)) (node (node (lf 12819095707) (lf 1035944469373648980) (lf 12819095707) (lf 12819095707)) (node (lf 12175256455500754599946) (lf 828753601639006240) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 15973728446) (lf 1053968765970890854)) (node (node (lf 7181017131) (lf 1103490773510832196) (lf 7181017131) (lf 7181017131)) (node (lf 48933972287513) (lf 7453277332776530870314) (lf 48933972287513) (lf 48933972287513)) (lf 3506485) (lf 1026915279751774252))) (node (node (node (lf 13221666949) (lf 116554675683380) (lf 13221666949) (lf 13221666949)) (node (lf 1499191) (lf 909828288926007304) (lf 1499191) (lf 1499191)) (lf 9076843046387410583718) (lf 3424633)) (node (node (lf 84023517438318590189256710) (lf 981890277923536960) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4765294659) (lf 7969885233938512265236) (lf 4765294659) (lf 4765294659)) (lf 2023635) (lf 136348770959412)) (node (node (lf 11208532131) (lf 1035947767908532314) (lf 11208532131) (lf 11208532131)) (node (lf 5839167571) (lf 8560262115688654241824) (lf 5839167571) (lf 5839167571)) (lf 3178765) (lf 116553870114840)) (node (node (lf 26941055082509) (lf 828743704423596040) (lf 26941055082509) (lf 26941055082509)) (node (lf 122610245001371) (lf 972881985465417790) (lf 122610245001371) (lf 122610245001371)) (lf 3195205) (lf 864785692898099244))) (node (node (node (lf 1138699) (lf 128649974775860) (lf 1138699) (lf 1138699)) (node (lf 9076653869361651925142) (lf 8191246156226359771144) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 16712016103) (lf 9060401163)) (node (node (lf 48930482233353) (lf 981901273039798344) (lf 48930482233353) (lf 48930482233353)) (node (lf 14295802051) (lf 828753600967917590) (lf 14295802051) (lf 14295802051)) (lf 8121147447) (lf 116557561364552)) (node (node (lf 94569074278532) (lf 9150639029324633423974) (lf 94569074278532) (lf 94569074278532)) (node (lf 119311307530437) (lf 1044936279626416164) (lf 119311307530437) (lf 119311307530437)) (lf 3326229) (lf 1116998268757737496)) (node (node (lf 846773498580123788) (lf 8191029983444245594120) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 12986944728738600517664) (lf 8560262132181328658494) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3260747) (lf 8486457131592242069548)))) (node (node (node (node (lf 1335429) (lf 9150620983040286703660) (lf 1335429) (lf 1335429)) (node (lf 16040452267) (lf 6493992579054663139336) (lf 16040452267) (lf 16040452267)) (lf 107598678076773038304280644) (lf 3490145)) (node (node (lf 1433739) (lf 8412670160794827784246) (lf 1433739) (lf 1433739)) (node (lf 4362592311) (lf 1044936278015803404) (lf 4362592311) (lf 4362592311)) (lf 61030076833871) (lf 864785695515344940)) (node (node (lf 2214846487) (lf 1053967664244621384) (lf 2214846487) (lf 2214846487)) (node (lf 40136939708425) (lf 7969885235038023893014) (lf 40136939708425) (lf 40136939708425)) (lf 9187586568371679461560) (lf 1026940571136852058)) (node (node (lf 7046750245) (lf 1103509463061299236) (lf 7046750245) (lf 7046750245)) (node (lf 66526426882133) (lf 1071957877524906022) (lf 66526426882133) (lf 66526426882133)) (lf 3457321) (lf 1053967664244621336))) (node (node (node (lf 1409392645) (lf 1026926274868150324) (lf 1409392645) (lf 1409392645)) (node (lf 105564995961004) (lf 828755799051681800) (lf 105564995961004) (lf 105564995961004)) (lf 57731273252903) (lf 3457387)) (node (node (lf 10403111059) (lf 105558888218688) (lf 10403111059) (lf 10403111059)) (node (lf 106115691421873) (lf 7305658332095684329492) (lf 106115691421873) (lf 106115691421873)) (lf 974947) (lf 116557292929076)) (node (node (lf 14966841503) (lf 8634103163766457532500) (lf 14966841503) (lf 14966841503)) (node (lf 1053962173196812426) (lf 8560036935707285307424) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 3260675) (lf 94561490010136)) (node (node (lf 96218878664867) (lf 1103509465343000646) (lf 96218878664867) (lf 96218878664867)) (node (lf 66526963769369) (lf 882806693846089776) (lf 66526963769369) (lf 66526963769369)) (lf 3522871) (lf 819749695013699628))) (node (node (node (lf 188423) (lf 1117009263874179124) (lf 188423) (lf 188423)) (node (lf 11437512784544503578662) (lf 1071957875511640072) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 66527500755045) (lf 3539321)) (node (node (lf 86871553228934) (lf 8486484164185122619456) (lf 86871553228934) (lf 86871553228934)) (node (lf 6644359235) (lf 8781695095570539806740) (lf 6644359235) (lf 6644359235)) (lf 1728691) (lf 1035927978913873974)) (node (node (lf 11476983971) (lf 9150612001129799385178) (lf 11476983971) (lf 11476983971)) (node (lf 14698586323) (lf 7969741127546529169444) (lf 14698586323) (lf 14698586323)) (lf 3293453) (lf 125351036878872)) (node (node (lf 11068532859376786243596) (lf 8559955857719852957704) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 6510321755) (lf 1044942878038360132) (lf 6510321755) (lf 6510321755)) (lf 3162439) (lf 954857684640268332))) (node (node (node (lf 614411) (lf 1053968763756265524) (lf 614411) (lf 614411)) (node (lf 136902151184567) (lf 8191327221019652587528) (lf 136902151184567) (lf 136902151184567)) (lf 61030211084363) (lf 9328558104)) (node (node (lf 14698143899) (lf 1117009263874179144) (lf 14698143899) (lf 14698143899)) (node (lf 14295801989) (lf 7969741119849947774998) (lf 14295801989) (lf 14295801989)) (lf 2040055) (lf 9060483144)) (node (node (lf 125355869642884) (lf 1103489669972656136) (lf 125355869642884) (lf 125355869642884)) (node (lf 1098997070630109380) (lf 8560181053094384680996) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3277079) (lf 125351037042712)) (node (node (lf 3288719403) (lf 6125012661583527231496) (lf 3288719403) (lf 3288719403)) (node (lf 6913040483) (lf 8781623064364780814404) (lf 6913040483) (lf 6913040483)) (lf 3391829) (lf 94564443144236)))) (node (node (node (node (lf 1335431) (lf 954863182198259764) (lf 1335431) (lf 1335431)) (node (lf 1450033) (lf 8560027915313891016712) (lf 1450033) (lf 1450033)) (lf 107598678076773038304034852) (lf 3391845)) (node (node (lf 95668115947654) (lf 1116992771199778870) (lf 95668115947654) (lf 95668115947654)) (node (lf 12953575607) (lf 8560262104693537964044) (lf 12953575607) (lf 12953575607)) (lf 16040943847) (lf 94567060471852)) (node (node (lf 4228112407) (lf 1117021358502264904) (lf 4228112407) (lf 4228112407)) (node (lf 57730333745221) (lf 8191327228716233981974) (lf 57730333745221) (lf 57730333745221)) (lf 2007229) (lf 128651921014880)) (node (node (lf 3288637449) (lf 1103500667102363686) (lf 3288637449) (lf 3288637449)) (node (lf 53332287348761) (lf 7969876236634862157862) (lf 53332287348761) (lf 53332287348761)) (lf 3440941) (lf 1117021358502264856))) (node (node (node (lf 4630814725) (lf 119852807815220) (lf 4630814725) (lf 4630814725)) (node (lf 450611) (lf 7010555456314998652936) (lf 450611) (lf 450611)) (lf 108203214782563847118798886) (lf 3359091)) (node (node (lf 46732801155093) (lf 1053947873035092032) (lf 46732801155093) (lf 46732801155093)) (node (lf 106115557171377) (lf 6494019607249497178132) (lf 106115557171377) (lf 106115557171377)) (lf 811059) (lf 9060483124)) (node (node (lf 53330676293649) (lf 9150639019429028773972) (lf 53330676293649) (lf 53330676293649)) (node (lf 13557596300) (lf 972878685319921696) (lf 13557596300) (lf 13557596300)) (lf 3514795) (lf 981879282806915096)) (node (node (lf 8633859947400709554314) (lf 5534653800828964536328) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16644776148) (lf 1044936280431722544) (lf 16644776148) (lf 16644776148)) (lf 3522875) (lf 819749696624312364))) (node (node (node (lf 1237127) (lf 136347495612468) (lf 1237127) (lf 1237127)) (node (lf 101717107957927) (lf 8560145008904202862600) (lf 101717107957927) (lf 101717107957927)) (lf 8121032807) (lf 3391869)) (node (node (lf 18143619768341) (lf 1053947873035288640) (lf 18143619768341) (lf 18143619768341)) (node (lf 13624729795) (lf 7969714098252183502870) (lf 13624729795) (lf 13624729795)) (lf 958549) (lf 105562176553024)) (node (node (lf 15235113123) (lf 1035953265466703968) (lf 15235113123) (lf 15235113123)) (node (lf 14698569875) (lf 828759099465662500) (lf 14698569875) (lf 14698569875)) (lf 3244303) (lf 100060390408216)) (node (node (lf 95119232770189) (lf 6124994647185017716744) (lf 95119232770189) (lf 95119232770189)) (node (lf 53332690034775) (lf 1044943977549987910) (lf 53332690034775) (lf 53332690034775)) (lf 3342663) (lf 1026915279751938092))) (node (node (node (lf 1663115) (lf 7822284278442500816950) (lf 1663115) (lf 1663115)) (node (lf 16644513974) (lf 6124985642184786214924) (lf 16644513974) (lf 16644513974)) (lf 13355938164705535475754) (lf 9328721944)) (node (node (lf 12684845205) (lf 128649974693960) (lf 12684845205) (lf 12684845205)) (node (lf 47833655337027) (lf 7305703369191469744150) (lf 47833655337027) (lf 47833655337027)) (lf 2023607) (lf 128651921014856)) (node (node (lf 3691372583) (lf 1103509461182251016) (lf 3691372583) (lf 3691372583)) (node (lf 1098997070629994644) (lf 7010528451209908797478) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3162395) (lf 116554004594712)) (node (node (lf 3154468903) (lf 8559982879317617229832) (lf 3154468903) (lf 3154468903)) (node (lf 15772459235) (lf 8560262138778398425162) (lf 15772459235) (lf 15772459235)) (lf 3359063) (lf 8412697176895033917484)))) (node (node (node (node (lf 1597579) (lf 1026920777309929524) (lf 1597579) (lf 1597579)) (node (lf 4362477613) (lf 7010510420318724866056) (lf 4362477613) (lf 4362477613)) (lf 1099005867797004484) (lf 3539301)) (node (node (lf 2214731785) (lf 1026920777310273590) (lf 2214731785) (lf 2214731785)) (node (lf 12819292319) (lf 8559964871516177481748) (lf 12819292319) (lf 12819292319)) (lf 1958063) (lf 1053936879865249836)) (node (node (lf 10805829783) (lf 8412697198885266473044) (lf 10805829783) (lf 10805829783)) (node (lf 12101532535098123534404) (lf 7010510430214329516058) (lf 12101532535098123534404) (lf 12101532535098123534404)) (lf 16040845503) (lf 1035953267949748324)) (node (node (lf 1333122667527847972) (lf 134703463465030) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 53332287332425) (lf 8560262118987189125158) (lf 53332287332425) (lf 53332287332425)) (lf 3375413) (lf 954857684640104492))) (node (node (node (lf 13221568645) (lf 128649974579252) (lf 13221568645) (lf 13221568645)) (node (lf 1387172460461703204) (lf 8191147077034557440008) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 131407277777063) (lf 3539315)) (node (node (lf 14295408773) (lf 8412670166292385923136) (lf 14295408773) (lf 14295408773)) (node (lf 869299194305118368) (lf 8560081965106489327636) (lf 869299194305118368) (lf 869299194305118368)) (lf 2007267) (lf 126453166161972)) (node (node (lf 12886220958) (lf 1053967664244621398) (lf 12886220958) (lf 12886220958)) (node (lf 6375989319) (lf 8560172043696106668064) (lf 6375989319) (lf 6375989319)) (lf 3211529) (lf 1116987273641295896)) (node (node (lf 1417261) (lf 7305541231908302716936) (lf 1417261) (lf 1417261)) (node (lf 1794139) (lf 7969885249331675054128) (lf 1794139) (lf 1794139)) (lf 3440961) (lf 9150404810258172526636))) (node (node (node (lf 4899151881) (lf 1053962166686400564) (lf 4899151881) (lf 4899151881)) (node (lf 105015642841255) (lf 8560172030501967134728) (lf 105015642841255) (lf 105015642841255)) (lf 7047258185) (lf 3506557)) (node (node (lf 48930482233367) (lf 8634112159970596012096) (lf 48930482233367) (lf 48930482233367)) (node (lf 55531042054213) (lf 6493992586751244533782) (lf 55531042054213) (lf 55531042054213)) (lf 2007253) (lf 1035933476472012864)) (node (node (lf 6778363941) (lf 1117019159478976608) (lf 6778363941) (lf 6778363941)) (node (lf 102762974726248130400632900) (lf 7969786163542802956324) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3178773) (lf 105557948629016)) (node (node (lf 103915728511117) (lf 7231799291609604079624) (lf 103915728511117) (lf 103915728511117)) (node (lf 14967070879) (lf 1044953873154637912) (lf 14967070879) (lf 14967070879)) (lf 3490121) (lf 954857684774584364))) (node (node (node (lf 1206988890464952330) (lf 9150449851752004452406) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 172627486720042) (lf 7010510422517748121612) (lf 172627486720042) (lf 172627486720042)) (lf 130857656139946) (lf 9060483096)) (node (node (lf 12684796045) (lf 1035947767908483144) (lf 12684796045) (lf 12684796045)) (node (lf 98531217785703672605851654) (lf 891813891356016662) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1693419988264583272) (lf 116557561462868)) (node (node (lf 127005875298467) (lf 1103490770423824406) (lf 127005875298467) (lf 127005875298467)) (node (lf 47834326425623) (lf 8560081975002093977638) (lf 47834326425623) (lf 47834326425623)) (lf 3326235) (lf 119852807929880)) (node (node (lf 7449468967) (lf 828750301493461000) (lf 7449468967) (lf 7449468967)) (lf 15504007363) (lf 3440987) (lf 1026915279752134700))))))
set_option maxRecDepth 524288 in
private def p20328 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1074179465385a20bca16ac28b03cd0b4e16a82d309a119062d5859e8b1319042c446518156033a324c53f0c83152403e463b81fe1462135c0fd0a31098e13184c904d5162e2c582fe800701bc001463589ce31ea319c05318e918c60878cb88c5f043c6524415808a059a030c04d00c1104e26a84128653135420a41ad80da06b2076c06b01d90bfe02982fe80f701a403d430180de0ca217ec05305f905f6029830080a301440be40c7809e031a064c04f0191031602780c4864f01bc193407d80d201f203fc06900fd090e26c824284831364120424589b209121b1c4d706c50d9626b836486c3135c1b0423f89b208fa27fc4d309fd140e269850286bf135c1af441789aa105a207c4d5081d104626a84108c4b192431d46198c9218922fcc6490bf1176e32485da8aeb19242ba46118c9218622f0c6590cad165632c85948a5b190429645638c82158a2a9c6510aa5171632885e08b8717142e145b78b8a16da2d4c5c50b51166e2e2859a8b2317142c8460f8c22183a300c6110c0117ee30885fa8be718442f945df8c22177a314c6350c5d189e31a86268bbb18d42ee461b8c6a186a297c6630a5d188633186288c0f198c31045b98b72181a2e6c5b90b99181630286328b0f18c42c345298ca614a22e3c6530b8d145633085148cb7197c28a46578cae145231fc65d0a2918f632d8514897718fc25d46378c7a12ea297c6370975001e29780068a5b14b400345298a52001a63fc4d918fd30ce03a8c32986b01d461a450f89b6143a615c0751855108626e8420830301640c0418980b206220c2c0590309060e02c8182830f01640c341bd80ea06f20dac075036906de03a81b6837301d40dc4c0d80ea30320ddc0750375142626d850886e3137c1b840d580ae0352067c057019d109626e842488471374211437789be0dda1b9c4df06e50dbe26f836e86eb137c1ba450b89b6142a183c05b060d30f62788c3c99870b5c6104cc18806009a65fc5a50b3318d42cc4cbd850e078a184c05b061132ee24c85268bd716e42f545778ca215da65cc0a501ae0312607c075181d32de08f813e8ab301c404b408b8ab2022a637c09b18dd32ae03a8203195532d604b801b019d1596318856499670a9409c4cb180e6025a657c5310a79178e32985e298c7022c63180c6865f01dc197455b8116156c656c6050c66124a655c1bd002e01d404b4ca9842a025a2aec55d0115329e1b683bc994b013406e80c68aa7154c04546398cb218e425d4ca3845a0b0214ac295027132862b6857a8a57001c045852b0a51173e03a85ce993f02ac64e40d180ae034264ec057025a033a2e4c6410b91175e2dc85d698d731ac0454c9b8292059a2aac5550115326611681e6878b0f3c1a583d70789325e04281e8992b087c15645b38cb216ca649c56d0b09324628383ba8607016c1688302991f07741174c8d8c8e16fa645c4ff1913145432286590cad321e2d2858f8c6a163a642c0570156034229bc5370be517f632c85fc9907123425646478c92191a640c55b011517be32c85ee8b63136411982408a770a9c29d85b098ff08cc11f4c7d889e302a63dc4d304660a042d886630c8613fa63cc00b00c5019602a806498ef04bc04b4c75828a10cc0be45418c821502069c05701a5032e027808b18c6032a639c6630b6131c626c823f18a613fa01dc03b00c515263298548982312ec28a8c110c6d31be0868c6d811601f4635c5530ca2151a2abc557011531a604582ff0aae174632085d08b17162c30285d498cf00f40314c6598c6022a2cec59d011515b6320856c98c715b432085568b3b15642b780c48a6714cc2ce45698ca215a2630c08b18c214f22f3c05904b206022bec6310af900e601c80628af3194c2bc45cf829206f2298c6510b9d14ae3298554800703b42bc857d0a5614c42aa85e70116000c19345618ca615820b7c07502dd18ae32c862a82df08340dc416982d2003c0b740f380e602bc0794c618ca2154a62fc011004a059a01fc03f00c5195632a851498bb01cc07945af893a148a29cc5390b5d312e62585b098b705440a984d08a6f14dc3264c598512315e26f851898ab138c22a84fc987f30fc2d84c538c8a168632c85a08a6b191c29a85bf054d143627984db04de143261ec4db187916ee0a680268a7714ec2dd4c51826a0aa2627c5bb0b57198c2d54c4d826a1ce22d1c5a3055214d42df4c4b8cc6167a624c2411847145461185a28a03134c2804c4789b61462622c0c304a1310e1188179049d18ee31d84ba988313bc2914c3f8cc6190a61ec4670a1117de33185f6987719242d14c398456025a61bc4bf182530d610681b49867082c0db4c3187ca30be32386490c19107e26e841e985b135c1c6834706bd30ae0a481d5036930a609683e0984f0a1c28c456f8c6215ba612c5150c32308e324865a829b052c0a684d09843016c1814c1f8a0e0ef260ec12307c1143e278850e8a23136c288430580b60b44182406380aa018a60dc515054e195c32c85bc9833130460bc28b0a3130562608c1385121462608c6630ca9303e10781b8981b053c0da4c0b89a613fc2088c098c8a185e32c8616980f134c272839d0a01301626984610756140a601c4d309ce14021a9c35106a6009a600c237051e09fa5ffc3cf07ae0d2c1e144fd89a613f25fec2fb063d) (ReplayFast.packedGroup 6 0x90c311469780b2002400b819d03361a5c5a4468f9ba612b424e84db00b2015c02a8a370dbe1b2c34789d701861ba251bc05900aa002400b8a411456062c34b8a168dbf016402a8009002e1164367868f143606645058697984e059a347c05700aa064c51f89db0a3e092c51b46898ce219d46e984ad093a1a140bc8de30cf50aae26d80930012005c155868f0d2e1464336828b045e059c33581b5095a087c0ae8b530932069c34446dd9bbe1a0a34bc1350dde017c04980550012005c28c86b7051608bc0b38697043e0574507468f8dae19cc02f809300b2015400480170a321aa4145822f02ce1a3c0ae8a0b142e064c50742ab812204fc277805b00b2015459282ab0dae19cc02f8a0313f62824217845f0dbe377c36e4b25964a19fa155c3e90c26170c1554b2580b6016402a86ef00be280c4fd8a09085e117c38a8ddf0e210aae02c8055164a28245978b3303220aaa592c05900aa2c944fd8193055627f2592c19d164a0aae15584a91bdb0a346204b3380b201545998a08964b06540ce8b249bb713bc28584db08ce11a425284ab0a32375c1448ddb0122015409f8deb1be237bc3818ded0db537c602a86f51bce10cc6f28a4e9bdf37ac02a82fb0dbe1c546f6c13500be27fa6f5c05b00ae015457f8a4501ba2cd26edc6850cea19ec6f382fb1bb537a6342867505f619ea6f3c05900aa28745bc8197169537960c8818d16ad378e02d805908b20bec5cd4de180b6016424e84489bbf016c02c8ddd87ea111a6edc05b00aa29140c68b629bb3016c02a8a45176306445d84dd78012005c0b64dd588d205b26e9c4a90956310427782b10a1533c628b8cf0989f313c15441598996133c0ac4dd1824a033a1b9c0110032007c012835306e512161fe848496672ccc0c88b2e9b9f029c0764dcd89ee148a248c301092218142f4405183ee0142331c1150152035c3314dcb826a372664685029b8f18842cf4dc581d60a0265ac0571969370e02c8183003a025a697c6450c2e103a2fac49d09ea14822f8c4e309f90d8e16f85f106c612d425c83291b1e09022f8c5f10bea186c2d48d2e9b830b7c6dfc3f1081d36f627b82970a4936ee19683369b730a2c04281e697a32f44527830f17b1308e26c8c229b6f28745c1830f170936d65ba8b8708e62e3a6d9c1791719090e2d082429b6318f461d823e8b5f13d42d74a87838e2a1a6d7c15f082d14ae165852a9b5b00740c04dab9a860f9a6d3cc591b4d18de31b8da98be60d7a6d3c2891b4b01c400d800b00e603040834da382ca31fa6d0c3e11975367e246828d0a45367632285a10b61366e1208d998b52193c2804d97891a148a6cac071001601d400e816d03d1364e038807503cd36462088d8f8c3616926c6c2310481362e19e855a85730ae428c4c23984631fa6c4c4dd0a31361e3228d858b4231fa6c1c3f1082136061d1834906c135e603b80731af131162768c449aff09046bec5a90be935ee0388073020935e61a783cc9aef002c00e81669aeb023400d80d499330a1c64c4cf199e207a22dac6290b6935ce31f861b081d35c6005801d02d9341e683847684a3094429c84fe993301c403a8c989adf01dc03a8cde9adb139c6b64d6b8b5235aa6b6c2510a0214e629c864e9a5334a41af4d6b8c9e13fa6b4c20b029e060a6b0c2051ac1359e25784b50709359624481a70caa31cc13f4d6382aa055c2684d61828e060a6afc0a918c53576037833b0aa5356e0ce8b8c9ab3048404b4d57840607446aac1490369354e1f883289aa3134c6448c029a9f2c4c58a842d15d935361e083269a9701140604d4988e60c026a3c20705413516103822e9a87183c32d4c75806a31d26a0c0751a7f083404b4c63809e318a0d6c049004d050e0f78143038206b217fc34108560bfa632c125015e0352064c10f18ca032269ec3d307ca182c30685ef0c8e0d941b0830d096213f269dcc3b0b7d34e604281089a6f0fbc2084d358c0e1852699c34f06dd0b5e16b83089a6311a42844d2f848612dc1944d2d89b6305a695c509098a1082694c5f30cb5349e1e783e69a4b0d3c1b84d23865a0f32690c2ed0845347e1fb847c9a3b0cb41e44d1b8c160f9268cc3fb004d345e32685009a2b19142804d13817e0dd2688c3fb07f2009a687c34f0791343611480969a17127c04b4c8d991a0aa2684c38f19f9341e314863e9a0b0a341544c2b841a30aa681c3f70841340664484fc99ff1264291428584660a1267ecc890a0133ee1f8847899f300340b34cf7808a05b267ac123012d33ce017804f013601ec31885690a8d2be657c831515ed33c626e816c99df0ff423e4caf805a0c3c17f8caf00c12eee5de8bbf06322eea5dec30f06262ef2676c11704960312675c12b019d33062028cc099b700a466d4ce999c608ba673c03902010b6e16d82d909a13396145822e99c70adc28c4ce187ee107a66fc499090133761e7863c99b7151c03e4cd9825e0a8266bc20718ed33560978ca899a70b1c17e4cd1851607a2667c12b00ae32a2666c0cf00463082665c13b00fa15242c14cc987ee120a663c5630a9533162b080ba997308cc13f4ca5801a018a650c5bd054d07860f085189927091c1394c7b87c60dec09d8c93018d31d61ae80ba8cc7031c65080ec8cc304bc1f0465f802e059a32ec24705411966017807a8caf)) (q (ReplayFast.packedGroup 6 0x17666f182cf0122016c1268bf31bf20dba167c03701c21c6412482cf0dfa0e941d980e10e32016c02a8a65063e2fd46f084550e290c7e02c801715690b3e01b80e10e320b74176871108b6093418f85d90bba168432584fd0d6e12cc120424d806e038438c83990e050926124805b00aa272401b824c859b12ac0c88aba849300dc02c8249062a0b345598de10e2a10cc5568ace859b25e4124424d80be19fa124c05501c234e435140cb886607fc2ab85d102fa001416782cd0196093412484fd0d5f14bc321453786fa19ea20cc53709f9032616e83ed08320ff43888717090e103a01bc0550192038470380370d470eec4e5403781c2032402d8055006e25c42248a448aeb29d41868a60806f00dc0708b2509be112201bc0c9006e0154004801712da284428c828b02cd0ade1f88487082103a6345850118aa140c2708685089a116c36e40378192038401b8dfb07d21834323857501d2301434540378192038402c8055006e0adc254847106220c340c7805900aa289c6538a20856f016402a84ad056e28740c78a4c856f038415b83bd09be1aba15bc055056e14644bb831112e90ade15b809319c911c637a8a2a806f032407084a50d46329c1de84df0a3203dc07f828904f6016402a804b143a374c5278a4313e226f41a0803708e11a8e064844d01c22c9426f85190e3a0b74176828b0d460eac52ec5030646177e2ef864c8e3b024402a836f069e0f84537830b14b91abe28c82b704f511c60358c6e88931464144827a8193378c064844d0892005c23883130e3a34f428186450c9a168430783e5079e2a9c0ad8ab1048a1acc69986ae954f01644cb471d88e20c4c18780c90892038402c8017154e1ca438e8aaf156b265c558c41d19ed2abe2528bee954f016400b846319ee265e4cb818d032e12ac5be4997969e06442558b5e8e3b038418980590866265c28c868b147e2bba238c0e11bf6032402d8059173211be2558191177d03266f0844900b60324237831d063611c438e89ad0dee2d0238ec0e100b6329c4d386f7167911c618d80e100b6015c38e8ca716120374238471d863a016c02c8195173111c634584550d0911be0708dfb00b603841dd8bf4819303841878315062603241dd8bec81930c4c18a844901c2329c4d980c90dee2d1a064c31301c211246538315066a2a5c04c833117ee0ce40378059173e2fe402b830f08de012c06e868505f610cc0648bfb0a3e2f9a237cb19194e2c2a224c0e100b22a9c224830f062a0c4c5598ac506622b2c19c82cb1bc22abc56781ff08661244394846f08e234f428187010c8a0bb430b840f0e392abe02c8ab3155b12a40c88abe955316841224449954e016c02c8aaf032a2b22222c449098a1112553c97900b612ac55d805903222aba4bcc30f12f21a7a53bc091027d25e600c800909be137417989788d3f129434f8059155a12ac0c88ab88d3f12ac19883350a321a7c1458ab68d3f01645548a770516016455a8ab10126005c0da8481154e070c239869e956f2adc0c88ac0956f2adc0c88abc956f10cc0ff83410126005c165849108da11cc0db8191156d381e0708dfa97af06445da4bcf979e0c6c1878bd6979f2f3418a8bce9c0b06445d746578032002432b4de79bca379a6ecc05b00b22e140ca8dd909562f5a701c41d1bad3806034802900fa152c2a3856d0aa605dc0624dff865a11f26fec1df045d032612581fd019137ee1d583930e1937e61a783e09bef03841d94de189ea37826fac2cb064d357e08a8d5e94ab024400a8c5c8e43016402a8a27009629cc12181ff0ab51b3e02c8055144e015c4f284f70a3613d428e82430d9e2952351c6a30d8a05943904df38c8a37c62d0823e9bdf058463f4d9d9b3a140a6f1c0e10775376e048813f1535331e03e8cc70175375602a805713ba045408789f101ea27fa6e9c1ff03e2293c2538a349b5f13bc2854d31891636ba54dc05700aa2a6a367c24b0d9d32be279826f0a152d361a3835e96670b1c6574b2b80b6016402a8a23169a065c5bd4b218316063451e4ae19b1e08fa121c05b00aa29cc2198a6481c3090c0708d3909de2b84284805900aa289c004801709562cca570cae1031a06442848009002e12ac234816d16bd2b866988dd481c313bc1218d31165e024409f824300aa002400b816d01c234e4570818d031e062c53884ab14792b8602b805515c2285406e8b2081c3002400b816d15de03846e983970d6e05843884aef80b2015c02a8a2715de03745954dd58cda0164004801702da1a0c0b08b4e81c3016402b805501c1374e004801702da016402b80550cf61ac4382816101c3282c0708adc9a7334e46e98703075a1ba26e9c39707361bba69cc67f0cea0e4c33d4b33947a062c6ea8a14965f136c6094aa18b8e0b82533c05b00ae015453789e706fa299a54dca9b1542271c02b805501ae2772550c057153601544ff4a9b954203740718a9a95432a8406c8ad4964b005400480c0947f024451bc289027d273602b805513ce281c06b89cc8def0244609813e8deb062c52046df851602140f54697851634e2347c5a104811a263778675026a1b5a155c703026a1b6a121cddb0712141c155826f09b6016402b86891ba612b42468499093a1a3c02f86cb0d561bd437b823102f213ac1f9869715e22dfc21b80d9032e) (q (ReplayFast.packedGroup 6 0xf6c5c280b9179e12ac5d8457583222e6a1edc3db017311bc37b80b887b702e4065857507b61bda2bac0cb0172016c2ba82b914ed15d626f8c1f0e21076e0ed844887b7016c23789af0636269a05cc0cb00b602e41ed8b3100b60164594819509562d0a1edc0b90196016402d819116510aae27283850bf6345a05cc0cb002a024c02d805900ae005c05c810f021a04440898aed15a22c1c58882ab14aa0f1c586851f051603e458a81b509022bcc1ed84731bc2353c39242ab8172043c02b805b12fe146205cc0cb002a02e415585748ba315b4052863102ea14b22bac0b502110aae02d83350a32137c26d89a7063207861d989ac8173032c00a80e3013e00ac049809100b6016402b804b03c20aac05c84ab07b62bb45408b7b059a04e42a582a3054a15b45c8865d0c610f6e255805b00ae37640c8818d0aea2a2c57b83db1bae06fc1438469192633ca05cc0cb00b6016405c831b0ba22e6a05cc1e10556032c00a80e3013e00ac02d805900ae012c2ef8aed15022e6c05282cd198e04ec2a583d30ac615b405c862f0c62066c118823f1afa30b22efc0cb0ba3016c6ec8191031a06541ed8bc103b62dba1edc51700b611241ed8b5c83c3032c28b80931bb207842ba8ce31bf915d635b805b0ae90aae0658015013e00ac2c1854900b6145c155807b037e37641ed84490d6e15d6595818d16b91126004865e87b7024c67442ab80b601645408191032a2a2c2558a928197015402d805713c2005406582ab1406043c05280d7018e15ac2a4805500b6015c4f08a03014a016451180b50126012c00b8697063e26fc19a833314b2298c01a82c9064206d4518432180da0514294431f805e0b3604d807c8557016c02a89710ded09262b1857a83c3002400b81e102cd07fe017809b198d032e065801482fb132c1ba413389fa177c19040cb80b6015469c8a65077603841ea83b500ae27844b880b50dee280c06b867f07ae19f41a783c9006f0cc41ba40158126016c02c805700aa012c00b803701960924166831f002a04cc52c89e11446272408c86f7140605f428c80ff051626fc07b8069013600c403e81b513e6151c51880a90aee07dc07683db18dd05f602a805b0dee280c60982ab0cf504ce02d805900ae015464881331442277c52f8381085e064c51c84a9088a1c22099cc91067e005402c805700aa012c163830d139e27a41c086f7023228245158133095229040f8851901fe270c07b8069006231bc4fb413380b6016402a84450aea012c0ff84330e2a1a14334817d0ba204cc2ab431f859a092401b805b00b2015c02a804b12da271c5228a1d13ba290c19f80c902320e0416384a509562f4451a843302fa175c18f806903e202742ae431f8c7626f200ac055002a002426f80c112d10b36065805b00b2112438b831b059a2e146488b9a859b1c5c18d84490196016c166831f192226bc37b8b42863f112402d899f0dee2cd2166c7170636112406580371bb2016c18f82cd15910c7e1ea805b00ae324418f8b1301ba19fc59283690a3219ec1eb867d01ee0f2a38cc1c700f51c5e02d824908922f340658059172a32440ca8bea8dbb192c281444980be00dc0658249061e0c5422486cf870219ea224c05715fa2c2c283805712fa1122351c46300be37a234fc05700aa044c08c89d28ccf0a2c6c443e3834e3002124c0cb006e0f541248331076a11bc1b383c9066a146452a8a3f02010c46189830b1485090e2728500819700dc188824301950dee27f8c530481090e02d80591a72090c5df81911731090e1218d39061e1b7434f837b0322016400b8ab5172d0dee02d8059002e2ad45dd42439a7201641218315178606445cf42439a72016c02c805700962efc5878b990e2e028408c81f106620cd45f88a911aba336a065c37b062200dc69c805b00b2015c02a8a3d14ca2794513833f02320e04065819314e1032e333805512e60164513805713ca016c53289750096113428c84a501f629cc1218a050e12028c61e80cb0e190dee02a8d3913950c4602d805506f60f8c4e489cb062212ac4e743e386f60f8c18a831309562b321f1c05b158e0c742558ac886f700dc351837b00b6016402b80170d9e12ac254844507c60c541898b9f16322fec1c084330e110f8e02d805907c60c745b6818d17310f8e02d805916de06345cd437b80b6015c02a80fb095612a438c8a6513c2280c1bd83e30e051c6602c805b088a015c02a871913ca289c12183810e111c6602a837906221c0c1f18a088e2f1c5c5f4831d17d51c5e18c831b17e91a8e02d851908de1a8c25586fd0e2326b418c89a68dfb0c3c18a831317d91bd66c784168dbb11bc4d446cf83b6105235bc21703222caa351c05b00aa25d44b8830b12dd1766277850888df006400484df09ba0bca18fc0150012137c06042cf9ace10d2126cd990b6109261b68b24806f378c01b40c9949a0c345214037859e00dc12480c9062611bc3518715063e3782064c03701c21c6402a80c91bc21c5422a824d14e103262ec82cf006e038438c805700aa11341268a6f13ca1c7435187150e060e0c36784fd089a016c02c86450c2e032424e844a8d470bec38145d9964a0922237c315061e01645f68b97095606445de42cf806e038438c805b00b2015416785d90dfa0e946fb8a6517322fa418d846f17e9) (ReplayFast.packedGroup 6 0x14b60a7820b037914a627785248a0b0e7c1d0838b11f112461cf838b0ed511be644850288db09cc4d04449872a33f2201c3a107461d521f5c33d09210ee61d78dca8707044c63d4009889e0022135c09b04d50d7e22b8db281d301c4074432387a23602190c4871b810c461038d5882a307ec319414582a2051217cc4871aa502be0578dd0809f013c31842f784163032166c20f012d07360b281cc8573051c0c04257852e37320f8c28d1b99076e229815f091634da0ecc205030d06de229815f0916068469b86170b1905ae010800d02d9051612b818480a3051402840e980aa32a2064c14902d502e61a783ca81431004013404b887a0c2200cc14f1865005e201832b08f900561c88397073a24aa004c4e307de34bc27f40078012001c05c8015061e032428c401580aa001c02b896b0a32002600380b9002a016402b8055009628fc00b82dd061e00d418689d713a600244f484ab094a276c4f580a303e20d04219801901f20ccc4e889e3021a362a00cc05500ae01644eb84ab13b607c44e980a30012012c4db833718de00644e8869f14aa0f1c4f34017947e015c02a80070172005404980590096005c05089d713a600244ef8335066226dc4f1802f06720b2c16685470b8a0c9c18083bf08da29544e88c6f03ee06f44ec40a1862a028402b831500b601640748af1031a064457181db15f103a602b80590956380c074818d032e2b92074c05900ae2b740c88ade8143015c02c80a08193015c237897c81432bac58584ab03222bd200cc05500ae01644eb804b0956276c0f885550a921c6403d89d5037e1122004c09300ae015400b806d00d227640ec89b6800f005400380d90031001e0048007002a028405c801901ae0eec02a84db0a0e1bdc17c830d1401006600380b905720eea004c0070712028400a82dd00121134283801901ae1a2c52e8019002a001c05080090a0e035c345844d071202e433d838309fa191430b8507089a11bc16e86a30d0634c43358c2704f5006600380a10012141c00a8019036e113416e838901920c8c2ee864b01d1032600a802b002a02e40508007001200640db85070712032461780e8856b0f441a4835e81930e24052867f077a0fa41ad80c907b506de283805900aa03644fd84ab13fa0ef4176818b036d002600380a10172005417b80090569006623786f680130364004831107750026237801900120bcc1908ddf0a0a0ee2190c05900aa0be4190842f0dee27ea190c701016e1af2188c46f01c20e04176870508be0be602a86f714110bde00383bb002a035c05c82b98d9e038215ac0b91bc237a2135c02f199507660ec81b4836f375c4fc417b8a6a140a0a0cd4307d5046608780a318c5036e26f80cb89b60eca003c015000e036405c86cf0196001c00a80d901c21a2a065c007002a036433f80b9000e0c4c00a80d9062a029402c804b0a06193430780db0dfa2e7c198833517ee2a5c19c82cb0132032c1f481191c01036e00380b9061e0c4c02c84ab01b62ef40c88b9681b702e40038313062a140c326860f002a036405a809100b2012c19a81411a4a0f8406d82f707020be45ce8a9501960fa20a0c0590cae265a06dc015000e036433d40c9998a15aa003c015000e02e406d8536800f02e4064800705f219ea003c0c900aa00540038665140a016451380b900960504538830d14b60cc419a8a6d13820b2c0654141821e01542558a3d01461294390400780aa25d405082b900aa02e400a80c902822704034802f026225d402c8a27014a024c025801702f629bc60e83bf0a3203d414589f5036a04546e78a330af615f40a2856d000e0bdc063417b802a00bc05280b907020f6c38186db0ad615242b0807d017602741e982ad07d605de30785c0828301544ba826a822f131c267826c8193015400a80d7140a01544ba86f68143005405a80a11536015c064897b0ded032602a80a1002a03644b680b50dee2a6a050c0a1022e05042b88605017201540648059143a016c2528dd317a20d042198492828302e402a805b022e02840648141094a2f441a084ab146a016450e8dd3002a290c01a896d009609ac4de8069013a14646ea8c6c8283015405080b9022e0c44524801500ae277405289ff021e031c1c08de2822f005402a8057014227740528059143a25b405c804b066a26f40178331148e0ce416580cb13fe05042b58177022a045c4f8414180d2016402a8a1d0126012c00b85e30a9214a41908301028228bc2368a11036e06fc0e8807b013a28d20bbc0a100aa012c00a8059143a015c4ee896d066a26f405c8331148e0ce416580cb13fe0294063837d0702292452580e1183a0ecc1a783cd022f03d428c40cb805e01a4052810f059a026c2a585470ada14b42a9817b0189028605c805b062a032c04c80a1179e0cd454740a18196028404c80b9061e12ac5d783351511032e05c830f00b6016408b8bcf01962e0a08bc1170956380c6f3411788de02e418a811706622f6a08bc0b9062a005402c8b8d03222edc0c68b6700ae2c14052802b009601bc19c82cb022e15ac6768bc9056a2cec318810f0ba205dc2ab42b5812605d615a8173982e08ba08bc057160a01645c68093009614a4190817502e62eac2ce81d1021e045c1178b3b056a2f221edc1190702031a065c4ab1c0902e602d80590196)))) (q (q (ReplayFast.packedGroup 6 0x108459d8049083d1dde04a822e837705240dd414b899a052c3bb4bc9824e31722fdc1a70bf52f1e0108cf8818f02940634a05845a07aa4f2ca0513ca038c56b4a0581ae03645024baf975e1eaa49dc26919d609922d1c5a3047d15ee26c857a9247100c69d8c7e8c3b187449d8922978703bc1e54a7789f208f426843eb88e60faa3b5c76b14ed2efe0ae819e977b16a45ddc15d18fd02ce05984d0976b2ed45b281c117512ebe0d3887296770fdc2418c9b084128d607c8518847b08ec11e47df946a2cea32ec4d30cb900563ef8014946b2ebc51a423d847a009a5dbc21303052ec607883cc975f065c0c58a1c975729345db819117192e7e1a98027017a0dc23b6cbc7176a0a9459b449189221db251acb791bca28d2023c04701812e6e059826c955308f4132497d92fa2de40ca8a3492fb064c0ce8a1c8ec31fb43e9839b0e6d0e364be838f12fa0ea43b04015802a2aa41c647df8fbe2e5e1d2838f0fa11f7e3ef83990f9d0e363ba838d0f090e463f587f307221cfa37ac6f5047d2e560d2832508f12d1e407816510e12cee5088b4b03222d5a59ac0c316012cc658885ae965709c4285461d86921872568c3f308ed1126269844891330f4444c4a5d89aa2b421ffca5d082102861ff80a096270b9c1ba43c589aa2c4a081c10307892c9636e841085f32b8417c43298c2230ec122823f016a12dc1948374963304d40618ad49613121c5844b158b2a16f24eac48b090e204232bc3a107a6135455985e113aa102c32b4b1382ca2aca588c49d0bea2c3e66b84ac961b17142a346dd8c361b724e8c4e713a12c2e24584870fd12c2627e8c091b052c1e09a8a0501b22b5a582c4f108ce142a57ec3b50bb12be61388dae820703ac0814af782ca087c0e5432985ba0ca257ac3d313e92bce1f8847695db05845764af187a60f3c48f4aef87a60f3c473484587a60f3c4224aed92d2363c6c14aeb82ca2b965708d8295bf0f3c4cb424198a234ec1204add82f210da568c1651b612b3e2288d36959b363c1944acb87aa34142944ac98e72030c3f848e585b60c2238ac4d50e291dde20f804902cd1db63bb88e5072e1da21d3c3a711e20e443b64ac7891a37b24cbc135132e14523c0c1351b550e9e1c683a70f011dde1c983ad0eed14461da8510864702dc6bf8322958b008401283589583139420c8c2c957f0f541f24abd816e0c8a55dc4e51a112ae61ea8524956f0f542fa4ab598621402559c5150b5208fc2598cfc9563115c23088ec955f004404182f10d452aa61d183a712152a9e11884e7049d25261e983d1129125f64be88bc8807087c153439f88062104434839f109d100e5538403075620ca553c839074a211a4bec3ab1159232e1e983d1119519d600386748a0b25f4282876b002b1df400a891c92fb2aa44be8aa6955b0f3c4914aa9923224ac1cc88e88d570f3c3554aa792160e3449e4a9797122f5c5244a95816e2b0a355c3c507ae1aaa549c3bb06dd2a465488745072e20d2548c3ad07261d22547ca8b0e9a0e744284a8b875e0e543a4446f89a611ba3b5c3af072a0eac3b54a81811a04fc6bd4a7794ee0e741d888f094ef1db41cc878094eb136462446a3865e0cda25cc34509721a8a539c15d047d29c6610844694df02d46cd46a38d460dd2536c14d02cd29860ae89688bf300244064385870a17e42ff4a5f9816191425b8df094bb12cc57046338c66140a52dc45b147129666c78d3694ab05943fc4205840a12b2200c4f908021342521c94f079e256a51ec4cb098e28f22cec4d30b3929061188d9a947f134c67e4a3d82fe112a51cc4d31a011c5e60484fc8b3b1c5c31e84b30b3928ce1fa8463083d2886661844493fb0fcc4e049c9890e27224fdc0b51a4927e610f8c1a93ef24940ed87e29117222c1e7888c93eb1f841e787e28a6b14d427f4979842e25e230ec34b12390c8616f83211b52187249dc347127527ce6128dbe8bab18142ea49f1816e0d824f0c45710dd16fe30885be93bf012417949dd89c61c5a4eac34912f5274611886391a29272e1e883d310b1272624487c8938f13cc137826493830bec22a83990a02192c3138434937f0fbc2718c7c937b08c4275852e8f4f121c24487a6936f109421082f11a31267e27c8268932f170c64a498788d213cc4bfc3b50a1125f61c783a511e125ee26b8d288e131c24601497982620ab24b9c45b064125c627785208e3b138c38e496b82ca25a6118823e8f17137461345f1889e17c2392c3f508c61082390c1611a6d1c7622784fe8e3313dc292471789b233f238ac3f1090e1c4661284108e1308c46f94705817a009a381c701120a0ec43c5470187560ebc3b746fd87ce30bc27e46f985de344a37bc287188d1b6e26984d510d91b5e14785c08d9f001c37c46bd800e1b5a224c4e508911ade2748c1082ef05dc15646ab8bfa346a142c0eb05091a8e05a82408d3f121c67d467f84f6261a32ec3f309c618e432e466b8a4a13dc410466982ae05242104665891a07c232fcdf30a05197632284fe8caf1914281463b88ca0fd4278844089230e8c248463395521912318cd3b055918be25e85188bf70a146258c7e8bbf0bec21a45dd88d210822e8c2df185917066468c028b3b30ec120457b89a6135c4274571800e1aaa2abc39f0742244229bc2df05f10d961b28d7d0489) (q (ReplayFast.packedGroup 6 0x1ace176836e849f05e412746b18f96069c46f44718d6211c450b46b18d6206440c68b608d632d440cb8b7e8d5325c466b8c408d4f25cc1d287168d1f0ff45ed468b892e33ba344cbc5085e2e02342c20f03791a0e2758179185d14ee600828f0a751a0660285248cfb308400880628cf705740af886c8cf319e440f815d0f7119e60b0815f0f3119d601e8a6c8ce736b404b467183222a0a336c31316b918c614481048af3358c0da4571805201822afca3f09ce13944404281846e0a02049c0930d022712105c5cd0aa1053e0a7820b0301147665280d08a1b084c0c3443b816e1a3a1ffc43b095e0ffa21dca5f09fd0e1e1eb8d2686ff13644e8434d82fe059a159c3fd0885092e1438ca2848317641c485e11b5616f4565411d823a32c2076c02b014e027c076857900c106e619c82cb05f9055e053810d01d903660dc81b502ae11f2049c0e301ba2a62048c3f708fd016e21d837f04a5015e24c84ac80ab31ec2de404f893211fa003c6e90496016c00380e10bb20f542528520800f1bbc003809100ae030c345805b009e0152048c3950a39015e02d8007048e015c13b8b0080b7001c1dd824b01c20f542928247165e024c04882a080ab001c37782430c9a183c62e86cd0cf900ce1468ab8800f024401983e107aa03843778007027e0eec027805700aa0e5c4f285710d9e0e5c1264007800e1b2c125805900ae0a5c13684c31825013e336804f0d1500ce00380331b7a1b2a019c0070d1200cc048813f048219d406c805b00aa0acc1c08a031bd6065413d850716850ace0198091027e090433a80d900ae015456a89d3032a09ec2838ada8483016c02c805715a60e0459440d98dde0e5c04880d90d4e36f4354813f026a016c02b82b281b31bbc1cb86b10496024402d805700aa0364120813f13ca0934371813505672b5c1c08b40849b1394126424180ae01546de85250da60acc27289e5049903660038529051a036435e850d0d95036611986ef0122015c02a82a3048204fc583404f846613641ca84e50486093432280b50b4217bc6928c7f0cf2056c1e9834715762d3431c840d05ba0fb421186828067001c377809100ae015407080d90d1619b4338839509ca090c6de86450c8604fc33985a10bee0e1c1268c7f069a00cc31883b706b602ec2af85650ad2150c0308a07009e279a318c05914ce06345ce40d984961bbc0488057072e03643598a67162e03745a2813f0566149206cc0e10dde024402c8055076e1b1406c86d31b7a1b8c09f870d026a02d43188a0703222cb206cc6c509be1bbc1cb84e501b2304c07086ef012209d4364813f0d0903660488dbd027e19ec06c46c58dde0e5c07086c50d4e090c6de864d0d52183c09a83e886ff0dfc29740d980ae273406c8aa301ba2a7206cc0d901c62b62386c6ef0122015c09f86e3139a04d455180d915b11ace02d805716062f741be8bd48cf702d4126424b89de1bbc1258c6d04961c34377851d872e1a2a125cc4b0a3a19ec12580e10e5213dc36986ef0122015c35947298a3a092c070870c8497147412584ef0e191ace345813f04ea2c62125c4ef0a3a13dc62584f50e5209cc36980930122016c02c80570d662bfc5c2824b05422902359c05900ae0e040bc8ae68d63016c02b8bd307022c0233dc4ef0dc51476625851d0ce61aa427d84e109ee1b2413a823114de376a28ec51d0dde1ac4359867d07ae19ea359c4f709c21bbc280864f0b8613ec625809100b2015409a813f055a09d44ff8191164d1ac627086ef0d62140432285b30a3a0f5426383cb01d61acc09a8a4b051e3152525c4f70ce11ace359800709ee1b2a359c4e10a02193c2e1828f05511ac628e83d50dde131c27b86a7180619142d986b107ae1acc14783cb046e3712520c05b00ae2bec1c08bc48d9b0f3c1f243878c9a183c09b83e8869b02941a683868a3b13ec625851d09ee09d43668ddb0cf51b3628e84f709c202d43588a410d99147627b851c8d0b04d459c451d89c21bbc27d8c4b0a02190c2d58275012204fc02d84f5153619b433986850ce2292c28d851d051e30bc5e5843317892a6e27084fb0a0219142d08275153602d42d880570d522c643534a4b89a6016c02c805700aa2c0c5ea8b8b14962ce41bf80dd0d0a19c421889d098f716cc62a4c6f84ee0afa374c0070dd131b61ca83af0cf531761eb80c30cf931561198280849f08dc1274c4b897a304a624c0d901ae282261ec2330a5d30ce2d08233097214ba522ca1d08662912617c237051e093a377c0070ddd05f60be8422985b358c0de4c0d81ae3032612c085066d2bce2438af2983f121c6df40e9825e03a232cc09b0cb11b6e26c86da981b043c063406b80d6357a318c6310b61089e1138096842b13bc29082150a512c3e2fa849d0b5e118c5874c0b991a13fa604c20919e9301614d8299012d2fee0388077066d2fe6039807707990bae1fc82eb083d1a0607180d713b50ec61d883ab075e19da1d8c68107621bc22bcc5790a7d111e27c84468cd319a40de4bf7823a31725f8c109020a02b46a54bef893611fa5f6c1a703952fae22b88f497d3069c5dd8dc708ed248e0ae892297cf07041534bdb892e11fa5ebcc7f038232e25aac28d08052a1e5d08a8716a91f1e3e183d30f8d2f46047822e979f080c104847e979b069c13f4b3b87ee) (ReplayFast.packedGroup 6 0x2c4059404385a606b2012c4031a7629ca007c065001e08b424a400f801e136c116827b033500461a18552801f010c25584a9097e12f40078427088213746108cc3004a00440b6898902a2074c19b41519322145c0f4898503f60ccc4c682c907d5003e255800f0952137426d822902a235840c1898f13220094184898b085617520a8c0430956003c2548229045a167464781d108e20c2417e89ab090a26d44cc899d135e091c163834102a210cc2c542fd89ba136c17e85d5922a1174486459d931e06544c14043895608b419a859d03a2010c4c7452b810a04120cdc4ab0336268a236c4db08d90bf617e842d085e26c217ec99b08562652021c4db033619fa007c52b001e010c4d589a7062a01944b74043801e00fc26d84df07660bf4021459d89ba145c26f81e908e2277a17ec4db09be14144d6831512e9010e4bb89af062626ca007c0650a56003c181896e801f003c18e822d05f9003e29584bf0a2e08a44d58653008612a4198800f009211f40de81e88a57136c116827b0a560c6c4d1452b845a019424ac4db04f625b2242c4db04e6268a238c025002233c217ec4db09be09ec1de89a08087010c32942b3892e0aca002c00505f9063e0c78b67171a0634526418f88e206540c78a1088e32d2c0cd8a1c882b105423889bb032626e2238c195033a29ea20aca8d0ce2270a1d8c97d17550a8603280668333048c09f406788e2066403382a108e206640338a0e833311c40cc819b031e286a150c193141506a65e78177893612b208ac13502ee0f9a070cd6f09321ba44b883d501c10306005801d022902a603a848709161a84347869c802706a40388073020202a400d800b0182004c0d586ba8027004c22d86ac84b7300c61f8c008153096c0d4807100e60a841d886ed015204021d8c3cf0de10a8612d81a90026006c005845b05220304054829383561c4c1e7870e852301c4039810084b7004c1d8825b035606a4009807100e6040417f80b505220934383429188b61a44245859c84b706a4038801b001601cc060810083570bb45fd41a9811a369c09f417380e201d4668411582ce1c92054cd790036002c06040138026007c610407780ee01d4242401382e6004c623819b033a02a42798da7011e002c03a801d00e61134285828b045e059c08a8b1b16a6096413e8b58831302340c0cd7907c102a60548da704e10456047800b003a08bc0b38066815311346d74067832a06740cd8b488027004c64c817303021cb40cd819d0311004e0c0872d02e60654026808f011a004c03b807100ce01d403986e504b619cc36a8d7505420a3c5bb8b1f14fe2e4c5748b91035606a404c8029022a02a419c852a84b71b940c0872d02e606740ca804d011e01dc038806700ea007412d8415045e1a940d38b73174e2e945428ba303060c5419c82cb01320a4c148842718d1096e0c0872d02e606740ca825b082b01c40058075003a33c460b425b811e01d411786a5034e2dcc12c8ba083131a942448bed0b2e30ec63f86c6830301d451f872308a61a3c3954173830206240b9825b089a023465784f30a1204fc038801b00160074039810105fe1054060836d08490bfe1458d7a84b71cac22c86fa82e70604005801d0e4a059c0c0817304b50b566c2858c82e7326426e808f02e5096e03880750e4a0b546bb41898312369c047808d054216ba0c4cda7031213bc2268b2a831309cc047808d054200740c486d50dca1cac147868883ef023c0468da70541060663c81f70bce060417f8a9b085610bc0478075003a01cc2268daf030628644f78a2d0c06096c28f89d70bc628a217fc08f001601d400e8073089a1c7c3958caf0dc2060c0b686bf02c231fc4f68a0d1416168413e8193194107de2f38181011e00740c4807700ea276c0fb8a250d9228b42158cdf0e4d07de0468077003601d4217871f0da21c2c06a845f0d0e030c4ec89e313d607dc19c82cb08e612542ea82fe8e1710bc38549db943e10bc385842f0da2023400d80d50d0e030c0c984a913b5287e00d808d011e00740c48a1f01aa275a50fc08f003a062403989ef00ea28642f18a290a3e180e13e8a1e8bc701cc4f7811500ee2894165833907020f041ee85e30c05284e03b807509051b2650c84731459179e2d7844d0d92179c6d7872d00ee01d45178a47093a11cc52745e7889a1274047801d0bce1112364c4f507fa1b220c0c44d1532060427a849d00ea28c403b8a6314d6110423983fd0e590606038800b00ea00742268181195e05b45098cd117a2066451d4181811e00740c08a2300162a0a54dc4530e452a66047800b003a060c5118a83831e05b45094a6f851236220bec2ed02f9299e2438aec94bf07a465581ea94971c5c60f4a418a261af622e86bc947f01d403b8cc883bb13740ee4a0789b6137c28249ff954214fa4f9c4e71ad625a24f3c86302be1e924f2c16102ba1ffa0eec1dd02d1274e25b823e87ff122c1ff49d18a920c7a4e6c4bf17dd271624389f28ca7137426f865292e71d540b287908f070ea43c147298f2a02dc43845e38bc60c9a386c4eb15b91ba624c86e88ddf11a4374c6a909591b8e28681d909591b4e6438bbe886f08c4275817914e610dc303859e8d9f137c60b46cd82be0ada365c28d04fd0ffe0b283fe8d93128422046c588ce2cc235ec16107fd))) (q (ReplayFast.packedGroup 6 0x11bc48a890c9307001c6b78499097a12fc67f8521009e04bc69f497b982e12f400786df1b7205244bd897d837a1a14106852292f7001c1458c17001e364c6dc84bd093233fc0d88c770a4125de24584870fb525be0b28aef184525b6147892288ff11fc15b494983b6057c10f847f88fe187a49ec91900ad176e0ad85da83f7001c24c80571ade07ec23e8cd7098a33fa48cc00709ee373466b8520922b113420748e9893237fa250c3fd094237fa439c74502ca1dba437c3c50fa921ae1fb804e8d87001c66046b38d861aca433cc0519fd04265fb810884530b9c1b7411d800e021436f82290d2e047408340b38166033a42fc2c705c1215614b826c909b0a3c5f38c00907f0a2c0f14087810e0182418c36d008d20865b1843316d1065e0cb8a268af315e44b1845f122915e622c84531221083e23e8483041e15e2261c20d09851ea61928bfe8ea72d5c2838b5e86cb144c1b246418c82094a29cc3fb028e1082127c28f049e14e408c472b93ca279a393c473176511fe2cd861287232e5c1c841c1838229e2172c35d006a0b92013c35706aa009a0b6c04102d906ce20281b308fd0b3603a82cc8e3f2afc68e47139b0e13f2385cc9d04d91c1e0b28c22857f04ac08f82bf0eed1bf62918c090a491b0e3b5890b072e1dd2359c76b0f0a23e41d6893c8887132426684428cc72754405848912c918260b08def08a62962167c2cf0c120f92305c6b3099634821f3c4530b750156075805487b313544e2428188ae118441e413b881e20f208cc4e308ae13fa019c60b0b7a04d4628803307cd015602a82a880db0a3c11b8c030b8235b4322864f01ae044c0528c0d0b66170c2b68c0105020a9c2c2806d03de198c051811907b204ea360c07103c91abe0d2868e8cd70a3c1404637954a312456d41fd846605842dd41f983fa07e45ba426784f6099a261c4c90986133c616425f899a1324221825f0a4503b608680ec8c2712245f6440f881e16ba306c3391be90f2e25f83ca8ae302642b845db845a32f2079c12501e5135e26b86368b77121c572455b89b22aca25ac4e51381105e2448aea839b122c0e6440f9bc22c42200c28714090f1e11d840082a30b440a84059878e01621f4c0450b750e0e11986ae81bf037c1c1411b8236156a1e5c4c5099a2392050c0bf017a02821cac211030d0e1e2fa867f0b5d00de1c3844d006e21cc36086c3166227821c3c867006e21cc42a83950796139427e864d0c1e0e1c42f83e907a6105c42643e9806e21cc42a84e510ce0e541e5870b10621bf41ea8dc90e1620c4146828f0cd50f2e38588310e56219a01bc6c10d861c9c435883f006e11443094037896a1c1c207884d10ce0f3c42f834f107e00dc30685db0e2603dc1f483ca8e271c4c36086c306ea0b7442a8bfd0c271b1443743e9881e213443384b5079e217c38380370c26170c38588310ea604d436086c307be342c6828c40806f0d3c3a9871307d20f5405c8d0f01ee00da25ac4b50e4e21ac26a863f0c36103c42686c10d861b14367871f10dd1de614786f4896b103c426872710d6122c36787a8881f1c9c43584db081e122c60b87a8881f1c9c435883f05be219c1e984d50e2618fc4bd861b096a117c207472b826a1d4a393c6c10d8611a457e870585da0bac20f84cb07f60dd437c870489db117c27682fb07de05e421c472389d6093a389c71310a91c7e0ed87a88e170a2438583d510aa1c4c2fa8dbd10de20846c4886b07de13542758c4718ae21cc4268347046e1abc2f8470b8e16215238bc49d04ad1c2e1448867165e21cc385871f0d9e1c5c426470b90ce1c2c224471f8f52122c6c4886a8e3b0524342471789ca0e841e98ab4882f105c1a7886710aa0e5427284fb0d9e1ea441f8a9305da21ac2458a5a882f0d3c289870705161ea441f886710aa0e5427284fb15260b74176841710d51c4e43383970ea50fa643383e507d21c2c09a88308e170a24383c86707a6315c42645bf83b616fc64a46f5846e311220cc39d16690ad620c82b4882f057c20b400980120b7438e86451866190a374c48709161f32372c3df03f51b8627b893a8923135426b88ea874f12441d388e90ef20e6c48c426989e6119c2d7849d1b5e0964221426784ce09a410883408da32c9c57380dd14391a2634485248d930f5408a463989a6322a105c2370c7100c601882e1041601f235dc4d90c7e145430d85a90d751afe24581650c2e168435dc9d30821162e2c584cb1a451a7661c844081cb039463a40ed81c603b225dc3ef09d212ea2fbc2330de910fe21f850c889f113c2718c70859f13a42fb8607059d1a2615f82bd1812148a1f5c33d07d51a1e03c81c3150d0b6e16d8c208cff084466c41d18932095a01ec1d1007919ce19d8d4c8b6b11dc2da827e8ce30a1c62b4417882e116c38b465389ea13bc2354603865a337a2f3c3a11471178e09785ae8bab136460d459d90b61e8c0ed885c8937126c04b405982520f82021c059008510ee118843b0c8a301a20bc45b082d162e19684828a2f2524556892a892b020c177833688e3304c647444185120b021f5c2c91a91010e0a380428683316c0c1403d807a326a17ec3f70845012e168804a85a7044c6ae419b841e066a0fdc521098a11f20f4c23b147a10020d6c09f01ce01820cdc47b0379054616c83748167) (q (ReplayFast.packedGroup 6 0x5b60f1816d03cd1026009891487d31e9c01b43a987d20dd21cec3a90e8e0e7442143a9871e0ea43a443e7825e025a1d7c39d071e1dea1c3c28b0a550ca60a78a2084bf112c67740f7875e03da09dc4d51ae503de09d80f7070e10241a785c109be17c4476825f06520f9a12fc4ef093a119c2d7825f1b5e0964222432992ee110c25d8453107a1f6448981650652087c2cb861289771acc0af821f08fe244c3b981350b7d102607b83870be217042778409077212ec1f3c825116a1bbc45b823307cd12ee4bb844309aa157c28a84bb0b5237bc548455f879e1bf4229855e89771354419879d132e1d12204c4ef093233fc4b8829f07c10e1e2f885c101ee10244768271070e36bc4128875116e11345334387827617c426f80f708120e1c2e088ed04e236bc226896f08861acc09a815f043e16fc23f8912881317c426a83b90976168c45788b1104a102445a45a38b8217c407b86c912ee0ee426a82711b5e11342af86b30b462b7c4b744438faa241c4a48908870f13bc24e8467070e110c222c2db08891b26277849919fe19844b846b38f3a07f43ed45f18b8222cc3eb821f120a1dbc09a82ad0b7a16845dd883a8b6b0a3c2da45c18d9e04ea05cc3df0a52049c05c45a389aa23c441c834b131512ee40a8883110208cc6f7834b0b5212ea2afc83703fa2402204c34b130503de07b83af98b204ea07bc3af01ee1dd21dcc5f50bc60f82004c3ef09c6134c00443af81ee04ec1d786cf0e690ebe3a286770ede122c43983ff137e11342078770859b115c48640f7875e04ec1dc86cf01ee22e43ee82cd1082242c63f8233026a0f3c2d285a3120618a4146897911da373448b83c5891a09360d38af281ef1b3c35983bb049a03dc2de8645180e17c437988f50b5e0a3462888ae81ef16843158da30d9e1c141a788ed1a4a315c01b80f7034e1a7c19283cc849b1e743ea87d1079e09344fd87d2877304ec1d7890510760f3c47e870112220eec4798d25016a09321d7c13b0d9e0ee41e284090e02122c3ee83af0fa910262af848b0f821f7420487d48abf22cc4888905081304d436b43c587721acc09d86cf0db60f1428a85e10b52191460187dd12d621021e2cd5112210ee609d86cf078a1acc2af848b12ee1f043d787dd0f3a1f5424c84f7006637342d0828d18fe10241dc455f91662444442890510761f5c27b8135006612242d0890f18fe17040e486c8878b1acc09d86db0f9e1b3c2f086450abe13dc1e288b9108220cc48543c5980e0f123e7c8b3110a241427b87ce8abf157c44449898c2a1884579470192221c04482497991720a3c444496f8ede1d143ab8a670ee507de14b81f70c05042608481068e0f25a46c6815b016a1c1a419c4d518461f3c0b287348f9f178401944bb89aa221c25d88808deb0a3c09a8c4f0de91c1e34b89790dbd1c1641c83cf106d1bf648383cf11fd0b3616688408de30a2c64b46ef82c22092166c1650fb9001e00382cc804f001c01343e9800e0fa2373c0070df9028600380a08d13001c34446e5800e1c12362c0070d891a76003869c8937001c24d46b7800e29da356c0071a211a0600386808d53001c5874691800e1aa232ac0070ddd089e00382268c07001c60245e7800e2e7a11ec007047915660038d0a8aaf001c4db452f800e3502188c007062112460038d0c889f001c2ac4449800e33d21c8c00719a90e0e0038cd6812f001c04b4353800e0d4a09dc13b0dce04ec597813b1a5a12441c18449072225dc1e9844f07a61c1c356444f800e25dc34887db0fa21e7436283f1068e08cc35b87d887230e4409d8d2d11d9112600386f10d8a23c441c834713150e0e69688b3120a1f5c1e98383121e122428a859b043e20cc309438389de136c28c8cff10760a2c1468233004a1f5a09dc13b089d06c600384991ade0cb430188ed0dca06c404b413b872212444bd88ed0aae25dc09d890b0fba1f3c420413b8a0a04ec1e988f1121220e4379834709ca0fc41c1413b92ee18f432a86470be21bcc22483f1078a139409d80130bcd0f163e883c5106904ee1a384e50a5e179c119844d0275112622488f68de7090c4784557922224142ab87d71076243c1e984890de523b624c832d0c0637fc06c84c511d7083467f444b9986112a433c007051235bc28c84bd10cd170624c8cbb0a420a3427b85c1110920ce0ae883a8f9f0f4c38345b5834e16d232bc2a7034a085c6dc439187222cbc1c886570dcf23ac00386e70d8a23b426d8c17106621bc3e746578722136c2488c171312195c3e988fb106e122c4b7498b8466241c4c588f08caf0f443568657000e08cc1a486910d8a1f643e8898b9bde16a425d498387de26f42cf8dee8d5b001c356879d0d8a122c4c1883c931313bc47e88b30fae20ec1e8815d1246308c146848919fe243a4c1c63d0c22076a437cdef1b1e076a32bc16509160f44611455b9306309a1c8c391089f23ac477897b0f9e20cc373823302ca0ffc227844d081e23b21c8c97b072223f448188370fa623ec245816515de0e842ad439192f612441e88657073e0e442ab848b0e0d155e2ab89048caf262c32b848b0fba1f544c487d08caf0f4432b88410e0e1f7232bc3d10c7a196c323860f0be2263432b886e931b20e441e8ab707c9262e488890511e626261e8824307ae30c2379c6f313ba) (ReplayFast.packedGroup 6 0xc545f0470786360c34529443587de10d469a84108c6f135438843a38f2a24d41d1895e84a7094c6da40dd8c6e038c06e8a9e8dd331244f44329892e1a2c194868e887f053c21f8090885b1ba4216842f17b11ba65c2842b171d1ab6347809108d5065e0cb8b21142a06445af419796fa065c5a74685969629f40e28b748c970a6404b42538c960644129464b97421c9c5dc45ed82be11fa2c6c6070bd90ea62c681a2835706ac17683a88af313944fe44fd8f620f4c3db44c389fe191c3a3446f807228720b9c173012d11763748af107a2251221dc4c90d0a130c2914253948e293c2398a2e80430fcc010418d8f3e0f4c3d2418b86961c2a0bec627087100663b58281003205f443e875b03161ef423780368317006401b801902fa0a0428186450b4237bc33388a482fb062c14084e709fa190c2d586450b42006401b8281051e05f20c5c28109ce13f432285a10032062c3e68a61006d062e00c818b0cce236a0c5c0190502139c27e86450b4200dc099c16112d1006600c81330502062c39885030c8a16845dd87408317006409982810516062c6c487588317062c3a04133831a006414082530876140c32285a1026612243cc845d0d4e0bb41198463097219743dd446f8a06193c2e1864b0b1e15e2099c43b050211bc099845d0c67205c1e9881c88bb140c32785c30c96163c22e8579843e32540ae81a301c618ca22ec7c10f6104ce14082530876140c32785c302661e6464a8135103904ce28186450b4231fc28186430c8a056c0ae87250f761ebc27183f300be1dbc3d982dd05f604ca21dc8130f5a0a0428183e38c8a16845dd425384a6140c322864b0c9e185c2d0858f0b8619e415b87b9103e087c64a824501c6068a129c813031621ea0c6c66700320a04367818d103e1f04447418d8a0619143158617090e0fc459287a1183d062e1f8848702c22c920bec4e712d214d40c58aa680430bec21c40198502139c27e86450b6610ec00c802102b627cc1f1828109ce13f432285b309f6117405ec3bb0f05008600c825309f609e439280bd077a2d946c4818d171207640c38095042228dc3b6401988760a0427384fd0c8a168427d82790032056c0dd89690f36069c1dd8ba8803310ec12984fb04f21c9405e83bd16ca06345c48185003207640108bb501a21ccc20c87c4817b094c0be8d21017e02f40d586ac8877199c129418d831a019452442538ef210ec14084e709fa190c2d582530af2214a129c77908760a0427384fd0c8616ac32285a104621c1c53987f10e722b246228253051a05e42d788068e0f139c27e86450b42193c2e187068ef310ec14084e709fa190c2d586450b661f543ce87a70ef11e76243879c8f0713ec13c84190f0631946428cb719cd1f5627384fd0c8a185c0b082b68ef31de41f1443b8502139c27e86450c2e168421d87d50f92298441747d5856e1f3e0b0815f0f3510ee27387cf0eca1b3c21d47cf85021e9e27e86450c561e9a21dc43b11911f0605b8d9c8f4f121c58483f114961e860ad82dd09611e7631585b305022c241f88a4b02b60b74258845c887722fc21d882e8f071064364c0d3190a047c36445798ef21d3a268c4d918790476145811c859b0b342bc424f89c6093a1fcc3f909a11dee1a88b128edf1364619474789aa18f2343c2170d0d0a4e6bc82928e1713644de46e589162bda353c1ab0dc90f8e1f1872e89631bc45ca8c2486431a9c25883208e0b2f9452b830f17c51c063ff83d30fc91bce44583d311311ba657889248dc321941e9884a8be316a4530446189ce138c451445d806e20a43d083e31031102646983d3117d0ea626586f30d590d0e45083d31121046e1a1811a871f1ba44e488da86ff2c2c3f28489125d0bae244863c85030a04009844d0dca1172140c2810cce1172140c409071e102423082eb05022ac4166844d0e12056c21083ed06fe0d1c0ae87d085d7010c22b88868297085c64140cd812a0f82021c0cd0d9e0ea422e80cd09f611345e3814b09ee13740098a6f04f60bac02186e08753033422e82ed0751168e57a89f507a21fd2268c2e9083d0fee27b870b1b7902ce04a80b285a30fd46ee82d114e103361fd80cc8837004c226891909590fee009845d0d520a7427b84dd07f6106c02482e9047a13442d185c1853e025a2d1c29d09ee113429285a306b200841028b9a8b47004c1ef809687f70a741fd829f0e010fee14e80130d5213dc292844d0b4604b43804267825a09b2066c01308ba1aa414084fb0766117406680130d5211341c78ab10842170413380ab0be209ec54a426789f6004c22e86a9089a0fec10284cd0996137413340cd889a004c354842107f60814266829d09ee0a5c6de826d0e16033404b426789ee215413347018026025a14ec29d093e373237ec2ed083d0ea6226842485d7113417584dd0026107c26584c507510e3e5588461071e2faa379c0bd06e91bbe356841e840b060c5db82048b7f13342df46c994922b0c0718b368d67319c01f84248be3115c23087708b47109420f84cd098a0fec2d1826c8b83004c2268557884a0ba42ab45bf829610822d1cbb71ac212b21d7c3af0f06246a2cbc3cf07a624822afc013089a12ee24c893c88bb1024166c45d08c20b32225c4df069e1342222c4df06a61ada221c29d012d078e26580a106e1))))) (q (q (q (ReplayFast.packedGroup 6 0x136428a85b71846056c2ea8cb9042e069441f405580aa02d42d8859f0b4231cc2de865719710156042828b0d2e041c098805480af25ec438836512c62d1c63f85a50b32186c407848b06c6238412086e512ce069424c804f07da13142088cff0a4211342af812f1a8e015a1b2c80f10e208cc1b188e1048229cc4b3859f093221ac63981a5197230041468dcd11510d8e43883630b62169c30785f30466316449a87950512257c1d183d3157a27c44a98a75068a146426e8963090e1c7c4b343638e52316449a410387ae0f3c32d8dab0c0204c408143538a5a0a740aa8dbd12fa1c2c136812d0292113c200435189b2178205bc0b706ca0d8a03ec2c90ce62c3403e432b82c20caa197c32b0cf605843d5432b8cf6202a17bc5eb07d5097e17882fd155d084e11881790c8229820ddcc5f07ea11942788a710572084c610863a833b298410f86d2812320d404888af03c623cc0ce8881037623d40e888f707e6095c246824f0f161f42127c48917d106760ce88f9049e1f440dd879911e906760f188f3049e1f4412381bb11ea1bac32a8469091a126424f850d0cd223dc0bc83f3034e06cc3598437033a2862048c0910fa2093e0f1866711e5024604888f70483087c0d941e9891216d2048c49903c623cc04881a5037623d4375865511f208cc08c824f0c8a22042d986cb1b99078e20380f683771bac35480f6836705743098cbf1775064e5078b5d06262d7a09dc13b02fe29a40c98a2282ff06742ba413b978228ec0ca8b7a826b1cac09a87cf105e05743e4411d88ce1db205fc135048102863f2815d109100360bb800d015213e405040a983ee0062050c00d09be13ec054834f18b235e437c8019014205fc35b40a1815235e426f800d18b2006405f834f07da0282054c427023a132c1f68c370152078c050c0a106ea0b7400683890dba307c2f3841281532fec54082dd051602a40d9813a823b101c21384fb023a05fc0f4807517f60b746b886f1037507a637c84df0d6e01da0bfc2e7152504761a884cf001a137c203842705b60cbc24a817f06a62fec16e836b1ae204740ddc0a9095e06ce35e848482ff137c03b81e902fe1294223400d80ee0ff450984970d161a3c6ff832b001a0bdc0dd84df0df2130a006c3fd03660a2c00684448377131c12f4177808601da066c169037605dc0a4841d1b12126421e8c2b036a03342934177829206d46ab81770375120e3ad830d0636280a1ecc48709aa0f6438a863f05ba056c31484b0887b0cb4612848285f3059411982f8835706ac690433f887a0c1a002c5690a620e0419f800507b50536562814c8243048409185288eb3087c3ac467f988219fc4b8475b967a0c54500469189521a42393c3950a1a31022c4c0990b111c463e48c4d0ffd098e27b829704c636f2366c9730e7d1b0e5c2833f171519961968b3a89070fdc17e832d09050d3633284768567118c15942d189f228cc231872505a201241a646c187ee37fa1e5c3cb060a107a35ac183158a0d02174c2e905e208f21e4c4f9079107c636681a70c2a1d1c639848d03e232e21e3c93707a62582159c4f90d1e0bdc15940bf869e0f1c05f46af91820f4c46a45e782c200da0afc15f02c2063221ac16102be1e8a177c16508a210d205fc2290bce0bbc05f83768d5b21a41e9884e8d1323141e988d883cf113c0f3463199860c0c19b44858d720f3c35a43c9933e02ac49d420f9196083a040c8c307a6235a006c08100190bce005801f05e62fea0b5c49919fe0f9c29041098e2a00da082c0750d8101de082828b03ee006427d840701ee116c03b84850a3101de042828b094a12ac23580770dbe1b3c1e4816b0211041620384fb03ee041400c42c182d21f7a082c8ed0e4e126432987110d59011e042828b0d2e011c08241098516352c084420f91760f3c45e40f189be0d3c19686f91a46347407886c31bfe146c10742099396211442341f798b207da056cc99051230dc60c80850d2e18c4056868904120b02344cbc91bfe147c68e464b9b721abc36f41f7851213ec0fb813d1b4a09dc317864b0d1107de0fb875a808f02b402342098c5e149429181290412025a3adc28909f631ba357c14912f90026004880c8c6f122c31b43c9865a146426084bf07920f346ff81290935130e1fe86b6829f1a3c0a7875a895f134c26184af1ae510ee357803682ab055421d422986a208a208dc20102350fee14b83fa82eb081c0ba447189b2260a0eec1dd08e1023e005808e8f4f123456845f18be2187a3d0c28904ee0af21d2c3a515811e7e1a384d0801b003405f810884c72aa464e82628f3b0a5c27b86888f33298462981188f0712941988d1e8ef312b40d4822e811f02340478dc300c6019a3b6c49d081e2f442564443853e110a3adc49909ea097e1fe825e8eb3072c58a84028e8f262415b4733834e35946cf8d068e63358c4be425189ce08dc128463782be18da0c2c185087e14e20a9c185029e054c027472780ae1ddc6a28da08e231c2c4758660886b0bec21a466b923a24d417d88ee8cc312643358cfe894725c43308c408907120c23e84a31aa91c2e607816f0a451c1e147875c8dd30f7c5e1466b99b214822cbc6610a4103ae33580eb1801162e0d2858a87a3165c4a383d1124d03ae0d280eb0b15037606e86e9139d1c16382870714a2) (ReplayFast.packedGroup 6 0x27603f809d0c622e3c5c6801300fe29f40328a1d013201340348031164e264c21683b102ea2e0408d8b8b033208ac224409d80ca287425480ee80ff00c459380fd13261462018c03100fb019450e40318262017407186d1155602ac03e803101a20f24183403180fa017409880e71712038c55586d1013a01fc09580ab00ba20c45c18db701a2099427983b7170a0b1c58e809f06b602840188a7c814304ac5c0809500ba03fc08380cf00ba05243ef81d3057d01fe02e813100fd027602e8131015e1b4203ec05d0262039c5c4809d1716038c55586d10156027c4c984c9099a02c453e8029021a098411d88311706046436180b3014200a45c58113013e01f45c38b81005201340838069036a066c0df8b8f00f608046354119998602bc5c3807d1639043602e813101c62aac64286d08163017409880e315561b440588c85024a2c740958b81012a08ec067810784fa2dd2067c1b503a6075c3ef40b18da202c4067409d964e027450e40ef9ab62de2050c0af1639012e18c831d06262e0c5c6804b1709027636880e3193e2aaa040ccad0bd101fe36880e30ca22aaa028c10d021e2c740578ae6802b13bc4b88cd90a45000e0018051002a01fc0d3821f0a750146028810680ff014404e803680a3000c00a896d0102000c11b807f013a00540288409034e05944b584170b4a11342cc86290c26052c57940818102000c123807f013a006400a846901421a22040c07f013a00540df80ef00a21db40d98081042e0fcc256848d049d03be00a896d0005027600a81bf11da000c03f8015041e0a3c4918208800702740018015037e1bcc4768343048218ca04ec00300fe04ea040c07f0d5d014603f80808007000c20d848d002a157c2268013081e010c0288987013a114c37080ef07e2093a04ec1190319014603f80150d120284356400380a2000c04e89870d590276001898700fe00543448517013a015c25080a184820f1a04ec01502ba31fc2cf8c730b4a18a428b8015037e144c47683c707e6069c08e40038006027428980a1023234dc0a3c61f0b5231fa08cc07f002a06fc204845d11da051a04ec003031a041c1048015037e252408c4003813a1b840c68015037e08240af84a1006e0adc30a861f0c42000a04ec0150a2602740b2815907a2015c26d823318fe17dc2d282dd0b32059c20b80ee82cf14646dd807901f2162c0e641598a2600540b28c7f0b4a186c20883ed0b3208cc20b807f02b21284347820f034a1b920acc269078d027603f80150812117404e84a1028f09040a3411d869a32e208cc8ed006d000e2db85c3002a08240d383bf020e144c08c828d054e0aa413f82830436043425b823908ee11e419e82230005046600a81a70a260472028c015037e144c0288209020e087c08c86450c9e18ac2e182a7051a23b401b81a7023b16bc6e687a70dc104661ce8502820f01fc0ac405180fe00540ae805118fe16a4327838d0a0501460ae8513043e041c27f8119096629cc2d2858f0b322efc0d181cb039e01440148588820f087c0ae85130c8a193c2ca85a1046a073a050c015037e057c39583d3014102764ab83d3125901fe04e82890c5e30545fc807f052e041a03fc1f700fe2cbc356407f94de0474597807e828f25641e9892e823b00540b28289188e146400a81bf028e219c1e3816f034e04720a3c09d051230545fc862f020d04760b48984820f148c374855881df25741e98932815b010c1ff409d851202746238516813b0274537845c802b041c00a8517028e199c04e845c802b089c0a38015015a095c0b3811d010a0a2415d852b17e203bc52f40ad802a02b40a34227828e00541428227015b02b46138c99027a12fc24d8dfe850b005408381f70a2d089e0a38015184e326426084bd0dd2089c325418d90c60f4c4244147820e051c00a818d148229bc3804167851236943ce4107965e0052075c107034a0a1204ec5130d7a082200ac97b002901fe49883d312b5005603f8147050201fc0a387c70b46005428186450b6603ac03f85a3028e059c380818d0466005432f815b0e4a0274476829d06ea19741a28bf9048b1ba404b4167828e29040c640eb89fa03ac00c41478fd60f4c402413b90ee0f4c43c4137824204fa08ec6df0e3a36e203fc4db0a32144c145818d00fe119c234809d0c121c0203fc28b00fe1c040c685130c12047404ec80107a61f9a03fc24505161f1c03f815b076a34aa03fc28b0b4619941ba848d031a144c63f85a50c5201fc2ee84cb07da2fe423a8557064a2ec203fc28b178e063463f85a10b7a169431485a30cca0dd41fc848d077e144c2548c67026e1a641d18475064a0bc40b386ef028e0cd46108415027618342f5855100fe027404d82ac87471a641f986a9100104de63384a9031a31fc2d085bd0b4a18a42d1866506ea12341df851307a61a4c09b847507e61aa43f34137978e0fe419282f102ce1bbc0a38335082a308409d860d0bd6154403f809d026e0ab2178c08305e20cda1bac80307a61fa2122c28b048a1c0423484ad17a21952122c28b080e0bcc2d188ed0d8a091434884ac848b06341198513089a057c30485bb101908d65398245046a087c2e18591080632540d180e3022207fc1e9826a82b3209c1e9882c804f0f340ac802686d70064471828f11550d96147805486c7)) (q (ReplayFast.packedGroup 6 0x2e0c0188aab00020cec01780af14f900be164831f161a0c9a002c00500d22e1c000833b022601bc02980ff0aa900b60348b87000e2e0c164800100622aac58e83c102ae15fc2f58672805302ec1248156800b01f40038b83000a0c6c0144005800e01740178031170600040028b8518421dec1da4005802200c455580350112018429e8069170e0cec17a8b33000a2b9c0168b79095210b4014402f943a2e0c0188aab00222e241ae831906ee1da2016c1f303de07d45c08b75171e01d46674029971a008e25584a50161001e000811300622aac008800715ce02940118c0d0ad615b42b085850052022406f8139171200fc50e802b017608741ad8b79077a12ac28840298002001c573802300622aac0528069170e0cec089806f0022318c04f809c80470e040504007807e008c58e8007077e03ca003c007007e28740168b8d00462c7404f804d00d22e1c000833b022601bc1818b85005e0bec0148c810c0a12942498b8e805f00fc0118b1d005201a45c3803f143a027c02680010676044c037855d0b720f72014c12500e600a2016c3150141008e50e809f00622aac015804d00d22e1c000833b022601bc00883c102ae15f42bb854d011616040f68139054608745bc84ab045e01fc0df807b14f9001e0038b1d00e6008c092809d00d22e1c000803115560044026802b013e018429e82d3005307b404b4023800200c4555801115ce008c50e802b013e018429e80050141008e0038069170e038c0554007800201a45c3803115560f04076809c800301a45c3800106722e1400383031705001e0248069170e000419c8b85067a2e3c0038b8900622aac0118a1d005606b429f85c706ba0b241704023971601240348b8700020ce45c2833d171e001c5c4803115560c0c5c1835d005204b41838c21067e143c0118373171a23bc02180d4805300c45558b8906ba004457380a50191001e5c4830317060c5c0034001805a2e3c0248b890002012c50e80b3005a2e3c0248b8900020c2c18b8b85000f0cfc5c64001805a2e3c0288b8100922e240188aab0002287401581ad0a86161c03c4001805a2e3c0288b8100922e245c58069170e00c45558029000200bc0f981f916f2001c01e812916962c7405384ab007e2e345c1840b0592039417285cd0acd00060248b8900622aac0008053170a0c0c5c1835d01cd00a60518028805f00b45c78051170204440348b8700de154c2c0802e80f30444017c011019e00a2016c051170204440248b8900d22e1c0378031155608040168b8301a229f4017809b00f2027402680e880f300b45c18049171201e40628a1c80f3034453e80311556026c0168b8300a22e04100848d022201a45c3806f06062e1402985550a92319c03c865881d331840d640d1805a0cd45c1402d80a22e04100811100922e240348b8700de00c4555801106ba00b450e80d1000203260ff80c881cf01a45c382c900622aac01a801105c2172c2b280ba81a301a45c3806f00922e240288b81022208040168a1d00622aac01c8a7d013627442aa402d809a0c6404f8c61005901460248b8900d22e1c0188aab00a22e0c01a835d0592034450e831913fe00b2068c031155601245c4805117060d745c5801101a22e3c074839114fa01cc0ff80a7163903460188051171604bc297813101a20a441c140d180d22e1c5ba847317062de46338b4b02860bdc2c94051813a01245c48051018b0c4c0504051866a039c53e4049818a01a45c380fb170a0ce4029806f00622aac0248b831b6e0c340288b8d095612945bc8b8f014607d42aa8549063e032601c8a7c809303140348b8701f62e14165833900622aac19a8a7d063e151c2e28301007e01a44c98a1d062a2e3425584a50a321f7c6da8049083a075406440c5971600c45558011018a041c50e802b013e018429f8549066a0342083c03f018b031407fc09b013e11bc53e40c580d22e1c07d8b8506720b2c5c180ff0b0615ac0188aab00a601bc00880510aaa07b40838ae7014a0314085807107ce0a545c0410b80d20cda083c12d196903fe2e38031155600d407ec1e305c503ee01880ef98420c1c0a88b05076502be4c98a3480d301a41988065015e330c6db40af80620cc45558065143a2e0c01a80ae81b30f6c1c085730bae334a03cc0790d0a2d2c0e38b79040606fc19880d881cf02740188aab005e02be00880ae81c700c4555802f00222b9c052810f01c6039c2b180bb063e09ac2a3838b0b8a1aac306867d1709039e0188aab0a960c7a071c031155630344e8856a81a30c7c53e40cf814632ca016c02d035902ce01f8b8281632e3c0fa8b78815f15c404c864881570cd453e407f83ba063a034c33314f900c60348031074e2e22034c3b5006300c40348b850606264c1b784c7099e0b6a034c03104522e2403f8b831a6601a203fc2ed006201fa04ec03f143901fe5c4803f143a0c4c07b403186b60db401880fb18ad00c65c1803b143a2c9c018831b1b6e2e341dd8467060d01a66108b85061602441be837915ce30a45c54031813e00b400880610a7e171c42f82e1170a0b14610402989522de2008c07f14fa019450e8029013201340348031164e027425284ab171e2de40fa80ab00f6151c2a78533044a0a8c09f8199021600445c540ab837e070c0e38b75019a2d2a050c3031709) (q (ReplayFast.packedGroup 6 0xee200bc02d10d20a0401b800f10ca20e400b8667151e218c0068003064200aa016c00f10ca1ae4362400f801e116441c400f802e34b443484e309fe191430b80170d72199c1458c17010a218c00781eb00ee056c14e84f7056e05ac01b4017805a219401a801710d21e94043846910c620e41f781db0c2a181c04d809d08fa123404c8850813b005c434808708d2218c01688650f4a076c30f859102d21cac41c844d006a1334202809d0142085c000805f034205c40bc881d04de271c3ef8c350072029a04ec09b002e21a4043846910c600b443287a503b6187c2cd848b0e5600d4416821f0396069425284808137005c434808708d2218c01688650f4a076c30f85910e5620e4226809b105a087c04e409b805a005c434808708d220e443188650f4a02ac04d81b68157028410b802d002e21a404382d70f4a11a40b4872b10ca00d40b88179103a09bc41087df007211ec053c68714f1028600b8869010e11a4431802d10ca1e940ed861f0b221cac41c844d013b068c04dc05f0e99021e01a801701c221a2016c035002e21a4016808707fa119c3bc4087892e00d2016c01710d2021c137802c810f005c5828868806b00dc01a8865010e1ae404d86a910c5026e3d2801710d2119c278850b04de20b410f85ed08be20e2043c03510ca00b600b886908ce2074428802d10720004431872b02d2017c22f80c3142e14745714035810e00dc01a8862813313a422c85de810f005c434846909de00dc21387a507f20c2441c84590e16069c04c8bac806b1e940d3840707e6005c434872b08a6076c4a487470c2a20b424685ab0c0e021c12b881c802f005c43284e30f4a00d4245848910c600dc24c886b0d820fdc06688591a42108c140809d00560b7415a4035802e219404d8035000602841fb8d210147033443540a1802e219427187a5006e0a041f984ff0c8a193c0d3862b0b8611dc2468a6f105a00645aa8dcc806b005c43284e30069026e04d8862802f005c04fc14f0151005e021801710c61e94395848b0e2e16bc416828d043e1d6423f843a802f28cc16e82ed1072000c015801710a102761c484fb0c160e7a04dc72b137d026617d88508117014c02b4089849a367c5e640878e1a2b1c391408182c2087c35f83a880ff1684099407d96862cfc1878a0880f716bc02b407982c21e4203ac4d9000101ce23486a680df15641ef868080d3369c5e8404d87e6093a00bc281074900063378001006212743a880170e8a1164246829d094a025c3a685d9053e0e2438c874907aa0f7c17d874b079e0b3a00bc00109ee19bc14e816b006e00c424e875107e612343aa8745096a1d22000c04d0cde01bc3aa80770e9e1aa400087510e8209dc0bc8005030e0e5404a82bd146e0b0a000c66f00de1d5403b874f0d521d443a0806904ea006424c8017061210fc0bc800080df013433786c500de1d143a887410dc601940bc845916fe28ac3a4830705f605fa037c7410cde1b143a8872702f2001413884a500a3180c620404d8cde0144253804d0e8201bc3628c410ea21c9c0bc8005056209c2037c04d0e8219bc3aa80770e9e1aa40ec82770ea2014e0bc8004809b0144253844d042e013412b8dcd0eaa1d0c1468a8f02f50146029804d00a21d52034c07700321d3c030c1fb06623382029c7410cde103c3a886e302f20014348827680a319bc207875109c6010c25d803707e613fc322864f0c56170c028822d04ae1cbc2468489034e11da028c743042e0a9c14684a91b990136337869080970a2c04280eb0de101265228a4e807b1b8c5a84035850218e2018c29d0b823732015c02b12f61f8a017c22d050e0a5c6de84f7053a0744125812306a6079a016c1bb0e4900ae37f802d093200ac3548655124e24ac2718457108e0574017402b805622f401681d1111a06fc37f81f712561b1449388470be227da016c9290dfe00b44958281108e057411985bb124a1aa449384e3005f1414389402d9252211c0ae8afd089a11a44928a6703e22232015c031005622341478003005e249426a802d13f100c6016802b111a0a3c001892b09a627e2017c4690056223411b86ff01c21aa432a8929124e12341f981e8805b1224494848b124a00ac10f888d0a760694435402b805624a40df86ff005a211c1198a730b4a186c07086c508d227dc493402d805624a44958847008606fc1ff89250566249c27183e309fd00ae120884680470c641828b5a80231aec084400791b22584402824110d10016000803118420b640778b8900620dc41d3400180022c9c002811f000e098c069400780022c9c65b800580ca2b9c5c28069170e00c45558011143a00ac0168007000a06e2003c02d000e28745738069170e2e1419c8315171a0004593801113260cd428c802314fa026403580f5163900b60038a1d15ce01a45c38b85067200045938381171600b417d8315183a2e341df84a5004618340408b8e805b2e140008b2700d22e1c0088c1d077e0cd43068a7d0bca15042b8400780622aac50e802b15ce02940348b87170a0b2c19c8001164e00445c18db701b22e2c60e83bf0c1a17942e480fc800b174c2eb856f0a8a021c06340018002044c0188aab002200b4003802f14fa0c7c135854b0a920f5c2b68005181a2e145738125199900be057802c800f00b40348b87000e) (ReplayFast.packedGroup 6 0x284060887700fe22fc05188c1118a09cc00c818500a5030603f88bf017725ec00540b1891a15e203fc0b1017621dc03b88c501462304413807f115902ee05188c101761f0c0ed861f0b522eec41340bb817634b446240bb813a19142d08c7f104d02c60b0882681471b6441386a9117e028c05888c5013a19142d08dee81631b6436240a38db21aa445f80770d8a231203fc3ef08b213ac03f85ad0c46310c563870c814311a457e405b8cce006a020c3f30175006e0398afd00e615ec02d801b0182028c00583cb012214141d980a1008209dc5ef40418502015c42087dd111210bc214842b02ba010202dc0a3001601cc57e8505076609dc5ef828108b2015a022c179008313a411889690b4a167c31385ab00b5006e01f841f098a1374212841f099619d2005c00b00e6261a005c0b1053a01cc28282d10082002c0228063003a006c6bb818307f62f440cb404598f20104031400b899a031c00584ab09ee0b4400584dd099e01cc282829d06822a5c12a84a51b99010627b82d100e60a7426e808d053e1c641ef8123025204b435a826d022e0334536804500820402066c4cd05d2108a063cc67007e108a005c4f7018216fc0058099853e099c38c400b8016018e14e809680170304005801b1aee018c04c8420818314e40518204816301cc1d94099899a0fec04c40a381821aa2039c07305da028c54984cb069e1bf425285970a45028e26384ef05da2a4a022c04514d9022e051808a813b010c058409997a2019a04ac15d0bf50206276858d0ba1017652a885c8047008c5978d2d17a21a42011cb2f1a5a0214203809500ba1144040882b0f4605a421a859d0c3e087c2c88b6103461d4c011866c810334b421a805d010a02642038169012a2cbc183809d08a2031c1cd805f0102231a063c7630efe087c17d8b5c813b021404a8d2d018e10d402e8099060e101c0b48b2f0ea6033404e8b6c819b34b420380c702d210d43a98085012a017404c8307165e141c5b1809d85f6087c4634099818e34b404c87370a0e34b421a840702d2021402f8065142102666968761086a101c0b480850e6e017c04c8a15013a1f82063c0e1010a017422880951a5a10d40a380c680bb025442e80cd165e34b40428407119e1fe40b281690102087c02e8b6116ae141c3a980230325033622f8084812b02541f085f4812b032404a408789d2021a064c5e30be90256042845f1a5a10d404a8b2f09de032414f8661018e185430f85ab0b5231fc40d885d0d0620aa064c08508be34b421a840702d204845978c41060e12945918b6116de2dac15288cf05f6231a063c2b712a2076c3fd40c5824e04a429440c3985a2b140de40ab9b4e025a042c085015603da05dc48904661cca055c6ed120620dc354865511fe123424c8667120201343e94085810a29bc07b408581ee199c37688370fa622c447d86a911fe138c04288e707420f8c28040858fa620dc04280a304822402042c25f035501e65438687038a2d5a025c51b08f9012602b88a70c12208a023c0490ece3164000804b008e1e5c39f848900921d9c0018a6f0d9a308a023c08500f20c9419b804702621e3405d800300021364282814080f302ac0d280790efa012c3cb80010cce1e4434f81610c5a184429b87748177012c3cb84870cce1e42055c0490ece01e42ed80790cce012c3cb8791090e000c611800080f31cfc000815d0002012c3cb873f0912000c611404b8002012c03c804b02b6022e17e87831a05012e025873f00921d9c0008c7f0b4a186c045832d0d16015c0ed8a6f0f21022e024876703a20ee40a9875d04ee022a025c0490ab61d9a024c0ab0f2e030c3c8804b0f121e341e780bb07e201241ec40c38cce02ee05587970e7e090400040b788a61c82055c001093202ac4bd89230e7d02ae1468dcd0e0d012e02587910002199c39f80ab04821e5a055c66711d9012e000804b0d1a0eec69982dd0d9e1cfc07882f90f2d012e000877d0006012c3cb84a10f0a141402b834707de13a426c823309a2135c608859f081a31fa025c003080e000426c84870a2a16a42db8c230156056c36680b5009502ce246803081631dac28140af87ae2ffc1a584e905f60e4c1c240ad815a05dc1ff40ad82ee02b428186450c2e18ac03b84f7053a02bc6b7816a815f01dc01b8c1f05ba2fec1e28030815b2a2c03b80ad001d02ae2d88000814f0fbc229863681432fd45cc819514c9027601f803b06ed026e18886e681330b7c05b408789160bba024c45f009101d61f7813302c2114c6c8406186a21dbc0014049810e01d43b980f700c20bf401f804880c3319c024c09900c209ec3ba80430ebe03dc03a87730cee126443586a91b9a347c6b48771051a0b5c002804909c6064429a4099810e01d40e88772810f018407b80750ee61d5c13b808708c610fc0298770810f018413b87570eea01d43b980f707ee340c0d4832905720d7c3b8406180ea1dcc07b846900c101d603a848d010e19dc32a80f680eb03dc04c808700ea026c03980028137122433b86a90ee20fcc0d38d06810f000404380f70eea0a0433b86a90ee2138c31c84890133199c39a408781ee362400186cf05121cd4120875e80fb01cc1da4035890601f200bc39709b20f3c1eb80330f0204542d081c918fd003e0078865002e00b61fe84971bfe)))) (q (q (ReplayFast.packedGroup 6 0x2401b40a1983e17e202ecd6f00ba01da04ac645013a01da024c049053a141c277807d0a52148414f825909520a846b880968093141c57c80490a52085414d80aa8093141c57c872700fa062434882a10ce205a2023c86d0142006402380cb11ba256c052880b00820eb404a8663077225041dd8057060e012400b409592b621b4050801914860252052c04710da08cc050801912b60c8c3678930814325ec06588dd10da202c476824112c902563c8823309b229d405a894107ae0e5c3c0810305122372022c0450185024602288e4810b01140a64081808a0d0203fc0450d6901860228730805b011428c402980320f3c00787ff0fde0fc42728060804700ac039807701aa008c46480d5004621ec02088d307561d9427d80bc804701140208023182e225440f8399048619142d0867918fd008e06a802b00461c0c36b86cf0e21008e27387030a02191432785b30b86008c01480008047139c06a84fb0e06140432785c30c8a16cc13c83bb004610644298029909a1c22011c51d0d91006600c8b2f0052006401180ae805300b4014807f003100b60118018805300640118029010200b40428019004624e437a8944810b00640118090805300a400c802d1a5a1fda016c07d003100a600c84f3005233fc14689228053006403e8241129900660168019005601cc042889b013a191431585b309ee0a7436787f70e1e216c014816b129a069c24483f302390216016802b0d9e01cc04a8029010a00b422a801900561b3c03983ff0d2a1ed4050805d853a13dc0b54029805a00ac36780850052116c00687f907fe2172014c019005a00ac367807301b6216c466889b0fee252c04e85af0c8a193c14685a10b66170c5eb82a6803300b4015807301b6091c00c8d6f014a0174014891512950176052802d00561b3c042845b001a01744f9885c814b00b4123808508aa01dc014c02d0056036c27386cf06b601cc42d88cd0fee08cc4f9828f04a20dec0b186351816035c052802881431fec01680db00320274322861705021fdc60f82dd07e21684321802b0972134427280a081b7035401640cb808a304a016c0db10c2021411980730d9e032c4a787fd0a26059463f85a50b3e186c3148c73159e015c27a802d0112255206dc00301970114430851912f60a243fe823311a2032c005894f01a3122c52e40cb90c208cc3fe889d051e0092057c07d1199028649c80ad0fd902563d180ad10b5024603e8786810301f444d407f80fa216a022c065140e011406d8974808b01fc02280db060626a2022c0410636036c4d984a501b6137c26e82f3008901fe26d84df03c2137c26e82f300820c5406589b3094a011625e80d3018e11b2020c045008101b61198513016e0584570404b977a187a022c07d01ed010602580f70016010402280a88083210407b804b0fba136437d86a901be01cc02b89170042000c020404b8cce03da022c0df01ed00ae06a802b00ee02a406f8d6f00421264067844d19fe1984106868f08c213fc326860f0c8a168429089cd07aa000c1d78c1707ca0332015c97b0056008467f829f0932148447683e0805725ec2698003013a191401585a1001617841bf80450096121c035c5e718fd012e34d88090096013e24e803080970274321880707e603443f8404587c60272015c5e100160fa2010c4f709ea1384070802101aa006403b804b005601fc28086430b5601ac027888f125a246c022891f07ae062c1a582ab086230ba035c02101aa012c27b80770032037c424404b89ee008403b80d50032038400184f509c213140258349009e140432286430bde17f42d58361093211f419283c307aa32ec146806b001e255c621889e80d72ffc44a806d1191013e01084f701aa037c00c404b89ee035400c80df09ee035400c8045098a233444d804f034a096a024c2fb098a0f5c057832500962fca022c4c5098e37fc28d8d1c8043000c277857b008a213c01080490cce21b2024c4ef09ee13d402b885710460204420402189de1eac27b84f500ae030442b84e10092184430c81db10da022c00d8037089a0084420404989de1eac00785ff00920bac01b404989de215c26284991bfe11f43d48860808b011402480df09de13d402b84f7112605e42708667126e1fac00d83f314c211342d2866b02f9012602284ef09ea015c2bd84f709c2037c333801b089a01240bc80e301221fcc4a1815d042606cc04a804d01420864110848f00be01aa071c34702f2038c3ee881105f60fcc10586230871038e1a3817902ba2eec0ce85a50b3e163c2d584d1033e310c1f98217051a1e844714049912e22ac33383f30f7e03442cf8bba808b011427784f7114e12f44bd851910160a244b688dc808b012427784f500ae11c430e845302c20fbc2bd84c501c60d1c5338045126e12346ff40e389de13d402b8453098a299c4748942809313bc27a84f7097a305c3df848b00910386277850480f32a1c03c81c11511037e333808a81ab03540fb40d982520e1a06acc591b7a095c14b84f700860a246d280d5088212641a9869d0a32129c094899d134a09f44c040d5827a1562066c72b0199034e301852280fb11a403e85d881a313a43cf40cf895a148c1c18520819b31fc007409989ee0262063c4a5006103060bc882281470f7c38c40a185aa068203fc07f117e) (q (ReplayFast.packedGroup 5 0x149404b83df06b1001601880050a1a0e543718523004201cc329400592f600c402b8005011612640b4809f0036131423e82d7059a11ac5b78b5108662dc200dc08b006200a2002c03100ae00341f9801b00f6028c02e8025013a13ac11b8489000a09cc01580210af60154069848d08ee18b4312834700c500ae012803100ae028c03982cd010e05a4235803c803700c402b800d07e6006c03982cd0012028404a8d9118fd006e010803100ae006c0158053019609ca00dc03100ae0fcc244801b00ee0904026804f091a034a00dc03100ae13ac53080750b4a167c00486270b56006c621844d051a365c386403192f600c201ccd7905e500c62d78031040e011c0164031893a12b42338463001203242d7852f0d1e00341f8844d0062025c03582f31ae235e4082801900860f3c31b4031893a12b423380c90b5e14bc347800d08c60024226803105320a74139803918ce01e40f281fd004900e624e84ad08ce0a742d7829904e60844231897b058100c62d780c9093a01c43628039014a00c404b833305320844106868b04e6094c00640a58b5e00b410381df008f0abc11740098012011a051c0090181001e00480068143002419540578012015a04fc009065d02760048bae812b00243314087801219ea03dc0090d8d01de00486d480d7002438d40638012215a02ec00910450156004884e809f002443f404380121a92015c0090f7d009600487aa801b002401b8233001a009405d802a804b002406588e3006e08cc1b580430cce0092021c009001a00dc119802b808e03444bd8810801b002406588e3006e08cc006802b06d6009601288108057002406588e3006e00341b288aa801b00340398002801b0034001828d0012010402380370d9e37344a18811091a021c03d400d8012258401b84f70e5a08cc006851300060f3c00c8055069e204454986f905ba0bb41738047047a0594225823f07da2b32006c037001a0154011c0090016198a006c009006e0d8c6118811001605940234009801a002427d802301be13dc014c46b093235bc067400d813e00241fe8a13009d002601580a9013a19142d08009001a1b3c066400980561b3c004401f8886028c04b40098152027432285a1001a007c1f48bbb001a02a4004880900121a6c020806301921fc401880b1100d007e01580a9053a027432286470012134c66e85e100320a4c052400d80e600aa004c97b00ba01dc02180950c2e00ac0048d7900e2007c35180ad05ba307c350400980ba101c03b80950b420024243806b07d10026056802b001a0a7404e86430086185c20384d30bc2028416e8009005202961a782448013) (ReplayFast.packedGroup 4 0x7c24380310c12015a00fc01b0032003c1e7897b0022027400a84f700b6007c0068009090e1b6c018805707e6004e0598d068007005405d8015053a004c0018caf045d007639c82410ec9001e4ae886f1005000e0098007000600440188057001a002404f84530e29004e008801509ee007400984910886026c06c8718803b005400e8491018a00bc09b8386803b0054017813705fd001e00886cf000d004600a8d6f0975001e62c8015003a008c004803100ae006c00c809f000e0f3c2298010803b006c00a84f7006232bc284850b0eee0f84024401b802a006c6bc801c803f00340048043004201ea00dc0150176006c00f828b1b29004e009800d001207f403d401b803e05a400d806918f2019a00fc015003b0a7400f401b802a13dc14e80310102081400e801b0b821c6200dc01509ee0074067835706aa0a7428f801a802b0094002c005002a12942514025800a13bc28580cb04e10056002807d007200142778015094a00942ac4015800a1a44014802d12f6005403e89710cfe05a4013819902d200ec02c8337007e00aa01dc101007605a4015c2710fbd009e07c83330106009a014c4ef00de0142012c0b912fd00560d8800509de01841a7870b12fa06bc37b8015094a25fa010c16518fe16942cf862918e608cc044401b8042))) (q (ReplayFast.packedGroup 3 0x42e7800f02d1000600a800900060a74018808f00260034032801509ee00242858509195e01f4001801100360a740188067010235a412c825d028a003c048807f06ce0da402080350e0a000406e8093003e116415286b080030074000401f80be04d450640138242025a006c01500220a74006800f0a5a05542e7809902e5003e00a800909ee000c03e801b05161b3c41f808502d900361f8848709aa005427b8009195e01f4001801b003200c40b4808f001a00840d3800f079e004a006c00d079e003c0368800801b135428a863d0b521844066800d017e1e6c05b87ca801b000405b873a80130044006805b0012) (q (ReplayFast.packedGroup 2 0x4018800512f6002c23540018062005427b801b00320044004807d195e00040018037001a179c00383cf0026003c39e80a70f25004e1c787cd11be012c05b400f806e14241c483cf1b0a00ca006c03710121e3c4ac88db002e24fa001c0110036005414e84f7001e1b3c0224001802a002403e8011053a) (ReplayFast.packedGroup 0 0xa8001000601f425280c712e202340c082f28007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20328 : (runProg 6 (evenMask 217) (s20328,get4 s20328 0) p20328).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6013 := (m.poolC false [3, 43] [57] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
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
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h29 h30 h64 h76 h78 h84 h90 h93 h102 h104 h107 h120 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u120 (R u104 (R u102 Z2059 102) 104) 120)
  have u100 := (R u120 (R u104 (R u102 Z2068 102) 104) 120)
  have u112 := (R u120 (R u104 (R u102 Z2070 102) 104) 120)
  have u72 := (R u120 (R u104 (R u102 Z2072 102) 104) 120)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u110 := (R u126 (R u102 (R u78 Z2394 78) 102) 126)
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s20328 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5293 u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u7 Z1149 7),Z6785,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u121 Z2548 121),Z3739⟩,⟨⟨(R u78 Z290 78),(R (R Z5445 u100 100) u107 107),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R (R (R u29 Z1470 29) u30 30) u61 61),Z6964,(R (R (R u29 Z1470 29) u30 30) u61 61),(R (R (R u29 Z1470 29) u30 30) u61 61)⟩,(R (R Z2769 u118 118) u125 125),(R (R Z4024 u76 76) u112 112)⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R Z5683 u100 100),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1791,(R Z7253 u28 28),Z1791,Z1791⟩,(R (R Z3094 u28 28) u64 64),Z4570⟩,⟨⟨(R Z964 u84 84),Z6286,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2207,(R Z7588 u28 28),Z2207,Z2207⟩,Z3469,(R (R (R Z4869 u76 76) u107 107) u112 112)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5323 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z1194 20),Z6810,(R u20 Z1194 20),(R u20 Z1194 20)⟩,(R Z2608 u118 118),Z3784⟩,⟨⟨(R u7 Z340 7),(R Z5490 u112 112),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1600 u93 93),(R Z7072 u28 28),(R Z1600 u93 93),(R Z1600 u93 93)⟩,(R u127 Z2862 127),Z4240⟩,⟨⟨(R u71 Z739 71),Z5763,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1842,Z7407,Z1842,Z1842⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128),Z4686⟩,⟨⟨(R (R u20 Z994 20) u28 28),(R Z6554 u28 28),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨Z2254,(R Z7633 u28 28),Z2254,Z2254⟩,Z3564,(R (R Z5199 u90 90) u107 107)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5361 u90 90) u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1311 u28 28) u30 30),Z6837,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,Z2660,Z3854⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z5612,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R Z1656 u128 128),Z7127,(R Z1656 u128 128),(R Z1656 u128 128)⟩,(R u121 Z2952 121),(R Z4298 u90 90)⟩,⟨⟨(R u1 Z814 1),(R Z5805 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1996 7),Z7470,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3353,(R (R Z4784 u76 76) u90 90)⟩,⟨⟨Z1077,Z6727,Z1077,Z1077⟩,⟨Z2310,Z7716,Z2310,Z2310⟩,Z3618,(R Z5235 u100 100)⟩⟩,⟨⟨⟨Z163,(R Z5395 u90 90),Z163,Z163⟩,⟨Z1379,Z6862,Z1379,Z1379⟩,(R u20 Z2686 20),Z3879⟩,⟨⟨Z555,Z5645,Z555,Z555⟩,⟨(R Z1734 u38 38),Z7211,(R Z1734 u38 38),(R Z1734 u38 38)⟩,Z3018,Z4452⟩,⟨⟨(R u20 Z879 20),(R Z5848 u112 112),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z2159,Z7520,Z2159,Z2159⟩,Z3413,(R (R Z4829 u76 76) u107 107)⟩,⟨⟨Z1119,Z6757,Z1119,Z1119⟩,⟨(R (R (R Z2449 u103 103) u107 107) u112 112),Z7769,(R (R (R Z2449 u103 103) u107 107) u112 112),(R (R (R Z2449 u103 103) u107 107) u112 112)⟩,Z3661,Z5269⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5299,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z1165 71),Z6791,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2573,Z3758⟩,⟨⟨(R u7 Z305 7),(R Z5452 u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u126 (R u78 Z1542 78) 126),(R Z6982 u28 28),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,(R u62 Z2781 62),(R Z4034 u76 76)⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R (R Z5689 u100 100) u112 112),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R (R Z1817 u103 103) u107 107),Z7265,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,(R Z3118 u128 128),(R Z4602 u107 107)⟩,⟨⟨Z969,Z6370,Z969,Z969⟩,⟨Z2242,(R Z7593 u28 28),Z2242,Z2242⟩,Z3500,(R Z4881 u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5343 u90 90) u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u120 Z1212 120),Z6815,(R u120 Z1212 120),(R u120 Z1212 120)⟩,Z2616,Z3801⟩,⟨⟨(R u1 Z398 1),Z5501,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z7096,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u120 (R u104 Z2914 104) 120),(R Z4262 u90 90)⟩,⟨⟨(R u71 Z746 71),(R Z5770 u112 112),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1894 u38 38),Z7416,(R Z1894 u38 38),(R Z1894 u38 38)⟩,Z3319,Z4702⟩,⟨⟨(R u29 Z1038 29),Z6614,(R u29 Z1038 29),(R u29 Z1038 29)⟩,⟨Z2258,(R Z7648 u28 28),Z2258,Z2258⟩,Z3570,(R Z5204 u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5376 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1355,(R Z6844 u28 28),Z1355,Z1355⟩,Z2664,Z3861⟩,⟨⟨Z518,(R Z5619 u107 107),Z518,Z518⟩,⟨(R u1 Z1666 1),Z7156,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u121 Z2957 121),Z4318⟩,⟨⟨(R u65 Z843 65),(R Z5821 u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u57 Z2089 57),Z7490,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3373,(R (R (R Z4790 u76 76) u90 90) u107 107)⟩,⟨⟨Z1089,Z6741,Z1089,Z1089⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7739 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3635,Z5241⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5401 u90 90) u112 112),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1391,Z6867,Z1391,Z1391⟩,(R u120 Z2703 120),Z3955⟩,⟨⟨(R Z572 u28 28),(R (R Z5665 u100 100) u112 112),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u102 Z1744 102),Z7218,(R u102 Z1744 102),(R u102 Z1744 102)⟩,(R u57 Z3032 57),(R (R Z4478 u100 100) u107 107)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5958,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z2166,(R Z7530 u28 28),Z2166,Z2166⟩,Z3422,(R (R Z4839 u76 76) u100 100)⟩,⟨⟨(R Z1127 u118 118),Z6762,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R (R Z2479 u40 40) u64 64),Z7799,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,Z3668,Z5273⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5308,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z1172 71),(R Z6796 u28 28),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2582,Z3763⟩,⟨⟨(R u71 Z327 71),Z5469,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u29 Z1555 29),Z7018,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R Z2848 u56 56),(R Z4208 u100 100)⟩,⟨⟨(R u7 Z713 7),(R Z5696 u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1826,Z7275,Z1826,Z1826⟩,(R Z3123 u128 128),(R Z4650 u112 112)⟩,⟨⟨(R u20 Z976 20),Z6398,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z2246,Z7598,Z2246,Z2246⟩,Z3515,(R Z4892 u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5348 u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u57 Z1239 57),Z6822,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2629,Z3823⟩,⟨⟨(R u65 Z427 65),(R Z5590 u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1637,Z7101,Z1637,Z1637⟩,(R u57 Z2940 57),(R (R Z4278 u90 90) u107 107)⟩,⟨⟨Z758,Z5777,Z758,Z758⟩,⟨(R u104 (R u102 Z1951 102) 104),Z7437,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,Z3324,(R Z4769 u76 76)⟩,⟨⟨Z1053,Z6650,Z1053,Z1053⟩,⟨Z2262,(R Z7690 u28 28),Z2262,Z2262⟩,Z3589,Z5212⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z5383 u90 90) u107 107) u112 112),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1364 u28 28),Z6848,(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2669,Z3866⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z5630,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u65 Z1689 65),Z7181,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R u121 Z2964 121) u125 125),Z4352⟩,⟨⟨(R u65 Z851 65),Z5828,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u121 Z2117 121),Z7499,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3380,(R (R Z4794 u76 76) u90 90)⟩,⟨⟨Z1103,Z6748,Z1103,Z1103⟩,⟨(R u62 Z2354 62),(R Z7747 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3645,(R (R Z5249 u100 100) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5410 u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z6879,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,Z2731,(R Z3990 u76 76)⟩,⟨⟨(R u78 Z632 78),(R (R (R Z5673 u100 100) u107 107) u112 112),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u102 Z1757 102),Z7225,(R u102 Z1757 102),(R u102 Z1757 102)⟩,(R u121 Z3046 121),(R (R Z4488 u100 100) u112 112)⟩,⟨⟨Z917,Z6002,Z917,Z917⟩,⟨(R Z2185 u110 110),Z7566,(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3428,(R (R Z4844 u76 76) u100 100)⟩,⟨⟨(R u7 Z1135 7),(R Z6769 u28 28),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2512 57),Z7819,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3712,(R Z5279 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5318 u90 90) u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z1183 20),Z6806,(R u20 Z1183 20),(R u20 Z1183 20)⟩,Z2589,Z3778⟩,⟨⟨(R u7 Z335 7),(R Z5481 u112 112),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u127 Z1588 127),Z7042,(R u127 Z1588 127),(R u127 Z1588 127)⟩,(R u127 (R u120 Z2853 120) 127),(R Z4228 u112 112)⟩,⟨⟨(R u7 Z723 7),(R (R Z5754 u107 107) u112 112),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1833,Z7288,Z1833,Z1833⟩,(R (R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126) u128 128),(R Z4666 u112 112)⟩,⟨⟨(R u20 Z983 20),Z6442,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z2250,Z7614,Z2250,Z2250⟩,Z3531,(R Z5193 u90 90)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5356 u90 90) u100 100) u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u57 (R u29 Z1254 29) 57),Z6831,(R u57 (R u29 Z1254 29) 57),(R u57 (R u29 Z1254 29) 57)⟩,Z2637,Z3835⟩,⟨⟨(R Z461 u14 14),(R Z5596 u100 100),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1644,Z7120,Z1644,Z1644⟩,(R u57 Z2947 57),(R (R Z4288 u90 90) u112 112)⟩,⟨⟨(R Z779 u14 14),(R Z5790 u107 107),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u7 Z1990 7),(R Z7450 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3339,(R Z4778 u76 76)⟩,⟨⟨(R Z1073 u93 93),Z6718,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),(R Z7696 u28 28),(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,Z3613,Z5216⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5390 u90 90) u112 112),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1372,Z6856,Z1372,Z1372⟩,(R u20 Z2676 20),Z3875⟩,⟨⟨Z548,(R Z5636 u112 112),Z548,Z548⟩,⟨(R u65 Z1700 65),Z7199,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u62 (R u57 Z2972 57) 62),Z4432⟩,⟨⟨Z859,(R Z5839 u112 112),Z859,Z859⟩,⟨(R Z2131 u107 107),Z7513,(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3386,(R Z4807 u76 76)⟩,⟨⟨Z1110,Z6752,Z1110,Z1110⟩,⟨Z2403,(R Z7753 u28 28),Z2403,Z2403⟩,Z3653,(R Z5253 u100 100)⟩⟩,⟨⟨⟨Z247,(R Z5436 u112 112),Z247,Z247⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z6949 u28 28),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,(R Z2744 u61 61),(R Z4010 u76 76)⟩,⟨⟨(R u78 Z686 78),(R (R Z5678 u100 100) u107 107),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1770,Z7246,Z1770,Z1770⟩,(R u121 Z3059 121),(R Z4506 u100 100)⟩,⟨⟨(R u20 Z926 20),Z6138,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z2194,(R Z7578 u28 28),Z2194,Z2194⟩,Z3443,(R (R Z4861 u76 76) u112 112)⟩,⟨⟨(R u7 Z1143 7),Z6779,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2541 121),Z7849,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3719,Z5287⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z5294 u112 112),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u71 Z1158 71),Z6786,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u121 Z2550 121),Z3752⟩,⟨⟨(R u102 (R u78 Z291 78) 102),(R Z5446 u100 100),(R u102 (R u78 Z291 78) 102),(R u102 (R u78 Z291 78) 102)⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),Z6969,(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,(R (R Z2770 u118 118) u125 125),(R Z4026 u76 76)⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R Z5685 u100 100),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),(R Z7254 u28 28),(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,(R (R Z3097 u28 28) u64 64),(R (R Z4594 u107 107) u112 112)⟩,⟨⟨(R Z966 u84 84),Z6350,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2209,(R Z7589 u28 28),Z2209,Z2209⟩,Z3470,(R (R Z4870 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5325 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1196,Z6811,Z1196,Z1196⟩,(R Z2611 u118 118),Z3786⟩,⟨⟨(R u7 Z342 7),Z5494,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1606,Z7079,Z1606,Z1606⟩,(R u127 Z2866 127),Z4246⟩,⟨⟨(R u71 Z740 71),Z5766,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1844 u40 40),Z7409,(R Z1844 u40 40),(R Z1844 u40 40)⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128),Z4688⟩,⟨⟨(R (R u20 Z996 20) u28 28),(R Z6562 u28 28),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨Z2255,Z7634,Z2255,Z2255⟩,Z3566,(R Z5200 u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5373 u90 90) u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1312 u28 28),(R Z6840 u28 28),(R Z1312 u28 28),(R Z1312 u28 28)⟩,Z2661,Z3858⟩,⟨⟨Z503,Z5613,Z503,Z503⟩,⟨(R Z1657 u128 128),(R Z7133 u28 28),(R Z1657 u128 128),(R Z1657 u128 128)⟩,(R u121 Z2953 121),(R Z4300 u90 90)⟩,⟨⟨(R u1 Z817 1),(R Z5812 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1997 7),Z7472,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3355,(R (R Z4786 u76 76) u90 90)⟩,⟨⟨Z1079,Z6729,Z1079,Z1079⟩,⟨(R Z2316 u61 61),Z7728,(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3619,Z5237⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),(R (R Z5397 u90 90) u112 112),(R (R (R Z189 u72 72) u76 76) u100 100),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨Z1388,Z6863,Z1388,Z1388⟩,(R u120 Z2693 120),Z3881⟩,⟨⟨Z557,Z5648,Z557,Z557⟩,⟨(R Z1735 u38 38),Z7213,(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u57 Z3020 57),Z4462⟩,⟨⟨Z881,Z5855,Z881,Z881⟩,⟨Z2160,(R Z7524 u28 28),Z2160,Z2160⟩,Z3415,(R Z4830 u76 76)⟩,⟨⟨(R Z1124 u118 118),Z6758,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2461,Z7774,Z2461,Z2461⟩,Z3663,(R Z5270 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5301,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u71 Z1167 71),Z6793,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2576,Z3759⟩,⟨⟨(R u7 Z317 7),Z5465,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z6985,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,(R u62 Z2790 62),(R Z4042 u76 76)⟩,⟨⟨Z705,(R (R Z5691 u100 100) u112 112),Z705,Z705⟩,⟨Z1820,Z7270,Z1820,Z1820⟩,(R Z3119 u128 128),(R Z4604 u107 107)⟩,⟨⟨(R u20 Z971 20),Z6374,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z2243,(R Z7594 u28 28),Z2243,Z2243⟩,Z3505,(R (R Z4883 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5344 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u120 Z1217 120),Z6816,(R u120 Z1217 120),(R u120 Z1217 120)⟩,Z2619,Z3803⟩,⟨⟨(R u65 Z415 65),Z5504,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z7097 u28 28),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,(R u120 (R u104 Z2923 104) 120),(R (R Z4266 u90 90) u100 100)⟩,⟨⟨(R u71 Z748 71),(R Z5772 u112 112),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u102 Z1903 102),Z7419,(R u102 Z1903 102),(R u102 Z1903 102)⟩,Z3320,Z4704⟩,⟨⟨(R u29 Z1041 29),Z6622,(R u29 Z1041 29),(R u29 Z1041 29)⟩,⟨Z2259,(R Z7650 u28 28),Z2259,Z2259⟩,Z3572,(R Z5206 u90 90)⟩⟩,⟨⟨⟨Z88,(R Z5377 u90 90),Z88,Z88⟩,⟨Z1358,(R Z6845 u28 28),Z1358,Z1358⟩,Z2665,Z3862⟩,⟨⟨Z519,(R Z5625 u112 112),Z519,Z519⟩,⟨(R u1 Z1672 1),Z7161,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u121 Z2961 121),(R Z4322 u100 100)⟩,⟨⟨(R u65 Z845 65),Z5823,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u57 Z2095 57),(R Z7491 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3375,(R (R Z4791 u76 76) u90 90)⟩,⟨⟨(R Z1098 u30 30),Z6744,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7740 u28 28),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3637,Z5242⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5404 u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1392,Z6868,Z1392,Z1392⟩,(R (R Z2716 u84 84) u100 100),(R Z3982 u76 76)⟩,⟨⟨Z599,(R Z5666 u100 100),Z599,Z599⟩,⟨Z1746,Z7219,Z1746,Z1746⟩,(R u57 Z3033 57),(R (R Z4480 u100 100) u107 107)⟩,⟨⟨(R Z913 u84 84),Z5962,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2171,Z7537,Z2171,Z2171⟩,Z3424,(R (R (R Z4840 u76 76) u100 100) u107 107)⟩,⟨⟨(R Z1128 u118 118),Z6763,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R (R Z2480 u40 40) u64 64),Z7801,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,Z3670,Z5275⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5314 u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u71 Z1174 71),Z6799,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2584,Z3764⟩,⟨⟨(R u71 Z328 71),Z5471,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u29 Z1556 29),Z7020,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R (R Z2850 u56 56) u63 63),Z4216⟩,⟨⟨(R u7 Z714 7),(R Z5698 u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1827,Z7276,Z1827,Z1827⟩,(R u62 Z3191 62),(R Z4652 u112 112)⟩,⟨⟨(R u20 Z977 20),(R Z6410 u28 28),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z2247,Z7599,Z2247,Z2247⟩,Z3525,(R Z4894 u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5353 u90 90) u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u57 (R u29 Z1242 29) 57),Z6825,(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩,Z2632,Z3824⟩,⟨⟨(R u65 Z428 65),(R Z5592 u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1638,Z7105,Z1638,Z1638⟩,(R u57 Z2941 57),(R Z4282 u90 90)⟩,⟨⟨Z776,Z5779,Z776,Z776⟩,⟨(R u104 (R u102 Z1954 102) 104),Z7442,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,Z3326,(R Z4771 u76 76)⟩,⟨⟨Z1056,Z6694,Z1056,Z1056⟩,⟨(R (R (R Z2289 u100 100) u107 107) u112 112),(R Z7691 u28 28),(R (R (R Z2289 u100 100) u107 107) u112 112),(R (R (R Z2289 u100 100) u107 107) u112 112)⟩,Z3591,(R Z5213 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5384 u90 90) u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1365 u28 28),Z6849,(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R u20 Z2670 20),Z3868⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z5632 u112 112),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u65 Z1694 65),Z7189,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u62 (R u57 Z2966 57) 62),Z4362⟩,⟨⟨(R u65 Z853 65),Z5830,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u121 Z2119 121),Z7501,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3382,(R (R Z4795 u76 76) u90 90)⟩,⟨⟨Z1105,Z6749,Z1105,Z1105⟩,⟨(R u62 Z2360 62),(R Z7750 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3647,(R Z5250 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5413 u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1442 u84 84) u90 90),Z6880,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,Z2735,(R Z3998 u76 76)⟩,⟨⟨(R Z651 u93 93),(R (R Z5674 u100 100) u107 107),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R Z1762 u100 100),Z7231,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u121 Z3048 121),(R Z4492 u100 100)⟩,⟨⟨(R u20 Z918 20),Z6013,(R u20 Z918 20),(R u20 Z918 20)⟩,⟨Z2186,Z7567,Z2186,Z2186⟩,Z3430,(R (R Z4845 u76 76) u100 100)⟩,⟨⟨(R u7 Z1137 7),Z6772,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2518 57),Z7827,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3713,(R Z5283 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5319 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1184,Z6807,Z1184,Z1184⟩,Z2596,Z3780⟩,⟨⟨(R u7 Z336 7),Z5482,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u127 Z1589 127),(R Z7043 u28 28),(R u127 Z1589 127),(R u127 Z1589 127)⟩,(R u120 Z2855 120),Z4232⟩,⟨⟨(R u7 Z725 7),(R Z5755 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1834,Z7309,Z1834,Z1834⟩,(R u127 Z3254 127),(R Z4668 u112 112)⟩,⟨⟨(R u20 Z986 20),Z6446,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z2251,Z7616,Z2251,Z2251⟩,Z3534,(R Z5195 u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5357 u90 90) u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u121 Z1276 121),Z6832,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2639,Z3837⟩,⟨⟨(R Z462 u14 14),Z5609,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1649,Z7121,Z1649,Z1649⟩,(R (R u57 Z2948 57) u61 61),(R Z4292 u90 90)⟩,⟨⟨(R Z780 u14 14),(R Z5794 u107 107),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u7 Z1992 7),(R Z7451 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3341,(R Z4779 u76 76)⟩,⟨⟨(R Z1074 u93 93),Z6720,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R (R (R (R Z2293 u76 76) u100 100) u107 107) u112 112),Z7705,(R (R (R (R Z2293 u76 76) u100 100) u107 107) u112 112),(R (R (R (R Z2293 u76 76) u100 100) u107 107) u112 112)⟩,Z3614,Z5217⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5391 u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1373,Z6859,Z1373,Z1373⟩,Z2680,Z3876⟩,⟨⟨Z550,Z5639,Z550,Z550⟩,⟨(R u65 Z1701 65),Z7200,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u126 (R u121 Z2992 121) 126),(R Z4434 u107 107)⟩,⟨⟨Z864,(R Z5841 u112 112),Z864,Z864⟩,⟨Z2136,Z7514,Z2136,Z2136⟩,Z3388,(R Z4809 u76 76)⟩,⟨⟨Z1113,Z6753,Z1113,Z1113⟩,⟨Z2412,(R Z7757 u28 28),Z2412,Z2412⟩,Z3654,(R Z5254 u100 100)⟩⟩,⟨⟨⟨(R Z268 u14 14),Z5437,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z6960,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,Z2761,(R (R Z4014 u76 76) u107 107)⟩,⟨⟨(R u78 Z690 78),(R (R Z5680 u100 100) u112 112),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1773,(R Z7248 u28 28),Z1773,Z1773⟩,Z3071,(R Z4508 u100 100)⟩,⟨⟨Z928,(R Z6194 u28 28),Z928,Z928⟩,⟨Z2196,Z7581,Z2196,Z2196⟩,Z3445,(R Z4862 u76 76)⟩,⟨⟨(R u7 Z1145 7),Z6780,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2542 121),Z7851,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3722,Z5288⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z5296 u112 112),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z1161 71),Z6789,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u121 Z2551 121),Z3756⟩,⟨⟨(R u102 (R u78 Z293 78) 102),(R Z5448 u100 100),(R u102 (R u78 Z293 78) 102),(R u102 (R u78 Z293 78) 102)⟩,⟨(R (R (R u29 Z1472 29) u30 30) u61 61),Z6971,(R (R (R u29 Z1472 29) u30 30) u61 61),(R (R (R u29 Z1472 29) u30 30) u61 61)⟩,(R Z2771 u125 125),(R Z4030 u76 76)⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R (R Z5687 u100 100) u112 112),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z7255 u28 28),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,Z3107,(R Z4598 u107 107)⟩,⟨⟨(R Z967 u84 84),Z6354,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2210,(R Z7590 u28 28),Z2210,Z2210⟩,Z3471,(R (R Z4874 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5340 u90 90) u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1206 u56 56),Z6812,(R Z1206 u56 56),(R Z1206 u56 56)⟩,(R Z2612 u118 118),Z3787⟩,⟨⟨(R u1 Z389 1),Z5495,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1614,Z7080,Z1614,Z1614⟩,(R u120 (R u104 Z2910 104) 120),Z4248⟩,⟨⟨(R u71 Z742 71),(R Z5768 u112 112),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1871,Z7412,Z1871,Z1871⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128),Z4694⟩,⟨⟨Z1023,Z6594,Z1023,Z1023⟩,⟨Z2256,Z7636,Z2256,Z2256⟩,Z3568,(R (R Z5201 u90 90) u112 112)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5374 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z6841 u28 28),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,Z2662,Z3859⟩,⟨⟨Z514,Z5615,Z514,Z514⟩,⟨Z1659,Z7150,Z1659,Z1659⟩,(R u121 Z2955 121),(R Z4306 u90 90)⟩,⟨⟨(R u1 Z823 1),(R Z5817 u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2083,Z7483,Z2083,Z2083⟩,Z3359,(R (R (R Z4787 u76 76) u90 90) u100 100)⟩,⟨⟨Z1082,Z6737,Z1082,Z1082⟩,⟨(R Z2318 u61 61),(R Z7734 u28 28),(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3620,(R Z5238 u107 107)⟩⟩,⟨⟨⟨(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100),(R (R Z5398 u90 90) u112 112),(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100),(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100)⟩,⟨Z1389,Z6865,Z1389,Z1389⟩,Z2694,(R Z3895 u76 76)⟩,⟨⟨Z559,(R (R Z5663 u100 100) u107 107),Z559,Z559⟩,⟨Z1736,Z7216,Z1736,Z1736⟩,(R u57 Z3021 57),Z4464⟩,⟨⟨Z882,Z5858,Z882,Z882⟩,⟨Z2162,(R Z7527 u28 28),Z2162,Z2162⟩,Z3417,(R Z4832 u76 76)⟩,⟨⟨(R Z1125 u118 118),Z6760,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R (R Z2475 u40 40) u64 64),Z7780,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,Z3665,Z5271⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5303,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z1169 71),Z6794,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2579,Z3760⟩,⟨⟨(R u71 Z324 71),(R Z5466 u112 112),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1553,Z6990,Z1553,Z1553⟩,Z2825,(R Z4044 u76 76)⟩,⟨⟨(R u7 Z707 7),(R Z5693 u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1821,Z7272,Z1821,Z1821⟩,(R Z3120 u128 128),(R Z4614 u107 107)⟩,⟨⟨(R u20 Z973 20),Z6378,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2244,(R Z7595 u28 28),Z2244,Z2244⟩,Z3509,(R (R Z4887 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5345 u90 90) u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u120 Z1223 120),Z6817,(R u120 Z1223 120),(R u120 Z1223 120)⟩,Z2620,Z3805⟩,⟨⟨(R u65 Z418 65),(R Z5588 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z7099,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R Z4268 u90 90) u100 100)⟩,⟨⟨(R u71 Z749 71),Z5774,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u102 Z1905 102),Z7420,(R u102 Z1905 102),(R u102 Z1905 102)⟩,Z3321,Z4716⟩,⟨⟨Z1046,Z6638,Z1046,Z1046⟩,⟨Z2260,Z7671,Z2260,Z2260⟩,Z3574,Z5209⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5378 u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1361,(R Z6846 u28 28),Z1361,Z1361⟩,Z2666,Z3863⟩,⟨⟨Z531,Z5626,Z531,Z531⟩,⟨(R u1 Z1674 1),Z7168,(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R u121 Z2962 121),(R Z4334 u107 107)⟩,⟨⟨(R u65 Z847 65),Z5824,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u57 Z2099 57),Z7494,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3376,(R (R (R Z4792 u76 76) u90 90) u112 112)⟩,⟨⟨(R Z1101 u30 30),Z6745,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7741 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3641,Z5243⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5406 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1393,Z6870,Z1393,Z1393⟩,Z2719,(R (R Z3986 u76 76) u90 90)⟩,⟨⟨(R Z621 u14 14),(R Z5667 u100 100),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u102 Z1755 102),Z7220,(R u102 Z1755 102),(R u102 Z1755 102)⟩,(R u57 Z3034 57),(R Z4484 u100 100)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5990 u28 28),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2177,Z7548,Z2177,Z2177⟩,Z3425,(R (R (R Z4842 u76 76) u100 100) u112 112)⟩,⟨⟨Z1129,Z6765,Z1129,Z1129⟩,⟨Z2507,Z7813,Z2507,Z2507⟩,Z3707,(R Z5277 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5315 u90 90) u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z1175 71),Z6802,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2585,Z3775⟩,⟨⟨(R u71 Z330 71),(R Z5475 u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1558,Z7031,Z1558,Z1558⟩,(R Z2851 u63 63),Z4224⟩,⟨⟨(R u7 Z716 7),(R Z5700 u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1828,Z7277,Z1828,Z1828⟩,(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R Z4654 u112 112)⟩,⟨⟨(R u20 Z980 20),Z6422,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2248,Z7605,Z2248,Z2248⟩,Z3528,(R Z4896 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5354 u90 90) u100 100) u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u57 Z1245 57),(R Z6829 u28 28),(R u57 Z1245 57),(R u57 Z1245 57)⟩,Z2634,Z3830⟩,⟨⟨Z440,(R Z5593 u100 100),Z440,Z440⟩,⟨Z1640,Z7106,Z1640,Z1640⟩,(R u57 Z2945 57),(R Z4284 u90 90)⟩,⟨⟨Z777,Z5781,Z777,Z777⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z7446 u28 28),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,Z3333,(R (R Z4772 u76 76) u100 100)⟩,⟨⟨(R Z1070 u93 93),Z6710,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R (R (R (R Z2290 u76 76) u100 100) u107 107) u112 112),(R Z7693 u28 28),(R (R (R (R Z2290 u76 76) u100 100) u107 107) u112 112),(R (R (R (R Z2290 u76 76) u100 100) u107 107) u112 112)⟩,Z3594,Z5214⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5386 u90 90) u107 107),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1368,Z6852,Z1368,Z1368⟩,Z2674,Z3873⟩,⟨⟨(R Z545 u107 107),(R Z5633 u112 112),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u65 Z1695 65),(R Z7192 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u62 (R u57 Z2970 57) 62),Z4364⟩,⟨⟨(R u65 Z854 65),Z5833,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u121 Z2126 121),(R Z7502 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3384,(R (R Z4797 u76 76) u90 90)⟩,⟨⟨Z1107,Z6750,Z1107,Z1107⟩,⟨Z2401,(R Z7751 u28 28),Z2401,Z2401⟩,Z3649,(R (R Z5251 u100 100) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5431 u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1443 u76 76) u90 90),Z6883,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,(R Z2740 u61 61),(R (R Z4002 u76 76) u100 100)⟩,⟨⟨(R u78 Z681 78),(R (R Z5675 u100 100) u107 107),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1765,Z7240,Z1765,Z1765⟩,(R u127 (R u121 Z3055 121) 127),(R Z4494 u100 100)⟩,⟨⟨(R u20 Z919 20),Z6014,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R Z2187 u110 110),(R Z7568 u28 28),(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3434,(R (R Z4847 u76 76) u100 100)⟩,⟨⟨(R u7 Z1139 7),Z6775,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2535 121),Z7828,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3715,(R Z5285 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5320 u90 90) u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z1187 20),(R Z6808 u28 28),(R u20 Z1187 20),(R u20 Z1187 20)⟩,Z2602,Z3782⟩,⟨⟨(R u7 Z337 7),Z5486,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u127 Z1597 127),Z7050,(R u127 Z1597 127),(R u127 Z1597 127)⟩,(R u127 (R u120 Z2856 120) 127),Z4236⟩,⟨⟨(R u71 Z733 71),(R Z5759 u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1838,(R Z7322 u28 28),Z1838,Z1838⟩,(R u127 Z3256 127),Z4674⟩,⟨⟨(R u20 Z989 20),Z6486,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z2252,Z7627,Z2252,Z2252⟩,Z3550,(R (R Z5196 u90 90) u100 100)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5358 u90 90) u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u121 Z1277 121),Z6835,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2645,Z3840⟩,⟨⟨(R u78 Z473 78),(R Z5610 u112 112),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R Z1654 u128 128),Z7122,(R Z1654 u128 128),(R Z1654 u128 128)⟩,(R u121 Z2949 121),(R Z4294 u90 90)⟩,⟨⟨(R u78 Z787 78),(R (R Z5800 u107 107) u112 112),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨(R u7 Z1993 7),Z7461,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3351,(R Z4780 u76 76)⟩,⟨⟨(R Z1075 u93 93),(R Z6721 u28 28),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),Z7708,(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,Z3615,Z5218⟩⟩,⟨⟨⟨Z141,(R Z5392 u90 90),Z141,Z141⟩,⟨Z1375,Z6860,Z1375,Z1375⟩,(R u20 Z2681 20),Z3877⟩,⟨⟨Z551,Z5641,Z551,Z551⟩,⟨Z1712,Z7202,Z1712,Z1712⟩,(R u126 (R u121 Z2996 121) 126),Z4446⟩,⟨⟨(R u20 Z875 20),(R Z5843 u112 112),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z2151,Z7515,Z2151,Z2151⟩,Z3390,(R Z4811 u76 76)⟩,⟨⟨Z1114,(R Z6754 u28 28),Z1114,Z1114⟩,⟨(R Z2427 u63 63),(R Z7763 u28 28),(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3656,(R Z5256 u100 100)⟩⟩,⟨⟨⟨(R (R Z269 u14 14) u38 38),Z5439,(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨(R u29 Z1461 29),(R Z6961 u28 28),(R u29 Z1461 29),(R u29 Z1461 29)⟩,(R (R Z2766 u118 118) u125 125),(R Z4018 u76 76)⟩,⟨⟨(R u78 Z692 78),(R Z5681 u100 100),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1787,(R Z7249 u28 28),Z1787,Z1787⟩,(R Z3092 u64 64),(R Z4562 u112 112)⟩,⟨⟨Z943,Z6202,Z943,Z943⟩,⟨Z2198,Z7584,Z2198,Z2198⟩,Z3446,(R Z4866 u76 76)⟩,⟨⟨(R u7 Z1146 7),Z6782,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u121 Z2544 121),Z3735,Z5290⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z5298,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z1163 71),Z6790,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2560,Z3757⟩,⟨⟨(R u7 Z304 7),(R Z5449 u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u126 Z1541 126),(R Z6972 u28 28),(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u62 Z2777 62),(R Z4032 u76 76)⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R (R Z5688 u100 100) u112 112),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R (R (R Z1816 u100 100) u103 103) u107 107),Z7258,(R (R (R Z1816 u100 100) u103 103) u107 107),(R (R (R Z1816 u100 100) u103 103) u107 107)⟩,Z3117,(R Z4600 u107 107)⟩,⟨⟨(R Z968 u84 84),(R Z6362 u28 28),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2212,(R Z7591 u28 28),Z2212,Z2212⟩,Z3472,(R Z4877 u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5342 u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1210,Z6814,Z1210,Z1210⟩,Z2613,Z3789⟩,⟨⟨(R u1 Z392 1),Z5497,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z7095,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u120 Z2911 120),(R Z4254 u90 90)⟩,⟨⟨(R u71 Z745 71),(R Z5769 u112 112),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1893 u38 38),(R Z7413 u28 28),(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128),Z4696⟩,⟨⟨(R u29 Z1032 29),Z6602,(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨Z2257,Z7637,Z2257,Z2257⟩,Z3569,(R Z5202 u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5375 u90 90) u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1341,(R Z6842 u28 28),Z1341,Z1341⟩,Z2663,Z3860⟩,⟨⟨Z515,(R Z5617 u107 107),Z515,Z515⟩,⟨(R u1 Z1663 1),Z7154,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 Z2956 121),(R Z4308 u90 90)⟩,⟨⟨(R u65 Z840 65),(R Z5818 u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u57 Z2086 57),Z7484,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3372,(R (R Z4789 u76 76) u90 90)⟩,⟨⟨Z1088,(R Z6738 u28 28),Z1088,Z1088⟩,⟨Z2336,(R Z7737 u28 28),Z2336,Z2336⟩,Z3633,(R Z5240 u112 112)⟩⟩,⟨⟨⟨Z194,(R (R Z5399 u90 90) u112 112),Z194,Z194⟩,⟨Z1390,Z6866,Z1390,Z1390⟩,(R u120 Z2697 120),(R Z3939 u107 107)⟩,⟨⟨Z564,(R Z5664 u100 100),Z564,Z564⟩,⟨(R u102 Z1743 102),(R Z7217 u28 28),(R u102 Z1743 102),(R u102 Z1743 102)⟩,(R u57 Z3022 57),(R Z4476 u100 100)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5864,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2164,(R Z7529 u28 28),Z2164,Z2164⟩,Z3420,(R Z4836 u76 76)⟩,⟨⟨(R Z1126 u118 118),Z6761,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z2477 u64 64),Z7792,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3666,Z5272⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5305,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z1171 71),Z6795,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2581,Z3762⟩,⟨⟨(R u71 Z325 71),Z5467,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u29 Z1554 29),(R Z6999 u28 28),(R u29 Z1554 29),(R u29 Z1554 29)⟩,Z2837,Z4202⟩,⟨⟨(R u7 Z710 7),(R Z5694 u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1822,Z7274,Z1822,Z1822⟩,Z3121,Z4628⟩,⟨⟨(R u20 Z974 20),Z6394,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z2245,(R Z7596 u28 28),Z2245,Z2245⟩,Z3512,(R Z4890 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5346 u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1229 u72 72) u84 84),(R Z6819 u28 28),(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,Z2623,Z3806⟩,⟨⟨(R u65 Z424 65),(R (R Z5589 u100 100) u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1634,Z7100,Z1634,Z1634⟩,(R u57 Z2939 57),(R Z4274 u90 90)⟩,⟨⟨(R u71 Z751 71),Z5775,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1923 u103 103),Z7421,(R Z1923 u103 103),(R Z1923 u103 103)⟩,Z3323,(R (R Z4768 u76 76) u90 90)⟩,⟨⟨Z1050,Z6646,Z1050,Z1050⟩,⟨Z2261,(R Z7689 u28 28),Z2261,Z2261⟩,Z3579,(R Z5210 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5380 u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1363 u28 28),(R Z6847 u28 28),(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2668,Z3864⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z5627,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u1 Z1675 1),Z7172,(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R u121 Z2963 121),Z4350⟩,⟨⟨(R u65 Z849 65),Z5826,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u121 Z2115 121),Z7497,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3378,(R (R Z4793 u76 76) u90 90)⟩,⟨⟨(R Z1102 u30 30),Z6746,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u62 Z2351 62),(R Z7746 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3642,(R Z5248 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5408 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1427,Z6878,Z1427,Z1427⟩,Z2722,(R (R Z3988 u76 76) u90 90)⟩,⟨⟨(R u78 Z629 78),(R Z5670 u100 100),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u102 Z1756 102),Z7223,(R u102 Z1756 102),(R u102 Z1756 102)⟩,(R u127 (R u121 Z3045 121) 127),(R (R Z4486 u100 100) u112 112)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5998,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z2183 u110 110),Z7550,(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3427,(R (R Z4843 u76 76) u100 100)⟩,⟨⟨(R u7 Z1132 7),Z6766,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2509 57),Z7814,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3708,(R (R Z5278 u107 107) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5317 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1182,Z6804,Z1182,Z1182⟩,Z2586,Z3776⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u103 103),(R Z5479 u107 107),(R (R (R u71 Z333 71) u72 72) u103 103),(R (R (R u71 Z333 71) u72 72) u103 103)⟩,⟨(R u127 Z1586 127),Z7032,(R u127 Z1586 127),(R u127 Z1586 127)⟩,(R u120 Z2852 120),(R Z4226 u112 112)⟩,⟨⟨(R u7 Z722 7),(R Z5703 u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1832,Z7287,Z1832,Z1832⟩,(R u126 Z3206 126),(R Z4658 u112 112)⟩,⟨⟨(R u20 Z982 20),Z6434,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z2249,Z7608,Z2249,Z2249⟩,Z3530,(R Z4899 u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5355 u90 90) u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u57 (R u29 Z1248 29) 57),Z6830,(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,Z2635,Z3833⟩,⟨⟨Z456,(R Z5594 u100 100),Z456,Z456⟩,⟨Z1643,Z7107,Z1643,Z1643⟩,(R u57 Z2946 57),(R (R Z4286 u90 90) u112 112)⟩,⟨⟨Z778,Z5784,Z778,Z778⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),(R Z7449 u28 28),(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,Z3337,(R Z4776 u76 76)⟩,⟨⟨Z1072,Z6714,Z1072,Z1072⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),(R Z7695 u28 28),(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,Z3596,(R Z5215 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5388 u90 90) u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1369,Z6854,Z1369,Z1369⟩,(R u20 Z2675 20),Z3874⟩,⟨⟨Z547,(R Z5634 u112 112),Z547,Z547⟩,⟨(R u65 Z1698 65),Z7198,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u62 (R u57 Z2971 57) 62),(R Z4422 u100 100)⟩,⟨⟨(R u65 Z856 65),(R Z5838 u112 112),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u121 Z2128 121),(R Z7512 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3385,(R (R Z4801 u76 76) u100 100)⟩,⟨⟨Z1108,Z6751,Z1108,Z1108⟩,⟨Z2402,(R Z7752 u28 28),Z2402,Z2402⟩,Z3651,(R Z5252 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5433,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z6888,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,(R Z2741 u61 61),(R (R Z4004 u76 76) u100 100)⟩,⟨⟨(R u78 Z684 78),(R (R Z5676 u100 100) u107 107),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1767,Z7241,Z1767,Z1767⟩,(R u127 (R u121 Z3057 121) 127),(R Z4498 u100 100)⟩,⟨⟨(R u20 Z922 20),Z6022,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R Z2188 u110 110),Z7569,(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3441,(R (R Z4859 u76 76) u107 107)⟩,⟨⟨(R u7 Z1141 7),Z6777,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2538 121),Z7838,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3716,Z5286⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5321 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z1193 20),Z6809,(R u20 Z1193 20),(R u20 Z1193 20)⟩,(R Z2607 u118 118),Z3783⟩,⟨⟨(R u7 Z339 7),(R Z5488 u112 112),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u127 Z1598 127),Z7051,(R u127 Z1598 127),(R u127 Z1598 127)⟩,(R u127 (R u120 Z2860 120) 127),Z4238⟩,⟨⟨(R u71 Z736 71),Z5762,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1839 u40 40),Z7323,(R Z1839 u40 40),(R Z1839 u40 40)⟩,(R u127 Z3257 127),Z4676⟩,⟨⟨(R (R u20 Z992 20) u28 28),(R Z6542 u28 28),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z2253,Z7628,Z2253,Z2253⟩,Z3563,(R Z5198 u90 90)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5359 u90 90) u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1310 u28 28) u30 30),Z6836,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,Z2646,Z3841⟩,⟨⟨(R u78 Z484 78),Z5611,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R Z1655 u128 128),Z7126,(R Z1655 u128 128),(R Z1655 u128 128)⟩,(R u121 Z2951 121),(R Z4296 u90 90)⟩,⟨⟨(R (R (R Z809 u72 72) u76 76) u112 112),(R Z5803 u107 107),(R (R (R Z809 u72 72) u76 76) u112 112),(R (R (R Z809 u72 72) u76 76) u112 112)⟩,⟨(R u7 Z1995 7),Z7466,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3352,(R Z4782 u76 76)⟩,⟨⟨Z1076,Z6724,Z1076,Z1076⟩,⟨Z2295,Z7714,Z2295,Z2295⟩,Z3616,Z5220⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z5393 u90 90),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1378,Z6861,Z1378,Z1378⟩,(R u20 Z2682 20),Z3878⟩,⟨⟨Z553,Z5643,Z553,Z553⟩,⟨Z1726,Z7204,Z1726,Z1726⟩,(R u126 (R u121 Z2997 121) 126),Z4450⟩,⟨⟨(R u20 Z877 20),(R Z5845 u112 112),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z2157,Z7518,Z2157,Z2157⟩,Z3412,(R (R Z4826 u76 76) u100 100)⟩,⟨⟨Z1116,Z6756,Z1116,Z1116⟩,⟨(R u127 Z2443 127),(R Z7764 u28 28),(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3658,(R Z5268 u107 107)⟩⟩,⟨⟨⟨(R (R Z271 u14 14) u38 38),Z5441,(R (R Z271 u14 14) u38 38),(R (R Z271 u14 14) u38 38)⟩,⟨(R (R (R u29 Z1469 29) u30 30) u61 61),Z6962,(R (R (R u29 Z1469 29) u30 30) u61 61),(R (R (R u29 Z1469 29) u30 30) u61 61)⟩,(R (R Z2767 u118 118) u125 125),(R (R Z4022 u76 76) u112 112)⟩,⟨⟨(R u78 Z695 78),(R Z5682 u100 100),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1788,(R Z7250 u28 28),Z1788,Z1788⟩,(R (R Z3093 u28 28) u64 64),(R Z4564 u112 112)⟩,⟨⟨Z958,Z6206,Z958,Z958⟩,⟨Z2204,Z7586,Z2204,Z2204⟩,Z3449,(R (R Z4868 u76 76) u107 107)⟩,⟨⟨(R u7 Z1148 7),(R Z6783 u28 28),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u121 Z2547 121),Z3737,(R Z5292 u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20328 ok20328)
