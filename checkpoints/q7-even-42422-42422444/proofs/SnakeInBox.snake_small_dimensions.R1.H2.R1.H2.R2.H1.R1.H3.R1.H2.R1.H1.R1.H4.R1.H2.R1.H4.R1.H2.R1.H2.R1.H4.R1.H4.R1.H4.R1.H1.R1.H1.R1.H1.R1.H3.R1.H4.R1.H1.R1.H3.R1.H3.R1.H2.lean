import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1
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
private def s37012 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408225) (lf 1071957877390688292) (lf 90117)) (node (lf 12013854883) (lf 9371900838335818137628) (lf 12013854883) (lf 12013854883)) (node (lf 13758980291) (lf 7896125297933001785398) (lf 13758980291) (lf 13758980291)) (node (lf 9076870067985174806694) (lf 134703463465030) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 106507) (lf 9060122664) (lf 106507) (lf 106507)) (node (lf 97318390243469) (lf 1008923970718318632) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698569875) (lf 1144031961552699450) (lf 14698569875) (lf 14698569875)) (node (lf 132507124990128) (lf 828753600028393480) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1812111379) (lf 131948912001035) (lf 1812111379) (lf 1812111379)) (node (lf 11437512784544503578662) (lf 9150539918246993887276) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101272279) (lf 1080980466318344264) (lf 15101272279) (lf 15101272279)) (node (lf 140204243271902) (lf 828753600296828940) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 85232590957989897477251082) (lf 7822194192156302082076) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1144019871287591070) (lf 1117004865827602484) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 140202699579551) (lf 9372063005305799114848) (lf 140202699579551) (lf 140202699579551)) (node (lf 3408169) (lf 828759098526138390) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1597573) (lf 3244399) (lf 7969849215037097885734) (lf 1597573)) (node (lf 1026915284114751620) (lf 94561892663336) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1695823) (lf 8855446061760190873654) (lf 1695823) (lf 1695823)) (node (lf 130857723248810) (lf 8190984947447971807240) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 112711552868493) (lf 94561892663307) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449468971) (lf 981879282806980652) (lf 7449468971) (lf 7449468971)) (node (lf 1761367) (lf 1144040757645852730) (lf 1761367) (lf 1761367)) (node (lf 1728691) (lf 909828288926007304) (lf 1728691) (lf 1728691))) (node (node (lf 10182836931262867980292) (lf 123151745351691) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 135802505322663) (lf 954863182198259764) (lf 135802505322663) (lf 135802505322663)) (node (lf 121510733373595) (lf 1117024657037197384) (lf 121510733373595) (lf 121510733373595)) (node (lf 3383707) (lf 5682272796012252938260) (lf 3383707) (lf 3383707))) (node (node (lf 2214830101) (lf 1026906483658752028) (lf 2214830101) (lf 2214830101)) (node (lf 1663171) (lf 1144031961552699444) (lf 1663171) (lf 1663171)) (node (lf 15101313244) (lf 1103463281961631756) (lf 15101313244) (lf 15101313244)) (node (lf 3359031) (lf 855768595756744730) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2483134469) (lf 3424633) (lf 8191327243009885143088) (lf 2483134469)) (node (lf 819750800901554310) (lf 117653515960360) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 16040845519) (lf 1144019866924613690) (lf 16040845519) (lf 16040845519)) (node (lf 62129856897071) (lf 6051207670890045292552) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1187979) (lf 119852807651339) (lf 1187979) (lf 1187979)) (node (lf 35737416605737) (lf 918828887084318764) (lf 35737416605737) (lf 35737416605737)) (node (lf 122610110881943) (lf 9150503900445091135552) (lf 122610110881943) (lf 122610110881943)) (node (lf 17114800375) (lf 6124985642184786214924) (lf 17114800375) (lf 17114800375))) (node (node (lf 10256777044239291965446) (lf 1008926172358901850) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 11584834533905444192282) (lf 126450682773556) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 15101304989) (lf 9371909876321398472788) (lf 15101304989) (lf 15101304989)) (node (lf 3260687) (lf 855765297221861396) (lf 3260687) (lf 3260687))) (node (node (lf 2080595991) (lf 918820090991296540) (lf 2080595991) (lf 2080595991)) (node (lf 116561924341892) (lf 1080990361923141684) (lf 116561924341892) (lf 116561924341892)) (node (lf 195719848542244) (lf 134702523645972) (lf 195719848542244) (lf 195719848542244)) (node (lf 3457353) (lf 972867685371379744) (lf 3457353) (lf 3457353)))) (node (node (node (lf 581639) (lf 112159246352395) (lf 581639) (lf 581639)) (node (lf 10994520702001000833034) (lf 131948912001064) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 1728595) (lf 1080976068271767610) (lf 1728595) (lf 1728595)) (node (lf 140203907735727) (lf 101164196823048) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1140957193) (lf 1026920779659116598) (lf 1140957193) (lf 1140957193)) (node (lf 1080961229026328720) (lf 8486367059599694495788) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1777753) (lf 8486511185782886891584) (lf 1777753) (lf 1777753)) (node (lf 16712130745) (lf 828747003226963980) (lf 16712130745) (lf 16712130745))) (node (node (lf 14564139159) (lf 819740897712603164) (lf 14564139159) (lf 14564139159)) (node (lf 69823350956079) (lf 116553870278708) (lf 69823350956079) (lf 69823350956079)) (node (lf 105785658223678075989245982) (lf 9150593984532266614870) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3277083) (lf 7969849205141493235732) (lf 3277083) (lf 3277083))) (node (node (lf 10625756950164884652048) (lf 9371810766343270563868) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1035941177349128326) (lf 864791188845625398) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13208400242012121219110) (lf 134705073340448) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3473749) (lf 999907975236206624) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 548871) (lf 3375461) (lf 8191246171619522560036) (lf 548871)) (node (lf 8338730055520019054755) (lf 8486484144393913319452) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14698504387) (lf 8855355989767643299894) (lf 14698504387) (lf 14698504387)) (node (lf 16712081637) (lf 1103512763877933126) (lf 16712081637) (lf 16712081637))) (node (node (lf 1155211) (lf 3892641803) (lf 1155211) (lf 1155211)) (node (lf 792728653582860428) (lf 1026943867054456872) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 186922882998354) (lf 1080983764853276730) (lf 186922882998354) (lf 186922882998354)) (node (lf 811091) (lf 7969741112153366380552) (lf 811091) (lf 811091))) (node (node (lf 10134659219) (lf 105557948628999) (lf 10134659219) (lf 10134659219)) (node (lf 101717107957927) (lf 8855419034664868462636) (lf 101717107957927) (lf 101717107957927)) (node (lf 16711885013) (lf 1008923970718318664) (lf 16711885013) (lf 16711885013)) (node (lf 1148553160883421374) (lf 7969759128750899150860) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 711654513434574986) (lf 8412490002516081475612) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 35738356162593) (lf 1008922871206674484) (lf 35738356162593) (lf 35738356162593)) (node (lf 9371954918371161129118) (lf 1103464381204840456) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3195179) (lf 891813891356016662) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1204363) (lf 3342703) (lf 8191327237512327004198) (lf 1204363)) (node (lf 1368103) (lf 954857684640038952) (lf 1368103) (lf 1368103)) (node (lf 909391) (lf 9371981917422762115126) (lf 909391) (lf 909391)) (node (lf 1974509) (lf 6051198663690790535176) (lf 1974509) (lf 1974509))) (node (node (lf 6346382602072256233604) (lf 100059182432267) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11879702699) (lf 1080958476085526572) (lf 11879702699) (lf 11879702699)) (node (lf 52232641470487) (lf 954868679756546112) (lf 52232641470487) (lf 52232641470487)) (node (lf 2007253) (lf 7305766411889671651336) (lf 2007253) (lf 2007253))) (node (node (lf 14295408787) (lf 136348502523976) (lf 14295408787) (lf 14295408787)) (node (lf 9076653869361651925142) (lf 1035927976698888244) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 120410684874907) (lf 8265123241897275113548) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260681) (lf 6051225691885624573972) (lf 3260681) (lf 3260681))) (node (node (lf 121506572230797) (lf 1144000075715215388) (lf 121506572230797) (lf 121506572230797)) (node (lf 14161600707) (lf 1080983764853276724) (lf 14161600707) (lf 14161600707)) (node (lf 6913040483) (lf 1103473177566429196) (lf 6913040483) (lf 6913040483)) (node (lf 3522871) (lf 828753601236353050) (lf 3522871) (lf 3522871)))) (node (node (node (lf 11074084997) (lf 3539321) (lf 972886383511928902) (lf 11074084997)) (node (lf 8486322024707295297670) (lf 126450682724392) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6510190665) (lf 119852807815226) (lf 6510190665) (lf 6510190665)) (node (lf 69826438291503) (lf 7305586267904576503816) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1695889) (lf 125351036878859) (lf 1695889) (lf 1695889)) (node (lf 91880723694654925561987088) (lf 1008900880973905964) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 122609976631447) (lf 8412670166292385923136) (lf 122609976631447) (lf 122609976631447)) (node (lf 17114783975) (lf 7010429357724455305228) (lf 17114783975) (lf 17114783975))) (node (node (lf 12282224791) (lf 1035951068658057312) (lf 12282224791) (lf 12282224791)) (node (lf 483357) (lf 105557948629044) (lf 483357) (lf 483357)) (node (lf 8265136760400524181660) (lf 8486511196778003169364) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3195157) (lf 828752501322055700) (lf 3195157) (lf 3195157))) (node (node (lf 6375596055) (lf 1008892084880883740) (lf 6375596055) (lf 6375596055)) (node (lf 125358554316932) (lf 1144046255204073524) (lf 125358554316932) (lf 125358554316932)) (node (lf 15369789605) (lf 1103473178237517846) (lf 15369789605) (lf 15369789605)) (node (lf 3244363) (lf 891803990382395424) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1630343) (lf 126452897726475) (lf 1630343) (lf 1630343)) (node (lf 783720904639398026) (lf 1008911876090232872) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5704933395) (lf 981901273039798330) (lf 5704933395) (lf 5704933395)) (node (lf 17114718415) (lf 972852292208558088) (lf 17114718415) (lf 17114718415))) (node (node (lf 2214731785) (lf 105557411708939) (lf 2214731785) (lf 2214731785)) (node (lf 3691421747) (lf 918828887084433452) (lf 3691421747) (lf 3691421747)) (node (lf 53332287348809) (lf 8855464081656258527296) (lf 53332287348809) (lf 53332287348809)) (node (lf 2007261) (lf 738667307118886924) (lf 2007261) (lf 2007261))) (node (node (lf 14564139145) (lf 954848888546983964) (lf 14564139145) (lf 14564139145)) (node (lf 69823216672815) (lf 125351037042740) (lf 69823216672815) (lf 69823216672815)) (node (lf 123710025195679) (lf 8412724223781565628506) (lf 123710025195679) (lf 123710025195679)) (node (lf 3244321) (lf 8781541973183208931348) (lf 3244321) (lf 3244321))) (node (node (lf 1335331) (lf 1035913683047874588) (lf 1335331) (lf 1335331)) (node (lf 5973286983) (lf 8265006136212335362102) (lf 5973286983) (lf 5973286983)) (node (lf 15504007335) (lf 1103490771363348516) (lf 15504007335) (lf 15504007335)) (node (lf 3424599) (lf 828753601907441700) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 286739) (lf 3506533) (lf 7305703377987562766374) (lf 286739)) (node (lf 55528357437477) (lf 8855446047466539712540) (lf 55528357437477) (lf 55528357437477)) (node (lf 182524098199564) (lf 8855392018564662329398) (lf 182524098199564) (lf 182524098199564)) (node (lf 16644882660) (lf 630578716770140168) (lf 16644882660) (lf 16644882660))) (node (node (lf 1155085) (lf 116557292929064) (lf 1155085) (lf 1155085)) (node (lf 1062946280693858444) (lf 1144050653250650152) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 186922882998292) (lf 1035951066443415610) (lf 186922882998292) (lf 186922882998292)) (node (lf 2007267) (lf 7305676339897124077576) (lf 2007267) (lf 2007267))) (node (node (lf 10403111059) (lf 1144019866924613643) (lf 10403111059) (lf 10403111059)) (node (lf 135802505339063) (lf 9150593961442522431532) (lf 135802505339063) (lf 135802505339063)) (node (lf 52232909840411) (lf 1008926169741606984) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260675) (lf 855785093665898508) (lf 3260675) (lf 3260675))) (node (node (lf 981871590588432522) (lf 85765799706652) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 12953567416) (lf 1117009263874179124) (lf 12953567416) (lf 12953567416)) (node (lf 6510338137) (lf 1103473177297993736) (lf 6510338137) (lf 6510338137)) (node (lf 3391789) (lf 8191210135125922136086) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1597587) (lf 3482023) (lf 7969885246033140170794) (lf 1597587)) (node (lf 56628003266595) (lf 1116987273641295912) (lf 56628003266595) (lf 56628003266595)) (node (lf 6375989319) (lf 954868679756480570) (lf 6375989319) (lf 6375989319)) (node (lf 16175177957) (lf 7010429355525432049672) (lf 16175177957) (lf 16175177957))) (node (node (lf 139275) (lf 105557411659787) (lf 139275) (lf 139275)) (node (lf 11745452199) (lf 7084369473998944649260) (lf 11745452199) (lf 11745452199)) (node (lf 65426780905495) (lf 1080969471201968192) (lf 65426780905495) (lf 65426780905495)) (node (lf 8121147479) (lf 8191246156226359771144) (lf 8121147479) (lf 8121147479))) (node (node (lf 14295408773) (lf 963886874261880843) (lf 14295408773) (lf 14295408773)) (node (lf 12953526455) (lf 105557411708980) (lf 12953526455) (lf 12953526455)) (node (lf 990912328639266970) (lf 9150593979034708475980) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3195149) (lf 828747003763834900) (lf 3195149) (lf 3195149))) (node (node (lf 120956816408716) (lf 7896026204447548293148) (lf 120956816408716) (lf 120956816408716)) (node (lf 14295867587) (lf 1035951066443415604) (lf 14295867587) (lf 14295867587)) (node (lf 15369789603) (lf 1103500665357533196) (lf 15369789603) (lf 15369789603)) (node (lf 3350935) (lf 999900282681540634) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1155205) (lf 3359103) (lf 999917876880851032) (lf 1155205)) (node (lf 26940786647049) (lf 100059450884136) (lf 26940786647049) (lf 26940786647049)) (node (lf 6510157841) (lf 131948912115770) (lf 6510157841) (lf 6510157841)) (node (lf 110621361578709332299202606) (lf 693629111553441800) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1302663) (lf 136347495333899) (lf 1302663) (lf 1302663)) (node (lf 132503030849709) (lf 1116987273641410604) (lf 132503030849709) (lf 132503030849709)) (node (lf 135804653068439) (lf 8265105220901695832128) (lf 135804653068439) (lf 135804653068439)) (node (lf 16577781943) (lf 8191020978444014092300) (lf 16577781943) (lf 16577781943))) (node (node (lf 118209782145171) (lf 1144037459715145824) (lf 118209782145171) (lf 118209782145171)) (node (lf 434221) (lf 981890277923356724) (lf 434221) (lf 434221)) (node (lf 69825498701911) (lf 9372062998708729348180) (lf 69825498701911) (lf 69825498701911)) (node (lf 3211543) (lf 7305658332095684329492) (lf 3211543) (lf 3211543))) (node (node (lf 14966579355) (lf 1116978477548388380) (lf 14966579355) (lf 14966579355)) (node (lf 56630687899719) (lf 918834384642457654) (lf 56630687899719) (lf 56630687899719)) (node (lf 1876133) (lf 1103472078994309146) (lf 1876133) (lf 1876133)) (node (lf 3211601) (lf 891809487940616224) (lf 3211601) (lf 3211601)))) (node (node (node (lf 9740061023700435124228) (lf 85771235524636) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 24741897609229) (lf 123151745351720) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430150867) (lf 1117009263874179130) (lf 14430150867) (lf 14430150867)) (node (lf 9372026984762097385646) (lf 6272631650169745866760) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 270353) (lf 112155286781963) (lf 270353) (lf 270353)) (node (lf 12282388627) (lf 1116987273641525292) (lf 12282388627) (lf 12282388627)) (node (lf 66526963769429) (lf 9150666030031676768320) (lf 66526963769429) (lf 66526963769429)) (node (lf 69826438225983) (lf 855760899175350284) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 972878684649324680) (lf 1116978477548240924) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 140200686117047) (lf 139646433034292) (lf 140200686117047) (lf 140200686117047)) (node (lf 140202833862863) (lf 9371972930014716657754) (lf 140202833862863) (lf 140202833862863)) (node (lf 3195173) (lf 891795194289324054) (lf 3195173) (lf 3195173))) (node (node (lf 2886000675) (lf 8265060165114212745244) (lf 2886000675) (lf 2886000675)) (node (lf 1477229061188665352) (lf 9150449851752004452406) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 16577781959) (lf 1103512761596231716) (lf 16577781959) (lf 16577781959)) (node (lf 3359067) (lf 7969759141945038684196) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1106053) (lf 3424615) (lf 909828290939273254) (lf 1106053)) (node (lf 125905692565667) (lf 9371981903129110954012) (lf 125905692565667) (lf 125905692565667)) (node (lf 121509793849485) (lf 9371909859828724056118) (lf 121509793849485) (lf 121509793849485)) (node (lf 16040878251) (lf 6493884492663606050824) (lf 16040878251) (lf 16040878251))) (node (node (lf 81000834017446539126980612) (lf 131950455947304) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4228259887) (lf 94562832252972) (lf 4228259887) (lf 4228259887)) (node (lf 14832836821) (lf 1080989262411497530) (lf 14832836821) (lf 14832836821)) (node (lf 2023635) (lf 8191147077034557440008) (lf 2023635) (lf 2023635))) (node (node (lf 14161240211) (lf 117653516124167) (lf 14161240211) (lf 14161240211)) (node (lf 105015642841255) (lf 100059450884148) (lf 105015642841255) (lf 105015642841255)) (node (lf 1558295504352788506) (lf 1117015860944044104) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3449251) (lf 7969849200743446724620) (lf 3449251) (lf 3449251))) (node (node (lf 2214830107) (lf 954848888547082268) (lf 2214830107) (lf 2214830107)) (node (lf 5033746499) (lf 1026938369496236084) (lf 5033746499) (lf 5033746499)) (node (lf 1585320401457315872) (lf 1103490769484300296) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3309873) (lf 738675003700281370) (lf 3309873) (lf 3309873)))) (node (node (node (lf 872488965) (lf 3506547) (lf 999900284157935664) (lf 872488965)) (node (lf 88859811084653856798556166) (lf 105557411659816) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14966972619) (lf 1026926274868150330) (lf 14966972619) (lf 14966972619)) (node (lf 15906676909) (lf 8191020976244990836744) (lf 15906676909) (lf 15906676909))) (node (node (lf 385055) (lf 112155286732811) (lf 385055) (lf 385055)) (node (lf 16040452263) (lf 8855256905078282829868) (lf 16040452263) (lf 16040452263)) (node (lf 119311441748167) (lf 8043699256020504772672) (lf 119311441748167) (lf 119311441748167)) (node (lf 8523800631) (lf 5534689831825006821388) (lf 8523800631) (lf 8523800631))) (node (node (lf 47830836371475) (lf 1080980467862077524) (lf 47830836371475) (lf 47830836371475)) (node (lf 136352328261814) (lf 117653516009524) (lf 136352328261814) (lf 136352328261814)) (node (lf 14832853197) (lf 9372062994310682837068) (lf 14832853197) (lf 14832853197)) (node (lf 3326221) (lf 738671705165398036) (lf 3326221) (lf 3326221))) (node (node (lf 2214846491) (lf 9150404801462079504412) (lf 2214846491) (lf 2214846491)) (node (lf 14295867525) (lf 1035953265466703924) (lf 14295867525) (lf 14295867525)) (node (lf 1859779) (lf 1103466581033435156) (lf 1859779) (lf 1859779)) (node (lf 3227975) (lf 747687700647411744) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1105927) (lf 3473791) (lf 8191327255104513048646) (lf 1105927)) (node (lf 1333091880732491784) (lf 105557411708968) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 12396716463577138528272) (lf 963882476215304250) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 16175194319) (lf 7969687068957837836296) (lf 16175194319) (lf 16175194319))) (node (node (lf 1695903) (lf 100064886734902) (lf 1695903) (lf 1695903)) (node (lf 132503030833297) (lf 7822284272944942678060) (lf 132503030833297) (lf 132503030833297)) (node (lf 9076798002144061571222) (lf 8412697187890150195264) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 25233924214) (lf 7969669056758351577100) (lf 25233924214) (lf 25233924214))) (node (node (lf 12416376981) (lf 1117024658043895920) (lf 12416376981) (lf 12416376981)) (node (lf 35738356244535) (lf 1080969471201902644) (lf 35738356244535) (lf 35738356244535)) (node (lf 69825364418639) (lf 8855419057754612645974) (lf 69825364418639) (lf 69825364418639)) (node (lf 3326231) (lf 7305703368091958116372) (lf 3326231) (lf 3326231))) (node (node (lf 999903581552459926) (lf 8412580074508629049372) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 98531217821735768159698950) (lf 1026920777309962294) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 56631493189671) (lf 134701985955872) (lf 56631493189671) (lf 56631493189671)) (node (lf 3342673) (lf 891817184522125344) (lf 3342673) (lf 3342673)))) (node (node (node (lf 9740205152083120300038) (lf 963856091224653852) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 97318390292645) (lf 963886874261880872) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698602707) (lf 1026938369496236090) (lf 14698602707) (lf 14698602707)) (node (lf 16175194349) (lf 7305649318299359805448) (lf 16175194349) (lf 16175194349))) (node (node (lf 11879456905) (lf 119856096297018) (lf 11879456905) (lf 11879456905)) (node (lf 1499191) (lf 7896161321232462676012) (lf 1499191) (lf 1499191)) (node (lf 123709622509781) (lf 963886874261880904) (lf 123709622509781) (lf 123709622509781)) (node (lf 140204310388959) (lf 6493992581253686394892) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 50031738724379) (lf 774704901707366428) (lf 50031738724379) (lf 50031738724379)) (node (lf 140200551833759) (lf 1008918473160097844) (lf 140200551833759) (lf 140200551833759)) (node (lf 122610245099679) (lf 9371972933313251541088) (lf 122610245099679) (lf 122610245099679)) (node (lf 3227943) (lf 7305649325995941199894) (lf 3227943) (lf 3227943))) (node (node (lf 11476967587) (lf 7896161312436369653788) (lf 11476967587) (lf 11476967587)) (node (lf 12175256455500821782538) (lf 1008906378532159542) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 127008828350631) (lf 134702523826218) (lf 127008828350631) (lf 127008828350631)) (node (lf 3244383) (lf 855785095276511268) (lf 3244383) (lf 3244383)))))) (node (node (node (node (node (lf 155653) (lf 3440993) (lf 7305766427282834440228) (lf 155653)) (node (lf 15235080355) (lf 8043744272225569259548) (lf 15235080355) (lf 15235080355)) (node (lf 14698520779) (lf 8043699250522946633782) (lf 14698520779) (lf 14698520779)) (node (lf 16175128805) (lf 134704671424600) (lf 16175128805) (lf 16175128805))) (node (node (lf 221195) (lf 3489988619) (lf 221195) (lf 221195)) (node (lf 130304007577765) (lf 1117010363385823272) (lf 130304007577765) (lf 130304007577765)) (node (lf 8043744303020015894674) (lf 1008926169741606970) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 974947) (lf 7010510420318724866056) (lf 974947) (lf 974947))) (node (node (lf 3422724115) (lf 136347495383051) (lf 3422724115) (lf 3422724115)) (node (lf 11437512784544503578646) (lf 8265105209906579554348) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16711885015) (lf 1117009263874179144) (lf 16711885015) (lf 16711885015)) (node (lf 140204243271870) (lf 7305658327697637818380) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 85232590957989897410068490) (lf 7895981168451274506268) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9371810785588483047582) (lf 1144026463994478644) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 9371954918371161194702) (lf 9372063008604333998182) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3457321) (lf 7305703369191469744150) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1204359) (lf 3260783) (lf 8191210143922015158310) (lf 1204359)) (node (lf 125355399856260) (lf 864785690750451752) (lf 125355399856260) (lf 125355399856260)) (node (lf 647243) (lf 9150593966940080570422) (lf 647243) (lf 647243)) (node (lf 130857723052202) (lf 5534689829625983565832) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 95118293049477) (lf 94567328596012) (lf 95118293049477) (lf 95118293049477)) (node (lf 4228243495) (lf 1008900880973856812) (lf 4228243495) (lf 4228243495)) (node (lf 52232775721031) (lf 1117024657037197370) (lf 52232775721031) (lf 52232775721031)) (node (lf 1108019663920054450) (lf 972878683709308936) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10182981046450943836164) (lf 125353386082376) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 135802505322647) (lf 963870381587218484) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610245066955) (lf 1144046255204073544) (lf 122610245066955) (lf 122610245066955)) (node (lf 3178761) (lf 6051207677487115059220) (lf 3178761) (lf 3178761))) (node (node (lf 2214830093) (lf 1035913683047710748) (lf 2214830093) (lf 2214830093)) (node (lf 1728707) (lf 1008926169741606964) (lf 1728707) (lf 1728707)) (node (lf 15101313240) (lf 1103464381473275916) (lf 15101313240) (lf 15101313240)) (node (lf 3408183) (lf 891797393312579610) (lf 3408183) (lf 3408183)))) (node (node (node (lf 2483200005) (lf 3449251) (lf 999903583229689918) (lf 2483200005)) (node (lf 1035923583015338118) (lf 119852807651368) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5302231113) (lf 112155286896698) (lf 5302231113) (lf 5302231113)) (node (lf 69826572574799) (lf 6124994647185017716744) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1187975) (lf 119856096297012) (lf 1187975) (lf 1187975)) (node (lf 62125695672361) (lf 954857684640153644) (lf 62125695672361) (lf 62125695672361)) (node (lf 135804250415303) (lf 9371864829330008408128) (lf 135804250415303) (lf 135804250415303)) (node (lf 16712130791) (lf 6272559594774731063308) (lf 16712130791) (lf 16712130791))) (node (node (lf 84023517546408279781031942) (lf 1035947770123173978) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 532539) (lf 131948912001076) (lf 532539) (lf 532539)) (node (lf 14832804045) (lf 8855419056655101018196) (lf 14832804045) (lf 14832804045)) (node (lf 3293455) (lf 891794094777696276) (lf 3293455) (lf 3293455))) (node (node (lf 4228112411) (lf 954848888547131420) (lf 4228112411) (lf 4228112411)) (node (lf 125358017364100) (lf 1117019159478976564) (lf 125358017364100) (lf 125358017364100)) (node (lf 195719848542244) (lf 1103490770289606676) (lf 195719848542244) (lf 195719848542244)) (node (lf 3490121) (lf 999889283538255904) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1122439) (lf 116557292929035) (lf 1122439) (lf 1122439)) (node (lf 10994520702000933650442) (lf 136347495383080) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 5839167571) (lf 1117004865827602490) (lf 5839167571) (lf 5839167571)) (node (lf 17114718439) (lf 855758700152094728) (lf 17114718439) (lf 17114718439))) (node (node (lf 2214731789) (lf 1035927978913873974) (lf 2214731789) (lf 2214731789)) (node (lf 1080969475564880016) (lf 8855301941074556616748) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 53332287348821) (lf 8855446067257749012544) (lf 53332287348821) (lf 53332287348821)) (node (lf 16711884985) (lf 7010456379322219577356) (lf 16711884985) (lf 16711884985))) (node (node (lf 12416360585) (lf 85765799608348) (lf 12416360585) (lf 12416360585)) (node (lf 34638576148527) (lf 117653516124212) (lf 34638576148527) (lf 34638576148527)) (node (lf 123710025195735) (lf 9371954913417183887446) (lf 123710025195735) (lf 123710025195735)) (node (lf 3326235) (lf 7453376399873705295892) (lf 3326235) (lf 3326235))) (node (node (lf 87046201075363972919820304) (lf 918820090991411228) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1035945575395639430) (lf 7527136373262611120182) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13208400238163494748198) (lf 1103473179177041956) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3490133) (lf 972888576092618784) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 155659) (lf 3391845) (lf 8191327236412815376420) (lf 155659)) (node (lf 1351717) (lf 9150566931048665137180) (lf 1351717) (lf 1351717)) (node (lf 8043708269824413548682) (lf 9150503894947532996662) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 136355549855972) (lf 5460866824533992112136) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 1269899) (lf 105562176487464) (lf 1269899) (lf 1269899)) (node (lf 1062946280693907620) (lf 1117015860944044072) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1531272257522515988) (lf 1117012562409111610) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 811059) (lf 8191102041038283653128) (lf 811059) (lf 811059))) (node (node (lf 10403094675) (lf 105562176553024) (lf 10403094675) (lf 10403094675)) (node (lf 101717107957911) (lf 8412724198492798189612) (lf 101717107957911) (lf 101717107957911)) (node (lf 16711950553) (lf 1080981565829988424) (lf 16711950553) (lf 16711950553)) (node (lf 3162371) (lf 828759097855049740) (lf 3162371) (lf 3162371))) (node (node (lf 8043492070650799079562) (lf 9150359765465805717532) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115691389105) (lf 1026937269984591924) (lf 106115691389105) (lf 106115691389105)) (node (lf 9371954918370892693662) (lf 1103466580228128776) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3244331) (lf 999900282413105174) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1335435) (lf 3375473) (lf 8781650069469870669862) (lf 1335435)) (node (lf 30239724216359) (lf 1008900880973791272) (lf 30239724216359) (lf 30239724216359)) (node (lf 5302214727) (lf 9372062982216054931510) (lf 5302214727) (lf 5302214727)) (node (lf 1941733) (lf 6124985639985762959368) (lf 1941733) (lf 1941733))) (node (node (lf 7526974222789667537028) (lf 100064886702132) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11879702695) (lf 1116987273641361452) (lf 11879702695) (lf 11879702695)) (node (lf 47834326425623) (lf 981890277923422272) (lf 47834326425623) (lf 47834326425623)) (node (lf 2023543) (lf 7969849198544423469064) (lf 2023543) (lf 2023543))) (node (node (lf 117108525670547) (lf 139647037456456) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076626847213796245654) (lf 1080963973643681844) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 999920078253867210) (lf 9150566957436944203852) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3293449) (lf 6125012668180596998164) (lf 3293449) (lf 3293449))) (node (node (lf 121506572181645) (lf 819740897981153308) (lf 121506572181645) (lf 121506572181645)) (node (lf 15235342531) (lf 1117012562409111604) (lf 15235342531) (lf 15235342531)) (node (lf 15504023779) (lf 1103475376589717516) (lf 15504023779) (lf 15504023779)) (node (lf 3391803) (lf 828759098794573850) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1122437) (lf 3187075) (lf 999907981276201030) (lf 1122437)) (node (lf 26940786663461) (lf 131948911951912) (lf 26940786663461) (lf 26940786663461)) (node (lf 7583932489) (lf 123151745351738) (lf 7583932489) (lf 7583932489)) (node (lf 13503584177088541540430) (lf 7969669054559328321544) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 1302667) (lf 126452897726516) (lf 1302667) (lf 1302667)) (node (lf 91882494582086001678942224) (lf 1026915279751823404) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 118211661586583) (lf 9150539929242110165056) (lf 118211661586583) (lf 118211661586583)) (node (lf 17114783959) (lf 7305577262904345001996) (lf 17114783959) (lf 17114783959))) (node (node (lf 14429708439) (lf 1080987064931844192) (lf 14429708439) (lf 14429708439)) (node (lf 532533) (lf 918839882200645684) (lf 532533) (lf 532533)) (node (lf 1826911) (lf 9150593983432754987092) (lf 1826911) (lf 1826911)) (node (lf 3227925) (lf 7305649324896429572116) (lf 3227925) (lf 3227925))) (node (node (lf 6375858207) (lf 1026906483658801180) (lf 6375858207) (lf 6375858207)) (node (lf 1630279) (lf 1144050653250650164) (lf 1630279) (lf 1630279)) (node (lf 15369789605) (lf 134702523662358) (lf 15369789605) (lf 15369789605)) (node (lf 3342667) (lf 972868784883023904) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1122313) (lf 131950455947275) (lf 1122313) (lf 1122313)) (node (lf 1417261) (lf 1026926274868150312) (lf 1417261) (lf 1417261)) (node (lf 6107619411) (lf 1008922871206674490) (lf 6107619411) (lf 6107619411)) (node (lf 17114718383) (lf 999873890375434248) (lf 17114718383) (lf 17114718383))) (node (node (lf 3288473609) (lf 9060286522) (lf 3288473609) (lf 3288473609)) (node (lf 3959857203) (lf 954857684640268332) (lf 3959857203) (lf 3959857203)) (node (lf 66526963769431) (lf 9371972915721065496640) (lf 66526963769431) (lf 66526963769431)) (node (lf 1941725) (lf 747674506507845644) (lf 1941725) (lf 1941725))) (node (node (lf 101165137297544) (lf 981870486713860124) (lf 101165137297544) (lf 101165137297544)) (node (lf 96114251527134608588390430) (lf 126450682888244) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 123710025162959) (lf 9150593986731289870426) (lf 123710025162959) (lf 123710025162959)) (node (lf 3277089) (lf 693636808134836246) (lf 3277089) (lf 3277089))) (node (node (lf 2617548835) (lf 1080949679992668188) (lf 2617548835) (lf 2617548835)) (node (lf 4899528713) (lf 8412580088802280210486) (lf 4899528713) (lf 4899528713)) (node (lf 16577847527) (lf 1103492970386636836) (lf 16577847527) (lf 16577847527)) (node (lf 3490135) (lf 7305658340891777351716) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 548883) (lf 3539301) (lf 7969786164642314584102) (lf 548883)) (node (lf 55528894308389) (lf 9150593952646429409308) (lf 55528894308389) (lf 55528894308389)) (node (lf 14832738507) (lf 9150539923744552026166) (lf 14832738507) (lf 14832738507)) (node (lf 16644964582) (lf 6051162634893771505672) (lf 16644964582) (lf 16644964582))) (node (node (lf 42334217805837) (lf 117656804573224) (lf 42334217805837) (lf 42334217805837)) (node (lf 1433647) (lf 819749693805723692) (lf 1433647) (lf 1433647)) (node (lf 14564368595) (lf 1080987063388209210) (lf 14564368595) (lf 14564368595)) (node (lf 2007251) (lf 828759097586614280) (lf 2007251) (lf 2007251))) (node (node (lf 12013723795) (lf 112159246352456) (lf 12013723795) (lf 12013723795)) (node (lf 101717107859607) (lf 8855464070661142249516) (lf 101717107859607) (lf 101717107859607)) (node (lf 1558297154224275530) (lf 1035947767908483144) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3285391) (lf 891813890684928012) (lf 3285391) (lf 3285391))) (node (node (lf 1286173) (lf 864776894657495068) (lf 1286173) (lf 1286173)) (node (lf 12953567408) (lf 1144030862041055284) (lf 12953567408) (lf 12953567408)) (node (lf 53332690018337) (lf 1103475376321282056) (lf 53332690018337) (lf 53332690018337)) (node (lf 3440941) (lf 7453376400973216923670) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1597603) (lf 3359091) (lf 855785096081817648) (lf 1597603)) (node (lf 56628540137507) (lf 1144008871808172072) (lf 56628540137507) (lf 56628540137507)) (node (lf 7449731143) (lf 963875879145439290) (lf 7449731143) (lf 7449731143)) (node (lf 16175177933) (lf 7305577260705321746440) (lf 16175177933) (lf 16175177933))) (node (node (lf 385041) (lf 9060286516) (lf 385041) (lf 385041)) (node (lf 12819226795) (lf 819749695013699628) (lf 12819226795) (lf 12819226795)) (node (lf 103367511432038939215151174) (lf 1116998268757803072) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8121147447) (lf 8781541966586139164680) (lf 8121147447) (lf 8121147447))) (node (node (lf 117108525670533) (lf 1008922873824018516) (lf 117108525670533) (lf 117108525670533)) (node (lf 136902151184567) (lf 4832313396) (lf 136902151184567) (lf 136902151184567)) (node (lf 999919527894007962) (lf 8855473095452583051340) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3244301) (lf 7010456383720266088468) (lf 3244301) (lf 3244301))) (node (node (lf 990878240020267148) (lf 8264961085922410414108) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15369609411) (lf 1080987063388209204) (lf 15369609411) (lf 15369609411)) (node (lf 1892579) (lf 1103503963892465676) (lf 1892579) (lf 1892579)) (node (lf 3547567) (lf 7969885237237047148570) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074183301) (lf 3383707) (lf 7969885257028256448574) (lf 11074183301)) (node (lf 1333091880732508196) (lf 864791188308672552) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 7583899665) (lf 136347495497786) (lf 7583899665) (lf 7583899665)) (node (lf 13503584176538181550126) (lf 6125012661583527231496) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1433735) (lf 136348770959412) (lf 1433735) (lf 1433735)) (node (lf 132504104607919) (lf 1144008871808286764) (lf 132504104607919) (lf 132504104607919)) (node (lf 135804116066455) (lf 9150548936441364922432) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577650871) (lf 8781316788803793485836) (lf 16577650871) (lf 16577650871))) (node (node (lf 118209782210711) (lf 1035953267681312868) (lf 118209782210711) (lf 118209782210711)) (node (lf 434205) (lf 1008911876090232884) (lf 434205) (lf 434205)) (node (lf 53332690001951) (lf 8265123247394833252438) (lf 53332690001951) (lf 53332690001951)) (node (lf 3227927) (lf 7969741118750436147220) (lf 3227927) (lf 3227927))) (node (node (lf 12819095703) (lf 1144000075715264540) (lf 12819095703) (lf 12819095703)) (node (lf 98530627489893313900199942) (lf 954863182198292534) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906676901) (lf 1103490770692259866) (lf 15906676901) (lf 15906676901)) (node (lf 3244369) (lf 972874282441244704) (lf 3244369) (lf 3244369)))) (node (node (node (lf 9740205138888510980100) (lf 85765799510027) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3020251149) (lf 136347495497768) (lf 3020251149) (lf 3020251149)) (node (lf 14698586323) (lf 1144030862041055290) (lf 14698586323) (lf 14698586323)) (node (lf 1974385) (lf 6493992579054663139336) (lf 1974385) (lf 1974385))) (node (node (lf 401425) (lf 116553870163979) (lf 401425) (lf 401425)) (node (lf 100067571941522) (lf 8265060173910305767468) (lf 100067571941522) (lf 100067571941522)) (node (lf 66526426865737) (lf 9372062987713613070400) (lf 66526426865737) (lf 66526426865737)) (node (lf 1720444884563640414) (lf 891789696731185164) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 118759605059720) (lf 1144000075715117084) (lf 118759605059720) (lf 118759605059720)) (node (lf 140200686117039) (lf 954875276826345524) (lf 140200686117039) (lf 140200686117039)) (node (lf 140202833862815) (lf 8855473103149164445786) (lf 140202833862815) (lf 140202833862815)) (node (lf 3309861) (lf 972859988789952534) (lf 3309861) (lf 3309861))) (node (node (lf 6644097059) (lf 8412634117704157593628) (lf 6644097059) (lf 6644097059)) (node (lf 1663051) (lf 918834384642572342) (lf 1663051) (lf 1663051)) (node (lf 16577781927) (lf 134702523793446) (lf 16577781927) (lf 16577781927)) (node (lf 3391835) (lf 828759099465662500) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1138821) (lf 3457383) (lf 972878685722574886) (lf 1138821)) (node (lf 125905692565637) (lf 9372062967922403770396) (lf 125905692565637) (lf 125905692565637)) (node (lf 14832738445) (lf 8265123229802647207990) (lf 14832738445) (lf 14832738445)) (node (lf 16040681643) (lf 828739306377019400) (lf 16040681643) (lf 16040681643))) (node (node (lf 95117487743109) (lf 94561490010123) (lf 95117487743109) (lf 95117487743109)) (node (lf 7449485359) (lf 918828887084269612) (lf 7449485359) (lf 7449485359)) (node (lf 14564368533) (lf 1117018059967332410) (lf 14564368533) (lf 14564368533)) (node (lf 2023603) (lf 8781442887394336833544) (lf 2023603) (lf 2023603))) (node (node (lf 7748434236364146507923) (lf 117656804573256) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015642841239) (lf 864791188308672564) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610379350219) (lf 1144037459110920264) (lf 122610379350219) (lf 122610379350219)) (node (lf 3482023) (lf 7969885229540465754124) (lf 3482023) (lf 3482023))) (node (node (lf 15944730714125) (lf 963856087936040988) (lf 15944730714125) (lf 15944730714125)) (node (lf 5570617411) (lf 1035945568885194804) (lf 5570617411) (lf 5570617411)) (node (lf 123710025212121) (lf 1103500665089097736) (lf 123710025212121) (lf 123710025212121)) (node (lf 3391797) (lf 747682203089240090) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1409359877) (lf 3252619) (lf 7305766433879904206896) (lf 1409359877)) (node (lf 88859811120685952419553286) (lf 4832264232) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 16040714443) (lf 1035933474257109050) (lf 16040714443) (lf 16040714443)) (node (lf 15906480301) (lf 8781316786604770230280) (lf 15906480301) (lf 15906480301))) (node (node (lf 647199) (lf 116553870114827) (lf 647199) (lf 647199)) (node (lf 16040583343) (lf 9371765739143089799212) (lf 16040583343) (lf 16040583343)) (node (lf 119311441748119) (lf 8265060184905422045248) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986798679) (lf 5682263784414951669772) (lf 7986798679) (lf 7986798679))) (node (node (lf 10256632915856606773254) (lf 1008923973335646294) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 4228341787) (lf 119852807700532) (lf 4228341787) (lf 4228341787)) (node (lf 14832853149) (lf 8265105231896812109908) (lf 14832853149) (lf 14832853149)) (node (lf 3162383) (lf 747678904554356756) (lf 3162383) (lf 3162383))) (node (node (lf 2214846487) (lf 9371765730346996776988) (lf 2214846487) (lf 2214846487)) (node (lf 15369609349) (lf 1080989262411497524) (lf 15369609349) (lf 15369609349)) (node (lf 1859747) (lf 134700106776596) (lf 1859747) (lf 1859747)) (node (lf 3260743) (lf 792723697592205344) (lf 3260743) (lf 3260743)))) (node (node (node (lf 73735) (lf 3506559) (lf 8191327257303536304202) (lf 73735)) (node (lf 1400875) (lf 4832313384) (lf 1400875) (lf 1400875)) (node (lf 12396716473472877428752) (lf 981896874993221690) (lf 12396716473472877428752) (lf 12396716473472877428752)) (node (lf 16175194287) (lf 738665108095631368) (lf 16175194287) (lf 16175194287))) (node (node (lf 1695919) (lf 100064618414134) (lf 1695919) (lf 1695919)) (node (lf 132504104607889) (lf 8043645201829859950636) (lf 132504104607889) (lf 132504104607889)) (node (lf 9076770979996205891734) (lf 8855419045659984740416) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 206716307161176) (lf 6051225687487578062860) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 14563860629) (lf 1144046255808168048) (lf 14563860629) (lf 14563860629)) (node (lf 69823350956091) (lf 1116998268757737524) (lf 69823350956091) (lf 69823350956091)) (node (lf 105784551419033653416149022) (lf 9150566962934502342742) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3162395) (lf 7969786154746709934100) (lf 3162395) (lf 3162395))) (node (node (lf 35736342749213) (lf 8486367050803601473564) (lf 35736342749213) (lf 35736342749213)) (node (lf 127008023044291) (lf 1035927976698921014) (lf 127008023044291) (lf 127008023044291)) (node (lf 61029808136231) (lf 16443179040) (lf 61029808136231) (lf 61029808136231)) (node (lf 3375445) (lf 972881979022753824) (lf 3375445) (lf 3375445)))) (node (node (node (lf 9731907717) (lf 1008892087498440732) (lf 9731907717) (lf 9731907717)) (node (lf 97318390292621) (lf 1008922871206674472) (lf 97318390292621) (lf 97318390292621)) (node (lf 14430134467) (lf 1035945568885194810) (lf 14430134467) (lf 14430134467)) (node (lf 132507192107185) (lf 7969732104954111623176) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 96766755176584) (lf 123154631229498) (lf 96766755176584) (lf 96766755176584)) (node (lf 30239992635415) (lf 8265096202707324796972) (lf 30239992635415) (lf 30239992635415)) (node (lf 136903762043093) (lf 981901273039798344) (lf 136903762043093) (lf 136903762043093)) (node (lf 140204310388927) (lf 828752500785184780) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 50031738740763) (lf 7084324429206577840156) (lf 50031738740763) (lf 50031738740763)) (node (lf 864796144030826654) (lf 1026932871938015284) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 140202699612367) (lf 8855473106447699329120) (lf 140202699612367) (lf 140202699612367)) (node (lf 3260711) (lf 7969732112650693017622) (lf 3260711) (lf 3260711))) (node (node (lf 12013838499) (lf 8043735265026314502172) (lf 12013838499) (lf 12013838499)) (node (lf 12175256455500754599946) (lf 1035927976699035702) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 135805726941383) (lf 1103512761998884906) (lf 135805726941383) (lf 135805726941383)) (node (lf 3277151) (lf 891813892295540772) (lf 3277151) (lf 3277151)))))) (node (node (node (node (node (lf 286725) (lf 3490145) (lf 7453376408669798318116) (lf 286725)) (node (lf 12013887651) (lf 8265105201110486532124) (lf 12013887651) (lf 12013887651)) (node (lf 13893198019) (lf 8265060179407863906358) (lf 13893198019) (lf 13893198019)) (node (lf 16711999717) (lf 134705074077790) (lf 16711999717) (lf 16711999717))) (node (node (lf 352267) (lf 100064618266664) (lf 352267) (lf 352267)) (node (lf 130304007577741) (lf 1008926169741606952) (lf 130304007577741) (lf 130304007577741)) (node (lf 1744981) (lf 1026940568519524410) (lf 1744981) (lf 1744981)) (node (lf 974931) (lf 7305658325498614562824) (lf 974931) (lf 974931))) (node (node (lf 5570207763) (lf 136348770959418) (lf 5570207763) (lf 5570207763)) (node (lf 11437512780695877238806) (lf 9371909854331165917228) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 136904298930389) (lf 1144030862041055304) (lf 136904298930389) (lf 136904298930389)) (node (lf 140204243140798) (lf 7969741114352389636108) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 120407194837147) (lf 8043555121041219354652) (lf 120407194837147) (lf 120407194837147)) (node (lf 1144019320927797406) (lf 963886874261880884) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 8265145767599913156766) (lf 1103458883646619656) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3522857) (lf 7969786155846221561878) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1335431) (lf 3285391) (lf 7969885243834116915238) (lf 1335431)) (node (lf 1026915284114751620) (lf 94562832187432) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 647239) (lf 9371954895824997842998) (lf 647239) (lf 647239)) (node (lf 129757540335786) (lf 5682263782215928414216) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 112710479093893) (lf 1026915279751708683) (lf 112710479093893) (lf 112710479093893)) (node (lf 7449468967) (lf 1026915279751774252) (lf 7449468967) (lf 7449468967)) (node (lf 52232775720983) (lf 1144050653250650170) (lf 52232775720983) (lf 52232775720983)) (node (lf 2040053) (lf 999900281473581064) (lf 2040053) (lf 2040053))) (node (node (lf 10182981059645083369476) (lf 126452897726536) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 7010591510958326464662) (lf 1008906378532012084) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610245066907) (lf 1144050653250650184) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211529) (lf 7305586274501646270484) (lf 3211529) (lf 3211529))) (node (node (lf 1946329101) (lf 1080949679992504348) (lf 1946329101) (lf 1946329101)) (node (lf 1859779) (lf 1026940568519524404) (lf 1859779) (lf 1859779)) (node (lf 15101296856) (lf 134699569905676) (lf 15101296856) (lf 15101296856)) (node (lf 3424567) (lf 972862187813208090) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9463472261) (lf 3473785) (lf 1071961177267748926) (lf 9463472261)) (node (lf 1035927981061849222) (lf 123151745187880) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6510207049) (lf 116553870278714) (lf 6510207049) (lf 6510207049)) (node (lf 69826572574767) (lf 6493929528659879837704) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1302673) (lf 123154362794036) (lf 1302673) (lf 1302673)) (node (lf 62126769446957) (lf 963864884029112364) (lf 62126769446957) (lf 62126769446957)) (node (lf 119311441649815) (lf 7896161332227578953792) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712130775) (lf 6493920523659648335884) (lf 16712130775) (lf 16712130775))) (node (node (lf 12282159251) (lf 1080983766396960858) (lf 12282159251) (lf 12282159251)) (node (lf 483381) (lf 136347495383092) (lf 483381) (lf 483381)) (node (lf 14832803997) (lf 9150566961834990714964) (lf 14832803997) (lf 14832803997)) (node (lf 3326223) (lf 972858889278324756) (lf 3326223) (lf 3326223))) (node (node (lf 6375596059) (lf 963856087936090140) (lf 6375596059) (lf 6375596059)) (node (lf 125358554235012) (lf 1144040757645852724) (lf 125358554235012) (lf 125358554235012)) (node (lf 23891583012) (lf 1103500665894404116) (lf 23891583012) (lf 23891583012)) (node (lf 3162443) (lf 792724797103849504) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1237127) (lf 119855827861515) (lf 1237127) (lf 1237127)) (node (lf 11745468587) (lf 139646432919592) (lf 11745468587) (lf 11745468587)) (node (lf 6107603027) (lf 1144026463994478650) (lf 6107603027) (lf 6107603027)) (node (lf 16040911055) (lf 891787497707929608) (lf 16040911055) (lf 16040911055))) (node (node (lf 3288473613) (lf 1080963975187660854) (lf 3288473613) (lf 3288473613)) (node (lf 1080969475564863632) (lf 9150449846254446313516) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 48934106603593) (lf 9150593972437638709312) (lf 48934106603593) (lf 48934106603593)) (node (lf 1121531563521802424) (lf 7305604284502109274124) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14563844233) (lf 864776894657396764) (lf 14563844233) (lf 14563844233)) (node (lf 69823216705591) (lf 119852807815220) (lf 69823216705591) (lf 69823216705591)) (node (lf 123710025195727) (lf 8486529212276024311894) (lf 123710025195727) (lf 123710025195727)) (node (lf 3178785) (lf 7969885233938512265236) (lf 3178785) (lf 3178785))) (node (node (lf 10625756967207516225552) (lf 954848888547246108) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1035945575865442438) (lf 7822284278442500816950) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16040911075) (lf 134702523777060) (lf 16040911075) (lf 16040911075)) (node (lf 3359063) (lf 999910174259494944) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 286731) (lf 3424613) (lf 828755801064947750) (lf 286731)) (node (lf 29139809902627) (lf 8412724189696705167388) (lf 29139809902627) (lf 29139809902627)) (node (lf 1679437) (lf 9371864823832450269238) (lf 1679437) (lf 1679437)) (node (lf 136355549855972) (lf 5534653800828964536328) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 1400971) (lf 9060286504) (lf 1400971) (lf 1400971)) (node (lf 1062946280693907596) (lf 1117018059967332392) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1531272257522515988) (lf 1144034160575987770) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1666396739890462770) (lf 8781397851398063046664) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 12013707411) (lf 105557948629003) (lf 12013707411) (lf 12013707411)) (node (lf 105015777091751) (lf 8486511174787770613804) (lf 105015777091751) (lf 105015777091751)) (node (lf 1117015867454570708) (lf 1117010363385823304) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3187075) (lf 7305703363693911605260) (lf 3187075) (lf 3187075))) (node (node (lf 981871590655615114) (lf 9371720694350722990108) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 106115624272048) (lf 1035944469373550644) (lf 106115624272048) (lf 106115624272048)) (node (lf 9371950412022486253726) (lf 134699301470216) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3309867) (lf 7305766419586253045782) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1597579) (lf 3441009) (lf 828759099868315690) (lf 1597579)) (node (lf 56628003282983) (lf 1026915279751708712) (lf 56628003282983) (lf 56628003282983)) (node (lf 6375989323) (lf 105557948629050) (lf 6375989323) (lf 6375989323)) (node (lf 1941709) (lf 6493920521460625080328) (lf 1941709) (lf 1941709))) (node (node (lf 7527046280383705464964) (lf 3892740107) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12819243183) (lf 1144008871808237612) (lf 12819243183) (lf 12819243183)) (node (lf 52232641372183) (lf 1008911876090298432) (lf 52232641372183) (lf 52232641372183)) (node (lf 8523817079) (lf 7453376393276635529224) (lf 8523817079) (lf 8523817079))) (node (node (lf 10537312389) (lf 1008918475777507404) (lf 10537312389) (lf 10537312389)) (node (lf 9076653869361651826838) (lf 1116992771199516724) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 999920078253867162) (lf 9371927886321861476428) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3326217) (lf 6272586620770541846548) (lf 3326217) (lf 3326217))) (node (node (lf 86321998758028) (lf 7084369465202851627036) (lf 86321998758028) (lf 86321998758028)) (node (lf 14161633475) (lf 1144034160575987764) (lf 14161633475) (lf 14161633475)) (node (lf 1876195) (lf 134702523580428) (lf 1876195) (lf 1876195)) (node (lf 3244351) (lf 855785094605422618) (lf 3244351) (lf 3244351)))) (node (node (node (lf 10000375941) (lf 3219847) (lf 972888582535184458) (lf 10000375941)) (node (lf 22542605918217) (lf 136347495333928) (lf 22542605918217) (lf 22542605918217)) (node (lf 7584096333) (lf 125351037042746) (lf 7584096333) (lf 7584096333)) (node (lf 13503521126143398363182) (lf 8191029983444245594120) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1433739) (lf 126450682724363) (lf 1433739) (lf 1433739)) (node (lf 91882494649641645491159056) (lf 1035922479140782124) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 135804653068487) (lf 9371900858127027437632) (lf 135804653068487) (lf 135804653068487)) (node (lf 17114783927) (lf 7453151215494289850380) (lf 17114783927) (lf 17114783927))) (node (node (lf 14429905047) (lf 1117015861950873696) (lf 14429905047) (lf 14429905047)) (node (lf 532525) (lf 954868679756480564) (lf 532525) (lf 532525)) (node (lf 53332690034775) (lf 9371954912317672259668) (lf 53332690034775) (lf 53332690034775)) (node (lf 3277077) (lf 7969732111551181389844) (lf 3277077) (lf 3277077))) (node (node (lf 10671579287) (lf 1035913683047759900) (lf 10671579287) (lf 10671579287)) (node (lf 56629748359235) (lf 864791188308705334) (lf 56629748359235) (lf 56629748359235)) (node (lf 1941733) (lf 1103490770423824406) (lf 1941733) (lf 1941733)) (node (lf 3391821) (lf 891806189405683744) (lf 3391821) (lf 3391821)))) (node (node (node (lf 40134925950981) (lf 85770966990876) (lf 40134925950981) (lf 40134925950981)) (node (lf 26941055131685) (lf 1116998268757737512) (lf 26941055131685) (lf 26941055131685)) (node (lf 5839151171) (lf 1035944469373550650) (lf 5839151171) (lf 5839151171)) (node (lf 140203773452495) (lf 1071931485487104008) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 139273) (lf 4832313355) (lf 139273) (lf 139273)) (node (lf 3959873587) (lf 1008900880974020652) (lf 3959873587) (lf 3959873587)) (node (lf 66526426882121) (lf 8855473088855513284672) (lf 66526426882121) (lf 66526426882121)) (node (lf 16376496348) (lf 765688905285763084) (lf 16376496348) (lf 16376496348))) (node (node (lf 118757323341960) (lf 1008892084880736284) (lf 118757323341960) (lf 118757323341960)) (node (lf 106115691372719) (lf 131948912115764) (lf 106115691372719) (lf 106115691372719)) (node (lf 140202833862871) (lf 9371954915616207143002) (lf 140202833862871) (lf 140202833862871)) (node (lf 3326241) (lf 7010456384819777716246) (lf 3326241) (lf 3326241))) (node (node (lf 2885984291) (lf 1116978477548503068) (lf 2885984291) (lf 2885984291)) (node (lf 48933166964745) (lf 8486367065097252634678) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040911047) (lf 1103500666968145956) (lf 16040911047) (lf 16040911047)) (node (lf 3178841) (lf 7969741127546529169444) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 548899) (lf 3359079) (lf 855785095410728998) (lf 548899)) (node (lf 55528894341157) (lf 8855464061865049227292) (lf 55528894341157) (lf 55528894341157)) (node (lf 15906480331) (lf 9371900852629469298742) (lf 15906480331) (lf 15906480331)) (node (lf 16644964580) (lf 6124949611188743929864) (lf 16644964580) (lf 16644964580))) (node (node (lf 80999653353768227677749252) (lf 123154362794024) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288719403) (lf 94561892728876) (lf 3288719403) (lf 3288719403)) (node (lf 14832804051) (lf 1117015860944044090) (lf 14832804051) (lf 14832804051)) (node (lf 2007219) (lf 7305703361494888349704) (lf 2007219) (lf 2007219))) (node (node (lf 14161207443) (lf 112159514787912) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669479) (lf 9150611975841031946284) (lf 135802102669479) (lf 135802102669479)) (node (lf 1558297154224275482) (lf 1144034160575987784) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3318163) (lf 999900281742016524) (lf 3318163) (lf 3318163))) (node (node (lf 18143888236565) (lf 85766739230748) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953518256) (lf 981902372551442484) (lf 12953518256) (lf 12953518256)) (node (lf 6510338081) (lf 134702523547656) (lf 6510338081) (lf 6510338081)) (node (lf 3178801) (lf 7969885235038023893014) (lf 3178801) (lf 3178801)))) (node (node (node (lf 7158066364012550996100) (lf 3391859) (lf 891813893100847152) (lf 7158066364012550996100)) (node (lf 56628540203047) (lf 100059182432296) (lf 56628540203047) (lf 56628540203047)) (node (lf 7449862223) (lf 981890277923356730) (lf 7449862223) (lf 7449862223)) (node (lf 16175177901) (lf 7453151213295266594824) (lf 16175177901) (lf 16175177901))) (node (node (lf 253963) (lf 4832264203) (lf 253963) (lf 253963)) (node (lf 16040452267) (lf 8264961094718503436332) (lf 16040452267) (lf 16040452267)) (node (lf 103367511432038939215151126) (lf 1144019866924679232) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8523800679) (lf 8191327221019652587528) (lf 8523800679) (lf 8523800679))) (node (node (lf 954848892909928580) (lf 1008922874092453972) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16711622839) (lf 112155286782004) (lf 16711622839) (lf 16711622839)) (node (lf 15101305051) (lf 9150666036628746534988) (lf 15101305051) (lf 15101305051)) (node (lf 3260685) (lf 7305604288900155785236) (lf 3260685) (lf 3260685))) (node (node (lf 120956816359564) (lf 8412535038512355262492) (lf 120956816359564) (lf 120956816359564)) (node (lf 15369674947) (lf 1117015860944044084) (lf 15369674947) (lf 15369674947)) (node (lf 15504007363) (lf 1103512759985618956) (lf 15504007363) (lf 15504007363)) (node (lf 3162439) (lf 8191246166121964421146) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1220741) (lf 3408255) (lf 8191246185913173721150) (lf 1220741)) (node (lf 1333088032240467976) (lf 1026920777309929512) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 7584096273) (lf 139646433034298) (lf 7584096273) (lf 7584096273)) (node (lf 16175194343) (lf 828747002958528520) (lf 16175194343) (lf 16175194343))) (node (node (lf 1695879) (lf 139646432870411) (lf 1695879) (lf 1695879)) (node (lf 106114751766673) (lf 864785691287486508) (lf 106114751766673) (lf 106114751766673)) (node (lf 9076798002144061571270) (lf 9371909865326282195008) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2039929) (lf 5682272791614206427148) (lf 2039929) (lf 2039929))) (node (node (lf 7896026205551422750854) (lf 1080990363466727526) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 368669) (lf 1026926274868150324) (lf 368669) (lf 368669)) (node (lf 69825498701903) (lf 8412697199984778100822) (lf 69825498701903) (lf 69825498701903)) (node (lf 3277079) (lf 7305676346494193844244) (lf 3277079) (lf 3277079))) (node (node (lf 14966579351) (lf 864776895194464284) (lf 14966579351) (lf 14966579351)) (node (lf 98531217785703672605851654) (lf 963870381587251254) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892455) (lf 134701180551200) (lf 1892455) (lf 1892455)) (node (lf 3260753) (lf 104465953177632) (lf 3260753) (lf 3260753)))) (node (node (node (lf 79791760605864921497911300) (lf 85771235573788) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26941055082509) (lf 1008918473160097832) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295916739) (lf 981902372551442490) (lf 14295916739) (lf 14295916739)) (node (lf 7584210993) (lf 828752500516749320) (lf 7584210993) (lf 7584210993))) (node (node (lf 9731940489) (lf 116557561364538) (lf 9731940489) (lf 9731940489)) (node (lf 3557072917) (lf 8855355984270085161004) (lf 3557072917) (lf 3557072917)) (node (lf 66526963769417) (lf 954875276826345544) (lf 66526963769417) (lf 66526963769417)) (node (lf 1720444884563640382) (lf 972854491231813644) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 118759605043336) (lf 774704901304713244) (lf 118759605043336) (lf 118759605043336)) (node (lf 140200686117023) (lf 963882476215304244) (lf 140200686117023) (lf 140200686117023)) (node (lf 122610245099727) (lf 9150666044325327929434) (lf 122610245099727) (lf 122610245099727)) (node (lf 3162407) (lf 6493992586751244533782) (lf 3162407) (lf 3162407))) (node (node (lf 6644129827) (lf 8486421093999130017820) (lf 6644129827) (lf 6644129827)) (node (lf 99739700883462732043010058) (lf 954863182198407222) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15503777959) (lf 1103490771497566246) (lf 15503777959) (lf 15503777959)) (node (lf 3440987) (lf 7305703376888051138596) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1204357) (lf 3539303) (lf 999900283486847014) (lf 1204357)) (node (lf 94569074278532) (lf 94561490010152) (lf 94569074278532) (lf 94569074278532)) (node (lf 15906480269) (lf 8855419040162426601526) (lf 15906480269) (lf 15906480269)) (node (lf 15235375275) (lf 7305541231908302716936) (lf 15235375275) (lf 15235375275))) (node (node (lf 95118293082253) (lf 94567328546860) (lf 95118293082253) (lf 95118293082253)) (node (lf 3154468903) (lf 954857684640104492) (lf 3154468903) (lf 3154468903)) (node (lf 14832803989) (lf 1144039658134208570) (lf 14832803989) (lf 14832803989)) (node (lf 1859795) (lf 855785093397463048) (lf 1859795) (lf 1859795))) (node (node (lf 1220629) (lf 123151745351687) (lf 1220629) (lf 1220629)) (node (lf 100617327796375) (lf 100060390408244) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610379350171) (lf 1080990361923141704) (lf 122610379350171) (lf 122610379350171)) (node (lf 3514795) (lf 8191246158425383026700) (lf 3514795) (lf 3514795))) (node (node (lf 1946378261) (lf 981870486713958428) (lf 1946378261) (lf 1946378261)) (node (lf 6644359235) (lf 1080981565829988404) (lf 6644359235) (lf 6644359235)) (node (lf 123709958095064) (lf 1103503963624030216) (lf 123709958095064) (lf 123709958095064)) (node (lf 3473717) (lf 765696601867157530) (lf 3473717) (lf 3473717)))) (node (node (node (lf 2483101701) (lf 3375481) (lf 7969885249331675054128) (lf 2483101701)) (node (lf 88859811120685952352403462) (lf 112155286732840) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14966972615) (lf 1080969471201902650) (lf 14966972615) (lf 14966972615)) (node (lf 1957999) (lf 5682272789415183171592) (lf 1957999) (lf 1957999))) (node (node (lf 647215) (lf 116557561364532) (lf 647215) (lf 647215)) (node (lf 1450033) (lf 864785690750566444) (lf 1450033) (lf 1450033)) (node (lf 122610110881991) (lf 8486421113790339317824) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986798647) (lf 666609712812425228) (lf 7986798647) (lf 7986798647))) (node (node (lf 10256777031044682629126) (lf 1035945571099918422) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 3959775259) (lf 123151745237044) (lf 3959775259) (lf 3959775259)) (node (lf 15101305045) (lf 8412679184486756958292) (lf 15101305045) (lf 15101305045)) (node (lf 3211535) (lf 765693303332274196) (lf 3211535) (lf 3211535))) (node (node (lf 4228128799) (lf 864776894657544220) (lf 4228128799) (lf 4228128799)) (node (lf 15369674885) (lf 1117018059967332404) (lf 15369674885) (lf 15369674885)) (node (lf 1876069) (lf 1103472078591655956) (lf 1876069) (lf 1876069)) (node (lf 3293511) (lf 101166075904032) (lf 3293511) (lf 3293511)))) (node (node (node (lf 188423) (lf 9060024331) (lf 188423) (lf 188423)) (node (lf 90067113590792198824411146) (lf 112155286781992) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12396716473472877395984) (lf 1008918473160097850) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 140203907735783) (lf 747672307484590088) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 7600842271574581133446) (lf 963870384875814966) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 864788446912544912) (lf 8265006130714777223212) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 9076798002144061472918) (lf 9150566950839874437184) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 25233924184) (lf 6125012663782550487052) (lf 25233924184) (lf 25233924184))) (node (node (lf 12416376969) (lf 774704900767809564) (lf 12416376969) (lf 12416376969)) (node (lf 35738356211759) (lf 1144019866924613684) (lf 35738356211759) (lf 35738356211759)) (node (lf 105785658228184424664121374) (lf 8412724221582542372950) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3195163) (lf 891813891221798932) (lf 3195163) (lf 3195163))) (node (node (lf 53330676293661) (lf 8855301932278463594524) (lf 53330676293661) (lf 53330676293661)) (node (lf 127008023109831) (lf 1080963973643714614) (lf 127008023109831) (lf 127008023109831)) (node (lf 65427854647335) (lf 134703462531104) (lf 65427854647335) (lf 65427854647335)) (node (lf 3391829) (lf 999903577189629984) (lf 3391829) (lf 3391829)))) (node (node (node (lf 79174032212100) (lf 1026906483658555403) (lf 79174032212100) (lf 79174032212100)) (node (lf 130304007577771) (lf 1026937269984591912) (lf 130304007577771) (lf 130304007577771)) (node (lf 14430134419) (lf 1080981565829988410) (lf 14430134419) (lf 14430134419)) (node (lf 16175194289) (lf 8191093033839028895752) (lf 16175194289) (lf 16175194289))) (node (node (lf 1204243) (lf 125351036928011) (lf 1204243) (lf 1204243)) (node (lf 34638307581975) (lf 8412670155297269645356) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564384981) (lf 1008922871206674504) (lf 14564384981) (lf 14564384981)) (node (lf 140204310257855) (lf 7305649320498383061004) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 85231410240267290920763402) (lf 774704902646890524) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1144019871287656622) (lf 1035940071326974004) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 140202699612319) (lf 9150621011627589025888) (lf 140202699612319) (lf 140202699612319)) (node (lf 3309863) (lf 828753600967917590) (lf 3309863) (lf 3309863))) (node (node (lf 15235063971) (lf 8855392004271011168284) (lf 15235063971) (lf 15235063971)) (node (lf 120410416455883) (lf 1116992771199664182) (lf 120410416455883) (lf 120410416455883)) (node (lf 131407143297191) (lf 1103500667773452336) (lf 131407143297191) (lf 131407143297191)) (node (lf 3318163) (lf 972878685588357156) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 548869) (lf 3514795) (lf 7969885242734605287460) (lf 548869)) (node (lf 15235113123) (lf 9150548916650155622428) (lf 15235113123) (lf 15235113123)) (node (lf 14698537163) (lf 8486421108292781178934) (lf 14698537163) (lf 14698537163)) (node (lf 16712081639) (lf 1103500669249847366) (lf 16712081639) (lf 16712081639))) (node (node (lf 614411) (lf 100059182333963) (lf 614411) (lf 614411)) (node (lf 130303739076749) (lf 1117012562409111592) (lf 130303739076749) (lf 130303739076749)) (node (lf 48933972369429) (lf 1035947767908483130) (lf 48933972369429) (lf 48933972369429)) (node (lf 974899) (lf 7453232278088559411208) (lf 974899) (lf 974899))) (node (node (lf 1812127763) (lf 139646432919563) (lf 1812127763) (lf 1812127763)) (node (lf 105015777091763) (lf 8265123224305089069100) (lf 105015777091763) (lf 105015777091763)) (node (lf 15101272277) (lf 981902372551442504) (lf 15101272277) (lf 15101272277)) (node (lf 140203706269886) (lf 828755799320117260) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 120407060603027) (lf 8264916049926136627228) (lf 120407060603027) (lf 120407060603027)) (node (lf 1581121) (lf 981901273039798324) (lf 1581121) (lf 1581121)) (node (lf 9371954918371161194654) (lf 1103463281693196296) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3162411) (lf 8191147084731138834454) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597575) (lf 3309935) (lf 8191246172719034187814) (lf 1597575)) (node (lf 125355869642884) (lf 918828887084204072) (lf 125355869642884) (lf 125355869642884)) (node (lf 778319) (lf 9371972910223507357750) (lf 778319) (lf 778319)) (node (lf 130857051963562) (lf 666607513789169672) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 112711552966797) (lf 100064618266676) (lf 112711552966797) (lf 112711552966797)) (node (lf 7449600047) (lf 1035922479140732972) (lf 7449600047) (lf 7449600047)) (node (lf 48934106488855) (lf 918839882200711232) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007269) (lf 1071957875511640072) (lf 2007269) (lf 2007269))) (node (node (lf 10537312403) (lf 131950455947336) (lf 10537312403) (lf 10537312403)) (node (lf 9076653869361651925158) (lf 1026920777309929524) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610245001371) (lf 9371900864724097204300) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227913) (lf 7969669061156398088212) (lf 3227913) (lf 3227913))) (node (node (lf 86322065875085) (lf 1116978477548339228) (lf 86322065875085) (lf 86322065875085)) (node (lf 13624729795) (lf 1035947767908483124) (lf 13624729795) (lf 13624729795)) (node (lf 1859683) (lf 1103472078054785036) (lf 1859683) (lf 1859683)) (node (lf 3473719) (lf 7969732114849716273178) (lf 3473719) (lf 3473719)))) (node (node (node (lf 10000343173) (lf 3506553) (lf 909835988728627270) (lf 10000343173)) (node (lf 1035927981531652230) (lf 125351036878888) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7583948873) (lf 117653516124218) (lf 7583948873) (lf 7583948873)) (node (lf 69826438291535) (lf 828744803935240200) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1433745) (lf 123154631229492) (lf 1433745) (lf 1433745)) (node (lf 62126769446953) (lf 981879282807029804) (lf 62126769446953) (lf 62126769446953)) (node (lf 122609976631495) (lf 8265096213702441074752) (lf 122609976631495) (lf 122609976631495)) (node (lf 16712130743) (lf 828743704692031500) (lf 16712130743) (lf 16712130743))) (node (node (lf 14429642899) (lf 1026943869403299936) (lf 14429642899) (lf 14429642899)) (node (lf 483373) (lf 139646432919604) (lf 483373) (lf 483373)) (node (lf 14832738461) (lf 8412724220483030745172) (lf 14832738461) (lf 14832738461)) (node (lf 3178773) (lf 6493992585651732906004) (lf 3178773) (lf 3178773))) (node (node (lf 4228112407) (lf 981870486714007580) (lf 4228112407) (lf 4228112407)) (node (lf 1026937276964814980) (lf 1117024657037197364) (lf 1026937276964814980) (lf 1026937276964814980)) (node (lf 1876195) (lf 1103472078725873686) (lf 1876195) (lf 1876195)) (node (lf 3195211) (lf 101166210138144) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1368199) (lf 123154362793995) (lf 1368199) (lf 1368199)) (node (lf 11611234467) (lf 981890277923356712) (lf 11611234467) (lf 11611234467)) (node (lf 5704933443) (lf 963886874261880890) (lf 5704933443) (lf 5704933443)) (node (lf 16040911023) (lf 909801896485847048) (lf 16040911023) (lf 16040911023))) (node (node (lf 139277) (lf 1080963975456096310) (lf 139277) (lf 139277)) (node (lf 1466419) (lf 9371810775139363586092) (lf 1466419) (lf 1466419)) (node (lf 66526426882133) (lf 9371954901322555981888) (lf 66526426882133) (lf 66526426882133)) (node (lf 2007277) (lf 7969687071156861091852) (lf 2007277) (lf 2007277))) (node (node (lf 14564139157) (lf 85766739132444) (lf 14564139157) (lf 14564139157)) (node (lf 69823216705567) (lf 123151745351732) (lf 69823216705567) (lf 69823216705567)) (node (lf 140202833862875) (lf 9371972927815693402198) (lf 140202833862875) (lf 140202833862875)) (node (lf 3211553) (lf 8191246162823429537812) (lf 3211553) (lf 3211553))) (node (node (lf 10625756967207516209168) (lf 1008892084880998428) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 8486466157489704943750) (lf 7896071254737473241142) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15504007367) (lf 1103486373316771876) (lf 15504007367) (lf 15504007367)) (node (lf 3408215) (lf 999917870841004064) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 548875) (lf 3457381) (lf 828759099599880230) (lf 548875)) (node (lf 29140078370853) (lf 8486511165991677591580) (lf 29140078370853) (lf 29140078370853)) (node (lf 5167996941) (lf 8265096208204882935862) (lf 5167996941) (lf 5167996941)) (node (lf 16108011748) (lf 5682227753418909384712) (lf 16108011748) (lf 16108011748))) (node (node (lf 1663115) (lf 112159246352424) (lf 1663115) (lf 1663115)) (node (lf 1062944631225090188) (lf 1144039658134208552) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 186922681647124) (lf 1026943867054456890) (lf 186922681647124) (lf 186922681647124)) (node (lf 2023669) (lf 6494019600652427411464) (lf 2023669) (lf 2023669))) (node (node (lf 14161191059) (lf 1008911878707740736) (lf 14161191059) (lf 14161191059)) (node (lf 105015777091735) (lf 8855446056262632734764) (lf 105015777091735) (lf 105015777091735)) (node (lf 1794139) (lf 1144031961552699464) (lf 1794139) (lf 1794139)) (node (lf 3195139) (lf 7969786150348663422988) (lf 3195139) (lf 3195139))) (node (node (lf 981870491076804746) (lf 819740897712701468) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 106115624272048) (lf 1080980466318344244) (lf 106115624272048) (lf 106115624272048)) (node (lf 1843297) (lf 1103472077786349576) (lf 1843297) (lf 1843297)) (node (lf 3326251) (lf 7969849206241004863510) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1335443) (lf 3457393) (lf 7969786166841337839658) (lf 1335443)) (node (lf 56628540153895) (lf 1080958476085461032) (lf 56628540153895) (lf 56628540153895)) (node (lf 7449731147) (lf 918839882200645690) (lf 7449731147) (lf 7449731147)) (node (lf 1941677) (lf 828743704423596040) (lf 1941677) (lf 1941677))) (node (node (lf 7527046286980775231620) (lf 9328607284) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16040468655) (lf 819749694074175532) (lf 16040468655) (lf 16040468655)) (node (lf 65427317907479) (lf 1035933474257174592) (lf 65427317907479) (lf 65427317907479)) (node (lf 8121147495) (lf 7969885227341442498568) (lf 8121147495) (lf 8121147495))) (node (node (lf 14295474325) (lf 1080976069815566412) (lf 14295474325) (lf 14295474325)) (node (lf 9076653868811560468630) (lf 1144014369366392884) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 999920078253801626) (lf 8486511192379956658252) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3178765) (lf 6493947549655459119124) (lf 3178765) (lf 3178765))) (node (node (lf 120956816408724) (lf 819740898920677404) (lf 120956816408724) (lf 120956816408724)) (node (lf 15235375299) (lf 1026943867054456884) (lf 15235375299) (lf 15235375299)) (node (lf 15369789635) (lf 1103490769752735756) (lf 15369789635) (lf 15369789635)) (node (lf 3277119) (lf 891813891624452122) (lf 3277119) (lf 3277119)))) (node (node (node (lf 11074117765) (lf 3416479) (lf 1071967774337515594) (lf 11074117765)) (node (lf 26940786663433) (lf 139646432870440) (lf 26940786663433) (lf 26940786663433)) (node (lf 7584096329) (lf 126450682888250) (lf 7584096329) (lf 7584096329)) (node (lf 13503584177088541343790) (lf 8781325793804024987656) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 1695883) (lf 131948911951883) (lf 1695883) (lf 1695883)) (node (lf 106114751783085) (lf 1080958476085575724) (lf 106114751783085) (lf 106114751783085)) (node (lf 122609976533143) (lf 8043744292016778559552) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577781975) (lf 7969660049559096819724) (lf 16577781975) (lf 16577781975))) (node (node (lf 100615985488019) (lf 1117015860944044043) (lf 100615985488019) (lf 100615985488019)) (node (lf 532509) (lf 963875879145439284) (lf 532509) (lf 532509)) (node (lf 69825498701915) (lf 9150611997831264501844) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162391) (lf 828753600833699860) (lf 3162391) (lf 3162391))) (node (node (lf 12819095707) (lf 1080949679992553500) (lf 12819095707) (lf 12819095707)) (node (lf 47834058006599) (lf 100060390441014) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906676901) (lf 1103500666028621846) (lf 15906676901) (lf 15906676901)) (node (lf 3178833) (lf 101166881308704) (lf 3178833) (lf 3178833)))) (node (node (node (lf 40134926016521) (lf 85765396856843) (lf 40134926016521) (lf 40134926016521)) (node (lf 26941055131661) (lf 1144019866924613672) (lf 26941055131661) (lf 26941055131661)) (node (lf 5839151123) (lf 1080980466318344250) (lf 5839151123) (lf 5839151123)) (node (lf 140203773452463) (lf 6125057697579801018376) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 3288604689) (lf 9328721978) (lf 3288604689) (lf 3288604689)) (node (lf 12282388643) (lf 1035922479140896812) (lf 12282388643) (lf 12282388643)) (node (lf 53332287332425) (lf 9371981922920320254016) (lf 53332287332425) (lf 53332287332425)) (node (lf 2089087) (lf 101164465258508) (lf 2089087) (lf 2089087))) (node (node (lf 118759605059732) (lf 1026906483658653724) (lf 118759605059732) (lf 118759605059732)) (node (lf 106115691372703) (lf 136347495497780) (lf 106115691372703) (lf 106115691372703)) (node (lf 123710025162911) (lf 8486529214475047567450) (lf 123710025162911) (lf 123710025162911)) (node (lf 3178789) (lf 855766396733489174) (lf 3178789) (lf 3178789))) (node (node (lf 6644080675) (lf 1144000075715379228) (lf 6644080675) (lf 6644080675)) (node (lf 5973286921) (lf 8855301946572114755638) (lf 5973286921) (lf 5973286921)) (node (lf 16040911015) (lf 1103503965503078436) (lf 16040911015) (lf 16040911015)) (node (lf 3277145) (lf 828755800930730020) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408231) (lf 891813892429758502) (lf 77978150488493595035746308)) (node (lf 88255274378863047984037892) (lf 9371972895929856196636) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13758980237) (lf 8265105215404137693238) (lf 13758980237) (lf 13758980237)) (node (lf 16040878283) (lf 6272523563778688778248) (lf 16040878283) (lf 16040878283))) (node (node (lf 81000833945388945089052676) (lf 126453166161960) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3288719399) (lf 864785690750517292) (lf 3288719399) (lf 3288719399)) (node (lf 14295916693) (lf 1144037459110920250) (lf 14295916693) (lf 14295916693)) (node (lf 2023651) (lf 7969786148149640167432) (lf 2023651) (lf 2023651))) (node (node (lf 12013756563) (lf 116557292929096) (lf 12013756563) (lf 12013756563)) (node (lf 135802102669463) (lf 9371972904725949218860) (lf 135802102669463) (lf 135802102669463)) (node (lf 1558297154224209946) (lf 1035951066443415624) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3350935) (lf 7305766414088694906892) (lf 3350935) (lf 3350935))) (node (node (lf 18143888236557) (lf 918820090991247388) (lf 18143888236557) (lf 18143888236557)) (node (lf 1597507) (lf 1008923970718318644) (lf 1597507) (lf 1597507)) (node (lf 6510288929) (lf 1103486371437723656) (lf 6510288929) (lf 6510288929)) (node (lf 3244337) (lf 8191246163922941165590) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1089541) (lf 3424627) (lf 972878686393663536) (lf 1089541)) (node (lf 88858040197222780681601030) (lf 3892740136) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13893198023) (lf 1008911876090232890) (lf 13893198023) (lf 13893198023)) (node (lf 15906676941) (lf 7969660047360073564168) (lf 15906676941) (lf 15906676941))) (node (node (lf 385035) (lf 9328721972) (lf 385035) (lf 385035)) (node (lf 12819226791) (lf 8412535047308448284716) (lf 12819226791) (lf 12819226791)) (node (lf 122610110882003) (lf 7822338327135587500096) (lf 122610110882003) (lf 122610110882003)) (node (lf 8523800663) (lf 8781623031379431981064) (lf 8523800663) (lf 8523800663))) (node (node (lf 1237015) (lf 1035944471588290644) (lf 1237015) (lf 1237015)) (node (lf 16711688377) (lf 116553870164020) (lf 16711688377) (lf 16711688377)) (node (lf 14832853205) (lf 9372026965513663807564) (lf 14832853205) (lf 14832853205)) (node (lf 3293453) (lf 7969687075554907602964) (lf 3293453) (lf 3293453))) (node (node (lf 1302559) (lf 8486322014807327686684) (lf 1302559) (lf 1302559)) (node (lf 15369674957) (lf 1144037459110920244) (lf 15369674957) (lf 15369674957)) (node (lf 15504007331) (lf 1103464382010146836) (lf 15504007331) (lf 15504007331)) (node (lf 3211591) (lf 8191327230915257237530) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1351813) (lf 3441023) (lf 8191327250706466537534) (lf 1351813)) (node (lf 1333091880732508168) (lf 1144014369366392872) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 12396644405983100600336) (lf 954875276826345530) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 17114734831) (lf 7305604282303086018568) (lf 17114734831) (lf 17114734831))) (node (node (lf 1433759) (lf 100059450884107) (lf 1433759) (lf 1433759)) (node (lf 132504104607917) (lf 7527136367765052981292) (lf 132504104607917) (lf 132504104607917)) (node (lf 8191327264458147414166) (lf 8265123235300205346880) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 206716307161176) (lf 7305586270103599759372) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10134659209) (lf 1117019160485757030) (lf 10134659209) (lf 10134659209)) (node (lf 1564735) (lf 1035933474257109044) (lf 1564735) (lf 1564735)) (node (lf 69825364451415) (lf 8486484176279750525014) (lf 69825364451415) (lf 69825364451415)) (node (lf 3293463) (lf 828759098391920660) (lf 3293463) (lf 3293463))) (node (node (lf 14966841503) (lf 8043645193033766928412) (lf 14966841503) (lf 14966841503)) (node (lf 98531217821735768226848774) (lf 1008906378532044854) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 61029808365639) (lf 134701314785312) (lf 61029808365639) (lf 61029808365639)) (node (lf 3293521) (lf 108863999754272) (lf 3293521) (lf 3293521)))) (node (node (node (lf 9740205152082650513412) (lf 954848891969896476) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11068262641749675245580) (lf 1117004865827602472) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14295916691) (lf 1008923970718318650) (lf 14295916691) (lf 14295916691)) (node (lf 202317723713584) (lf 7010501413119470108680) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 11879456909) (lf 119852807700491) (lf 11879456909) (lf 11879456909)) (node (lf 1387137825643986964) (lf 9150503889449974857772) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 12691792317210438565960) (lf 1117004865827602504) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 1720444884563509310) (lf 6125057699778824273932) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1269787) (lf 6715389547731715719196) (lf 1269787) (lf 1269787)) (node (lf 140200551833775) (lf 981896874993221684) (lf 140200551833775) (lf 140200551833775)) (node (lf 140202699612375) (lf 9150612004428334268512) (lf 140202699612375) (lf 140202699612375)) (node (lf 3211559) (lf 828752501456273430) (lf 3211559) (lf 3211559))) (node (node (lf 11208532131) (lf 8855355975473992138780) (lf 11208532131) (lf 11208532131)) (node (lf 12175202411205714526218) (lf 981884780365283382) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 131407143526599) (lf 1103500667102363686) (lf 131407143526599) (lf 131407143526599)) (node (lf 3162463) (lf 7969786163542802956324) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 1335429) (lf 3162479) (lf 1071957877524906022) (lf 1335429)) (node (lf 125355869642914) (lf 819749693805658152) (lf 125355869642914) (lf 125355869642914)) (node (lf 1062970472097464460) (lf 8412724203990356328502) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 130857723248842) (lf 7969624018563054534664) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 112710479126669) (lf 94561892663303) (lf 112710479126669) (lf 112710479126669)) (node (lf 4228243499) (lf 963864884029063212) (lf 4228243499) (lf 4228243499)) (node (lf 9003002018649834406036) (lf 1117019159478976570) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1859763) (lf 891813890416492552) (lf 1859763) (lf 1859763))) (node (node (lf 46732801187861) (lf 123154362794056) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015642742935) (lf 918834384642424884) (lf 105015642742935) (lf 105015642742935)) (node (lf 121510733439179) (lf 1144040757645852744) (lf 121510733439179) (lf 121510733439179)) (node (lf 3547567) (lf 8191327223218675843084) (lf 3547567) (lf 3547567))) (node (node (lf 18143888187405) (lf 1008892084880834588) (lf 18143888187405) (lf 18143888187405)) (node (lf 1630403) (lf 1117010363385823284) (lf 1630403) (lf 1630403)) (node (lf 123709958095064) (lf 1103512759717183496) (lf 123709958095064) (lf 123709958095064)) (node (lf 3522869) (lf 101165404782618) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1409392645) (lf 3408249) (lf 8191246178216592326704) (lf 1409392645)) (node (lf 127005875298467) (lf 116553870114856) (lf 127005875298467) (lf 127005875298467)) (node (lf 16040714439) (lf 1116998268757737530) (lf 16040714439) (lf 16040714439)) (node (lf 69826572574823) (lf 675614713043927048) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 81605370723245044590002182) (lf 117653515960331) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 62126769446959) (lf 94562832302124) (lf 62126769446959) (lf 62126769446959)) (node (lf 135804653084887) (lf 8855355995265201438784) (lf 135804653084887) (lf 135804653084887)) (node (lf 7986667575) (lf 6051198665889813790732) (lf 7986667575) (lf 7986667575))) (node (node (lf 10256777044238822162438) (lf 1080981567373705302) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 34638576050203) (lf 125351036928052) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101305037) (lf 9150548947436481200212) (lf 15101305037) (lf 15101305037)) (node (lf 3244303) (lf 101165002129428) (lf 3244303) (lf 3244303))) (node (node (lf 6375612447) (lf 85766739279900) (lf 6375612447) (lf 6375612447)) (node (lf 125358554316994) (lf 1144039658134208564) (lf 125358554316994) (lf 125358554316994)) (node (lf 23891583074) (lf 1103473178103300116) (lf 23891583074) (lf 23891583074)) (node (lf 3342663) (lf 891802890870751264) (lf 3342663) (lf 3342663)))) (node (node (node (lf 319495) (lf 100064618266635) (lf 319495) (lf 319495)) (node (lf 10994466657705893576714) (lf 123151745237032) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 12396716473472743178256) (lf 1026932871938015290) (lf 12396716473472743178256) (lf 12396716473472743178256)) (node (lf 140203907735759) (lf 792708304429383688) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1187857) (lf 1008906381149601846) (lf 1187857) (lf 1187857)) (node (lf 1080969475564880044) (lf 8412580083304722071596) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 9076798001593970114710) (lf 9371927879724791709760) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130777) (lf 6272586616372495335436) (lf 16712130777) (lf 16712130777))) (node (node (lf 14563860617) (lf 85765396955164) (lf 14563860617) (lf 14563860617)) (node (lf 69823350956087) (lf 112155286896692) (lf 69823350956087) (lf 69823350956087)) (node (lf 105785658228184424395685918) (lf 8855446079352376918102) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3244315) (lf 7305766418486741418004) (lf 3244315) (lf 3244315))) (node (node (lf 10625612834976808796176) (lf 9150449837458353291292) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 963883583311200390) (lf 1116992771199549494) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 13208400242012121219142) (lf 134704670638112) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3424597) (lf 972886377069330464) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1138699) (lf 1116978478555529244) (lf 1138699) (lf 1138699)) (node (lf 95119232770189) (lf 1117009263874179112) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698569923) (lf 1117010363385823290) (lf 14698569923) (lf 14698569923)) (node (lf 16175177905) (lf 6494001586253917896712) (lf 16175177905) (lf 16175177905))) (node (node (lf 1543675923) (lf 126450682773515) (lf 1543675923) (lf 1543675923)) (node (lf 65424633159703) (lf 8486457131592242069548) (lf 65424633159703) (lf 65424633159703)) (node (lf 136904298930391) (lf 1035944469373550664) (lf 136904298930391) (lf 136904298930391)) (node (lf 140203773386943) (lf 7969732107153134878732) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 85232590831888008332066826) (lf 7527046286976412385308) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1144019871287656606) (lf 1080976068271767604) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 140202699579599) (lf 9150666047623862812768) (lf 140202699579599) (lf 140202699579599)) (node (lf 3326247) (lf 7305658333195195957270) (lf 3326247) (lf 3326247))) (node (node (lf 11476983971) (lf 9150539909450900865052) (lf 11476983971) (lf 11476983971)) (node (lf 13893214411) (lf 1144014369366540342) (lf 13893214411) (lf 13893214411)) (node (lf 135805189808295) (lf 134702926594110) (lf 135805189808295) (lf 135805189808295)) (node (lf 3342687) (lf 999900283352629284) (lf 3342687) (lf 3342687)))))))
set_option maxRecDepth 524288 in
private def p37012 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xabc8c5474d904a1d328efc67508b147761c481dea3a710ac8e951db8bde090a8ecc085229d475e06e80f7036947563da8722a3a7016c0438717235d47468b481e4a39f0e641fd423b847602fa883c29d220d1f1e42687c6a39b023415480dca397016c05f873b10961c8c03a80052339472616c80dca26b016c8e447b9817e44d409e473f817e1cec39f884b10761c8c3dc91c980e6001c1e951c7863e0e128e2c0f72387019c15580dca38301e48a881e4a373070c04191b8a353016c8d451bf8b1e11728dec38913a946ee17e877ca373041c17e914ea36f032417151b585f20e128d9c039013146be211805b073246ba8d8c05b235f0fac1ea51aba35602fa8d6c84b0f9e1162885d10b017d46ae39f872700e946a600380728e8b1d1405f51a780b604f28d2c35903bd41f62ca907ca3471c9c3e951a18e7602fa8cfc603043d46761138238906b213c41a868c94a30d6c528519b80b6093401e8070a203440403c519982ce169289cc389059944ce2ca845ca22b0e1c171477d80b644cc3fe877d046e00440029114a267016c3958757227108ee899823a8f5f20943d7511b817e446c0f2519784d60b728cac427017d464e156915aa3231d4c3af478d8ffa1e328c7c1f905191efe3d887bea31b0e2c8c5c67d05c546261a289be8eeb1dd405f5187809e461613f918383f2087239ec73d017d41f605f845d20fa1cea8c0c0f705b945fe8a881dea25707dc8954c99868a32628abc05322ad45f602d80e1012a01cc8bdc7270e65097619f825ca2f32dc41a28c54a2ef32341a28baca2eb11ac2a68514a2e715346bc50fb80ce43ea8b8c2ad070145be2328488a2db0d2c59947ab909e1eaa8b5c05b01d206ec0ef813b22d31d4c3b451678fb21ec439c47378f1a1ff439b516581ee0a0416e47158e2a1f628b1c2ab04811e0e4188782a2c30cdc1c8471d8e3a1f8a87dc2ab21f542be8578598a2bf21543f9c84f0fe5210642188408e871d0c05f47dd909e1f728aec6b70aa21bda8adc1cf07092146429885121c945662208588a2af07dc10e5121868a25e23c4c0bf22421e223c3c84b0f0d45561a28aaca2a707c42ed823c8ef320ec3bc51518ed21c9e41d8726a293017c1279148a29f017405f91350285453607980bea29703641c25149807601c2398c84d0e61451e88182caa21b1a348868808a277021402f81f12276097c3bb9145909a1e22899d1330ef1450e02f913aa26306e40cb80bf012e1dd639d884b0e5d1c5e3df8715817e1c5c3a2470d8eea1df438687150e461ef489851418e7e02fa898d13100e944fe41d87b8a27b1df43fe87bca27707c411c513980e2000c09d5137a26a02fa389c713017d1d4e41d8752a26b1d4c899c83b0e7d1c4e38987408f331c543cc5131800e0f523a7c84b0e9d44be02e803d01d244b60389101817e4404391512b856e019c18682408ec320943b0475584263572389c7130eaa04ea888d1110ee944a60e0813aa24f212c3ba512586620e523aec84d0eb91ed642587b4a24702fc3ae9121909a1cf288fc70d223b1d940f0510ba2161d0a88dd1010ec90636045818ca233031416e51178eaa20943bd5115827601c4889c74f2223212c391510f8ece1d264268748a21b214c419510b846e442638a877c844f1df405f87150e85087e10f801f044d06460458190a20f07c411b419182220642882c2c9220702fc3ca910190961cea87fc0d101a60e1287ec0c5018e0e1287dc1f7048120be42c86770e371c6c41750f98d5a1c8437a50f7804200cc10e50f581f20b82879c08b032141ae356906a86ff1ab436c437d86fe035c1be50f18cba1c0a3d4c6d30662053417783288e3f1c7c3d450ef8d5213ec37250ed8402080c35150b58a8e42d2875c48b21d31f8c36d871d8e3a211a390c72110a1439e0a6832aa1cb1ab437b50e3907e1e6e427879a8e431c8441e86daa1c31aec1e884b2a1bf1b1c35283330dc9437656583451549436e35686daa1b3425401a50d78b32118c40187df0915435635c86f68f43214c3d050d3825e06ba868c6a908e213f42a2812f093d433e1a58aa4a19b119424550cb8a721bb2864c22f060120de41b868c8fbf210c3ef50c78d821c0a862c1170d45430e37185a48fe3214c3f847198e321e9418150c18a8206c285fc68d0fea210c41b50bd896642ee3ed87e590a61f9285cc393216f0b6c16980dc8cf319e437650b5813e06c2859c69120e942c61598268a15f21044218802a15b1ae41af8300a1571394854c4630911429e00e80310781429626784c7023513761d384dca14701a41f086cf07bd42863dd909f904a1d5284ec069086e426e1f090998bce17c43515097819e035401a509583f607f4351509380d210dc1ef50918d821b142c1508f88820372846c10f0905422e34b869d09b14226211845a8fef212c3fb50878c761bb2842c6a50d821b92841c6150c1e1b0c372508180c603e403e507f80c601f283ec84b0f9d41ee364860a8b0f0abc33844dd811e10dc20544d789ba1a6426b45838b0e03642c150798c7641de34990758a8e1bb2839c1ff04d141c636c85c1107e202e427880aa0df14fc376506d8d5a180431e906b8db21bd441e906990a62142833c1190315419623a84770069418e0ff82b1049141862a6905f88d6144a82ec22f04a534c6225844f1a61) (ReplayFast.packedGroup 6 0x122296ac4730a55472616891c8a5a7198406e52d1825e127a967c62b0dd94b3616b839291ff059c0d748cd919a0d1447f52cb85ae1a02964d1750fea210436d52c788ca14628adc2b322b54b163658708a587017c3de913f221245040068238a583021c2178806a57f151c85a80dd011206c295ec5390a614aee1cf83dea573014405552b780a6088a95ac7310f6d4ace1ea91d500e94ac601f805d01c64ab441992af8e9e1cba956c19f01294aae3538222a55316cc30f52a78a8206d2952d1d500e54a8e29a853f0316007405552a1808a02aa94fc57508f214aa94ec1cd0222062294dc0c90b66488294cc6cb0e051d9e04a876703c14a5e07c9295809641fa949c1c705fa04ea948c5d107854a3e0aa84c102e948de1cf84cf246d1cde14e81f10e6d49063159240a51b020c02f82a30386442a8fcc5bb23f117ee2fb85fb0d454a2e35486ec836702240d952898a8a1bb2943c6cd0e014a162b6859ca5070eac1d486a28f13021414f833f0f114a068d083c0a4ff197c380527d88ca144a93dc1eb2336444411b527986a2048293bc43d07cd413e2148425209e411c2f683e0a4eb109c403527380ca074c06e52718d9615b4382526fa2f6025a936c62d0c4949ae3348700a4d30e2c1bd511d8e9e4472933c1d3055a0e2c187837aa4cb18a4931c6570c45485e14e81f1010a017c8a08779242d46b615791aca4c30a848a0525f83ae0dea92ec6330dd9496e31a828ea4b30b84056863320e9423e0eb908ea4af16cc31252558b2e115a929c65901b94946317828ea49f1ec43bf524d82120552925c057078149262ea83e0a48f078404b87678e621d9a922d1a1078948d62209234a4870c8c18d86a2a11f0aec84752418b5a189291fc74b0e6548f63148624a4770fbc2cb8079247345440f05237887a0f7a91ac6ff244148ce2ea86730c1d48c62a1849ea45f00cc111522d827a445c11e522b873e0f02914c0330785489e35286ec8b27164c25281e122d204f2912c4ad0285488e403911ca4430aec338521f8dfe0e1290ec1930269464609e919102fd482e905837aa4371bfc1be5219804a087290bc23705f20dea90ac4a10baa0f9a909c5430dd9484684a8224a41f10fc906c39f07c1482e15d8700a413036c1bd52078d961c02902c62f0515480e31686eca4031bfc15d8382a3ff06ac37651f18ba20f128f1c7eb0d19473e08381b90e661cd43a9876b0276077c17c838706f544f604a913d0e6547063938078a3730fbc03c51b3873e0f1239bc0950e6e097a8d8c8070eca469e2cb81e0a3430e941d186a2850f013c143841d015946760e28806a2fb01c48899128a2a71b2c2b68700a27b1c9c038513b8a8a06c2196c34502410c96192869b065944e689e83d48e7703cc39d513380b64702898c08123c544be02f919c8477017c11d509d81c644c284dc06921351c36030870c90a706ec897484f874e427212ec08504b92136213913290970a6489c4843810e473a41dc2a3237120e60309152906f02048be4833837647c2418c1bb234d20a621291b0904f02048d94825853a44ea03ac05b00e901c602d807080ef016c03b407380b601ca03cc05b00f105f6041817c846f017c11b40998102026212fc08504bd05fe041817e8307020c0c143d580c20f5204ac08101290fde04383f687a701841e943d980c20f621ebc06107ad06060418180847b017c11e423980be08e20a1c05d028504f602e813c827f017409f414180ba050209dc05d02750fd604383f487f3021c1fc40978102025a131c08504c50fee04383fa84c30214130481f908620da40cc84310311fa642187e88f4b210c3d2480d908620323e6c84f0f991e4642787908e9720ec3a5480790964682385c84b0e151f16425881e8f67212c3e2479f8f661e7a3c2c7b30f09201640388048fd7201c3f547e3900e1f8a3e1c8070f85206e418881a8f8320c43e0480f9062203a388c8530e21205642988148f631ec441447ff8f621ffa3ecc7b10fb11ff63fe88268ee71ff43b947fb904a1fea3f7c8250fdd1dae412876a8e1f21343874771909a1dc2346c8390d191c46419868c802f1c4400b470f8e1e005a385c70b002d45fe074805b22fd441e02f9106a253041c02e9128a3f706e48fd516380ce458a877c6c521dd42c604690b08817023c20540af811202ba056c0890159090603382408493019c124424580ce0912121c0670485091e033824684d302341345073811a41ca24fc6a9093d0f8603483e082ab01940aa40ab811202aa054c08901511b9635286e4a0cf022c833418b8116062a0c4c08b0311063e045818e87c701a41f143e580d20f921efc06907bd424e1d39092a3fb0124840506380ce418a8bfd17f00e147ee0418101032a05f28e0c59707de47028fcc5b9006945260759148a3ef18dc3765195853203bc1c482c88e77465421385950e76212c3b287cf03ca0b1422d43e780d20f9a8fac6570e0d1f2e3d887ca8eb7212c3ad4227844e08f28a6c193223f03bc043914d0b2e447c39d51f38b2e07928f8c0ff027546b633e82e0817f02fc8d6873aa3df0ae48edc06723b547b601983c6a3d707dc11147898f12098a03ec063009201f28f4c58f03c9465607991948e831d0405f514d884645328f3c5010b494796012801f00f9478e3ba8098a3c326ac1af89bca317)) (q (ReplayFast.packedGroup 6 0xd241a283471056464c992899f261e2a8a8c9c347068a0d241a1868f13262a5c5a98b238a824882415c6c10d8e273440f834306920d141a3882b0d8a1b0c3478b23169e264c58d8a9706ca457442a87dd23261bb431a863b16b211345a551938a8a42445a64b23868e0d141a483371646464c4ba4b23866e0d0c1a48345068e20ac98789a31336263c1b2915d10b21c6c1ca82bd05ae4c8c4d2482b96ba2ab498789a8903f273436386c1103e4c9c1a98351164620ac4e9930f15a54c9e36086c7139a207c9928b4710562cf2992c3370a1605bc1c8839503a64c4615683849647207c4e686c70d820d4c591930f264e2722591c35106a64c9498f89789057207c19b89cd0d8e1b04415835306a22c8c4bc919387220e541568385018a073c0e981af035a05ac2a3804501592c8e4158353103e0cdc36189cd26221b1c36286c1261e27142a8839513560b5c16789cf12c6091c31f822f203a407c22085869057207c19b86c3139a4c4436286ab16721544591919313220d5454a932d071e0b5c9958b43105618fc99b532d93220d5454a835722ba216438d839526570af416b8b43264718fc33b519387220d5c8ae88550fba4cb2591c9cd103e0cdc36386c10d1e1bb49918a9506aa26441c88395232606ba40fc6c70d8a1b04347932b103e0d341a7834b152a264459c8b1906be2c8c59e915d10aa1f7499186ed265b15148488b369647207c1a5834f263e264240fc6c1139a4cac598881f164630da40fc351157a0d4c4de86c7179a0ba43628c330d864c44355868f0aa2207c37988550fba4cbc37686350c7630f42268c2e903f1b1461985510d561a5c347863d0c7e30f431a861f0dda0fcc2a2853b186230d423184e320c21fd43f4932d103d4cbe2a28c312123118c271848896474ccc59849cd8d8a1b04355811d139a2c8c848932b265e4cc41a9834b137a30cc61e812f0c7e30c499c9335186d4ce698b85510fb64cde83486f2a66b2c8c848933106964cce1a9931f13794cc699786c11646424499589cd023a1b1c36286ab16722c645a18b3106be18fc1a786f51322215409787dd166e118c247532f8d822c8c848932b023a1b1c362868f265e2ce458c8b3106be0d341a78a95132218d409786ed166e15045e28b3ca65f1b0459190912656273408e86c70d8a1aac347835306a20d2c4de8abd179a30cc097863505d230c437684630a76150461a8c370a9a4c5c27187db20d21f9438886f3265b175c259532b98820d2c5a35329968e0d445695325967a4c761a88ac8a123424419b83910d8e1b041ca82ad070a074c062812d0dbe41fc0b95091866e2c8c08e86c50d821a3c992835306a227144e98979264e27242a8931d138614244df84e9089e273c31a86ed0a6e42448285327866e1b1c3609326a64b0cdc591811d0d8e1b143608b47167226441aa8a95264a2cdc98e8b3d264f0e441ca82ad070a075c36f85a2a64b2c8c347850920562cf424e86ed264718d431d8b432643113459a4b23939a1b1c36286c10d560d241a28347164604bc28489751352266c4c7836505da40ac4cf915d10aa4c8429b8543133a265c23588350b522684304844d13494c8634792218c5e1bb2815c53d0b492c8e9908337068a0d2408e86c70d8a1b0459189a91336263c4cc8365178a267c2858391072a0ab41c281d70b452c8e4e69321066e0d1c1a2811d0d8e1b1436086ab07220e541ab82ad057a0e1406c81d72616488416b932720562c845978bc5164540ae36086c5068a0d1c1ab902b24432a8c54f8a9d178a2ab2815c2bd055a0d5c36386c50d821b0c35582d72442091c8158ba1264a2e72815c6ab264e4c8c8155327976e2ecc992c63f105e1bd2991c6970d1e2f1498b8bc90fb618bc30f87f10dda0fcc2a3853b20c21134696502b97262e245c78a3f0aa240aa990c34506920d0c08e86c70d8a1b0458d899316ba2d3c1b2812f169a2f145a9931f8a164c4a86bc4e321ad4c765e2931b86ae0e4298cc5a90b814c5e23184e3091540ae117863f20554c5640a8808978b118c98a4b298b52202c2e049cd8d8e1b1436086c3139a0d141a48343023a2d5c5e28b9b13462ca419b812f06ca0e441ca8b8d055a118c1c281d726162ec498ac4e322ba122c986c7df10ad4c2e2858c6d8a82167a4e6c6c316820d4c1a589cd18760cdc98586c30d8a31ec3608ca1023a1aac097839118da0d5c231848b0fb641a498686f6a6171b0c270930b168232441a989cd262715042d253118d8e1b045a0835306a20d2c4e68acd18764c3e19b8391072a0ab416a8385039e074c0d6816b014641fa986c6c518f61b04650854b0aae15446438c910a6a1682985d30d193e13c42758c6d18f64344985530d89c21b1463d84e318da4c34097930aa61b1a6424f854526172d041a989cca61314f4376530788f214b2982c10b03114c0e31486eca6030cdc37243c9874e0f821dfc3bf00420f2297fc051082e4bf61d083c0a5f714dc239849ea5f320fc86d52f78fba202c2df868909114bd623187dd09114bce35386eca5db14e435685ad080614ac976861ea5e30534977c6d309bd4bb631e92eb8a961bca974c471093d4b9e369814d06514b962d6861ea5c714e4201852a8a2f153c28b52e1908e1b6a96fc2b307014b7641f86daa5b71a9c8fb52d98b6216bc01a52d789e2) (q (ReplayFast.packedGroup 6 0x1a403380631d0a254e7f5825120212386034806700c60fa41f78e8491b7181c46d48cb8c0a236a453c8a7042623841178952914f229c11788caa7f3092c1268e96a7ef01a40318eb70bb63aba9f9c0d501a201a4032858b27e616229fac5a926321af4886493d80d2019423884da91bf237c117894891bb24f446e822f11254fce23c84daa7e3035406886e527121b042c553ef8fba1242445c5450a8e0f02440c88b069622029f6c27905b94fae29d86eca7d339d41258e92a7cf093c1268ff291b7236c1178924a7cb242c1a588b2a7c701a40318e9f049e40d29f0c019004a088a9efc06700ca0dc419252138c66484a89ac7290f760fac89a53dd852e44ba386c70d04714f6e34e86a104114f6629d81b4a7af07ac9eac2a504714f4e21f83e0a38f0adc8e353d1882e4f3e1d0840aa79b03140638155279715dc1c253c98d9a1c0a9e3c52521e54f162bb90f2a78743b412053c18a22060a9dfc05d03921d0a1d7c3af0d454ef606180c10742015401a53bb853a08f29dcc1150996055294fc1a726090ff629c83fd253d46460e08107032a46429dbc0f520fd4ed61a58b42a767185c35153b18a7e16829d7c1b1254e042c87944f989f24a129d6c37127570cc41c84f4d80ca018c0b64f239e963d342538f22a753019c121802b01b94e9e41f880b0b7d4e8e32e93a18d921c029cbc4710da61a8a23ac47507854e4e34582f6a71b0534369879ca71715042d050e38d9a0dc4382479d88f214ac1e484de8d0f1a1c40785c10d061a2c36c90e305ed1a1e3ce884505ee1a1c36c5387836206bc02680aca4af16b41328620a2771b4c26a45138a9e144a878c63b014e0a32057c051015d3cfe047808d24ad3cce15e867691471424372489d913a4e844514f318d9243c2783c2751e0d3cbe10885c49e23023c045853b0a5d3b8e8d683949dbf0bcc351489d868e227276ac6291e211a3634688d98fc61222469c6310dd9230e2a3841e917b189431386290ce121c679f8f31032e3b1a424c8f5066e234c9d18871109122ae797824b1e5121c6438889d868a2272438c8ab10e218bc457c089003602340158223051d21c645780cd005609041c5808901161a9c31c86ed117a06b446c8870917b04749c386b311f644ec29d88bd271a4e4a45ec6db107e1f741a288bd219a230a46ccedf1dc60cfc76a48af8112023414682890c724e0243ac089011a0b5c9cb4849866e234c46c93a311462124799887490933c84105938b023a22bc17482f70f3e21249cf53a58dd60a329d1c347274144ee044808b22754e861a888aea73f1acc36c539d8a7a13e4974539b8ca21ff43a150c19e72065c75f4f3d86ca41aa76ac08901163b547714eed811e022420f4edf811a3b7c776819703363cf2776cedf0112023476181951dd92416047808b0a6e4302469c8d31209430623985309e430224046808b21820a3a76ad39b05fa3c847b5819f1da917962f286a2a73702240458f9b1e56067c76e5399a5560a3a9cbc63505193e7619b93889e5b203c2df4edf811202340458edf1f3a067c7965391851e4e0600d802b0445498e9c786d89f5b11e42bb85329e23023c04692629de33c447d64ee38112022c7788ee29e831acc9c84ef1a7023d040cd8ef08e331c6442b4ee39dc63e829cac28305c14e4e1a288c6a7230c0c36d938f8e3e212247cd1fd072923d647c88f5270f0d24438c34510e145ee01c807322f6209a47cd38711f200a4065815521a223d4044808b11f606b40d8811d0a764e3c455c34511554e3e047808d05da1acc1a288bd118e230c23284f109161f6c38885a70c494e36278834511794e1e044808b21831bac0d848fb8112022c86048f991ea00a4065938702aa022404581ad02b24e24469c34511a523d601480cb02aa3ccc43a9387271a056447a9389120923d679988750052032c9c6811d02aa434447a88d90112022c35981b10a76150447c88fb08ca13c4875538d9e6621d49c5c089011606b29c4c6c50dc94e1e044808b02b606b29c2c6570d014e0e36285030dc93cce1a988ae9dc73ccc0cf8ee2a70306540cb8ec89deb066c77a4f119e22065c7ea537f856207fc121537da22604ea9bdc2ab26e14de602880aca6ef1a0c34484b2a6eb081410386a2a6e7021414a8742a6e307dc121536f874611c41e0536d80be07ac385536b8bb60f5a9b4c1070f714d9e043842d100d416e15181cb22813f962c8855e9fc73f9482d85951fc53f962c885971fc94d9607b827b01594d8e0e78188a6c31ad437a535f887e0f929aec2a904f24d6e0fc826890a3214441e535988ca14529a8c06526a14d5e33b871b10894d5695283d2a2bf457c28a53538c4e18b4205535180d2135a9a7c43f0e0117de25e83ab0e0217dc1f0534d8072103c04b534b87d60f5a9a4c51107e91e3e3d8878ea68f023415980dca68b18b43105343856e09029a0c11721e615dc1be533f81fe041c75d533d822e43ca99dc39f00a210740568639078d4ce638787248f7301743dc533780ae4cd62e88222a667015c01a53318da21a8a997c29503da09b412f532d81b603248f28242a65719d41665327839a04440aa5325897a4c8e21e83e4879310dc1e4530f837644dc0a05193839e0acc1bd49cd850a0b9607b80ac85bf0b9406382de9057151c05381b4903f1b0436389cd103e) (ReplayFast.packedGroup 6 0xbf4151930e846b128403480270032059c7ef832d078a08d41e1432d80ca01a47ca81bb00ce409401285bd0ba2401c126803d233607ac39187250e9e1dc44188141042e002c17e826b10a6414c14e90b1206108d649e83b70d9e1842118c01700d2018c11885971cc908c62278449002e018c0348eb10462019c74280651c92111422880d501a2016475781671c66399407f81bb046a12842c586ef065a1c4c3a282fd0f623aa437f864f1d650cb6033806900c63a1415282a31d661bfc754423580c601a40328e49037603fc0338e8501a603443dc82a505460a5c7598ea91d2a1bfc1c583808463018c0348d99010e020c430886b1d5a395c31985270459005e2228451089e12341f483eb002e256436e883f107a211c3ee9069100a08c449c90ab09121664342846908ce11944a28235127e21ac033806500c601647268e430aee256c37b86f3037a0a8c2ed871707b108d60dd813d0eb21efc1ec85d50c2508c62278017089224bc24685430d5247dc30a420d87320fd200bc3eb088a1124228848d00ce019403180270032243c48f83c1078a1a9c453850d0942249c00b8e811d4a391c44688810aee08b472a812583824da200bc91f091a229c2868451089211141f589270d9612840138019078a174430185c70d4e0f04487806700ca018c0b3891b096e15dc35182e7045a049400b8e2b1c4638942ec81bb10764da471882a50dfe38ea092c06700ca018c72e8e3f1ca217640e0883b26d2398c15286ff1cd9005e173802700320f142e8860307d60fa4222845100ce019403180171c8639042ec804303d6083471e8101024a0a9414b8e4f0cfa3912116c0d1004641d40c5420d81a201940318023037243cc71e412580b21cf43a2870f0f7e0f34118401780ce018c02c80ff037604f43ac87530f7e08c41e6822d1cde005c8a08081010e385497f8e86802f010c0dd80ff027a1d443a4875d213e0344033806300b2008c05b8017024a08d48c890f31ca504960218891041a049211ac46509121f6c3f88515032a0cb48fd422d81fe04f484f82e70bb208b43dc4231926e255c1ec86dd073220f43f8927d128508b6151806300b20f3411a822d0462005c4428043060e39da2ecc087010621a44318865258e17642ee8465217d246e033806500c601643808e8b1c9a39ac71c867d037603fc74c891b027a0a5c42e9136924f123428684a1004e00641e285d10d4e0f04487806500c6249c7528e7d1c9a059c7358e390376010c07f813d0ea21cc437680d100c6008c2a385390836062c7108913012d249e0138019078a1a9c1e0890f01aa034449348a7804e006448f83c50ba2180c35383c1121e0fac1f4844508a2113c24680d501a2018c44c8e7b114e249e8658588914f018c0338e8900ca392c37788a7124e1bfc9fb886912ae383c36e81bb215d249e03380631d1207ac0328e4b00b23aac38181c705fa0a8c33e8e9704962174885491f921e0fa406a80d10d52247c44c8927178a248c2c24e0f80ce018c74480591d6e4fdc152939a914f019c0318e8900ca392c36686f90d921bf49fb88a71d552f16365893c924f1aa406a80d10b12248e29b86ec90bf016417e82a310be4c3a48fc90f09324a2a48dc06700c63a2c73e824b1d31245e4898e271c16065c7124913922638440cd8e509227067c0ca8e0e921f009c00c863311cb17341e148cb812e48fc091488d80c6020404388611c36105c7504881854a0a5c753867d1d251236440848d0dc6232c472850901a6030c0348067004e00644879017078a182444682e327c5243e06980c300ce018c013801907d63a041e28609111a174417193e891cb1b8c01380190a12239430483c491cb225448780d3018601a4031894b05c60b1c74983eb2069238e00a80052565232e9f2848d866e220428488e3023a2204246891f122e140c48d88e51196248a472c06700ca4f7c192892b06ae2f12465c609124e247c22689130c6e220428186a501aa034403388cb203a432c2c2448d9246182430288e3023a2204281848d1266113c49c448d91021384472844f091925562d485be924b0b5c1ca448d9276252423190e121761232491c02700320f12472c94b12aa24fc23190e121764c5a471c06500c605aa46fc34511d5232e465888d1129237695a809691b7009c00c85cd0789229e17e88e2913301a40318eb507d64162440c8dd11be4fc419b8335114e2202446c609111a113c44c48a780d2019c00c802511b6229c1f59025119609341119006914f034c061806700c600640128e891196088c73d824b1d2e0b8c30388a691b7034c061806700c6006401288e50446236c7448e7b04963a5c17186070cfa4fdc49248e581a6030c03388cb0c12249c48582e3058e404a46dc0670032009411188db1fda22cc109892291b7034c061824d049e3fdc46d82e291bf2374034806700c600640128eb5205241641f5888d049a414480583351196088a46ec06900ca237444a88df09ae224c274888c91bf4fc419b888091bb01a4033806511be437c7ce833727e24074372904b1f161b0c25388dc91bf237c36383350dc9237e80886a501a6030c0348063004e006401288cb04464f941f483ef1cf20f141e1824b0a863a54171867f0dd9232e30286091196237c22788e5045e25529fac2e927e9404647093e49fd7)))) (q (q (ReplayFast.packedGroup 6 0x104c29f8ea11caa14444a085951cc1255e350869b09bd251e35886da924f1c74244439b83e6152c0348025124e168c4ab89470fca0fbc7ef85950735255e2a585a307d20fac4ab495b81d6093c14b88070f721c8c001807092b31c8c038492780d2249c1f583ef1ec9249e0348063124e38ca4abc54b26a201940318e691c961654256893a928f152c9a8806900ca018c7328eaf0b2e3924252893a921f243c376494583e244ba49ec29d2285166e126927a873b0af41278fea83e7166c1ce893d03e5250e428837e927b16940138019093a24e629f83c0926f18d437649338ef208e2497c24b27b9247e0dd81e49237198c38148cb804e006435486a70789166e46581f300c6166c0b38ea491c3034c06182e28b3707cc1ce88cb00c6166c0b385071b2a2192465c39d03e6009c00c88cb0b36141c1e288db25e5232e03483eb02ce412a462c02700320f1496d83c08bbb48e48cd439d873a1772402c06900ce20fc405891b0cc618022eec8cb091a253449984f308db11b436e439d919607cc097887b06a623121cdc5dd07360e723f2c06900ce2384812439d87de401a0f9c8cb00d2019c0318027003207cc7a88e330fca0e741e185d1123d0e7646581f300d2018c7198f5d07de3d9437187e5129a219c07680671ea201644978805076e24ec1ce8946925f01a40318e3300ce3d44036891f87363d2a3f2c1f300d2018c71983ef1eca370c48f8f6688db4fbc41f439d8d621b5c41f883d10161f949bb84b30b8611b4237803d03d64ce48cd42fb80d2018c71983ef05f63d921cdc24d112907ce1f581f285f7009c00c8507078107ce03181f305f6123427f892685f7232c0318e3903e60e6c4a688670942019c71580651c4638bc06980d100b20bfc21283e91c4e06ec078832d261e0bec71882f9243e38ea1cdc06500c614040b642ff80c6019c71580d301860a9415182971c7638c48c68e2c85f7176c1529141227e0f64009839d0736453c17f82fb0dae1c4441e41f380c607cc713492787d238da0f9c0631c7201946c3816d03e6247e2cd82278a0e21920f9c4e100ca018c71181bb00ce38ac71c8d8711960354068806900b21234433893b0b1616144a6850d07a212ac25883cf08e6252436480f10dae20fc405891b0d46180417386ff106a38c40f982a305fa089a48dc5a70b8e16fc4a348cb8b1e005a453c7bb227e427c8a0800b0279224634e869709b522163e1884690db1bb406980c30cfe185431c82e090d7020c84e4863854646ea2eec5d1256d11462a192e880db009c00c91f0802f1234034806700ca018c013802300320094228801700da380474f90171f12412c1f7904910c63d7424d850d078a128425f84b71fae171c2e881bb0d463fec8cd87230e9e17740a0486380da21860328063023a05aa11ac5d127c101b600b806900ca01b44428f9680db08d4246844f08a2112400b823110c62184286844501aa034403488911ece3d0c24c85850a1e21ac03680130006041c79a85271ec60fd43e487cb0e4e1ce446580971d9501b60348f430376019c7a88059004e006401288a71d96246c8cd88cb1e9601b42e88221252220ac436491b8a1e06ec03380691ea2034402c87230e521d3c3ad876b252604ec0bf81df1ebe0be479a83872402149c7b48f63054a4b02465c06700d23d4400c802500e2466c1278f4b1eb217441408220914f020401c80970e661cbc3938753100e01c4115813a90d71aa40348193114e3b2c0cb8f350a4e21ac316841e914f030c00c8899910202aa448c235091a114422480170462218c430850d090a034406180690046006401d80ff110a3f840dd84930932223478e8891032606540558fb5082e14ac0c5489180ce01a4813803b01a6048c3a5874d0ed21ca40ef919b22920e1c8049165207d22360cf88ca910b08c411a848d089e112400b886310c2143435480d501a2161429b920310d5220620e86ec90d7009c00c8717078521a64348fa303363bca434c19f032a3b92430c3ef01aa03440348e071132161443092fb0a72219646d86ec90c708d406a80d104620fbc0b388990b0a112400b806910c214e4703920290c301a40339025004e00641e185d1200e0934447485f8e9e04ea38bc6a70dda18dc318892e846b08c400b8445089211440138019046a201438b83c4900b019403184fd02d91c5e0138019078218dc35384a1091a034c061806900ce01942e385d11e9a1c5c7bf90271f923d4425f84b7007603fc35188310ea2427c398872900e23fac402833105ba09ac4138f031077106c37648058046009417947178ba2171c353806900ca008c01287171ee23e5c7bc84bf096e09348cd86a30e4620147c6830705e5201602c81bd0546217440347178d4e16f4250806900b21c5c402826b1076466c8048fbf1e9612fc25b80ff22921a8c4188ff50ea21cc4413885f1dfa400c97f832d010e401242fc30707160ce241dc06900b21c8c392874f0ee204f40a0800b0006004407f88071e9608ac10b480581a6030c03488050e46466c7df8f4b22923fd416e83310716217c801480580d20164012874f027a050400580ff05fa201c7af829d21623d5238bc0690046009405c81bb1f7e3f8412684bf096e49ec35185dd85f20bca2ecc6ad0de50f36201861e846b08c41f78017088a11442468234865b) (q (ReplayFast.packedGroup 6 0x1a46ee883a8fcb01a46ee80d30186006492c80a88ee31bb433f82e08e8f01a40328f7101fe019c7e4803b004e006477980e10e8e1dc43998095012e09ac20684af1f7e466c39287490fc91dc63a380691de603840328f7101fe019c7e4803b0e4e1d2c8cd812310fe3efa3a3c06901a2008c0c98770873b07cc03481db088a0344011839d03261d1c3b8c18910d11d1e0f9844503b601a41ce819300ce3f248a4872b0f320a5c12780eb01860064054826b069e0b221cec06900ca3dc407f80671f924524391874f25263f6439287710e9200ec091848500ce01a47e4824f004e0064012806d078a3efc2de81eb042e09ac13690b11f99076e0f98445007601a4033806501d2076c3a3839d017202ec0dd81bd1f123dfc7c183ef088e45241278f950e461c94394872d0dc6449c3a487710ed61f640f38877090a048c0088103046e3d04283894c90ef019403480671efe009c00c806d07820f147bc840d0b7a07ac22d82c5042d0e7622281f301d200ec034806700ca111c0f087690e4e1d2c038839d1116452443b8f7e911701a40328f8310ef01b407f848502451d1e4308447088a0fbc43b81db03e603a401d811d01a6030c01380191c4e03fc0dd8747071607843b482dd0e9620ac3f2c1230e9b12141e044478b1e111a3a3c877088a1f940f983ef1c4e03fc0ed80e90076047406980691c4a0e1c44584850a8a048c0da87470e9a45943a787292526466c801488b83e611140ed88770fca0fbc71380ff1c4a0e1c08e80d30186009c00c82dd10560f023f2c06900ce009c00c87e51bea222a713c06900ca009c00c8dcd1f2a222e371888b10d93896074803b00d206ec8b581df22fe0bf43b4824d0e96400c091887f890a01b243cc53b21e521de0ed81f3023a0194031816d09c221ec28385010a1621dc43c887f08c61ac449386d69ba71b8c43641db83e6067c0c9844501d201a4061806700ca016400c83ef1ba6389c6e68f891efe3b5c7ca80ab0152106c371841704d621b47c98f831c4a021c2119149049e1c8c39588070f32076c1644e278046064c06881f31ba6062c0cf80690186019c00c8e270fca3c0c055841d00d2019c7168df50dd9389e0dd81f301a2064c01184451ba6062c1f7819f01d201a47138f131b5e3c6c3718e2d10da3c34712824f23764d8c78b4e2d804e006429c8e2b89320f02714c539083d389e0618019015602a431d80d10046062c29c8bc49c4b01a4011829705464d8c81d4dd3832a064c03480c30032374c43482fb0155388e3588e2189661fac970487b888e21ea430c86103e50e761ce80691fd6383e1268ff4895f006490c444580d2018c0f984af1cca11142c7806300d2019472481bb01fe04f43a987691b320344061801901e207840c9819f032a387472b80ab01524a8c843444580c601a40328e4903e612bc73281bb01fe04f43a9876901e2111c0f08193033e111470e44478b2a005a222c0f100c601a40328e49037603fc09e87570f32427c0338e850186016400c80a9088a3a44707827b089e111c74a8867052e1d02222c0f100c601a40328e49037603fc09e87530ed2019c74280d10046021414e87b9088a07840c481951cad383e0618019015209ac033806900c63a14707827b1cf23a54125829701de0b2a49cc19f1271383e061801904fe02a249cc0e3012d2196369832e895f12bc43285a5118b009c00c853d1271219625780270032141c49c806300d23664432488d8a7e4972442c19f248d1cee01f80e3111912be03180691d3e0194724873b1d5e1b8c031806900ca392439d8e65118a1654257888512992316034806300ca392439d848d002e253435888858dae22141f8473b894a13a4276848d12991c5e13a80988737156c3ff875883e70e6c00c802703e60f0c2e68453878212645e241f3918a0e6c0b381f285ff019c03180f11cb90bee20d888083e707cc17d8431118a019403183eb1c4612b439d82ff0b2a389a17fc0631c42174471482ff00ca388c0e4840d00b2114c38a80e71c16106c38b47158e2a116a229c4531c1d388604080871c16105c71a4e0f8ce6018c0338e2b03d60bfc0328e23039201648a087450ef21ffc2af8e0f225e08f412582fd1c5a38c41c588e09c1f1bbc33980d501a6018c2ea863f0ce238ea39dc39b004e00641e284990c5a4a2a17dc8c5073607cc0348e0f05f616547a142fb80d2018c7198e250dc6019479281c9084e03b40338f5100b2009c00c82fb1c4245043a287270fb21cec1e1840d08b619cc30a473b8ba238da17dc06900c638cc712842700ca3c940338f51004e00647a1873b07860bec2e888671e960934429473b80d2019479280631c6638940e480ed00ce3d442a58059081a14e439d8ecb082e3d8c295936708e61c8c0368e37a3363d2a39dc06900ca3c940318e331c4a072421380ed00b2020401c87450e8244c43ec876b0e76116c0f28f590ce60e1c4704e2580ce01a47a8829705460a947ac8f5f1ed20e2c33e88e09c4303540348081010e3b2c9e88f629c1f23140b3839a928318fc2ef471d8e3a1b72462c39b00d2018c462849b1c5e0fac7ae48c5928223125e2c8cb0dd92506465839b03e601a401380190dd612641e0853f0a72104c1168bc507d6411c7d78511128216547eb4bc580c61bac013801909320f044658539045a) (ReplayFast.packedGroup 6 0xd244d04f639efe3d8a7c4c4f109c62e7a7bfc34f068626427b4c3391c053d9e27784f116dd3d8e4c9834916613d565a4834316653d364ca834916653c762a093ae8bef130c2fb4f0380ae4a423b3c0e30ecd3bd60ea928e9de718b49764593837e164a773c0ed24751e260e187889dcb03b489948db81da236a036c0ef00d908b6071822c9d671b9c9cc49418d6a2502757c0ed22693ab60e893c49d3703cc9954e9980be416a74bc0e903c13a462138fe49d1b075c9a04e8b81da474a38bc0410e2d3a1e0e293c09cff1aa49cb4e7d88664daa73bc501250939b601f92ac84bb0a7c12e484d81e22132425c0ef109539ae215884290730a8441c4837807220da5e2c201178921860e88860927300fc49c4e678c5e495a731c3371145394e0e991c690670174419482781c2209a728c62b25c9243e0e8890e873b17a41ce4e4f808a4eda726c3372705392e15890729c93176c3864e458882390e15a80dc9c8310f425e92ba9c7f0d5c1c94e3786960d144744e2d8f2618bc1a2835111412296317862b114938ae42086d89c2307dc12048cf842617023c9c629119e1e4c3178e109c4b1a643724e1191360b0c4414e0f8d6e1bca406c6eb0b491e4e441862f0c56383c44d88c90f26084440685c49c1f0204042862f0c56226c464821104ed38361b893c89beb084498c4dd38556091a12ac21104aa4c644058780993700bc00e82228e7f1cfc000800f26a92f16184824492df07dc1224953881649024a8d3530c4125368898072929749340ba48e384da4652386c8e30e19252622081d70dfe162249fc1f1277524ee2bb9306925f014c09a492d9c4a3bd47d2491381f20b8a43dc03910f5243e08c93c691b70fbc2cb845c9197445c0a048c581ea4a8244cc4730a59225607384292261224e2db8034910b0d1464d42318d5a08c2440c5ed27a521ee070913c8a53046429490f290ef073c187811102aa456c0b090f308f24f1436584d490db254c1278e0e90cf0e04943837a90c310e42938588900b18b42dc84010c3d1dbe3b7880512ea084c4c44805841e08444d0476f92ba25bc10a895e8e430b7431a82e288a7150449b44478c7e1bd442b87a510320c0434585e0873b1a5c348869d21da07ce155824283b71abc2d493a70db1010e2ed93d4802f076c00b804307d6019403183e91c95010e0328063002e076c02183eb1c7d010e0ed83eb0086005c0f9811d00ca018c0138019073a38340cf8447078221ec24c81b4888f07cc00b806500c60e74706819f0086047443d83cf8a8e06d21cec063002e01946c4804310c221fc22386e310da39141ce806300ca019c721802700320f0c2e88e41049622521cec063002e01946c4887f110101b60cf839c8087005c43b886103b607cc37188c51196163c0328063004e006428385011c7e0f141e0806d0b7a1034720804310da3912021c06300ca019c72181eb084a0a5c12583cf00c601940338e43049607ac02180f10186006439787650ede1f3c49c821708b6383413582c50152064c0f343cfa24e08e41e8889285ff1a4c34784de846b18dc353906e84631c84379422d807e2212113c1eb125d01663718614802f37d40f980ff03b6019c0318027003221dc4658453002e0204048803f01ce016437588c5093238b41e0806d045a10342a3891310f6025c72e8e671cb61cbc1cc936c80b307cc0ed8df510c221dc229801701ce024421288cb00c6374c113850709fa24b471b8e5f00b2072411a4227804e00641e088db083d01664308df510ee141c27e82311009005e0ed81f310c237d443b8453084a232c0338063002e0bfc72e8e871c2a111c043887f0dc601644368e7e80b3018c0338e5d037603fc0118059027a1ee43a982990ed23a0c0f08193032a4d8c729405990fe018c0338e5d1196035406884a1095a3a2c02c829905363a0c74686ff044e162a02cc1bb119603fc061805900320f3c0f081931131005e6fa80170a0e236c4628bc4802f07cc6fa887701fe005c25084fd10ce06ec0788447027a1d4c3b48e4890cf236c46580631c2221fc376401783b637d443b88cb00c6219c708887f100a005c22784ad121e24fa402cdf510c221dc0ed86e300c6138406a80d1127625341e884ad09621b5c4a48e6b0b161b24402492d804e0064206844908960f0c49d894b0c060f444a4486783b6009c00c844712760f4425684b11292219c206844b0786180c4a5486783b607cc6fa887709c2111c4a4886701fe01644968e4d091a253436b806305460a5c15289431d3625442f58804925b07cc0ed8447125a03c40dd8425023a068443d81e110561db471587d90ce6116a726c0f103760f3c724c1e5069e0782723c50f0b09114e00c80271c8e0f0c31584531be9391e2098415178908d601f806300ce397414b8059226209d411a8e5a9c7b149c0c54e37837607cc01f80e3088e221271ac1bb01de1ee2719c2f923250f3e3b487650ea6201c1e7813c9c57034c06182e0924f1b7423289269c4f120c3514e25833e06547734df583e604747a6488f88261bb2445c40d078121fe0138019083638aa43bc3eb03b51f960e48747895a04f2222d2fb07810e7613a809483b711140f9806900ce076c7e4839d1fa21d1c3f2828510ee0a047df824d0186006405580691bba1bb444785410892225243bc7e5050a))) (q (ReplayFast.packedGroup 6 0x112469b54a1a90e2ecaa4fcbb7293b2dc42248b829afb2a2c1178d7ca93733042258cb2a933037404e8f1ca6af12042965031a6ae1b641bf9030a92f15bc0a984de948752641638a411486525c527549996ba35d45a88557169d525e2ab8d74a92b2d0c5e48b5929270d6c8355491851e0a2c04e82af05c5523e1a28ca2a91b0d14531548b868a2962a44cb1b06ca2cc2a43cb7f08922db2a42cb6716f2112c5d954838d4e2c8a948cb5b178e0b1c5265027a5222f2a28ccba108d614626bad0270bb135ae1a58cc49a5735ac695844d1ae952062a086eca8ff0aa4170487b84ea21eaa3ec6750e2951ee1cf83e287070ab41c1530b8ada4c2a8ccd199072951e6064858ca8ef142c98054758ae21c1a69fc46508d634faa39c545093d48e685b839491271b3c35185b58b6a224a428c6ad10a1457691c915c95f313ac2788af8a59313ac9644a33949e0d445195471a2ce115aa37c7f126b151b62bf8700a8d71d043fd855aa2bf1adc235855722be1bdaa34c0a5079d519e336860ea80713ec97453f1a7e20d44a0153f1a7e22ab2a07c547281d2c265848ba8a8cb112468a546382ee1452a30c12f0a12127a715c54f1c55517e31e90c6a8bb0ad4863545b845e1782a2cd0c708823f92a2bc159035d515621c8584a7cb00cc24150cfa19e4f945aa50cf869a433a56bcad706a22d2aa29d28307cd514692385c4a89f03242c552c98d624b22a26c0db056a4a642c28706a89711ec9b6544988f61a8aa23c7f50fbe45ba680c44d08923402a22c2c515ba0b1c51542c5858a0b0c534544382ee06ba973c33125cd5106874916ea87f2e042248b6e90cb0534432543d803e00cc1e05433829a33e2998c6a70b564cc256ccad928654ffe9ff8b90a877353427a8d04a8730d4457d44478d72111aa1bcc2309de2ff2a1ac2e90d660c02a18d431198d50ce54e834d16993d9e7b38b6f176a13bc5c84f67a8663d9c27a8b60a8672d9c2798b88a86313d46544d61981e13cc5fc4d0d9c9e05aa681d431116533e66b08d0d19f2340a6b0d43528663582a1acd3b1a9613b467e543389ce13cc68454318696242a6b0cd1909ca3582681cd3f09d2340aa17c6ad0d661abc614542d889a113c5af542b89d62d8aa14c43908764f8aa13ca9f069a2d3aa12d425175a15345d054258aa2153c5ca542381ee0b82a10c0c90b093f762c885971fb9507e7ed859520ad06ce04581b2a83b06d407a816ca837036c06482e0a8331104381541781b61612887c123221e0782469c6a711a52c261a88b089c5715446674e0f8aae383a416ce2b105950562ab85d8a82710fc1ef54118c6e41d292bc47124ad503e3199226a683153c9a0540d842a084c515525789f6495aa05c6d1281316dc3515407842a084c51854058aae153c6b04d5d8aae3572a01c211149d500636786a29513083c54453ff86a22c029f0c63525954f7e46c88109ab7118c6ad53c7a7c24f1a511c2150426288a9e3d3c727bd4f861a5835327c126261a98988a7fb13bc24449df869a277a9fdc35113092b6e1a5835115b54fde5a8834d154129f61078a7c93332a741aa8998a7e3084c51953ef803e458a838c5a90d5e41c2388c2e90d7a1c429f4c7e3215126861a589a0a7cb0d4456f53e38d821c029f0c35112f54f7e4ba834d13254f7635786d8a7ab18f434043af875a0eba9e3c34f278d26061a8898095b30d2c1a88ad893130d444c453c786aa2a5a9e2c04f01554f0627889b2a47348e442b51d3a3a6269a97cd2f725f14eee5c8835313fd4ede198838ea75f11942318d54a74f4e5c9ccc353068a21ca9cbc86f069222b2488c3890de224429b6c6cb0d454dae3618600a6d31b3c30051899e9a0d4c8c45353869226528f8c08f20ca127c1d0812b0069471e8f891c6a6a303641c153418aa235527aacf5506960d14616492b802e24aa494c0171251242e00b890aa6730d14634532b868a30f298cc34316754c3e1a18b40a5db2cf45a9c34316a54b961a28c70a5c30d2c96dc345186d4b5e1a58c40a5830d1461f4c41868a310295ac34b186b0d1461a52b396760d0c5a852ad805e43ca951c34b19b50bde17482f6a54311ec01a4cc986963322948c34b19e54a1e27892870db94a3e35c835f0de94a1e41f87dd25ad216e42d86f2a4f74724340525d8692267292cc6cf09a9495e36284d4a48f1f8c408523f8d92180291dd16b204f409c42b52399082436a90cc63f21f148060e68111031547c61a991d38696277a8e3c9a7069e2d6a8cac83f0db146461a98a14a31b1b8c730516b8d6a18fc3794a1786a6285a8a4c3530696275a8a1cfcf0b2a40e289ec337072933e627584f519f1144e2328512a26f11f435151358d8249fa899c357128544c697b883ea2270084111510b88761a02870c2130d0d42fe4a58172a177073c0d850af85aa0a4284ed073210f0d141a58c30a0e72cdc82dc343169940ee1a18b4690a3214436d50318d622e82069c0d30069409e420837ea02318fc9b0500980ae0a42802c05d261d22ce00b88b2a00713bc27889ec9ec73e4c7b14ff5868a31fa7f5cb43069226927f2c6c10e093f8608581349a1b13bc27884e31a193f367d28fb586a60d144e44fa5967a3e8e1a4899e9f3b3e5c4e1c34506a6270a6f0c5910b2e37827cbc99906922cda7c9c34b06a60d144de4f8b967e) (q (ReplayFast.packedGroup 6 0x33026a2c14702d934fe69f8d5b1a8914b60c2852ca12f4f54835506d96ea11245b14bf597ea2fe42788bfc94ef29cc545844914ed035630180d490f31b4458886a28a3321e428c504d86b62f3a821c03b00e540e60dd87b894af295c532835914dd29665c9916f1759294652c8a5114a5409e3188cc11ca117762ee8e7527ce3fa25a6cb4d068a30c27eac4f518893eae5c4834518d53b7e1958e93822a1a8a6c0c0c7018a0e026b6c54711a534e636991369983189432d826895d72bb42788aea81ab18c435380d525124bfa588c2ef19812c065788b1109de2c02692c1d502e5340e1a28ac8908311e4a5840d58b8e035431886a71ca2189432d907504d200cc0288d808bbb21042ee40d58ba20352660c2f1006929661af836514b130fe15c824292b7017c4ad4bf198c60d145c04519987e0d945f8412b8c621a0206ac051014e35b431886a70b5a39443108e6729020fcc1e492ff074209ec9bf82670a8a340c06a84070872425c8f885190256151486880a71c9e33040d7811102d5330647f81771a4a33046708cd114d2335c69c8cac99833a4c1bf8cc09d2720fc3f985171956112465c4d259a4a0d0c52f8c911896320c63b8d3987a2155c4368eb09a4b0d0c692837f18a611246314d25907e1fcc28b8c490892316a28cc12b0a31337e64b8345176d2106128824b1d011466270854521a2510c28c8cf319be339c9648cd48a3314641a18c968a3321043fa834b0a322eb2420c8410dba34942248d389a074bfc04e805101124f44681854501ba47c40c2849b035d38ae0c281ae9b034a241e04d6d8c621a9c9f581529aa3049c0d641a98da611f417886a282a7054c304862f0d4e4a240d44d4d9a9a0d0c1a58a369a9b522c51c4d2d98a606ae1a28b6e8353054c32c949104ca1a9c317867d0dda06a40d58d2c9217152c6ba48eb921623aca1d41ab811a02740518e4f03560f0401380dd02ea0ce40a4816c835318bc0a9867d035234b62e882909a4f2ed45d5854f287d21fe36990e683531a9c31781530dda150428684e10cb21954a488265011a18f404e80a303520f04906887f07460374696854b097e349ca6594ba9a5b14340a581d919ca0df2693cd270dba349469c84491b01349e41f87dd1a5a45bc6828d2708923532696cd6d28ca34b2695c14d064933c6350832699cb4bc42864bd586b60d7c5ea4ccba86e304a521ca431966332c2778ce4948750c427984f11959242e6928d5109de3602475c4f309e2346a1b0c4f3188d054ea48861b04ce0994353862f0ba2230c0a986050ce2090c06480d9088210fc17192df0522028c695909706c20e8ca5843619c9e52e4353909723fe036435383611f621b8436286df02aa05c21b0c3a301b243cc302819305f20cd4978842106c1177680793e71d250d8648588eb148617741b08ff9202a3a7407682970b3517768078fab1f9e3a4c7f990332286070c07885dc948738aca5248eb9216527c69b94a322860d842ca8fd486c30e247de8fc71cc2290c7cf4153a922186c1b0853b19e21a9c31783612922099c475861b0b5a230c30981530bd6409c2398edea04f015435383c11f630bcc8d043618c5e524430d88c30d4e34ac1b0473f80c21cfa695d289214d33c60c384810a6123ae4758cdd8d4e18bc9f54b5b96b60d2c1a18b4496b74b045ad48eb8c5e524430d88c304ce0234475836092173a94821901d1f6240e47ff80eb27ce242a521c24f01da242e0f5928c91d70bc400e80230c26429c83293309187029c461446d98620d945f243618c5e16b42e8815300aa5244046826504ce184c2f585ef0bda199431e86a711d600d41d983a3076a337414882e3018a52642c4890b023a4bc467c836108da33c46959405299111b66ba8a4308da0d14a60436186c2409a66ec62f02a61a9c8ff487986be0d6c5ef43618dba20fc3ee94bf09220d145c941538d4e52442e8808d04ca099c2d686130cca21e4051809d0bd617bc2f6861b11d6037401a83a302a614ec0c2853082a71a9ca4885d1011a099413385ad0c26199443c94bd0bd6028c2f685ef11d600d48d083b50746027406e80a71c9e175430d863d2986531496b8cdd29960d8483681530a1a34aca028cf920a20c1c82b415382a64bba1b0c1b706ae0d840ec830b02a6143467c904d20923a2c75154cb8a96160c0ea84db09c253261a5943ea98f11246294cdda976531c66e854f19c9531e2a5906d06ae05240ec52d7a5ae527aa62c541035d530e35394910ba218bc43c81a90dd95306633855718d152fe62a8c81215631ca620cc4116b921e6132862f05220b8c06286ed10f206b2a5ec5ad2922023413386130bd617bc2f686a70146242aa5dcd7519823392a4dc7a510ad33c6a4d8cf092170bcc8d0803511d724a400b890b125641b41ad88eaa973150491354b7821a043c35154958c5e489a948c1190d4540c62a281b49487290c818949494874a445219494a96b43cc0d654b18a7614aa96dd4af06964b6c1a294b0a9670bac1748bd6a96330b42248c2ea95f5214a1694a0a95b503c913853b0815524631785d1051619f4a4854ab8a1a05b2a4ec345192950fea55949d1aea50faa55cbb504622eda660ccb308923302a54c34518b9529e0f88788a94b32b466b8ce119a2155c1e8904aa94732d42248cc29a6f0d1464b4d239a46) (ReplayFast.packedGroup 6 0x2ef255bd54b164e083c55b554b842608445495549807a01caaa3c1070279551684a92b6a51714f49455543a6ea09a2aa0c4390a4e4f3aa9fc439279d54f60ff91daaa77156c07e95398a1e062aa9bc3a5078554d69ba90b0aa671b5430a55318bd21a8a02cc5d100b13db60de8f6caa5f1dac0f2552d807201ca459c8b303c954ae08a8154aa530074a9448e58062007431688e4a2070d145674e9b8536440c74d552980620f0a7d8c03300623ec28e8c1bb23a204eaa93c1eb0471507e0cb8041012d469e07891a69fbb326c0aa4a0f9fba507a4b6c9b312da08bc507552583fe0ac4120552381f20aac1715521886e0e9c1f352c3a5860f540078015225d20be31f9011058e20baa8fc2af236e161a92ac3e924a953ce31594f2aa3b10d432952bd8c6a0a2a321c4032579155632185550de5546e15c8246aa3305340b955178a9a16628f6c05723da0892a8ac05704494576275915caa2714ec91355118d961c042bb950f8872102aa86c6a10d361362885c62d244d196688586590c3d542e32c8620aa130dbc1c65507881214aaa82c47d09b5540e02b8f0ea9cf15dc420448f89ce539a17ac80b0fba171417a848e8e331ae438c90d4a3bf03cc8ef5501834e062a8d5c05b235553fe8768244a9fb17d490654fb978a0f9ca298033062a0912a7cc42b07320f4aa7bc101037205fa103c269040e187a912c1c9244953d649c92af106553ce2d68620a9e3195c31048998a6e2262968c0eb00e912d6198832a88df03fc23784b4a2a3151496848df85da0c02459d15100e5005e459801711bd526e23c857709bd3cce38d8f32905b20b433b50ada51e526c85654ef8d3e1a5c19554ed9d02176c74f5315a62a178aa75c4ad26a953a632b8e50a9cf436c97ad2f5107d539628d861ea8c317f461f406d807e01b2757c4251d5d3a6e14d8e9aa1ff18a487f4f7f8a8a518238bc34b1efd039607287169cdb038c73652ad8a6a4ab29abc53b26ad13e629e84f8a9b31b1c19a94d8865b017c196471380ba1c4a827c423209d229e02e88a6a273176c89c8042a9c706ec615477b8ef61ca4038800504714d5675783eb213e20c4009800326a953860418124a9bf012486c54dd85aa0b3c06e54d18a6a5342a6dc80b0b8919be364866f0e05536628586e4a9af01541e054d58ae61682969c65f25a5534e1ba837301b953462b385a0a99f153c86a50af813a42baa66c6211c961802a65c4db29934b0426c54c7962234e2a62c3110d45522e0a2832aa3e303d405650c986b62cca069c0cd01a535b60d6817502d614049934ccb83ae0e025facbf5199533ce239847721e5035686980d4991747c46794153a02a093474e40d59ada18c4979853b2192322c0a980d50a760e84205948b0781530e1a1835f163153061a58b20a97f52ec7b354bda1e6034401a54498da65122a45c0d92915511e5c4916f1745054e0a98e508a27511c28954bb868a3f52a5ac65b28ca1a0297ec34315294ab62b19306a26f41fc0b650ff8caa1882816c6f11ff13fbe36791369e0f40b47838feea05f4ab41344ff180aa4bf2787c08f21fd3c26784902f1e1e09c47fb4f099fe209b413a8f089fe33bfc1378ff0a94b0d7c1ad8aaea9470d14619549d8182033416e549186960d0c1a68a94965f0d645975357830e4d5aa1fc0db287d44ee672913aa8cb0aa41578620a193432446952cb855209a2864c5470a8a14ec645946525964f3c864511981ae4462a45c01d025a52d2a3cc67d1ca151962d686310cfa394431083a10552102ca1fc0c905b9322e31886a72512322a965c6310cb2442c7284c8b8ba2322a8ffc1d30709461e31885ad22ab19f43105143839e43ca645c6310d4e322c37650ff874200d2873c3a12216102a7eacfd5189613cc6354fd589e23f52864d0c91ca1340e1a88d029b070d1c8aa4c8b8c62035452c853b0a8e360c64590c98c6216b4a1e8cc0991718c406a8a590a76151c6c18e5097572eac1a28c8a9b070e845f883c10816007c06d82689a4f29ec1178d48994b09348bf4c8d827a002c4034c2b81fe04f25f8c5ad0c6218843128659279d296616b829085d703a40ef40d58d4e18c494480d5011218c43538a590c06234c29d85410a8e014497f83c1214e00cc01385af073e0e8c813809d05ae0a2c1c982b31ca20d5c31e865912924d1c939836f22860bcc17586a297970d1c5514a598c621a9ca4086310d4e47fc301918701aa393c87f88d30a76151c87382d7072650fc1ab8631124a0cc41c281d703a605b496584e10a1a18f492083c909be0bae3558bf114b21e8c41f86d7194a2f2c5488d8318560bac8644a598fba32341a28a58991b31cc8b78c8c97e343e4a328d2717e20d14a635465a93a2ed2a1fc2bb27c1439e0278631043a16c487350ff81aa18c4353869d20ee1bb429d90e7124a393c87f543b875a102a873d187009e087401990e70c4943fe0278089066250ec05682d704320e4ca1f816d0a1a11ec23e90ff006950fe03281d3022a4a840aa543b818e031407b9437870a0e4a620cc41069640ea869c54511a535862a290d297eb358427a8bf4996732cc1a58b6ea86317745395405818a51e2193c32702c20cba96bc1a702e94b0621e83e0a51b12b409251f1994a0d64615514389c2135c67c50e7815a03242054d5b8b5a18c4728862503f2))))) (q (q (q (ReplayFast.packedGroup 6 0x5f2917c50b0a06160a8f3c4130a3654fa8e2c3c500665452872c01f00660f12860c471280122be31a88ae9f330d5ca1a4f39819a0304044808d05c60a3279bc08f011a48f2496c92d1e6d3cd6044808d24b53ca614f87129dd718ec83a4ee9a1823ca2756cee91f32066c79c4e8f83363baa434c8691e6909d613a8e8f1c2609b470c4e8f84de09c47394e718b1614d429848bd819e0334047808d1179385e0cb81e09bc3126c1e242759c2e39c413a8e8e9bb311e42994dd18792107a6b5c03300620bca6a5c5ab2ad9352636494089a8f04bc4154d3d8c724bca69dc08d011e4902693c28f01ee02aa60fc577240d2c869bf839d0c412c2e37491e695ff0fac6f44a8987fe187a509c6a70d4a18524fec875113927e65ce844f16c5258608f8960936303fc0e4813c926b00ac046801b01123acc44e45758d4a1aa42ba8b8491eb353c1098a7e8aeb3e245cb4303948a2ebc1088aa283cf138437485a503cd08a602b922f0789079e35281e70d523d9a0f3c22909c204746ec81750dd21a9408f893506720c0c1c389b1036a55d42ba81e710561c6635386a9077d079e35386a9043e363c6ea80e900a246cc2cb8de903ce1dac757457589c205b4aa69327039a044437481b511ea1a940ba833900ca1a9c348868f0d261c641c989f913fa13542ba90b723ae471415793690c1915d62ba90f293fb133c4fe49f98dd21a3c34994dd21e615d4295843709a91c661059327039a0ba4352833900ca138434786e70d260e2c38c84d513fa0a2c4fc934f22b527f63538de1137127e637390af268e0a2a4dcd40d15122c2a38cc357264e044409b86a50d52152c756871911d526c611484e12aea284a49ac11d09c237640ba833102da053411486a5126a13c41a58cd2926b04742708dd902ea0cc40b6814d12691d563aa8a80926b1ba427085a52af50c0e114811f09c204746ec816d02ea1ba4181932728ae26c2181c6a5060613c41a28bde86070474270811f02da051c18186e90b4a121c35386a5183e308cac58c2486071ba43528e77060655347568de1068a2f5a181d3c1137108a6270811d1bb205b40ba8229060624d4354834517a524d6354814d1ad50c0e3548b85029a2c82114c4e1023a37640ba816d2b2a34f449a8065026e1a3c35286a90d260be419c88f504522e145c8814b09aa1acc2a586d9107a41a43d0830313f22e4c8728365166d27e61c986a90d4e2e2c51f868f0afe1c0ca6e959313f10c0e35486a517221acc1ab830305da2cda114c2290d4a1aa497249f98d4e1104a6e821f0b2e3752114c2e909c204746ec816d1a7a04dc35986d9108a20f438d87a1060a0c0c1ab82f902ea05b4374868f0d521a4c1a9835104521354993945713f108a6352817505f20ce41c9822902da23d403281d513fa349c35492cd145208bc57f4d278d4e1a9430649fd857a1a4434786a90c0218f422082af0cfa19dc8eb89fc926b019409b86910d1e1a943548693126a352c69d8b890296053426a8339181e0ba43599263060a0c0c1148d2706ae4da41c98441287134f6aca84e1023a37640b68065026e05d435386a50d520f2c69e8dd10296053419c88f51bc2352c6a38b89181e1acc1748d4907ba498c1818357072650e6a6e94389a93352469385a90bc60c1438f881c9ba31aa46f08d3a9a7b138408e8dd902da05d437486a70d5207542678d3d2b0a4c9c0aa9457193627e46ea81951ba156163548b851ad70cc46b5500381d201ca6eccdd909c204743748e4f036a1694509c6a50d523d9c08f9003142613ccac24dd989c21a9c34786a50d26566469e959b1bb6057426d8e4f0c2217d46eb92971b4a082c35486e71bb20a4413a824b1451566eaca95990b2e564269ec6a70d5229e469e821317095666acd95991bca05746e380ff29c61d443a48e4f1b4e00fc0cf8122ab331a9cacc559b8d4e3754accc21f0092088c0fc95978dce4204727828cab2b1384aba559384222a72ac8c6a70d52351c53d82131711563e19d8514ab1b53741c9558b8d5a0bd48ca51d5a3aa53e2886d10d0b7d56260f582970471561e0df822cab0b33f408f89e6ab07105c1e355818b521c4246ec0e729f2103c46e557f884a0f4aabec1c7185555ee1a58cd0aaf315fc93f55778d4e1aa48d951d78dd2475aabac6e90b493a6e0798e9a865f1b4419744dfa7a6137aab9c62f0b661882a2dc6bd28b555c62d986630c4155be04e8290a5131aa4944556daa4a1802ab5c4bd212555a615b93c2a5bb4bdc96e55678d461804ab2d0ed2ac948a600f9228aacb0adc18c8240aac7198c70654c7a98e00d2ab0c66327c5557e36585810e094e3e1b286b311be4e3c1bf555d888210e495448df845e237aaadc59503c5556602d80eb052a1d0295bc1f7256d555e1b8838caaab11c4aa9c6d3029a136a491c6a9124517662a785d8a21f03fc0dd910eaaa314d42a0818aa3e301148f850ff82b24ba285ed0a908c642f27cfc14d02e13b862d990fe9dbb3b747cf8ee0aa9f1954954554d8dd206ba76ec19f1dc133c60cf81951db933be34c8cf097db33bc61d836517d939262198e489e8706f407887449e77534c3824f359e6a3b2a777ceef1d813cde7678f37032e3d1279acf43032e3cd2777cf2b032e3cea770ceef032a3b827cfc19b1f3d28c65468a4d042a28c2aa5c20f0422) (ReplayFast.packedGroup 6 0x2ac455e836515cd23d6a528abb06b22b4a419c4c7099a43b228cc5191915209e5f48365186d1d562d485e28e6b0d14560457589a61a8a296c53b0a590f1e1a58351068a2af2022c3c7008a36342ba80450e6a05a46dd8dbf1bbd1cd60228dda8aeb01140b18dda808b0f1c16c82d7008a0be4abb8dab05ae1a9402282f90672370413585751b5a39b439a876b033e0f1cabb86e90d4e1d546e5815f1ed216940f3956d234e12840db8fdc8eab39b439a876b0e661d4c0cf803f0d4a1aa40dd94e30ece469c250858f0a1a3da22bac2d7008a0be41e38db4808b0f1c16b826b008a019c3aa88272aee362407881bb0aea05ac6c3830d256203fc4198d971b0a1d4413d8281228a364c6c781ed1b4a097421084271b164e440e88d9c8aeb0b5c1e388270eaa3624abb8575008a019cabd868f0d2a0b64168863502ce0ca447a85f52a2a090c6bb803308420f8247ac68f0d2a1d5416b83c7104e55dc2ba81670652362402280672af60b646cc84251aee011416b83c7104e55dc31a95150aea019c47a4d77837603c4354808904f622540d38d930326362c042810722521c4c3a982a10ed2367c0f0908f0b2a3672413c045104e18d46bb95251c9e0a3a6bbc0450aea05a43aa80670d1e1a5416c82d10c6a0ca483f801f048617d447ac8f503ae55749c848f58dd21a9435486930b423392413c0491b211d562ba83c702be37722bac6e90b4a15d43aa8e030d4a1aa4a198bf48eab15d43aa816f008e0b6483f47559aee05ca2bac045078e55ec37486a70d1e1a9434982d70c6a0ce4189830d1b5236246cd816d1b2e4adc6c788272a2a16942fa88f50b2e136c3aa8574904f1aa4135827b112a364c0d381ed104e362a6d4c163008a0b5c3528339062636c46db81bb1b8a019c34786931b52128426c84db028210f43a993910ed207448d38db9032e393c6d04db182c61a9416b804506720c4c1358dbf1c9e36c26dfc1e7094236a637486a50d52169467c4737887e1cda6c8c6a723d51cdea3085fd00660f9a022c3c704d601146c88df302c605746df8dc92562393c6d44045878e011439b8d771bbb05846ca4d7785ae0f1cabb814d0d4a1aa46cd957519f11cde022815702ba370402282d702be55d40ae82d11c0609ac6bb8de522ca09e46d68df901c6067c01f87369baf06ec25381409b8710942cb83e908b9011602283c70dd21a94354826b1b864a5c6c48d850102038c9588d8702ce366c2d2867d1b3e0a942149005094233e26d8cdb11b9e4ac46e24dc3878e1a3c34a82d905ae09ac19595771b5a372c9588dc11b57011c83f4045850209ec1e38dc31b5601146c74dc3878e1a3c34a82d7065636d672795769b5736d413d867d1b560f1c02286e91b12364c6eb808501e210a40b390051b86366a022c0452b2d375e6c48d931b0e06ec04280f10852373607f87129b6b19f41e38e4f1b3d36ae14e82a51bf5209e41391289b4b02147944da38ae249fa413c751228a09721e3d155078e00f416b882701da01cc391874f1b5636b435283391b6a0be46d08dcd02c236944198da29b9b36d46d086e91b62079c6e1c5a511e936d6352833905f21ba40b381591b62368c2d28da511ea36ce0dd81409b57209c13580ed22f6103438c4affa24e1c8c8cd48278d4a1a9c308867d0c6a0f1c105828f05ae09ac07683ef07d62bfc41386a50d4e1844354919b1b5617d4a928e071c020be41df831302ce10346e68dc329ea37726d5c6a51be637dc19c816702c20be46df8dc92562375a413c6a70d5209ac39287312b16209a57fc5d51b6a36bc2fa8da9049a466c88893d6925f46a44144895809a04d21e3c2d105ae0f1c07480e11baa45946d243c78d4e1a9431a83c70cfa184444a8281281a2bfa44ac05b0dd21a9c354826b125e37c41df83ef07d6103420f8ded1bd255ac2fa91b31bde378c1528da7006e22540df8dd4925f1a4413c8620878f55ec1358deb2b2209e475986a70d5209ac02b83c7081a24bc8bd8da4925f1a9c02b822303ee07a401286a904f23acc1e3840d2af609ac6d9892f22f636ac6d48da1053a00ec03987230f0e097a6d9c6a70d523acc1e3840d0dd21a9416b826b032606c441b8dab1b5236cc3e987791b5a19f48d983391b6a36bc17c88389b6719cc42684591b6610840e89390ab231aa46ea8da7106e064c0cf8dbd2b07015409a4deb8d4e1aa40288deb0742560a6f5c28100a255ec35386a90ce637acac88073007636f409a80a7077d564621186a70d521cb43ec84592b1710341df515584f618d43489154a7231a9c16c8635239247340449390ab0b007401883c49ed31a947b451a381da0fbc22e91a300e555b66f28dc11aef079c47ac6a50d5223d46bb84e309d62e426bbc8f50d4a55b4ac848f58d4e1a9447a959109ce35dc1098a8a91eb1a9c35286a909c613ac47a557b803a1a9c01886a9078955de35283391b2955b62738bb4aa9b459c22c5515a6fe4dec1474eb3806600847595439a55e0502a06c0512aed50261d083c4a8031ee445393c180260f4a986cdd32a4a3b8228ec1d10a3a0632826c35b06be2f5a66ac117031133361af904c982b30546398359199932066408c1906b23352535ca39144629aa979c46b0965498e657834b16d5496e986916ea34b0cd4192417d820e1ccc39787350ea61d6c3b59129234a)) (q (ReplayFast.packedGroup 6 0x423c76884ad1d9617f4a19c43f07cd4fbe1508ed3052a3b142f791a8a723074c0aa4ddd9bba3b0a999d5251d854c9621c8ed0a60b07dc99a52b785564dec1238e911d7d4a96005813aa45b1754916524f87120792916c2b11d8602141558ec505723b4c02e829301e610a433a87450f621932411ced30cea10a407985d50526036c25088231d7201740e3921b1d820ac47618dbf26e5486e0e3805d05fa48448a0914f0ef2004411e52118016003491651eb856e44e66e08ec090470f6c41148259d72175425081f122723b241568ec50d9e209289cc293038e44e2412c5d504b636843339573104a53cc9088ebe944b175476782930096015c7058ebf01da0fbcaa48723224e289476182b11d820934a934a259d7e175412d91bf1d820aac762828904da094451251bf83da0a741268238a377108c212842708523b347658ed11da60e9c2679412a35303e47058ebd01be031c8d48ec1237e46ec12151bf81be03e47058ebd23523b0406391bf1d9647ac12151bf9d7a03e470581bb010a016c06f80c9018a0fac9aa84ad2a92128476887230e5a1c9c40387d91ed20a847648ed3246a1bfc33991bf0b1547ae01980c907c146ee6d08423084a109c7668ecb1da220cca9051a9810a06ec14e824d0b36214c43182f9084e10a47638ec91da23b4c8bdc38b2435459625084ad0f1d45560df8ebca28f133c768507d884e41f2738c1d70dfe186c738858ca18b243c03481d7087a4d1c06f82b31b42431476280f926ba382c75f91471d82166c17c914da4d23b1a8a3d52526fe1b4418c85f90d45431648781d71b42451c76690930a4e1334879861d2189451e8a3890f087a075c9a38da1229a3904767514d81be017421180870e821dac0468597223e07940c9838726c6464c00e80310b6621e28a3c05d07924b049928ecd00623b3c8a69362a2730bf4465823c991b1f4c3e78753191944a62fa932d07c1444603180f901b93f7675e8f0305f2016c03580df1d9e05d41898331061e3b0476482a3037a201c2cd808500023afc76191a304f219cc16f4fc3837a0a644034f69810a0a7c8a04f2982c23b1a781c14d084a108c76590931d993b762f694529d6708dc88880789d230934736cec706263b02724d1a1266537ae6fc80f1073201842118087252e3b146fd8e490f921f4c8a081bd037e06ec0dc8ec91da23ae475d8e6d1b8637aa736c4230cea3b4c1fd850f24024a9c4a44e499c9206ec6508eb89c9337ec0308087084603c440387cf073244fc1ea85d529f236e40788ecf1b86129c33986751d724a543098ed302ba031c06490850ce137ee1498295052e0a6c7618ec12a7a3b4a6f7c297084a0184079844108763b4476680871d7a06fc8a0913f1bde37e61f48dba9bdf53e425684a31d7237ae0af8ece90433b1412880f3053619d49bf82cb04da3b0a00ac01508b91f161c58ec68f1f055475c45539b823b040fb80f30f8a1f3c410913f0ffa10cc03083eb08ba00542ea937f26e23b0c15b93731d92071c75c8245017f0c4c763401587d610cc41491af07ae02fc7668553002a3b42294d3ef20fd0eb6150825f0f1e19320ecc61b1da63b4421a82a905c60b7413c85291d7e3b040f58deb054a19cc39083ad0d32368432688210ef24f5c11e824d05f2382c763806306721bb438091cd02ba05a489b94ad0a3e0df40ec801d031d37ae7608ed3054a19cc34e869901b2108421b84391d961804768927f0bb60e043268ec910421bc43bc8bd905f208f2294d37f0bea14a26eed5251b970c34763452985521c841d68da10dda147c29480d90826102a294c2a905c64dfc34c8ecb00c2195476984290baa019c33987211b9614a47648ebb054e020c32687b11e863af26e5d1cd25be557493f4945810a25126e4cec31b8b464c75d4dc1854a176c21980f30cea36dc7058ec702d23b3c75e8dc30fae36fe3fe864c9b773b3c6dcc1691d8d36de07982a5049e36d61f58e48904b092c13688249b630a5c02f912f228e07a40f8826b21623b0a6d6c7fd0fad36a68dd8eb89b2736843764015884a36a441087c5227e1f3c1ea91df072e00542068d929b530a6c33a84250c99369675d8d9d83723af26c9c29b0cea1094a9f85271d763c0c0e181c11d7e3b2475c8d931d82176c125864d249e08e26c9c0f3063e364643b8ec6817f003c1cb829b0cea03cc21280610e8a1d0c05f87b10f1a103432685d50bb63b047818ebf265e362e9bf8ec29b0f3b1c6bbc15d02c2382c1f68ece90ef3af40db81b9037e06f475d8ed11d924c9c26484d11b4221dcab48ec090ef4c9c26788771d863b2c0ae8e0b02c23b3c1f684a11aee3b4c15d921e9aef35dc73e8007254935de21985db03e20214152806500be368489c83d5049e09343de913f0f7e3b1475f91090e5a20e417c8ceb228201cc75e8037037206fc0de8ebb1da23b240458111264e1344264838b212a3a348d0803499d703a475e4823854e10a41ef83e10942133c26285d51da23b3c37881cb0ca23a443fd88229943057476345e58bd61792645c09d036930a624f91512609309e969868097db165c2c88fc289bf11c426f4bdb878e0d1c1a68b3090e33b744384bd997da32841ac8c2895cf309c675835919392af655d8beb06ca30e255dc35f06b62f62558cbed06be0d6c5ed44b9898612e435148f591ea) (q (ReplayFast.packedGroup 6 0x3b049bd8dd31d7e0be401e8075256e3ae425693c1244915e604282a10866018492887450f7e201c39183eb125d0d9e03092510e8a1efc403872307d61754497426185560b84135863d073a10941e58da108720dac76691af0f6e1ef48a287c70ffa15e42f985931d860a847358e8b0ca609841b3817b1d923aec48795668b270aac13584391d9a46bc3db91450af209f4aae4579a6fe090c76181e904bf0a8412f436b8baa0dac76082ab1ba60b8c17095150c7218341998ec686d71754212925100c201642ed8ed308820abc2c392350dde3b241b591cd01ba3b0c04581f10f123aea1b5c2a300ca3ae40e382fd11c20e1c1b587ad0f5e1d4c952874088bf229c1e9406f873e4b0403780b78bea3b02037c43d07be133c75c84c709424b042ea806300b2368403792510bce17b484d8ed3054a538490d8ebb1d92012c045811720fe21e487980c7279501be21488811da5016602c88331c15016605b925100b23b2c0378ec101b20fbc767920d257639042ea85ed094213147688ed31d723774152921b29c23b240e78eba874f10a42118852816f02dc2118ecd084e3b4402c8ecb074e55ac76743a780de3b0405b84271da2075c76481d51d720bf475e81d1267e016476584231d9a0e9c2148ed324a2165c94991d10eb255a43ec867308be103426e86550af250ca05bd2511d7a02dc76481d3039e075c75c8ebb267e3b443868ecf0332164a386c94d295902de928870d016e3af40378ec100be06dc15187410ed653ec75c81d51da2165483e867303ca55a606280d7070e0e241718ec4a9f701bc760805f24a202dc0db82a322821de417e823d00221c4a05bd25100b23b2c0378ec101b2021c04180b71d9a3aec1d381cd039e3ae4764921b239712841ef494da4a201bc76091cb010600040058ebb039a073c75c8ec9129a4a4a8e5c0591d9603648e58ed30bda48329bec7d908ad472e928870d00b23b2c0378ec100be06dc06c82a52282472c393824d00e63afc01b8003073e17441ef91b30786128422887b9098a3ae2928c0f11d791c362ea80591d96036490640d180e6001c1ea405980de3b040688eb903a63b2415181b7039a3aec0418ebd01e20754768805f26fa382c1f5907d0ce6109492880590bb653ec76940598e1a093475f80591d8d53ee0688eb91d7a03c40e68ebb010606dc0378ec100be074c76482a303aa3b449be8e0b07d641f433980d901ae17543388fe50c254df60688eb902be49460688eb91d7a075476885951d9e168c1f484a302963422068c42500de3b040db8ebd01e203442568ed103ae07447648ebb267e0a8c17e957681a33af421280f126aa382c6dd8ebd036e03c42cb80d10e8f1d4c3b491a7069e0792068c06f1d82375c0688746a3cb32847054ddd8862377476551a982d23b3a6eec435085a214e7698ecd074e22023a3c2fd1d91053e0778ebc81a306dc0e981cf03ae3ae499f87471da101be429806f1c1602fc6ee406f81a2214c75e80e900b6075476881d31d9201bc0db80710e4e053ca928ec3084e3da20a7c0bf10a5034642980d701a2032c6d0803d1d7e07dc12182410da20c740a78e4890a720cc4294e919b963b22471c5f50485214e75c8ebd1c1601bc07488531da653ec0fb81ff1d7e3b0c01e80710e461cac3a787991d223b2447192509d2306dc0e791a9267e04f2429ce0b0852214c01e95691d7d214e037885301d206dc748807100164df2748c05b00de06dc074885322fa44b475d82a7039e3b226eec0d7048203148f2406f906601ba6a4c1d10e0920ce062929480df035c705806f26e2091c75f8e911d723b1c186883280df382c02d81b7018a035c2ea85ef0bea17cc7698ecb086601bc75c81d3039a07547648ebb1da23af415386f1010603a439e8743228a1ff432886731a920904a9281e91d86097413582c305c23b126a4c0d10196368411f8e91063a053c7248ebe80df17bc76985f51d9610cc7058d4900de3b440eb88329a93382c06280d7048207dc75f82511d8a3b1c6a482e30c0e0ce26a4ce0b1d8e0944762838b106720cc75e406f9d9612b476985d5036e0be40a087590f7e35241ec806f001e004c38982a70542377476454fb81ae476a928d2511d89352625683d690a70be4a928ec30542021406b824103ee3afc00f8247018a41fc705885308663522419ce0b01d23b240db80d700b620cc17c8e112a4a091c75f8ec30bea17bc7658ed308663da439383eb2a9120ce70580e91d92036406b8da12ad23afc1288ec51d8e494476982a72aea3b2c2fa824326fe53ec76184a11066021476884352009494606285ef235a4dfc9285575836e0a9c2199575095a3b440e88ebb267e55de0418712aaeb229c80280852adb003c76183d90baa4dfaab4c1f7266d54f6a9280851d85549e13c82e0a94b0be41204959900e00144ac4d498bea3b2a09cc1ff1d8602140fb8ebf1d72529415b84ad1da2075c0f485d51b4201ac8d495271a9204e47664d49819208fc0ff8201056e075c2db80332a7a35241c2553d8a462542a93cebf1d72129c76784ad1da207a4015802501ba10e47668139295b36e470541398732018401e91af1d161edc09c870ea35317bc0ff8ec303ee3afc250803300560094a198ecb095a3b4484791a901f552960ff8ec303ee3afc2508033005600941508ed327de) (ReplayFast.packedGroup 6 0x6e40e281511da600a4011805907f2037406f85ff1d82017c04180b30e861ff411d8652838b071476583f90062492211dc1111d7606e41fc81c51d9600c437792490bfe3b040888ebb010602cc014802300b20fe406e80df067a134c11d8ec8838b0544769833d0052008c02c83f901ba037c2ff8ec102223aec05985db086615820a8c33d0052008c02c83f901ba037c2698ec90bfe3b0402f81111d76020c08a8113016600c46d081c51b3a3b342fd8d87214a1a8c30c83851d860be40a881f1220e1ddc3bc91450f8e4504131817b1a71361e02c84d31d223b222fdcda100b2044c08a84d31d92367476685d50bf6361c7654d9d8c2e3a443514d87867a00a4011805907f2037406f85ff1d82044475d80b3085615866ce8d87258508ee8da823a838b00a4011805907f2037406f84d31d9217fc760805f02223aec0418115022602cc0188da10dde1bec37f86a31da2071430b8ecd085a14443a087450ff61f2c2b084a11a7316cc1fd943307323b2a19ec3f9022a044c0188da1067a426c765433d89a63b242ff8ec1067a34e4769433d8bfe3b041fc84d31d9204540898da10bca0cf4761911f0ce219f430d8ec51d9a093c7058deb1d79447e089811515fd0cf60188111022604541fc80290046016406e8da10bfe3b042f290a501be134c764805f1d76020c05980fd1d221a8c88f86ff1da207143a08761067a185c766511f80b20e14187c30f1d8d3a4637d8323070934e66e08ec724ce3b121fcd25107f10cf619e8e8687f3134c76483f91d8e210e187887687f3108406484d31d9217fc760805f02223aec04180b30e861d143fe87cb10863b4c1fc84371d96176c6e08ec50c9a19cc3e282e287f3044475d8083016610842ff8ec100be1d143e588431d9a3b4c21080830166017c3a287cb228244fc3a187fd1ca20fe42888ed1087a3b2c2ed83990c9a0f5422583f687f31084018801d07f210341e14843884210fc220843b1d963b444218ecc89a717fc760805f02223aec04180b3038634e492884d3084210fc220843b0e8a3b2c7688ecd0f96210e288884289a734e408a81131b42179469c925102223aec2ff8ec1022a044c01890a509a6466c76644d3806234e42698edf1d9649440888ebb010602cc0e185ff1d82017c0898115214a1d143e5839900be01646d083fb0a1e3a443518619223d3a4637c84d10b19134e69c925102223aec04180b3038617fc760805f0062044c08a90a50e8a1f2c748876101fa368476891bf1d9a1444743833f1d86186435183fb07323b2c2699432a37f3aec8cdc05f0c36447ea538ec2a14b36848528ed1086210b47658ecd0aeb50cc30b8574a14b3b7c83ec4251d953b7e26794329d2334e492881111d76070c2ff8ec100be020c08a8113016636843a084271da210942118ecb1d9a133c2fd95209bf3186c7614d39a4a23b4c69c814702223aec04180b3038617fc760805f1bba1d0c3fe80311bf23b4474885db07c63b2a748c6f1016654726fccddd006249dc7658ec70bfe3b042ed805f02223aec04180b303864504393913f02ba35dc0688e0a9bbb044c0888435086610bc7688ecb1d9a4294a904d399da617fc760805f022234e434b86cf0d9210a42ea8ed31d76070c04180b3005e1d0c3a087fd0ec21dac32986f11da237e421c955d1bba189a6fcc1c301fa01642c6858b0a1e163c0c18ebd06b6079269cc115022636842d986a28bff02fc69c45f98bf217fc3514ddd8c5e09a269cc02f048102ce0598293005e09040598d391da60a9c7484d8b87d637e47054d3981660a4c01791da870336842f240b39d820a5c762805900520a4c1c091111c160a8c76480231d7a037414e8ec3054a3b4c05e80b3006200bc6d090b10c320b541bd92df05e234e437f8aff0cc63b4408a94331d7253ac76543819d820a7476182971d8a0a8c76482a51da602cc14980fd00b236842208ed11b160e141c082f905e23af41c3838b0c32165476f832323a23ae26c5c2a50cd23b4a57fc6fb0c321a8a4a6c1cb10ee0c3c764492f840607fc01983e1086e189a429c1bf20f902de0f48033003e36842ea80b705f20bbca05823f09963b0484082a5047a382c893872324a2466c75f85d124520f141ef9093092a036c064841f0cfe4e5205bc5d5005e007c02c8da124a202dc75c815527721b3c9ba909521da3b0c75f8ec12102382c57f91be816f175405b883324a207a40158059054a214c04280871d863b3415481f9086e3afc8888e0b049a2bfc11c4853854a0174214925103d201648a08779047a0bf47638ec9055a49a2419c1bb1d79002e0e3872700ba49447b48ec30e46002c40382a31d8217bc9bf4737838e017492887ad0f5e1c8c39387b50e9e050409d84a10016004c3c48ed30e6e3b2c21288291ed217546c547afa4a236848d0807307d60fbc7658ecf073a17d425c83e28f5b071c02e92510002001c001803d02763afc3ac875326f61efc2ea88291d9617f4769878988520a9c8a0477f80be3b0c0428723100e1c3676481bd1d79183612792d0824b129402f8087037e109c2cb925100b20a5c88f8745024a1ee40c987ff2a763aea2c9c4a10a1e156a2bccdbb24a23b0476581eb00861dfc3ec8ebd1b8619d494b8ec486cf45541f592510866018415080850e82201c3a2909f0e461efc1b385790bb6)))) (q (q (ReplayFast.packedGroup 6 0x149c06e94050c3a48fa0a8c1191d8202c476881151d7604fc765805901b6054404280871d863b3415a85271da6163430e85db247e23320a8c04303063ae208cc15100863ae408c82b71d92071c916415181623b4408c82b11d86021405982ab1d8a053c0218eb900ba0adc76481c70e8a1f2c0e288070eca036c07e802f00b23af41c48151038e12848f48584838b045475d813f1d96143c2938e6b1d99046608a8ebb023200c400e8023005200bc6d08241048617a443c40b1805e02c476081c5056e52941244321a742456a124c0b11d82071415b80431d72072409f8ecb095a045475d8119022e02cc07e802f1b4248943ac87bf24a2453c0428087001e3b0c76683d90baa092430e83210d450716764813f1d9603f40218eb9038a48943ac87bf0ea602c476081c9095a01740599251229e3da4ab641c581623b0417c80431d7207240178245245a0902058c4d31d8a04fc765855f1da6176c1c080431d72072425680b300b20714058921124360be42ba4381827e3b2c0218eb901fa0aa41568ec31d920bf41c09224838b49440e2455f80863ae40e4813f1d9612b405980fd24a2157a269c0431d72072409f8ecb095a02cc07e814f09a63b4c2afc1f30f71134e09f8dc11d9507ce04280871d86186c76641c580863ae405981c9027e3b2c25680fd0f71045608a81c4828705a4705411582863b4c08a8ec100863ae40e08083027e3b2c05980fd24a21094763928d0e263b4417c82fd22f63b220e2cec5029e010c75c81c10166020c02e84d30e8a1ffc08a8ec1038a0bf476482f903e6050c7698059243e3b441c2813f1d96010c75c84ad03821bbc2af85951d79134e0218eb9022a3b040e282fd1d920be476281f302863b4c09f8ecb00b210c490f8ed0838b3b140a784d3038907ce0a781431da6045476080431d7204fc76582bb1d920bf421281c482870454760813f1d9615840a181151d82010c75c82ad1d920bf492881f2828749440a14575a29a3b220a1c13f1d96045476081430ac33704762414380863ae408a8ec103e63b1c17e8ec9028601649344227a35e3b320f9c13f044e3b2a0a1c13f1d9610cc0218eb90382020c05980fd05f249443894115805e050c08a814f03e63b1208ac14309a600bc08a81c489a704fc83e4143805e050c15b83f99b96090219fc6ff2809050e9288ec90bd217bc0a1813f1d963b4c113c433038b010c75c80830382060e07e80b30e25050e09f8ecb1da610cc0218eb90382020c02e80b301fa00c401782f9038a3b140a782412a4a1cf406d8ec30eba0cfc0c1850f12a104fe0218eb91066010c75c813f09a63b0476382fd1d920fe470582270286175417c80b300b215842ba85f9a4d23b122bac0431d720fe470581430baa02cc07e8031029e093c2ba843f0ef6427c8e5813c8aeb02cc0a78227028617541fc8e0b049e251476180431d7204fc17e8ec905f217e46d8857501060e1c6e245f98cea3b4a2bac14f1b620b3400689330f2d158615682b31d8a3b0c0a7824f1289134e2fa814287f3010c018801d00de41fc06483df214611f46dc84d887cf109c7684227828610a42f68ed2828700c41f080431d7202cc07e8421087a10dc7688ecd0392021c92887b9006212841f1413f827e10f476880431d7210840e4925101fa02cc21b8ecd010e1c4a09fc03107c217541ef80b324a2089c76884bd1d9e01bc70583e7027e0fbc7628757213e050c88487291d8201cc002823c87cf00c41ef82271da212f476780b3027e1d5c84f910907de1ca4a7e83e71d81089e928803107c217541ef847d0942010c75c80b301fa36840e48427229e020c9088ebb1d82045c2fc4143805e050c1558226847708ec03a43e7849e183411dc005046d04fe0218eb901fa128409f414380863ae402e80b301fa00c411d82ab055a0aa47608ec91d86071c042814324a245021c0d117127d08ee0218eb9016603f40188023005201646d080dd01be3af40dd871301063aec08b81192135089e2148ed30bfa090a0e2c2ab005e52920a1c7530ef2050c90a893e82a3453c08ac2f90489010e05980fd006236840888113022a3aec04181510476010c76982af05760ad415c8ec51d923b0c760814f067e017c0e282271d963b7c76885751d9a3a1c2169122844f05440218ed3055e3b1415c8ec1044e044475d82bb1d920ad4761833f03e2053c0598ec702ba382c6bb80790e461e1c1314227849e47920e2c0431da604540898380808708ec0a881111d76020c08a8113016636840218ec50556071411383e721323b2a1f3cec100be10cc928873c844f07140a880431d8a0aac760805f02223aec11d80830166377439e8ca119d6382a0e2c1111d7605440218ec5055a3b241548ec3067e0aac76081f101664514131404380863b040178113022a36847638313048a17cca98404382a2031c00e8043049e41fc7054043829e08ec0a880db02223aec0418031038a3b4421a80431c1637047659249029e031c113807d1d7d010e11d805f02223aec04180b30e8644241f38ecb12b2010a1f3c15101b600c40a383de838b10a402f814f047605440888ebb0106045408980b300621d0c3cc9109038a3b2419ecebd0cea212a0e2c0db05663b0c0f88043038a3b2a11dc1111b4907166d084cf21320f9a0a8cebd02a23b4c21481111d76) (q (ReplayFast.packedGroup 6 0x98474582f91b223ae20a1c25b03b2010c02c81428477096c0ec8ecd1d96010c02c823b1d82050e1ce81430c4d08ee10b806f1c1646bc3db914503e20a74745918b1da61c3412f82ad232d0766765842500de382c1f592510086085c02d802300b2023c8e18ec103b208ec13e8ec305c6462c1568ed31d921c347b4913f0ef20f5c41c84a105f20bf43c7427d80b223848e6423b8086016404791c31d823b2c10b823b1da60abc06e80651d7237e4130c42500de382c928805b1d8e0e2c764870d05fa09767b48779127d08ee212806f1c160fac928821700b60a94189824d1d7e3b1c1c58ebd1d9206f41138ec30efe3da489f80d0844f0aa4a9341d98086016404791c31d823b2c0378e0b0cfa3b4c1528313049a3afc0ec82d7095e42da0ecc67d1da619fc6d086ed00de382c1528313049a3afc0ec8ec306ce479c76841d985524fb2021cecb042e01bc7058da101b6108412e86eb04fa089c8c582e31da619cc11d8ec1073a545414185f30c06098476684391da20d9c76181d900861a8a130c06f1c160fac92891af227e1f4c22c840d077e12647678dc31d7908ee135842100de382c1528313049a3afc13c8ec303e20eb2113c27d0842085c0378e0b04c23b0475e80e904763b4c220843b044e3b44766913f010e3a64217c7c51d9108ee0378e0b054a0c4c1268ebf1d8e09e41c58ec30e1a0d9c745823a862701bc70592511b69089e0378e0b0876089a130c27d05ae1baca8a85ef04c23b4a141d52521f60a3a130c06f1c16098476883671d860c54a92427d842e036c8d682e11da601bc70583eb24a219cca1f842100b60a0c760827d1d7e3b1c1c58ebd1d920c4c0de95251d8655243938f68850701bc70583eb08420a94763838b1d7a3b240de8e8b1d9a10e4768884d0de21f5c3fe865084fb467c9bd425d81b636843b8842101b601bc705805b004601641358d930e4209f41418ec31d7e02140f68ec707163af40da8ec901d206f414f87430f1a09742af407787d601da1b5c7b307ed085e10b918b1da615d476085db1d9617541e48ecd085e021c03482a500de382c02d805924a20dac15491cd05ba10f413c8ed11d7e093401e915522590dae10b918b1da615d476085db1d9617541e4920d01b61c8431142178aea3b042ea82170ce619f41698ed3054a176c765925100b210a40378e0b00b615e41e4843d1d9a3b4404387c51d921bc40e587450f62193a10bc5751d82175410b91ad05c23b4c15485db1d96183c1e49240842f15d476082cf04d617540378e0b0c26183c2de85f91d96176c1f5836b1da6085c75f82790f8a3f942c3843b2481085e12681eb007a01dc10b87730e5517e62ea860f00b20f242bc8593087e3b4a2c9c63d1ca115e603480dd005a0f822bac5d500de0f647054561a1da090a1d5d1471d710c8614d914084774c94766406f80de3b4c11d813f1d9508ee94b8ec51bf6328475c8ebd24a236ec092c42503760fa42538125001e5002037d2971d8a37ec9288ebd19423ae40dd805d085219d40378ecb1b723b3c6e184a7191904961f4823a80df10a431e92971d8a37ec9288ebd19423ae40dd8ec707563b040378085010e020c7618ecd1d76424c1e484a10baa484490d8ec9218a0be4190406f80de49442148ca11d72017494b8ec51bf63af40dd87450ffe18f476383ab1d8219d42ca8715081a049476690930b261372092d2971d8a328475c8ebd024a46a21d5cda10bea44a49968bc5125e0eac1f29449048901be0378ed08abf062475d423b8376129c22f407d9d963b0403e8ebf0abe3b4c6db85791c1501f614b806124a21084064802300b23704769843b08823b3476880870732362c8aa8743100e45048848723227e0f4c8b282f9047601f4705455f852e10ec76684411da2362c0439251084237bc705803d22aa46aa269ced308763b342208ed1010e0184928842103ee07fc75f8ec3052a45543a1878d265d0fe649788e287b30c546e943819dea3b4218acec706270be4189830d062a0c2475c87371d91092601e90031d7907ce127814f2381071675c81c71b51060e76783ed225625bc76483131d72129c0e3940082a306f49274143857217bc9d4413f873e220208cc63b05c1045615583f8816718bc14840b1837e4d9a021c3091d8d008e09f8ecb084a3af40588ed303e6494401180431d7202cc07e9038816302c4768811524a2008c09f8ecb00863ae405980fd0052016408c8ec51d7a06ec9aa8e0b222210e476680870f71046609f8ecb023244e208ac02302323b0409f8ecb00863ae40599251022a3b4c2ed921b1d920ab48f58ec4822b008c08c8ec100863ae405980fd05760ad47648ec3038e0bf48ec4023a4a2010c75c883302323b0409f8ecb03063b2401182ad05763b146e08ed28047128408a81f300463b4a08ac0431d72046476081511d8e0be40c18ec9027e3b2c2538ecf00ba02cc02c91410e4e071408a85f9049e050a08ac1191d82045475d80431d720174059802f128a44bc76181eb2162464c75f935d04d60e1c8828ec4838b08bc1e88079295905460218eb9094202cc07e81508307010c75c84a102323b0405980fd05fa05460a88ed303e61c4a0a8c15100863ae405980fd0e26008e09f8ecb02323b042ed863d01623b4408a8ebb004600a402c8085010e23347618ecd0872) (ReplayFast.packedGroup 6 0x1c4c391877900060044039823d07d617540a140b7810a4d74761407580ea0534021807500de382c05b8ec107b21b3c05d40b7802a3af403a812b1d96133c76881bf084e1314767859700de382c1f785a3016e037c02d8a7117f224841158806825702dc3da80151d7a01d425080df00de382c01183eb084a39f4a7c8ed31d9a186c761829d0e7e06fc43b8380817702dc3da8015008601d425080c700de382c6d083d90baa4f0c2658ecb23764d2a05bc04300ea01bc7058da1016e3b041ec86cf01763b3c25d90ed22c602dc73640bb80ea00540378e0b008602dc76083d90d9e1c8c06180c1004636841f782491d7e43ec0fb831d1c9102de3f68723002a010c75e80750942037c0378e0b016e093475f8ec702c23b3c1f78597200613dc01b848526ba174476191b3053a3b2c212873f10861c3205bc01500ea037c0378e0b23723b3c2628ecb07d601e203ac043004601640aa8075061e3b2203ac01500ea3b2c011805902aa3c0c17c80df00de382c05b8ec10546166c75f80bb0baa176c769867d017f174430740bb802a037c0378e0b0546166c75f8ebd037a016c9ae825d1d8502de0118059017e055203acf29004601640aa8015019201bc6d080751da605d418b830b1db901f627584f1198901d603a804380863b1203ac06f1c163b3c1f7802300b2055400a80df0192030c0608da11d7a05d42cb831706163f74a2992830e4602dc01a803700e5010e0378015057a03ea00ac043029e01d4765807d002a10f405d8ed0802b005403a8069a5763b2a00ac0751d9601a40378e0b00860054760824f029e01640958ec9268e3b0c0bd85d5127a449c3918183098a46e47674183802a3b0402c80751d9601a40958ec9268e3b0c0bd807d1d7207040e48ebb1da2022c26384bd01ba2894412417b80ea050e9068eca825701f403a8ecb038e072c1d5407d80ea3b2c1cf812b1d86023403a8ecb00d2010c02c807d07c24d1c06e83df1d920ad4411407d80de382c02d8043029e0054760829700ea3b2c21b8ecd049e10f476893670f2a10fc7698675059a0e1c0958ec300b2050c764807d0dde4b7a03ec043002a3b0414b814f00de382c02d807d00ea3b2c21b8ecd010e1d143d8843f1da619d43274143808600547608297029e01bc705805b00ea3b2c21b8ecd049e10f476893670f2a10fc19e8ed2825701f403a8ecb00860054760829700de382c127814f00b6016404281f1128a4dcc2ea878d0ffa0e7c9e983e11da6036c33a8e9b04c6193c1c3835b242e3b2203ec4271da2010c00a8ec1052e053c0378e0b049e01f40e28ec900ea3b2c034842908463b4c766808f211d01f603a8ecb004601647818155099e0f9a03ac3cb00860054760829700de382c127814f00b236dc03e83eb084a3b4c03a8ec3011a0ad406e80651d7220cc42e812a80eb0054760806f1c16010c1278297084a0fac6db8ed3079601f40f880751d920aec0a188331d7249cc045808f1d763b341cc81f30f161f24131817b07f5050e00a8ec1010a10940378e0b07d6010c14b824f029e04ae02d910080eb005476081f1010a10940378e0b07d6010c14b824f029e016c880806f1c160fac02180151d820a5c127814f1d66071c75c8043029e0be46c840158086053c0378e0b002a0a4c15c82b11da63b0c214867502863b2c1f580751d7e154c09585d50c9904ae0378e0b0086053c00a829305723b4c1588ec302863b2c1f580751d7e0af421480851d8e060c37186110256184a0a1c01501b653f203ac03d04a201d43918787265d02ee0f58ec6802b010c0378e0b01763b2c21281430baa17bc769829b0cea00540ec82511d7e154c32641d9829e01bc7058077006e001c01e88291d7e1ef42e881f70f32088413582ca802b19d4212806f1c160fac0a787230e5a1ed43ec8014828702ec7658043057a01bc705805926e23afc01e825100ee1cac3cc88210486134c9d440bb8bea0fe42fa8059087e4ea2021c06f1c163b1402180bb1d8217d41ec40bb9d8a010c0348059047602ec21484231da63b34157808f01b902ee05d823b02863b0c14e808500de382c76392511d8a010c034821700b601648a08779127e0be40ec8ed3055e462c42480dc83b33b1410b81431d860a74928806f1c16016c05d808522821de449f87430f1a1d143d881f103b20ab4329826306ca3b2205dc1431d8607c47638ec5042e02ec38682ad0716462c17182dd1da619cc13583ac8477050c76181f1053a01bc7058ec724a23b14021821700b6036c210843d087e3b4476981d903d725340e48eb883b302143a287430f621e34326825f0ce609ac170414380de382c0ec824d02863afa0ecd2511d8a010c034821700b23b1c0ec91cd0286108421e8437087e3afc7688ecd1da607ac04393d7054a4424130912e83b33b1c9288ec5008601a410b806f1c16016c02c8ec3010a0a7449e8779221208ec0ec80dd084210f43a18ed104c325349df8eb883b3023c0ec889684773b0c042925100de382c02d82af055a3b4c764870d0f1107662f385ed0c4d050e9ae8ec48087010c765821700de382c02c81d91d9a050c761808d239a470c760823b04fa19f476982a506264d741268ebe8477019475c806f1c1620cc74582a3085d050e765821700de382c0ec8ecd235e1ef488492510476050c760829d127e))) (q (ReplayFast.packedGroup 6 0x75c37f836706ae11041c080190b160e1436993f309c218f449590f91251006618a8367036a006491a867d2331006615d81d70dfe0d9c03380650bd6006434a84b5070900661b3831501861bb431780191dc5009623186b121d5006618a81b1036a009c00c80250216022ca5e86ff03ae0aec29285e5060e0e121c0c0c3062a152c913848d0c5e46b4861839486cf0aec37f8cca86834c0c91a433d8b6a4a6c023867b01f50c862129354862f06ec0f043158a7615044a443138dfe075c847808b036223ec29d9158861f06ec8bf430b8bde546a175c6c90ae20b363368700859725ec1a18978859306240c781d10a550ae6048826f1e0d0ac694183de854b0adc92f429d80aa491214bc05124890a0e32b8e0c84fb1b243824263a4161c12130c35906ca32d212ec42d2691096e08792a0849318d4491418b8216062a120c04d015508f694183e28477195c94c423997aa2f9a11bc9f9172d08c6312828f08764f42115c5690a59088631683cc843b00cc13482b51009085e10b821d1cbe09347e2421d84a2092c72e42179f76396c1278fb88403202c3cd93930b8107de32b870283eb196c92941f38c760a420f8c37124e107ae0e8945483071a643508328829f30fc310414385ae0e3a09cceb51d6e1bc475540bd8c523944a9b861e816f13f497440758d9e01d40a18c7680eb02f409c854500ea1a648a8812f09c2053c0c1854b016e14aa0eccc93038b112c62e40b782720e840978545016e07141e180510369071662e86c318961b240e2418380ea04e42a280bd025e1a648a884e1029e1b0c62586c90d2e08c431e8b3d036a014405b8c5d0306071606a844b1925060e1e1835108122b24317861e829f436c41f87f3190611ac2ab9463035d02f609c80bd00ea1a641b2814f22a213844288557068a2e8a0a7c0bd00ea0d9409c8699029e060c428414f82721a640c181390a9622640bb80750ab202f40a7836505da1aac2ea90db1e8243e441f84a90f5620d41a3834103ea0eb433986c30c29053e1b282ed0d32060c86d90f910a220fc31e854b0f5622640bb814e830713848a8414f8682096ca7941398d56465403a8fab091e04e43678143868a2e5a09ccfab0fba1b3c09c8c76817b1b4405e86d100ea0dfc41f87dd0d9e305c0958c0f0273139c854412b8c5e4a2208ac68f0dd902f655a8351164902de31686cf0d921a6432192e3030a02da05dc347167902deaae858a80eb1b245db86c91a6d01be0eb858a80b3100c93640438c76230a01bc10b2a01008e0778320802b03c493a401180a23c3a006c3ff001718b4954400580160be40088ec100ea3ae40028015008643ec75f93ef2665002e037801501f60044760800500ea3ae400a800b1d92003476193ef1d7e07dc08a400d80163b240088ec1001a01d475c806f1c16005406f802300b207fc05a8ebb22fa00dc01e8ebf04f20872005c01500223b0400680751d7201bc7058005017a02e406f82a70f5a3b4c03887230016217a05ad363216243cc29d8c8a80233b1c03a8eb900de382c00a80df00223afc01e800505463b2414b8ec507160034011805900d20be48be8ebb26c64f64879406986721b8c0b64011800a0a8c76482971d8a0e2c14e8ec3054a0044769400d800a01bc705800d1d820a5c15282a3053a09347628ed31d923b0c75f8ec70716004633e827905bd003600280bd00de382c0068ec905323b1418a812a801b001405e8010800b001421283a71d95001600680051d8200466e580751d72005406f80c700de382c12082470bea3af4765813926a9001600880751d72005406f806f1c1601a476280b5070e0014394872b0ed61e6475e82c903760d5417540058022005406f806f1c1601c405b8001000902d6008800d016a001405bc07510663ae2002c0691d8a004403a8eb9002a037c064806f1c16016c4039141225a256c3918779000a128403c823907a217541f28eca816b01d475c801501be01bc7058085010602d47618ebb1c661df2034c011001a01d475c801501be01bc7058ebd03761df476382f9071601a404280831b9101a603a8eb9002a3af40dd80df019201bc705805b100e44b4391800300f21ee41f584a100d1004603a8eb9002a037c064806f1c16016c127824d1d8a3afc75e81bb016e201c8a08723227e004400380030e261ee411784a1105201a2008c01501be03240378e0b00e60fbc1f585d100ae3b3c76591b309fa4aea006c0751d72005406f80c900de382c02d8ec9038e003476280bb1d820bf42cd80111d7d02ee0068ec501763b24095c06f1c1643ec75f803d002a0f6403a8eb9038e037c02d91632a4a080476185f31ed21c9c3d7400d817601bc705800d04a2093c0a78ebf03ee3b02006c01501be01bc70580751d723b240e3800d10c63b02006c0bb00de382c006803d1d7e07dc00a80c70481003603a8eb91d92071c0378e0b00b6005406f912d01763b2403a8eb9002a031c0428001001a3b0c0958ebf03f2053c0a18723224e05ec7088ec082f70bf411b414f802a031c0378e0b049e09047604143802a037c03780711c1504ae05d80751d723b240378e0b04a204ac76082fd110d04aea9e80bb81763b04037801501f601bc18a8e0a81770be403a8eb91d92071c00a80df019201bc705805b10c6166c1278ebf1d8a004605b88072282) (q (ReplayFast.packedGroup 6 0x1c026f0c5b92a1d377629c84030c5a4b8c2979077090206226e5c5350ace13842ce4dc98aee13626e2c6632741370e2d9862f0c4e392c9b5430f807a0c3a6e0c54b18d936ee8058eb5049a40a26dcce610b2a3a92223c22f088d17062a785c09b6f18bc3104db5845e408a6d8c5411b5b1a9c9674da98cae4f826d2c5490dd9368629a93029b3b143c2054d938c724a22646cc8d1f21364605381f29b1718e4a5c4d799af21f826c3c4ad1f0935e62d48f2c9aef06fc0f04d5d8cc648fa69cc2511d1134de6468f8e9a5311cc8334d158c3e189415a954298c33184621844d18a13186224844f18c12c0e7f986e31fed170e2d485c295f32be458184e715f5341e2788a9c937314042d1430393720c0a675cee91d5a067c0ca8eda957b509455e8ba299a7039c0798f0a84db09b477d4cc58e020e1204cc09908b5117e0249304801f5004007845e99831a8c505c523087250ea448ca1b1416155c503417982f2457a328cc0f1b5a10a414d86750ca11b4e36984db11221a8465a48238d62208a04cd167013132d6a2494c69943129c252903e991b323425684a520a5323682a84a720ad11fe240847f0069318e381858c9833139c2788a80981f10a433a845c874f181c1d347c1892e42322e1c80f0f82206c2e183f1049a178a451c3350d8e228a5fcc41b25712f6e38b8992934f0d241a289a6978b219c3834b2f8c5e16ec13386209197232c0e081bb038e3e82465c8cb0372070c7b748cb9eda3daa0bdc1c705fa232c0bd4ae7811a3912497c0832339238e49788e313a52b462d488ce957b2edc2ab8b96956b35746bc4a718a9e1534687493f927e422a530c4f309e22bb252cc35306a24482512c47909b1260e1a9898294032c44a6249ef93de06b24fcc1ad036a14ec8a149efa7b206424f0c085052a45024e7c4a3094a3e324e2c267041119be1bb866e8ad3099c2dd8208874f1824362847109f615a487790ff074e0ec4a6449bb873e4b024bdcccd18a925e633192a892b72c4401a85bb1cfd25667fe90370496406a21dc43b0815254650084f313dd253659b84f3166525160188021026924fe9608890927b199c954493b80ae17448d9492fa3c2238e471892f13c124ce8539582925f0d944d6492b8bce4832494cb2f168d2486171828891bf237c59f48e386b60d644dd43298d3e0ca2470d0330cea411246fc34316a9230e63789cf023e2d0a44bc4790aee24ec365929d09b115a6362856921dd0a7e151829f2019221e23c857712761b2c382936d10ef073c66a479d8f3a218e260929d260d218655e8ae690bf195c60f485d9fd60d141a989ce90b715fc9a7484b82264e42164c2c90a61210e1b290d490730d1463c4833906620d659c8349133520ce1a98345138920961a28c628fd713f484983df01b6504c34f869b0d421aa43f548238d661ab460c48218d52484a400ccd306962e7a3f6c6b108d6153471047eb8c3e18bcaa186268f97113c2258d288f8b04a409880348eaf06e43ab442f8b6610ba3dfc4e527d105ee151817a824b03c409247bd81e2370a3dcc6a921811ede04295588f63038ca0f47af8852477a32cc6290cb11dfe06b877e841b10ac106423d8d2208f2294c0f90a511eb61358bda8f570384a9647a585ae4af23cdc4fd2aa91e660ca94f68f2f18a4a7847958c6a29623c7c53725a91e363659578839b18a4aa74191839a0642031c06329bd1e2e3148cc08f131084827477f86e651323bec62929691dee36994968ef314ec71547779a0e34542a88d1087370e6c6154773a126107a3b8c61f0c4a10fc72141f9843e088c0fc93a483d7149c0f5475d80a643623abc0e31c2d1d0e20b92ff21a2231239fc1c12a8d1cde02e81c70e851cae02883a1082e0f0a390c1cb0de24e6a11ec6970d3e08f238cc2b7048d1c362d484e70ae91b6e27892dc8d7f44c436e467b8c6a4a2233cc7a5060119b635f83d10b5208bc2f146538726193e15e882c8c9b1af446f461d866e2492306c57b24fd17fe31a82d7062629622fec6b109e24bd436d423f847e08222fdc6c128ed17e6a95924d093d17ae28391508b8311948668515023a510a2cdc4f322dd166636193008b0f16a4a2d45798a02135a2bad0a9248e16fa2b4d0ff09b512ce35b846309661fac42d455f8b52177a2acc53f0b49154e27992f889a7159c9f144bb823e124225ac6cf09b512be0df81bd10a112a62bd926a891b083c1088bba885f198c95486270c5e392a1ffc11305e50fe6312861f056a19c21f3c0551bc10f666b5928287af2a641a28abe875b0ccc1d6432986520cac15b8560879b173430743ad86e20e421d5c7f3100206842cc43a788e24ba402a83c3073e056426d439d868a2b421c0c81928b50d9e1a28ac286830f2c26d433d9efe14247124315866a4e0a189c21f044618d48c74065a3f248f200cc0650dce006418986ff062a06c419e83411616218420f4341a80a149c714433d8e32019615d81d70dfe0e1400c831303ae1bfc18a81b106ce06d4085808b0882243c032806f06821bb4368833d0d460c1c91c862b29b21852061c34514c1019618a86790da6075c37f831503620d9c0da810b2286149c48780190626022c2209235253617b42f2831b05de136c24d816500ca42c4a6e80fa80cf523c5e3406580b249041df402798a20d145b640198576) (ReplayFast.packedGroup 6 0x3afe2a18ebf093e0ec43e24ebf877223ba186c30d063e05c275ed5510b410a5e14b841e9c2f011488c4dc180aa127a684c345191d33f60eb80dc99eb438c2208e0c993b0d1464e4ccd85e2522a2b2c565271531b61a7835316a9224e0218057281111ee23d889298ab33f467a4c2d8f4250d22b1c56314492ffe1ca83912622075c9c54be18812187a5b4c7770a9e155c6844b1d814e151c0d84943a312250c2a283ab0d5248824a1cd2d03562f8470b834516e22d845b48b1d06ca4be427089431ecd2f860d58c4d188a2ccc62a835306fe26fc41f8be118924bdc27084e71faa311c2b18c6c97c3119417a49439b82250a4bdc6650cce0372130c97b17c225ec1308c2c92f725ec1ac8ccd17fd159e2b392a88f2f195c314879703ed3aee360865703ee4f8c0eb8e438c6a195c76a8e4295df0d445774eb98d9a438c198860d0afa2454aab4de18d9615dc3824bcf963a0d145e747979bc21e5a0d5c1ab23113ade23595809d6723bc24f49cd8dd60a422d3c5770b4d243e2bf80dc91cb03ec68541b3852a40320d5c1ab0366189e09786268f1f227468546fb8ae61c12313c5450d52189c37642cd8d9615fc16646278a8a10740da41b383563d543c7812f0a8a1aa437681b503661a5c91480510e564de44e680c7072609a437d8626836715140d781b308e611dc48741b38a8a06d40d986a90dda48a447280511bde2734351839306e20bca3c7c1ab025e1e3a487d143121e1c12756d14307251e3e7aa81ab0a8a1aa43768ead035e06d405182850e560f0c1c980310dfa1e3c8a14ead9eaa06ac2a286a90dda06d4051828507860e4c1b88fb0994f0dcc6534e9b96220caa72ece5d14b53a6607b82e29d2335ac158459f8a8a17ac09785070b3e243c0d74e898ae6396c1c94e7786a626ba735c35313cd396e16d89151a0251d2724c35313c52b9e573835306aa2a62573c99506a225f200bc01715cd1b4e00b86d288ff005c23f4cb5802e32d24adc01712b51d7600b875c8f8b005c3e24a01802e28023b8c0170ee1019600b806484b7005c12d45b5802e16d2449c017112507d600b81f48023005c0084e25802e540a613c017184d388600b958c90f3005c43c4e11802e4b62705c01723ad372e00b8f3a9a3b005ca6e4d0b802e534a680c01725a532c600b8f0e9623005c5884ca7802e5262629c0172171314600b923895d3005c9a34ad5802e472255fc017257d275600b908e922b005c85b40dd802e037201ac017006923be00b9064919f16e4a25479d8f3a27541a98b488f3b0d2c1a7899489a72dac1a989e8835706ac70b84d28acf424c30041ab9eaa159c0d58685802e14ec32b86291daa4c0c347860d03ee534c2fdc2db0d01169e365879d112d159e2b38615035614e42ce8e4909a5159e2698e110bf61a1430a84d30356159c2bb857b1bf60cdc84284e10b4e24546808ae88b4f152c97b87e711de342c85487e1101e16fc4aa85a726ee34741e5866326d6233c71248efa5ee1f9c2a586c10d4a113456a8d090fc2203c2df89550b4e4ddc68b86630796431c9b59567119f282c21745678c2a1a1472685670d0a18542fd86c109a64c042708e0b119e2afc68548cfa1521f8440788ef12aa1134ab08d168bf71a142fd86148d0b134c467868491df25544774ad5a1522afe2268d08919f185426981ab119e0d0c653844d1959233e29a86a524422b52342c3431961159e6fd84d38ace1a147aa8a5b035631146268b330426134c6258a5b0b8a202440888150fc64244623857721c6233c5e746898d1216fa467d3e3274618f42c38c4e89a7195c26945678d0a311462681ab18a2159c6218539166616741a88abe8b3b18ec91345679c42159c29a8e5b0b3a311c27090a90fc2203c4aa9561189d1c361a989be8d0b06ac62688cf18a631143428c4518a6159c29a93a3189e1c3473b8c468d0b312c7ea86838db61a0c34293df0b7d233e6298c4d035631447358dcb119e2f3c1b890e31c1a159c2bb863d1faa311c35886d7108a3ccc1c948cf988a1acc59986d9107e202c7448c4b250e1a244678a5a9d13159c9d84dcb9cd6314462281ab1886372c87185671c4311346254dcb98a631347108bcf0d66372c96e4e8784264fd273ec1cd0c2139b62d994cc9cd745b46164e5f8a8e442a0d5c1ab075739241d54e5d868a28ea72dc4ff250939261a3834515310eae55f8351166506ae0d586a5077e3bac1d58e17868a4d4a1d5c6a51dd626fc1a98b32833b15340ce90cd21ae1f6c0cc946e833b06741d5935891df558468e41ab9c2e3d541df88ef03560efc7aa88ef068a2d941a48345068e0efc23288b7153226540538eeb0d1e39249438b669c93005c72448ef98a6005c624846511de2ccc1a88353157e26fc0538eeb250e1a3c6258e499e3a031406c85731e75391631d80a7051d390e00b8da324f5378615982071c5654d23cbd2651bc21e5a32ec01727463cc40eb865d0d9218a42d981cd1dc2557426e9347299a0b643404d01802e0e441ba94dd072933f66808cfc9c6700bc9f24e2b8d3250ec505926a9c4b1a9436086a30cc64dacab290c69c4331346298bcf18961acc36d4e17988a38461a28b6095ab0d1c1a18ad495d30d1c574491b8d92246a705c34516bd37ee1a28b689bf3005c23f9507006937be00b91f88b3b159c2ce4deb8ace)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x189430f866b26b5318ea8787008e1309a485880d701b619ac6318708a17f008400f866b0cd209a42058624a117188431185b9081535260c681cf1a9114b62be852c880b1014826c6690c3d389e92f870080ef00f403b4d31a342389a4efc0550b5a34eca1e90a704b6277a693c1f50c412f86845808d1bde2f8401a4cd18a361c02433d50f08161c1c06c886694f7241453d45e18b5217825eac44107f12b9666884e709e231da4c5c05117a91e5e32b87970e01209e316906e86b30d64826882691df23bc4c58ae494f737bc53d498b91de262a692c22b01b9339e1e4920f0c3d32062a19202984b349485f4be397c60d941af8c2e97c72f441ad8be2982b05540b54bd5836a02b406290f28803036c9a8421d8b7208742004359992e339c1ac8c248ce3031c064867095af47c40da4239847232021a6c34d15ad19e635c86f50cf2215a11cc23906ca2f54619498b869e262a5e9cd27051511b660a846d06b60d7c5e942b58c5a49b415a861e9a3334c468c49df8c5632c468a48ef86aa277a45ec69d117a23ba86cc3e3258254323c5c6290f16187a86bccb10f1602f286ac5ef0c414206365866928d935c68b98d70880310049364f3f88721c02023c047210111ee79f847a99e703c467950cd85564f0a678ccf1122d12e62f384b8a18b16b4315877088f716cc7f7847b0069430e1e493d31ca143064fc83929a33348467b844d1a3139b632a8e6c99e333ac1268cf0a11f06aca024e9f9d3e423a85cd50b081542dea92830b29e542368468e80a14b0ab4170509199624902847d04907d63a8a846c3eb202d0ad615a8268a1171884311808f1bdd39ee8b19343072534e669c93f91cf6093c7fb4d39a02634e47f6507d80aa0f12833c5d123892da6071911a94e33fa4780827120190ac62f882b08eef2da43bb8a711a35001601d80390009419607481e4a0af10f495d4e9f87de0fa474f4d35889234d282ac0db2295413ea2890aa94df0e541c89311055a29ba734d18d1cd14116280814d0ac540fe7088b111cfd11d609784748a0f4344283497786a225da5f2d4c117c940e61a18b18a053143480d4dc982ce0564344c4790d96372217ac68905e9408e27392dc9fd70234044828e9fcf393c74048978a72225a4ebc35313ad3f762798b6c986b30d45a84f359e6a2b54ab780dc9f8b3f1427984ed17093f165b184e716c1319e62284ed18cd2e265c48b73089a2e3a636ce4f252e0a422f5cc6d170a13ac5c444758a8206d4051882b08ea17aa283c541025e141c0d79327077a507489b4ca9889232a27e1c34b14693ee61a5895e9f6f374ca8d86809f4308bc5ab40439962010a560c34f0edd288e5118a6b04222a5a487c44f15e50d361a1834d158116062c0890e981f027406e47ed87a21fb22fbc85b0bed17ee31985fa8d0713c434140f381e6303a3f6c4eb0fd92c060788b0095f703c457d432181d20c82738c1cf03191f061d187c090b71b2c42d484b8636212a118c2310c4102d60e780b483871104738417d838605f215cc2bd05713e6e0778fc2802b06fc00a4cf38546486a614ccf318512c06212925495f706fcaad4a6194c22c02575c6d5128529865758a6109ea2bea7c8c6352515350635191a1092e535a682cd411a1e139c6824d4189da13cc6a04f8d971e0d146374b43868e0d445a14f6fa53215fc685436786ce2a741a38b3686cf0d441b34cc999922e2a7b6cf6b26562d627b5c34327693b267648c39068a2d52798c2ad28450b9614082e493233cc44c889749ed329142788a3e9e8330842788c1093230d1c4c8498186a62602636c4f109ce2e5a4eccbb309e22e3a4d0cc6d1342276255ad34115693cee2c092069ddf4c3c5ab4ecd868a0d2c61d4e8f868a0d2c61c4c79990a153463c4bd98c6a3b343d24ab195622f62678ceef19e23a3c7cd4e898dfe3a2259fc351068e2cfa4aecf3b12ba0d444af4f3b86a60d5450e4f3386aa2b4a6c1cd832651330e6618347068a2a4a661caaf06a22c62632ccc306b231920e9c1d703a6135a552cee9167e0d1c5524721818e0314064838518a50f1e1e387ad25fa2a5a328c0f30ca110d621a87209e630d5454ac349152916be0a385ae85930b2497d4ed39da63ca2796cb2b068a2f72794caa9068e2d0a78fcfb107813c3e2b693b09e0745bc5d44efb8126047c0024ecb9d96279a774c34506a22b2a516ca2d06a2291a771c16707213b7e06b94169dbb07543824edb8ae203726abd4f3248219a42054661809e014c0da4579829a15e21bbc3770cc24f225a0c3b51aad2a9e553834716813b4e1a891029833035c537c0c505c1030e0618a4a86133064537417186120c740b84d578b560ef453c448fa1b620fc3ee848f22de355a0d4c6a70b5a06a2768c1d70b113b3e78f8fb7032e3f9a0a7d37f029d2d3e534834b14892ce65a783431671334663384eb18d5331ea518b4e80fb01f466884e7198d3b369e2828c8b5f16bc49f4ecb86a62d9a37dc6cd06f21bea764c34306962cfa763c5350dd9376600e80ac8ac3060c2b04ab5956a35a2103c2070c4514c6283902a859311cc29b82c9021614c2510cec7068a0d44510484190824a746ec4ec7946e0d1c50e4ec5818a03242c44ec3818a513a53dc6a908e61a8a53cc6a911de21e2537ca7909d629ea527ca4f069629ba760c39f2825) (ReplayFast.packedGroup 6 0x2b1a39ac19912e636c436783510e6a0d44681844d220525ce0cc90d303321b544b98603287a091431885ad091e31b406a83390bba3374a32886692e7066436a8969a20203524a6c44d11873c0c5c748ab95420d1c59d46cf833218ac94488c30daa22ac359896717121b6441f87dd1ece1b5419c85ad216e18ac353916f091242a4230894d0c26429ca1e8c6d05e631c4351837d0d9e08e40a9494d8daa06644a6853b27ed259e6d8819892a31384989494d867242dc16f89590bba059456b48c38daa22ac19c8199118619ec1e348c38daa16b40cc80d50cae18ac30f83a12a22180c7f892ff07823f140258b211ada1432455c62b03321a9c36a94811156123c9448b88891f18ac944848e915718ac0cc86a729021b542428f67115502ee05d8aa291571b540cc8485091e18ac35394810d661b5c41f87dd22de4fac5d48975097711345d1448f8c561a9c06a93eb0cae4f8485f4199918606642478f63129a2602247c8ab0332123c46186031ec624cc4a680af097613cc4d78bf31df62aca25dc4bb107e1b5c3578353136d12ee3ee84bb12ed22ae461848f131e3d8c4a689ea891f123c4618f63115625345738951133e11244cb495195ce44e422491369157066424786b311863d8c353894d11561b5c41f87dd22de36843f6494d85ae1e543d282652572031488d9436891f123c1a283531f6a26fc22489c0891f3d8c4618199287a2544301894d091e25ca4a8c97f22360b5c965494d89e60d4c4f4896712a24e3c4df448f9ec6066446186b30dae20fc1a9883d0f421f74301943d048a18c43538ec7129a0b5c3ca8e4f12d234e4280848f045e3e6496649738d661b5c1a9883d0f4225cc50c822f06a250d44c68357259927c62798488842f085c59249eb86aa2a4a4a6c98106a60d44763894c918727ac46189ab86a60d144d549eb9186270e4c783491631264617586630d9225e46f593ce9187230c4c8885d06a60d147e6844d1381264646194a111863d344c2c44f1f99257e4af8349146d230e0cc862b0d4e230c763898513860d4c1a284f3137d261635986d9107e1f741a989c3068a45bc4e3494da2de2612461c62b03321a9c76388c31fba25341a4899708962652461c1990d661b6441f87dd12ea26444618b8e9323112c7a6497596e645bc5bb48ab95ce13cc4c047ed95420d544ce4217889a2c7a0ccc9751ec614c44c88199042e180c16b87ed07260d5c4f886b30db220f43d09435045e0d4c26984f512d91fb67b18975042e1e94a9287951c9e264416b82490c0606642988d3909fa0e4c4fa88ab180a2fcc6038c030fda3002455c8ab13d527d61ab86dd107a1e843019435045e28ec1a989f494771b7441e87a106ae50d41178603147611242694a3b86a625b24f8c9eb09ea39da4f5c3531365085e10b819913d627c42278e4893e30d4c4fb49eb8332085c298835313e122ae2248e76842f066410b844906a611344f54217833214c473585310332112c1a98a10833314c47b189750332138489682170f2a21d43d28e4f11a6099c1de83b5093a351401a4217a29645448a6419993223d8c4ba8a3b152a180c3ca87a505ae092472795251a72177427e8167042e4b34738819916be2df45bb87ed16e906660cc8449132906660cc81a111563caa24cc6a709324c0a54aca3b152a50b45bf4a958a6228ec224915116d928ee2988fa49323264451d8963868a258a51dc353132314c45228a3b089228f24bfc65729e525d64c88ae712ea44dc4bf4975932225d4224914e92eb2a544ba499186a226428a8c44b285a2d9a8a7c53106a6261a72dd4d51cb5296652c899093331a9c3159308930326044cc4fdd9fba2e3a8a6cbb309ea2db28a5cb7909ea2d7a8a3cae709ea44e44c38351133d44e61aa8353154544de1aa8353153544b689684f52855026607380989563099c59792410cca102a130c23904c20f4455848678cae219c1d08e50a25f315c8548c58a25b2e5c2768b6690cf195c4338e5092d715dc6e2496992d645bc4b450378cae40da461c49122de230c1a28ba8a17f18ac2d6943d214e28ac33590bf04d242424e2d0b7138944ae2f684dd1ca144a62a5851b0b2635d285cd43d21ad40de728862b0d0250fc9e74ffda6fe1772590cea31ffa0934128901b206e19f45904f33831e063401780d704d242e2736ce6d1e66274a736c34706922632660c6291cd92a2e965918682a7054c7fc439b83920e6a515d4f31ca209a406d93ce944f099c11849218b5a34c2217ca8b1e1228bc515844d144d09f62d9842f198209f2066c08d01120304066892099a3195c6689264a24f34e44ae5123818a508274ac3c927a6188a742c86d1d0a092c74a51218cae1b2463fc5b30acd31c62d98663213248fa13bc2c304ed138e64a8c7109c631fa88fc66b0cd20372172c04f05c93cd631a8f3495972abc56685871595446e3149384a2331af411793151be92f465eb844d17a10b4631a82d10d01442e364862f0cc6442c4bc51178d9218bc33189791b8a1c0c21c83750b09442e66886eca20f297c2268a5c95170c245458a8309c629fa880c6570b5a53cc3be943d04d143fe161882c91cb23941c9477f8efe4d6a4c5c1b5131606ba76ec47926d935960aa93911db91ade35b86b51ac942e685c878a9c4f195c71381f6a1f7113c22589f0a1d7)) (q (ReplayFast.packedGroup 6 0x28a22a9c5530b8a084c54c4563853651f21c7c5c506060e3c2788f6906a228a21c7c3030422084c68343618daa15e2186c2030c410ade12382b7071d09f615d8392846335ac1d741998116023c29741718332096c49389330c0603340b886a70b560ef41da86d315622d020b8c9271266096c0cc86d5046218e42d5943d214e180c35389910cc625e473383a125fe32c4a6b804b02e225ac14891b7279d05c633186d10a1a159c3688171061a09f2118c927126618e42d5825b0332158c27083610ef608c48958265029a554c26b86a1141625344b3477b86c21b443bd43619f8a0d1463384e706c11dee27086d5029a411451288eb225234f22b1c25b0daa249c30186dd107e1f742d589330c7206644b4912b0ac61a843bd946505c622f4431c14d2aa64bbc2808ec48ef71b540cc825b124e24cc30186dd12d2158c350912b107e1f74066863910c60a4497f809d1ca225ec3bd88bd9eaa3db422588bc8ef71b7436a877b12b1158e2d5943d214e1b4430186a71a8224842b1895992b227d24b4c93319ba218a482c05105211b4e482847310f115e67b3835114c115b62b691530bda15e22b1c14d1a761b4435385010ac644ac369804b02d91f0629d87c092cf053426b8ccb10c925661a28966924f066449386d512b2184a4b3c83f0fba26da4acc5ad0c561b34353837712fe195c30f870123ce282c69e95429267096c1e3492790c61b5406a8612917b44bc1a283431695218e12d8f628f8315dc9c6478b9c56187a367c86d1d0a39e2194c69d0651147e1de83b5207d126624c84eb09ea343a24cc4991a3504ce2a281330369141e6ec8f1c89db15049c34311a96e560a023c14d062214040238172847f0bbc11f448f8b161104340442f8aee438a188c5010621096e0cc86a71a7616b412d83b5077a2c4421784e1066213b494b848f0da235040ba448f8daa123c36a86130a0e10bc27682d7228d123e247861289db44940cc449989da358a217c25b076a34ec0cc83bd0b5a18ac353842f10f21254376442f84b61b5430984990a0e066436a825b0c260a0c2d683b51a760ef45888e7f085e18ac673851f252e0cc42c1905120923a8c1f587768a3f1b5412d861303320a0c21783bd076a16b469d862b0d4e147c5138395117a2804966451f83321b5412d86130506123c2d683b50c5610bc340863d21ce18949bf86cf1e6602bc283838d06ae43e428f849b293e0d1443889d28a3f527c1a2895912e910be12d83b51a7606641de8b1108e64cc429b86d511a6184a12dc50703321b5412d842f252e147a333cae5068e2be228fc4e10a3d10be36a842f091e096c0cc84e1287a429c309833110c61e2a217c42f0daa0664283825b252e138467c893306623e7a217c25b09c2141c31581990daa10bc14888c50a3f33e41989518885f066412d84e1287a429c49983310a3d0c460a6816e84b7141c31581990d4e1b54367842f18da0c44309866727d644ac853943d0b5a34ec31586a70f8214340a693ad02d6015412d8cb119ca3944aae8ed10bde34aa3e0c17502e654643e092430721218e31590af1a760a4497f8e512a1225ea333c199085e0c443158c6d0d9e141c2d68d3b0d4e0e5416a92b9051e369416a89330daa184c33381750a1a11e469585f50bde1bb4a7292f08ccf0dbc574897b080e187a217d0a7287a16b431586d5085e123c431946505c2249c333494d8bde3942493c0f727b24b2c9de862490c71b54217848f0cce066436a842f091e184c36886cf214e50f428386a70a76249c28689df10c5249e21781990d9e429ca1e878a90c706d41c68051216242423c5d3b70a3e42c40969090885f18ac353842f0dd9147e1c681752162012c848442f8f1602bc49986cf287a141c2d6862b03321b542a4842f252e4b2c31294f323ce147c09f8ce502e910be31585ad0c06429ca1e838f21621894a79909123ce147c09f85ef0096339489d842e8f1724cc28386cf214e50f42d6862b0daa184c49390b915161e2c02590e702ea05ac431850c924f141c2a486d50c26066431585ad287a053c67390a70a0e42e43c5804b23ce147c6728926885f34e421749278daa25a4545912690cf1b5430945079332066428386d50d9e18ac3539481072a0b542d68ec71a76219c18889330c2631b4368912b07220dbc4bd86011ca605aa433c37119ea1bec71043118d4e1e540288925259a0f0418383112341141e283862b0d4e3b1c36a86678b5a18ac309943d1456199433393cf04d21892283d43d0a0e1b3e19881988a0f2a2c1ca4217a1a244b20ccc1990d9e219c86985071e5a085c1a28bd090cf1b3c0cc86d50c5616b44b389af12e608c41328867124e2fd436e89eb1299249e6088f41124e30724b9c6cf19851cd62d6912b1ab91b3e0cc87350b5a18e44c686cf0daa25cc118826510ce26fa4dbc9e9136d219e247886701a926fe4df80c3068a441a4facf67129925d652f8a5d0892296a4a6c83f0fba511c4a68974937f292c51e844d148926be0cc86a70c564faa4c6c735290606624b9c98d0e6b2884367c1990d9e364c39a46cf8e6a0664367948329761acc36b89af033225cc39a94830d9e26fc4f5c34513d320fc3ee89c1089a316c8b78c569383320c8b78c6a937f1acc36b883f0fba0d144dbcc8922de31ba4d7c735131b33740cc4977868a) (q (ReplayFast.packedGroup 6 0x49c6e490f2843b15fc1fe885b03220bfa0dbc83500ca154c052811506e60dd444e85bd043e0c3c2a383090dda072c85981930cce4c9c0db83cf013e25343c741b7872a059c0db41cb872a151c0c981af216a2afc47f9457023a06dc10e858110b60bfa0dbc39502c60e1c0e581b6861f16f410f80a5022a154c41a80650a8e1b541c583090dda376c6f28303061e0b6c30a430f8a8e1bb41c583730f1e0b843c685970a1a380a184c62d00c90456052883500ca0e4c184809f0a8e18b4859811528ca07dc1704309906a019436a80a5072216f42a98393057a151c1e781b1023a049c1598633183243cc6e4821d0dba211438d8ed312d619da159c1150e0a07448798527083d087618490e10bd5029641a8065014a1b5422a80a70a8e06c416b92cd22b643c20e5c39502ce25620dbcdcf1b3637b41878dde814b01943168835216602920c2c12d28d1029644e8065014a154c41a8361043a06dc0e59055056606121b0c55306c10e3e8798127079d06de0db889d00ca16f410f80a50c5a154c41a8547043a100c1108059127a18f4332952503960b844bd818503a21de42a58d7514660e3447f81631a71072e201862d013e38a20dbc5530b7a50bc36c883f10160e3c2a980a5285e1b64422881b00ca0e1c2de821d044218f40db8351068a2b2c5648acf113e2abc4508ad303962b320c2c62d080608840c2897b07f1087641a85470dba20fc3ee87f312ce1b7441f87f30fba20d42a3821d068e155210ecb3d043a2d1a0c2c54708060614297455595462ab454e85c11541087659b85c1167506de0ed8aa6814b20d403285530c5a42cc05282b307264c3479b87210b7a087c2a39303070e064c1c8882d036e07440d788ff02c60d842aa40a580ca20d434380a50439259e1a88345158e2b2456985c11585087610e85bd078920b631690b31e6e07d45448c528d0f20d4032862d21663cdc39085470d0e274c85d83848d0f019441a862d20ee4b8c2a3930307264c342de821f0d1e154c41a80650a8e0e1c0c983cf03620e440858163032243cc77181b709b2199c2aacded1bee377c6cd803d1949154e2a989c28567075c1c282b305764d122a9c83511f601942a3863327621a1c2aa94d50ae23a242a94687814e4b3400c93e08aab20d403285590c6641dc85993b10a8e1df447d872117fe259c47f81d1205e349a22ac5bd0c290da6019911280cb16f4032953283970dfc41e90690d5a155491d863f2432072c416845506d24412283d2292a520042276c4ed0a0e43ca032c5bd00ca36a44c74065906a16f403281e7131e326c16b82490726450c6b040658b7a20d44d582d703ce0e4c1ab806527c218f483586871335019664d88af05ae150422986610d261a4495585ff0cb200cc5978267013a196c0328967081526ae2de898f843e079a4a6c62d223e2a22493cb3d09e22cda11dc65704763cec168837a906b3d8c51e8835124e1acc4d549278db220fc40585c50426167a41ac8351f9a1a0c7cb4835931e249c4a68f0f106928f64d4898e947718f400549279386249c52c47ed8fda0d4c9fd87ec938716f4a9949ab9356270a516c65527c128a6239890b84424b8c31e890a944b0d5c616498f931e0d4c4c7834913d6082c51286b31631263e4f5820b131e26ac3598a24931f263c35989eb0416289636c94db107d1e2e34e878a943b08bc5dc4a198cae454a505c6b1204527d636686fb1c8521e62d9887893d7079c7b149e98c523b84a92912093bf290454f8df51735274e31480d70566349a4e5ca0d06a62eba4cdcbb70d062e4a41ac8350d623f1436b883f25ee3e5a023c047072925068b584a312810d5654f8355133526de68180ba935f16a488c45b79a76431211fc5b7047d10162dc840493531aa464049918a6a169221ac2a70869214e0788852931b0b5c5ec45af8b5616ba0ccc1991bf125d66e192a88db71b6c0d849159e3a0a14a4044bb89762dda36dc1b50216450a342c699296115ce2b9938a8cbb4c4c77192a683cf1b540b8861502e2079c36d86d50d0a197430846db922a1b6a4b5c63d12c741ec381495192a23e2a4afc371259924ce2cf895e922b079c32b93e114b1167e1a989628aa7245434041e7926625ac2cf81e70aa625d40958687868a325c3418c7283cf25ac499859f0aa615e44ba8b23068a299463982130d7e139c0f3868692eb24cc2cf897386a60d144e9496b9266167c0b88c9c92d334244b4834518bd25a62268c9892cf23ec2b28d2492bb0d1462d49599b3637f41288dec85eb202c17a4951868a0d4c4e5459f9266154c0b88bbf170625642cf8bb70d062e4c6b090d102ee2e849648bad049211345e4459f92b224cc0b88bbf0b3e2e4c4a886be92b324cc4a6c9a906922d1a499c6db0aa6249e16b863507260d5c84b4921a7aa17622bcc6a90af11b6e0b895328da70b5c89245798c5e4c222a9c5531b05159e1a8834515a5154e2a9817114b2151435493032a65154e1bf883f124205c42a983510ace0dfc41f880b042617122a9c37f107e202c35685530af21b6c3698a3e8db70dfc36d883e8af3154c1bf883f0db615e22a9c37f107e202c54e8553143924860b890dd02e22cfa45ec44915d51dee1098aa88db70844a6d46d38db60c0c2e2457986fe20fc4ae8a2d0ace0d4451f895125ed159e4058a1d05ea) (ReplayFast.packedGroup 6 0x37c265880728d61f3c2878457081a103c25c44cb886a246448e84c50b4510d60648df3086a406c1f783e91d02405c07c80f5073e04fc8078f011f8e0f7c80f86750b2e128414d8b89203a24440df909b0eea132c02e8f7c971310d480d83ef1d0203e480783e9202e04fc80f829b085203241cf83df09423f1c2cb80f51e02020433a80df018a48dc7be805d03761c545ef9223081e2cfe7a7892b97124062488c43520360fbc740804b07d2405c1cf80c116223f1c2cb80c907be48342f8813f01f2168c488838d202a4b141ac4775884e020406f871528d61034207850f0973137480c443597a604fc5e980df019237cc80f842917aa4074906839f257624ac2ea84b90be212842628f7d00ba07243ba8e81086a403c07b8f011f8e02042ca8bdf1e9e126c02a94b71222560c80a8193054e2cfa5efc19f223a538a488c0c5018e03045888cc4886b017480e901f01be031406380c1057a19d45ef8f0100a22c447e38cc5071a4054962891108692f7e80f86750536407421480df010236fc9df47758852037c07c80f5201e3c047e3829b01021dd40364bd59c822f4e06f908d202e03e407a8061084a403c7808fc7010201b43988bcf203e0a6c5e94bcf81f2403c03084251f8e03d4780806d0e5e1ecc3c3873100962f3c5ea901917b30e641fb4bd581f2403c7e380f51e02020406f861b201a0a545e9c73d03762f460af8f7c979f10342079019178b0e8430d83c3201a17449978fe880db012c5be840d081e40641d0806d0782126c7a74b7d927205947a7406d96fa01b42e88fe886d70dac3974bc3857e07925d6c13f202d2e260c981971f52042c71e4b838f563a025bfc9ef25392df61e183e7081a24e47a748db8d824f8c92f87028c8718bc010803100662014ab9861f17c22b5ca9284dd26d103ae3e7876501d6165c0f282c711b5034621280ed08ae1f4c89f872701a1061e0c384810c850fe63178291240a028c1fc4b638b5a01641338ef3077611fa526ca4d06a625c25afc5471a792d4e06c857117892d065a08c9e968f496ca674b41868a2f0a59fc0e924452c862e883be939f273c69b4b1f8a4e543a58cc19b007e0404041806108660a6c3a0873d0ec21cc40bf80970a1e10342054b1589260f12555c08524c12a362878582946328c4546954b280e2aaa546ca8d2a962c5210bc6d5042d2bf6a798e5109ba352a57cc6a72821164e1f98592842f085c7b34aeb8dca1b0c3074ae78416079a563cac702852b961b2864c95af18bcab9952518fd2b4e5b18345188d2b3e30281aa800b0fac0024acd9c2638641258e148e1b2abc30480d5159a1c341a28acd955e182406a8f4c95971b641bf86af1a3d2b1e9668338958743245a44abf8436086401a4005800a01ca1ffc1fb07fd2ad67dc8964956714dc4694ab194b640f203cc0e900f129b65368a6306b62a42557d1f50d4e479c9814aad8c622a9e94b868094fb2dac1a28c4e94d708bc5e74a2b821246843ae498b8a5e29ac5aa820f15bd154e26d84d708f23b12152c30b0549141e57e8a7d171511de10f81e7078d07362a292fb28e611dc4c54133826619ec36890d10aa504ce2de8199039a54a49148507026632c230cc61914552a8e7508ea50a223952530ca61156a359a550c6550c212a7e263909a953b3a441ef4a9997be0d145964a95a4524cda549c0c7018a0dea544d0d108a24ae2218c74f0f6a12b421893c10fc92996719909494c32ad46b84a5da082296e6508f8709463e0a52bc0d714ad273e4e78c8c94af03141714a5194a2295a51ec66318fd0a9686382a527c528ce06d91b6875f0ebc2054a2f855a431a511c7192a36431a4e9c91707d621a24e8c6c70dc926ae991935f0e01243e487844908962c3a487c90f15e90a3696f9171051916162c28700934f1a9c1d983bb0b8e2c4465a499b93ce43ec50841ff843207fa316d0950c5925ee29c859c92d71a947754967a48605aa4acc5ad287a0f0401890d68d0f11e435385ad0d0d186630c861b204d1dc61db8170886f10dc3b849418b66392c86a493f8092057c74d493d87660eec58849278426413a47fc0a101f5227e16382c115511dee44f877b145d227e1088215149522762f494ee8ac31b1c35285610649141628290de86df0dbc1c8485ba4620f0a416c9a7168a0d4c4e847a9873a2aac1a38b44873b0d441ce455587a21aec85490bd0fc2152c40d85550e011de623186bb0d191c8610a904e8e3716e449f46878806345233bcbb51f122e42333cd191afe34d4690462da6ea2f4a2e0d2e3044201643218ec303a2005a2b4c62d25c6100c10e455f832a45d20c1c14d1c1a0dc43d48d2b03065184aa945558c7a157a2a9c1cd21263302297c5bd14450ff63148d2687f3099c08a4361811a0224146423f814604ca0ffc23f05de07fc2b4430f902e21544a041998332270c41a85bd061e029c6c8805706250c3e0228eea8613012c1e242b3878a41f4a34421d97aa187a0e5cecd1ddd06de0db84f125c22d4c49341b7a10e416c493419980ca0f1a08ac53b26ae0662052c547079e06c4093914280cb019405286271069029641a8065014a04542a3863b216641e4053882b0362042c159914304421bfc9714115814a20d4032854706121bb418783950b7a087c08a889d06ea0dcc2a981cb036e08743c7809f079e)))) (q (q (ReplayFast.packedGroup 6 0x49601b817f1e02014405c901b01ca3a047e3859701ee403c00a843501be37cc003900323461cb433986750fb2407c22b9235081a4dbc2f24007806e12847e380e51d0200540608df3007600f47a78fe9000e407c09f901706423df426884c91455001e0018007000200dc25080b9203605fc7808fc70b2e03dc8078015086a0a6c0798e350fa63df489f84cf07a6405a01bc0b920360394740817f1e023f1c2cb80f7201e016c00a843501be03140608df303c6405c2128151203e0a6c33a80f3024a468c3e78f7d000200ec01e8f9b100e252c7a78fe9202a06e408483231f5246843ae8525006d05460f19017084a05fc78080b9203603947408fc701ee403c00a843502a2400c03c800101d60ac480a40eb80b606f47cd80ea82a305fc78080b920363f1c2cb80f7201e005406f87290ed60ac40a890148563032437f833f132201ba0f1c0c92575077e211901882ff3f1c0728e81007202e480d8015086a165c80187250e521cb4398876b0fb21d5c7d4817f081a103c0ef417f886a037c0628939012e115c7a78423125503960729017002a03246f9839f153e0f7a072c0f51e0202047e380f9201e02e480d801501be0394206840f20320e84a9f8b1f0a1e3ea40cb81b903c61e640bf8f4f020e068a0f1c42500c2165c3b187610eb61f643a087650f7a0afc0f140e5884a3f1c07a8f010172406c00a843516021f4c3e8913f0f8e1cc449c8f4f01ca001c1e981b3894e068e0ab8f7c81cb03d47808fc712723d3c06f80c5012e068c0c981970a1e02f60c58fa881730ac47e380f9201e02f478080810172405c2128061002a037c064804b01ca10342079019074254fc58f83c10a1e3ea424d81b91e9e1e6458c8761203e1d0430d81b281cb0ac407c900f017a3c0405c9017086a0fd47f480e50e721f643d783f7979e407a1fac2b1017a3c0405c9017002a10d46f983f507ee17440d543f79f8e109421a80df1d86163c22b87d10e622df21fac04b097e130425b91a106561a8c2e5924507860f9c2a1940312850ac600a80b9202e02f47e381819e023a0401c8425086a037c26582730e661d7c3b487c90fa6060422b8757081a103c106cfa903bf550480c418181be163c891850f0346103c80c85271f52065c0dc81df068606020d1c0df018a24e404b820d167d02f605c9017086a037c07a80f71d02014405e807700e600ec7a7849b1642028483340bd802a02e480b8425086a037c391872d0fb2068c22c845d081a02f2139c4a1098209761908f7c817b163c3da878700a23f1c07b900f01ea10940308435004e064480a825d017a406439585d102e21824a1840bd87e602f212ec435178a1bfc80c8ec3094253e20d1c7b5002a02e407a8fc701ee403c7409017084a018421a8df30ce619d480f8191202a48d42ea85e5235e124c97f901883230d5c1c48f9b071a243205cc015019237cc25e82b12645005600a901d016316547e34015a03a02e480b80b11e023f1c1fb808100c2109c21a80df037e064400a91410e7a1f3c265914508ae3a04206840f01f24064807804b178906461fb8427086a068c74080f9201e0a5480682730fa61f4489f87c70c3640641cc840f29f209741fa84ad1f52143c0c88f7c84e710d406f8457081e186c80c41a387ee109c21a80df0072132c39987d308ae103c80c861b201a09cc0d1809487ef109c21a80df203e0fdc80780f91d0212e480c840f0ce2115a25cd01f07ee403c07c8e811f8e018421a84b90c8a2134338c4cb0fa519161fb900f1f8e06fc07c8e81084e10d406f80c90c8a132c3e987f908ae1574206850f279d132e21a87270f5512e67408fc7010210d400a87230f550fde0408061086a0a6c33a88531f8d02c605c901700c2407421a80f7201e3f1c1fb9019010e02c480f829b0cea214a058d01d2032021c7e381bf01ee403c07a8e8100c210d4058900d052a3a2c42985d50ce619c492081aa8163014480c8fc701ee403c07a80b1230a01de74085dd00ee3fa2058c1bf00c2109c21a80df0e461ca439680b10ed61f645e1845c87ef3f1c0df80f7201e0184213843501be0fdc39687270fb2278407984b887ef3f1c0df80f7201e0184213843501be0fdc079901f0c3640344f08775227e132a3bacfc701ea3a0421a8745800e400a265c43501ee403c079901f084e037c22b840d0c2e11743398fc7037e03d474080c9018a37cc1e98829094212b42ea8f7d0c3619c480686ef0f6e1fec2ae850f2876102c35180310d9a05521fbcfc701ea3a0421a80df0eea132a05cd01d0e8a0fdc80c80b91e021dd607b8774817340743a283f7203202e474080f90eeb403c14d82950973407c30d900c81730fdc80c80b9084e10d406f80c90eea1c8c39687f70fb2115c20684b88eeb10d43d543f7884e10d43ba87d30e4e0fdc80780f701f22e0c7804775886a037c22b840f1e0203dc80783f785360fda3a2d01d086a002478080f501ee403c3a280f307ed1d167408fc7086a037c265c05b0fa61f3c3938015000201ca004d01d084e10d406f80c9010200247be805d0392201c3a287cf0ffe115c206840f203212e626e850f0ab6128495d400980123f1a1fbc13f203d0026040901d084e12e425084cb0f66005400490932032103c1fb44cb886a037c3e78457081e424c80c44b9a03a06fc0408427086a) (q (ReplayFast.packedGroup 6 0x17049174095a02e109407485d11fd2552439187250f661cc45ec901925fe07ac78087b11f5101e60b28e81001e001c7e380e902b63df428684e100da405c0308055023a37cca6b83bf072e0e8480c80870856423419084ad096212ac3048c5509221f6c3f88b210dbe3fa4940803d2a920b9c39187250d1a1ecc0f7870f020e14541fd400780da405c250800702ca3a040ad825d1f8d001e250806d202e406c03c8e81000e10347e3842507da2c043e9913f0e4e1d141e9400780da405c1f6800f0002535c1d09019000e53e478087bb2572069c3b58fc703263ea40dc91a680f30154000907e80132b4c1f6800880db01540078df3236601b4ac1810d00f216ac7f794b70d8633e48144079873e430a03bc1091efa0704087810d073e37cc2e3909b2132213ca5b8421087a0f8c80c901d0942130c288873f20361d642c887ff0ab501b6007805523660e7c1e086371be641d200ad29502e5003e24d901b002a003c0978eca8033128425283df087a4072007c49b001e406a00ac00107de36ac740400f8b2e3f1a004d07f1d01001e1f691d50f55000e073954d012d00060078f0101ea3a0402d80f7201e000480e8fc7037e16540018427000e10d406f80c5002a4034004827f0bba01e439187290e5a1dac3ec933d03ca21347d482bf125d005602d81bf0b2a109c04282950f6e2784429876b0e4e079416380788013001c0638008801f000480e8fc7037e1654213843501be003c22b87d50ed6078400a8f4f1f8e000c0628193032e02f200ac001203a3f1c2ca8427086a037c01f819f001e51c404b400f80060324206840f279e4062004c20504d1000e287800300123ea40078f01032e3f1a007c001000e143c00488991f52000c0c98fc7032a3d3c08688948013000c0c98007018a3352001cfc700024074213800701be16540df8003202a00547be800f0002407406484a1095a4aec80b4003800240740df859500063c0406f81e1000240740df85950102109c21a80df0eca1db43fb87d90aba115c378840f203e406430d829f0012201c03090168007000480e8427000e10d406f80f501ee3a048078fc700b616540018015202a0e2457d81910ec900560df884b0942003e2ad87ff0eda0782001c001203a3f1c2ca80f7201e10d406f80c91efa0c5c3b2876d08621f6480b80f3241a17b480f4001800e00047e38037086a037c0078e8101f203d4025900f1e02020400a901b1c82405c030842500ee01b40b28f4f007e000c04a872f0322201c80a829b0032407a036cfc7001e3a0402580f51e02005480d807701f2403c0008007086a037c06280c7016a212c43b8f7d1f52473c03640b5a01e3f1c80a838d237901de0c98197033e3ea47a7849b1fc100560078e8101ea3c040038fc7018a00540c9819719aa3ea200ac00f1d0203d4780800700023f1c01b91a70eda1f6403b8015073e0e8480b9019081e2c0203bcfc7000e000401b8597001e3a0407a8f0101f2403c0018766806f06f40dd901510963df200ac0f51e02001c34d86a1018237cc020803f1fd23d3c0868062801f01ac00781731f8e003c7be81bb00d6016c00380df1c82405c212818101ee014480780370e4e27848068205002a021c04190191f52045c0084015800e01ac7e38e41202e060407b900f00b6003c7be81bb084a037c02880370e4e2784806820500021a840628015202a008c80f81c3022e4a7c05a403780d6001c03b81fb266900560358fc71c82405c0c080f7201e10940078f7d0376016c000843507123e6c391876500ee41942e8858f03563b0a007c06b00b63f1c0008007086a037c062884b0226055480a82ef001e3d3c0ba803b1c8201cc80b8723084a060407b8011201e40640438f9a801f001c00080c502260554177884b202a3f1c21a80c100aa056c9de8b11203640640438423001e064cac183b50592423a007c1bd1dce469c0758769201e132c07b8f008007001c34d86a1018e37cc135826f000500060008429084a2eb480f4003aa864032000c4a10002406c25e84c11efa000c74080371f8d000e80b843501be03e48078fc70376003c14d83f68003000400184e1000e1a6c3508435018203e4025900f1f8e165c00a84db073e2c4496090fd0baa1bbc37f8651203d00567e380f51e0203e4807804b0942001c34d86a1086a03046f98113099e405c0ab8f4f033e00fc46e9019074232c4031820505720a24576931312f9000e00084a1000e10d40628e811f8e165c0018f7d0636044c2678ef5202e0154757876b0fde13dc242801503723ea49e6933c802b48748d340039f8e165c06f81bb0e8e3f1c0dd84a1000e10d406f8db310621cfc17c80031f523a341c3801480033f1c80a84a1086a037c0de80b91d0203e4807838d0532000480d84bd0982405c0078f7c800302e474080f9201e0e2414c81bd00023c0421a8597010224245b440b9837a00047808081094210d406f805b007200dc80d8597002a400c39187290e9e201c3b5835d0eae3a5c0a08fa903264a747be4001886a037c07a80f71d02403c7e38389037a00dc80d8ee5002a00040754037897a09cc80b40158b2e22ca003c43501be005405c901b01ca3a040bf8f0101ee403c7e38597006e05440038125200640543948389037a54ba0a8cdf308521094211901f202e406426384cd2765) (ReplayFast.packedGroup 6 0xe841e08d930e55000e0d280028027001c7a7819f0005003e5758614800b14f41df4003800e3d3c00180ff1efa04047d4809116fd000e00180071e9e00fc002901b0026003c0588e8100f21eac41b840d0e4a09ac3a48123090a00642e891ec803309ac0488001004651fc538400f87d2003c80b4013800a001c7a7803f20364064207801301623a02009c3ef00f1001600180e7000e3d3c01f80571d02001480c840f269a01e4399908d0e4e1d2c3a9839f1c8201c40918121203a04fc242804d003224ec1f183df0a1a3fa401193e30c0a084ca0d8a6112f60efa002c0571d02039c0038f4f007e02440099093202e423400280b9106d015e07380071e9e012c7e3815f1efa015c80b8425016a40641d080d1002602f2068c1bb007e08b4887840d0e9902f6047800301ce163c2ca901d087207ac7d480bd0892113401340bd80ba001c7a7803f0002025c435817d052633f480a40b5884a039c01f840f07320dac04b40579f8e057c7be81bb000e3d3c72080b5203a424c2ca9019081e08b2001c057203619cc0038f4f007e00040689019081e108c00183ef01790346072839f00ae406c33980071e9e00fc00780d1203a164421380032346103474084dd00961112068c0e500ae001c068816e81cb015c80d8673000e3d3c01f901707d21094001840f20320e847e38425000e3d3c01f83e90006103c80c840d01ce165c3de87d50ed607843ab81bf1f522c7c80e40b581ce001c7a7803f097a131480e8f7d009a03fc3a887310e92025c091840d090a012c915405780ae02c6000929480af19cc07380071e9e00fc74080570f5601e4391872d081a103c3ad87d92032004c8499017084a11742c780b1203a07aca9f8fa90a1e1e647e340b1909a3f1a02bce810ce6039c6f9908d001e0e7c72090190f1240749a6840f0e661ce43a987d908b6163c026947b0be2179c303839f0a1a124c3f586a2809b001c7a784a1098a26c47be40239d023fa480785dd10f5004e1d084a1000e3d3c009800f2ad6131480e8f7d039230ac3a8909f0e621ca43d58e8100963f1c27e888b1271004e0118e8109fa004a011c04d202e128402b8f7d098240747e380071e9e067c2ca802280af0c847e34013a5fe3c0402683a1202e109425080071e9e012c1e0840d0026406c7e3893922ce2c02009c0071e9e057c7e38f7d127206ec009872e809b0e842509017000e3d3c1f4908d2036012c3a184fd07823c047e3815f081a24e47be87330ea6538a007c001001e039405e400f800240740269295001d01361d09093009a137428785210942001c7a7842700ae3df4058839a80af001c26280b525d2012c1e0404da1261284000840d082e3c040268f7d252a02d2026c0071e9e072461587510e620132007ce8101ca424c25080071e9e00ec7d48057081a105c05a8f0101ce3df40cd800f012d015e1e483a121261374956889907820efc02b860502e2180c33340e5aad60fbc80d40d1899e424a05cc7250e9249e204ac0ef23b901de7be80ff0fc900e625184ad17a2406a00cc001252a0e7c8499019002a3a04076858f000237cc01c90890fa21cc403b80191e0101de0038f4f009b24e47e34039873e424ca09901f07be036406d80011be619cc33a900f003200e42db83be807314fc08c877280330e7c028933b20de0f0200ac40d081e0f040288f00800f01340038077002a405c00c80392032479c2d14019802a405c02683e92035005603b849d002a0064ac14039802a000403b8bf91e02001c29a804d2036163c215839900723a040ab8f7d094e3f1c1e981bb01c602e43dd88a7032e427c3b58fa91bae247c0c5835d039e405201cc42b002a000403b8bf91e021eac39687d9007101de02685a5000d00e6003858f01da025401c845680330e7c026901b000203f4084810b1efa3ea40e080771e02006409e87590fb202f404ac01500020904026901b000e163c07683ef01c101de1cf81091efa042c7d481c101fa013480d80070b1e006409e87530ed20252026c015000e37cc068804d00aa126c1cf95832366535c086853f0c6e1dcc6e885ab1fdd013624d8015009a03441cf9583078a042c03b8fa881a3001c0b28e810b1e405c846842501da126c072840d01a2115c2ea87d30e4e1eacaa48f011fd2107429f85d1244e1842072c0ed002a001c2c780012572535c78083a10f564064396840f26f900560008015017b4a547404015802a3c047e381a71f5206e4003858f032603c40f087690e4e00046f980bd2a923fa4143948081c3103420b81df08ad02f603580bd000d005600381930b1e00547408fc7017a008e07087ab00461ca480e876b1aed02f62a085a52716390484640b59d020fbc84684c5203500567e38007016a00040b2901b0326163c2d18015202e0fa421281a3017306ec18b84a700261d9200ad237002902d60718fc6812b1d5c7e340798f560384937406d8bd619da01cc40f1e01004e3da874f07a6004c09e402381e200e43d587250e521cc43b58097269a1d5c206820c801f4abc39f40098002008c14c901f13aa4052003c00100aa01b480b800700f2406c007901d09460022007c079001e001c80d8cf900da405c1f48ad303662744612407980f2103400780071f8e056c7be81651d0214340369017211a0c84256901d012a41f40d583a3074a))) (q (ReplayFast.packedGroup 6 0x16a44aa857510160c3a049d4651d31015630480d4804740b47ff40118d4e209c05c85ad0046015401080110cb2102c05a8d5a80ab02c400886030b5a19641f280230c1205c400f8631029e2d04025911b01aa02f4340805100aa02d469d80fb012607d40e7839311dd02d601180110c62086c482409399e202d44344023804600fe2e881708047024c008907f22361a9c05880231b425012011c093002241fc298911b0c12035485395830c062d04556863d018a1a9c01180b10b46168475e84e102d214d443889ff140e286c01f88910965024e07280e10c12004430185ad0c62446c06a80af01ce1c34312937f230605c45398cf715e22dbc4f68093041e2b3477b824f1df1039e07286090022446c06a80af0c621a0407086030b5a196469d8999214e560c07380fb0b4207d429a81cf01a205c4a1e8a7313da053c67840e781f62752072c0e1002218243188681223618f407292cd06ae34b4835917881cb02e400886310d0218f488d80b115a618243018d2d159620f48349179282a32aca498c4881c318240088603016216b432c83e50c62234c2a085350a7a446c2e88171287a2d040a7895905222fe40708393224a43f2070c0e10d9e25c45418a87152229b40bc8a6281c30f4440040d1a1ee460c4a940bd92e200fc367401180220b5c33e80bd29e6007c96540bda8f20e8431886a726120f02008d4790c6200441d0928b0781004605894792126007ca3c85ad0c625194353867d1516114c0088da116a64f3a008c609003a007ca3c86310d4e3894008804b00aa05c45458da1279e063c06c828d0e1a274c8e940b18c624a2c2d686310ba202e43be8bf102e2180c6738a190c12035469d943d0c3231b44dc856f0ad654fc56a80dd1ca20a4402883c10746218c1c28ac70a320ce40588e9c81731a9c6d040b596822a0c1e88a7281630c2c33e800127ce2932056cab7146a287c10a8a5481574fc45478b17041e2efa054c76f011f0c0c0ee898a80f3075c1c24077965608bc525405b80ee18ac353808f00b6276403c86dd107e1f74461408fa902217203cc0790a76217203ccdad00ef01dc5ce805b171e139c4a3883f0fba42ac5b64077977601dc5d98f6d00ca011e198804680ef016c5c784f10d7e2eea039c62b2511016e2988bb3290e189c42e4057830e28a41dc8dee809b08bc000403f940e0f444f640398056023400d808f044a18bc3124037a9da3a9a00cc3370001005e317904c802b34049f04013899254aa004c53f0a8227aa003c395214a0e42001cf6f240d00067e380071e9e000400481bf002603c42ca8f010032103495c819303c21da43a98003202e005c03b400380263c040008019081a4ae402880ad000640641cf80151b260f0a00cc0131e02006402d8fe6803300242ca80f10006406421681bf010e001c7a780190342488a00cc0371efa00e400b813f203e0a6c026900e802f405c00c908d07d2005a00cc00320320e64393913f01e2001c7a7957f0032410c740403980263c0402880890012165407881bf0a96000c80c80071e9e00043b487d303c207948448193032a0afc0548bf91f52403c13d8281022248046fc93db0a5500de14980090b2a03c40df8001006e403c01f8673009a407c01c87530ed244540f24039800e3d3c07f8039001101360098f0100a237cc150900d05f64d9201fc0071e9e03fc004859501e2000c80c842d037e116c3e987d70faa1d4c3fe876b29c604ec3f281e509420be480b838706ba4aeca3d9015087e10042ea901f0dde192a01bc0071e9e03fc004859501e2000c80c842d037e021c2b1901f006e116c3e987530073538c3f284a11d82405a01bc0071e9e03fc004859501e206fc15f81e5027e1da480b87530fc9006601c8008802f057c80d4009800640642118037203e006480a8009203a001c00080f1007e013414f8057002d00fe004901d000e018401f405783aa05ba026d01d006e407c2208019202a06f4004901b0006406404380071e9e0004403876500263c04044804d032a3ea40e880dd055e403c1c491f2809b06f40019019010e46c201bc03700263c0201bc009203a013400c9015054e002480d901d000e00dc80b8061037a000c80c8087000203c42cb8f4324461f640c980e125710066004901b203a001c7a78001002603c42cb8f010112275480f80191d0200ec1f7900323461c8c396867500a21e1c3ec900f01c202b49b282e504d640347f481ed04bd00660098018809b406c00383e9007f405c01bd23702dd002680e8e410012004c84680199c9e3c02004c0071e9e40740588e81007603a4039872d0fb21c8c3ad874f0e4e000c80c8e41202e10ac030808700263c0402880191efa03fc0dd813b100e00240e881d71f5240541b191fa803340740098f0100a2022401f8ad31c82405c001901908560e640038f4f01623a0401d80e900e61c8c3da83d50d761cb43ec872700c2138404380011be6075400481b9006e06f47d4901502224c9c4ea8323203e46842eb803503d21c2c081810523c611ba004c0890006406421583990f6a0f5403080870002201c149800901ba403c220901f15561904806801908b100fe7209017000640640038f4f09421304a7c8f7d2142538a011c8c508a647c200cc40d26c9000e0038f4f0032000c780401980a2000420b80ab26f2) (q (ReplayFast.packedGroup 6 0x2dda0e4ce7f029a13f409d41c38ef62c4a080c101038507162bb88412935070e3c6885f279e53a20e0caf91ec5000e0bc86cb1b96000c3358580837f012c75941b9aa4a374c14541b39a02431a0cdc337033501de03b8bc0835f0d9422341a588e2136c4dd84d883470d1463d413785d21af43d088150e220c142f18461026e0d020d0c291009207e2014c0292a51066e40f86e480fb0d2c03e419586aa0d444c141939f9a13ac4194191868a0d2c619418d9a02037438182ad0d01062e1288ffa830f0abc5174181845e30120bfc2c705822c3a0bec6e30bb900a601780291d7e56120bcc0c9019e19a400141738abe545a0abc4e50aa905462ab916b10aa053e40589548287151c0d783cf1c9e4b5c6868503264d02560de809482831acc87f413d87462c5209dc5b30e35044634b8110824b3cdc1fe412380b62f1a009c1d500250036332800c824316c44e2411b85760b4208cc62f144d00962738024822f058c47c41118d220ca2087c5a9221904366fd8c4c82170b5c3ca87a51c9e3ff2083ce4d15a5040e6be8c2281fb17445fc879481e702ec05ec345009902ee03a8bb525da00645d980bd0176019408340bd80ea2ed45d886af01764bb40328baf1f9a01d45da8019176626dc469854519ba085c8749446817726dc97680190da62eca03ad2ed1c9a00645d98607176229145b38609175e040c5cb4019a5da26dc3178019176216cc03a86a50d8602ec1d6866312f2442cab08643017a543a05dcbb701e62c9435c8019176201d436186a50b6602ec42c89b70c5e01341b286f50c7a36dc30f864315ae54949b483dd1f9a397c9f5840a81e74bb44db8019176201d435280bb0fc218bc86f84e1021a3f32070c5d50c1d006691980bb10b24bb40708bb500320ccc1d68bb70c7e4c6c9b0401981c22ed452292ed164a42dc00c40e1817621149ee40bba5da1e0c0858bb501762c940328baf00ea2ec402680e104b6082c522822f27ba094c41e82bd0f4238fc32640e1821602ec9768bb500ca03845d74075976a02ec592939f107a41a49768065175e1a9c4db8075176e1b24331910b15fa038657c8fcc80eb01349768065175e26dc5928f3d108618f42a58b2f1f9a2be403a825b15fa086c08a40bb976a19cc97689b7009a03845d89563176e03cc5d780fd069202ec4cf40e1a5da1754070410b817a042c5bc410da5124faca2340e18d5e0382085c44b16cd0426331957104ca236a083c603175d04161a1804c820716a42df8809102a02d43368fab11462c9200cc22f0031040632b88d308263942079c04d1f462d7ca4240e18db220f48348bb3176203cc5db90110c7e0382079ce0d0c7a0dc402686af1796257c3298bb2817702ec1bf883d20d220fc3ee86d5118e16cc0798ba3020208fc0818b97282a18f44028b2f14f1040e3548471076221e207ecbb5275a2edc1bf883f0fe626dc07e804d0692267c86880f302062e8a07ecbb501fa2ec4573907081fb2ed45cb86b10db220f483490231f56558c4db804d176e03f45d18abd08d6563c37b41038fba2ed4080cfab0b362d9a079cbb506fe20fc07e80f31f5503f6317892281e73d9c97b40eb8d961aa426f80e99ad6233a073c6dd22620d9a070c3570c9e4eda026c04d01c2324c0818b3c81c3297c07e8c9501ce3f5462580e919221abc36b883f0fba3eac07090ab18ed038607e80e91922038407e8c9501ce3f540748c910d5e1b5c41f87dd009a2cf41a989c901aa1f044e040e98c060132073cfcd0a8a013462589b711a62d7c0ec40e182022cf2018c53721a211c435380310b5e04a40a380e10d364364a8240e18062046c351851d031a135c06c90a2809b323c59e804d004232540798fcd01c20474415931c81c30d2c61b93ad192e0dfc41f80e90401008602680e101ce1a9401083372105039e64780eb0d8e039a05ece5f1f99013652f8b3d020a02f464a8c4b191e3174225804d1925041605e8c95167a1b1c1a580e7186d02f664780f3020a2cf49d680bc820b323c59e8c9706fe20fc40580e90b89040e1a88ac918960d4c4e48b5f0389040605e81030202324a081cc9517ae08bc4db93dd05ae20f45128392820332542ea867310cd03f6070881f01cd03ce59e8065017903ae59e8a5f03323254026c04d0c0e3242074c21314bd039e010930081cb150c69e40e1967a02f61a58c36809b2f5c35e822f2966084c8388c95017a1e8c40b83010bc20d5ca2f804c817b084c594404d86ae0d644db8337028500867268c770d4a13842848c4b0dbe013405e8c910fc21aec1e88a5f0042170c6478609192616b4a5b95831cbe071205ec4e11f56118c245811d0041013659e8c4b1f56039452f402194be0cdc72680bd01c231dc2848c4b1f562cf40728c9100422f5c38c804c8043393463b80bd1896297c2848fab167a039464883d10d761384010854b217900860708371192e0db47268c77017a312c52f83370a123eac59e80e519220f4435280e7224a0084825855719064fac9ec82850cfe508a010c3e507c608f40648021075241fc4b340e798ee312c64883d11392047ca3d8f5c81c3393463b80bd1896297c2848fab167a03949d580e081cb18144938c8e81c3297c5eb8337192208bc0008dd3071902f619b8a5f21be16645eb8c91045e000405ccdd3056d02d66bc90aa8163) (ReplayFast.packedGroup 6 0x34c12141b9a85a521a0d9c96f037106369c08f2082af14240cd40838106055c1e340838dde020c0c68375218e19f41c9418d8dde020c0ab81b3031a036c32f9429227a19fc10341b3866e1bbc04180c9018231420c6c78f13fa06ca0abc6ef01061b040c681570cae07dc0eb93e2839f073c0e88fe4831b16f445741578dde020c0e9896b0c6a07d436085bd0d4a181c05080c90f1a44d4a149459087a309c932894d1ce209ec34f8821053a4a544e98a0313f6055c50440a1814218d436080c70319028656a80dd11fe02840f980490625074e37780831d761bbc041861d03ea4ad4976844916ed068672781a081d71e34aaf80eb03a5020e041834b2632020e0fe824f04a630d404181f522ee1b04227821528ee09043908b0684a72c24127c1fd03ea093c5d48d4319b6030c1098e4d209e3562127c24f14ce45dc36081f5089e51dc542424f83ea07f48bb82152672084c827824113ae333c4b5930b1972112466b4241a2ee1b040fa844f28ee39346a94215a2ee1b040fa8b51089e51dc05d41fd8b7a45dc36081fd0482398c10a8475229108560fe834b03ea45dc3608e6319ae113c10a424183fa45dc3608e6315b507f610a91770d82398c9fb91770d82398c5a885bd048202ec23a81fc8483113c0fa42158a122ea40cd92a28357089411d81ab16ca180c68986af042a0b5c72e93dd107a1e844af8bf705d208bc71f8300847f0804455423b975208ae1a28c88844b4ad4959421596ca08061a8897683fb0d3c4ce41f596ca0d1462441ed879239420efc2310815076e78382b904e23fca00dc375244218bc16a801b1a16447c6db86230d2e3cfa0a0c34509c504ce36087a8810f14e48fb40858d8220b2041d339170d02069bf830d048901fe03f834b03fa01fe099807f01061acc454834511ad01fe099807f06fe020404288d4810304cc03f808103b50216099807f06fe0802040d5630101020e03f86d9026502069ee88cc80ff076c41f807f042a089404181f50266019414186290f9a4e9c9f586930d2202040428345120e242c47840858266235448588b88103021c0408410810720fc04286a9107e1fcc04180870c524a240a08283251607b447b89070a2e01320a0c13300ca0502042c7f30106021c042822b068a077a115c7f311e60d14042422582661b5448083450245085610a883e83db20fc1a280bb0f261fcc041808711aa145c0f688c0842b08541128345047508964508351115908569d386390fe6020c043928919ba02141a288f303bf4b1c47b40858106021c0ef407f907e1fcc0ed81330106021c03f8065010a09ac45281f5274e08549448cdd068a077a0a0c87d06a62322042c22506a204cc032883f119222a444185ad0f261fcc3c881330106021c0a080850c7a082c30f81710ee2100c0efc8bb258e230203fc07f06a20d1c456407f83b608949d3883f03be18bc03f9289068a0bd4479407f907e077c3f9807f0106021c09588bb258e230411f8b230d2615941158d1d224908fe45d8133017613c497b422591420d1444d41df83ea089445681df04770d1c44d41df83be4eb446a41df907e20f483487f3026601fc041808703be02ec226851711722d8c46041df915a1a9c59181de844b20fc0fa83450f22222411288a1041e0212112c62b068a08541a98872842b1a9c5af948111e20836226804c84030d1448340858102021413b4133826638dc45881fd868622b20fac8fd068a23220edc8e9068a22c2099c13303b607be285819a826704cc0f781db03ea23041a288f683eb066c2848e4d03ea0d140fe41f583ea1fd43ef88bf116a22ec23593fc83fb07d43fa87df11e623b423293fc83eb020c04392c720c224c20f7c94f00eb02f403a41eda7d6077e1a4886e826704cc0edc8d1068a240a099c6a502661e4c9f59396826738b435293eb2731039e41a81830d52151491080e7106a060c0cc81df15da076c5868133121d077e0ef85bd1179077e0328199069a20d409581838306066403286d51486077c35f8ca9196d077e03286d514861afc7d541d9906a019409583c683070d2c0c180ba822b14ec1fc86610229060e0c1834503b21a0c0328c3083b30d2c0c1c0650d0641ca0bccb4b06862cd2073c7ad01ce079c13585bd043d039e1a880e704d626dc1a385430d524c0c5a1844f1665039e13589b706ce13c407341138662060a084c1d9044503ae1ec83e08137092416b8eac806304ac7b186a90c5e1bb400d800305aa00c404d81f480631aa401c80e902f218bc49189a9081625e401880eb1aae499430540eb82121aa431786ed003626a449181d902f200e4205803512f203ac72881ee81d713e423886a912922bfc08980ea82131aa431786ed003605e4aaf8e208037006c0ef4031935218bc49181d90d52488401c84fb0336042411d8f390c1e0ef401881ec83f735ec1178c2083eb13f42388dc10dd640220f7c4fd005107b6354803505e63844a2541eba31e0a420ecc03303b1077e0158d3b03bd076631785bb03b10796317822303fa076613381d883c70b5c30a41e180aa3d8a0efc6eb04463faa0e4c19b1ec500e631789230f36072401c869f077218bc26e813f0c3d0766310843b0c4900e60e482ef05e218bc01c8feb006a0e7c3cd403983921a7c0ec8d3b007107660e482ef05e2147c11141d592ba))))) (q (q (q (ReplayFast.packedGroup 6 0x86c03c85ad002e342c04e88e484bf354499e9290802f19a42028c63002d08c61c9823101a20b54167821b0e0a005431c85810ba23faa118c0d1002a021c03c911710cd086e00a80d1010e1b2c9d681e18c721b5412f40d1802a034457c8a5883a30ffc74940d184360054353807902e2034431585ad21d638ac11884dd212a1a8c6ab950f07fe255c38440d183c207c403c821b002a1a9c0b880d114ca1c240e840d1802a33d40b88079077a03420f0c079002a07840b8427d93de05aa10dc0150d92065443341e18efe074687b8d56802b086c9d68065002a0dd40f08aa5163a3bac0e8868f0e09078600a83752abe078403c898f259a445c3074015a75a019400a8aa4846f42d404f838e831b000c88f894d0b09005600a821b0daa06341c992cd1a3a41ec03dd4190e0900560f093ad00ca086c0c6807b019208dc053801504ef25a405d805b089a2dea11bc21b00f21b6c2a38237035a079c1b4805303c908de10d80790db6151c8a181f99936079a03dc21b1a3a342c04e80fb04360e5403c80a502c601ec0f381f90369078610d807911f607842b9938b0ae23474653839283c3086c47d8079131e08dc0f083731e3a4e2c04f8eda83c31b5410d898f046e07842a088fb0726396c4b142378a8223ec1ba83931cb630620f0c1e111f64e2c2b886ff01ba027c32e421ba75a07120f0c2af04f9045638185fb1a1501e69d6807900ca04544a841c580ca254208ac1150afa15ec03c93ad00ca0714552818d1a39071608a8079275a019429d857b07260e544248d0b154a322c04e816301f504560e2821b018a377403c81c503c2086c4c780c51e2218bc68e809d03d6045210dc1e11e22342c6e587070d3214b488f41e1880e1a1425441c5a1c601944a8807983c2534436a80790a1a01e4353842f183e37841ba81c5043614e457c85a70b56221a10dc21b02e1071636594e71f5a071466a85f71db9086e36586a70462185c30d862b0cc63b7474a83ff293501e63538079085e307c34485771082086c0b8861707fe3b7210dcaf9112d01e603c821b0daa08dc12fd0b70c261b2451e407980f2065211bcd3b0daa3ae40128612843718dc2e7817083c31dc40f085371a7a29620f0c6a70ba64faa08dc169127d015602a811b12fe09e488d411b810e0782081d2e10175040611b8a3880ab01545af811a80ab18243018087002205c408180550436434c06a8cdd287a29dc67c850d0d9a0ddc4d58243020234e416c918b279232cc3538e9f0b8e429c1838d30820318e4636405582020152081c609010e0ce431c86031f6e05c43048603002200040818a7700022d041178bfd0892302a02ac055043727ac3048087238d046e7b1808785ae449404340fd9c7638c43788e38810f1a9c9818da900aa182407e90fd158d01e666e86a7259a046c0438da910ea01e43d28925131a086c10c85c9018a11fc92083850812280203cc92506624b349f08cdd0492004419b82770f2a01e4727847909024e4412f4277a7c221d410d821908fe01e66d492cd22b6046c03c861b0a65068e0d18b9a81431e3405042379f422c6a0fec1bd053202543b581fc836f18c49448a58832b195c0db8aad050618c40ca928929d20e844bf86a7077a0edca888aaf216200bc102939126c608dc87388990dfa29ea11bc38b0dda12740b541b7832a0edc5599036832b53a431886a722362a2c447943c804b06dc57c8195004a011c4238345046e310c62b87bf18b108de0128047107e0d140db81950fba09dc301823684ef011c41f87dd068a09dc1a886a7050e42ac14083aa850f1a9c56282818c721134a40804c84ef112c622423798de31f48558026836f065402388471f3a46243df8832832b17443b8419186620f1a012c025032905d66d88a58804b009429880bb285a0edc012c191036e0094089d2970729009608986d50a1a180c0db8175023a016c05d8237089e00945b041b7866206460c8860302260f1c5af805b0176113c3ce4191822602ec0c881958c06016a0c8c191089a17f45b94191889a2dd2089c1130322360c11a819102e2065435385cf1d8d0656023883d20d220fc3f981b704ee36c40ca41b79b621fb20c8c047107e1f740898191036e20f483487f305022e145ca8fc522dd0a0613b8b8721562d9213bc557282a164c82f41b797422e4c8558b70832314d469e411385d6534435386d11236209c33186a71ca21cd418c83ae808f064436c86b1008e044c3578b9b2ac62ce20c8c113008e1b6435881b72ac606420dbc0470db21abc35881a282271b741bf80471a0a011c1bf86d90d622e841a88b050dba15e424c4047808e044c27c803906fe43447364113808e00e44db86dd09ea011c01c83aa808f1b740898047036d044e13b856d022509de02386d90d5e072a139c4f51f5509c610d83bb02e1044e1388047808e1b74270837f0daa044c475427186fe3102137c5ab0d921a9c94b826f0cc61c0c3808e0d071609c424e849502d648dcab3427184d2429c77a816a84df1bac209897884d31a9c188425fab0652aa12ec6950dda1a6c4bc86632ac62b5c885908108264f3a03fc07f1b99096e03f873684a701fc196424f80fe1c52120c07f0e25085603f9004840f01fc38741fd80fe1d02037c4410dfe01ba0f9cc610099075e17a8c4483a71844008861281a7) (ReplayFast.packedGroup 6 0x1a4c585949d287e1a9c34786a9011e1dbc705812d02ce46cc26d4057802a1a9c10f86a91bb636546f283eb011e38043b783bf073e0aca013c0650d4e2a9200cc6a70d4a184200bc1651c9e21c200ac017002a07bc7aa4017802a01d400b80150c0e462400c80570029006600b809d0029005e013801700322dac577801916d60d2c657912505ae183a013c085003229f200bc017002a1a9403c8607004e02c41a9806327d6489c4f38539089a278a031c0b1002a01e47aa83370c0a04340368e5d02ae0d4c1a882131c9a1b0c35287770b063ffc9c08c9b06d22994241806304463a9402788371e2902c600a8079013b3d543038e4d15a6055c0cd84e101762d84a57809d16ca02c42a3819d132902c600b92270029027600a80170d4a4fac7a640858c0a005203cc01924c600645fd806d00f2006426980191a2e347c00a86a5002e4fac6898cff033613848b08357168d01e60ab801480db006453e8acf0029006600c806d22f1006603c8015003202148c48e5f037102168c48015003201e402bce5f068a318200cc079004e006404280571cb9021600c83ab002a1a941a58cad16461e7200cc079010a027401380bd0031027600a83ab021a362c8c44085802a066c00b922700f2009c042928b09fe14d45698151016233ea042c015004e005c3528019010a34449f58e6a810b009c00a8151020d01e61d58017002a1a9430480791eaa0b5c64d836923124fac77581e5009e01f602990c080f339741d585d51eaa005430480170336489c16b87a503424dfc0be406d9eaa00541d680151cba1754511833714d6000202bcb49158620ba011c0232001005e31783aa802b3d548c480150a820eac1358d2d1a7a043403280170c2900567aa83ab00ae462400a802700da04345af94af068a01342268c4280db015c8c48d2d00ca011c03694bb042d01b641f805700da0d140eb406d9a5a015c03686ad25ba2d8200acd2d010e04340328047107e00541a280bb0d062d8202bc3ab231243445698d2d00da01f445b80bb22ba01e41ab833b25923d545b292cd00ae06e203ec345009a01e68c490d115a634b4036915d06ae3d549668d4703e501b67aa8d2d001245e2033c1f300370d14a574017866224941eb401583ae2cca008c0150022005c02a801a8023005c00d8b5f0012004496d40178022002400b405b89e609ca00bc0f31d921a0c84e4011802a006c00886d50a8234f430a4011802a005c00d83770df6000c6d180110a823cd422988af008a0374330809d0625005e36a8016803700241e34017943227a40e9401580123d8a001c68f0006006c004801516463d8a00ac01b0012000c34780150c5652049e340158036002400b80150d96433c50594268037005c00194d10d9a1b2436586c10d562d0469f801b177a2cb45a282ed021d006e36080031b6220b200bc0170012005400194d10d9a1b2436586ab0036016c27984e703ea068c2328067219e0d2c5f382e9021d019e00b801500b6139c00d80030d9a1b2c3478b23106a20e202dc01b002e002400186cd0d1e016c59188351d1d016e00d8017002a002435f90ce8037000c347862b2902005c0048f92802f000c34780170c56520404240158d8200549ff801500122b6200ac0150012427200ac003002a520c36093ba802b000ca6886c10d9a1b243658015168234fc5c88c131a9e3a1c53f4015802a000c3668009106a1504347922115b100560048cc88007019c0018015169a0d2c03386c1002a1b347d581831716006c091844f16c10056033800300b6005403680bb089a05e2036c01500ce000c02d834b068a30bc226810280b71b34033818300da000c02d801b11bd01b603386cd03060d2c0018e8f0006006c99540158d9a019c0c180150d5601b4a20800300f21b0403e801b2546048a03ec00300f206ac36486cb275e35a46b78d5519b20f44711834318f101e634b869904421be49714067802a1b040338b9100da048c099807900aa2ef203cc6c10d922d043658b9f0b5215d2036c6c10d9219cc3094067817a01b403386c1089a2092036c6c10f52005c5af808480cf01b4360806680db005c36080550739006e02a8194802f005c3608884802f006c00b86c10d922d04743806d08c64b92036c6c10d963fd200dc6c10d9a2a6200bc6c12919005636586c1002a1b2c360806d000601f200ac14100d9002e78381db04da3c2a004c01501a234f40018009043208d403c800b002e39ec39a4017802a000c0f880248017000c36a81d28007005406880171c9e021c9d681190062039410d8d3d0d4e01e42d68d3b0036000c07491fd022e031455f83950726097c0e8847d02d203cc6a485492a0a136436e892d2186152c37f883f00161fcc1f9885d089e07d493e89e48233005406893ad010e0782072c01501a2039436a8cf91b26064a072c0d10daa00c4a5f401b81a200542d68271010e18e4353807910ce046488b825d08f5005e00a80d1010e1a9c118801705aa0394113801a831b315c1a28b7281cb005c00a817115f2034469e808704de219a00bc01501a234f431c801702e2106c148401781a2005431c836104620dd410d8d3d00f20a042d680170a9223fc0c64017802a16b49d680d10c720d8410d86a700f2039400b81df248209fc4724287889e4622140c01501a22be4118863906c2)) (q (ReplayFast.packedGroup 6 0x2d600c9544816300647d840ab803254d2053c01929fd029600c9244813b0064a24409b80324a0204cc0192901025e00c90ec811f00649ba408380324a0a032c0192129018e00c86a2808b0064376401b803617440224059823a0bda022c045000e006c0b8877100c62d7c00a836709e61c742cd4045803616b43b8801102e2018c5af8045002a100c02c82b5040a0194230847910461b6441f83670fba27c2032c019044217942b44063803600540318171046a2612031c04510b9016e1438fcc809314e400340458036015400d86d5008a00440244045803601140db404981aa2962022c0550037011400d8199077d01160ec801a8043195c380401b9d92006c01080651dd1006e01080150092006c022806506a6283422489f2808b006c00480650042285c00a805b0042012400d804500ca018c0038249002a0d4c2278a1480c713d486d883d20d2019422785d90c7a4f848c8405b8092006c03289ca808b01944e5805b0012019450b90db107a41a431d8353136a010400394cf089e0d5c9668a1480830064865401b8042019402280150092018c0fc86d50082016c00d40419ac2026c30a401b8032005402490db107a41a441f87dd2a6618d402093eb00363eaa031c6d5014e06142ff86148093013c0e2404580123272010c00900ca2efc00a837f107e1f74a9980210389010600c82d70c6a24849f5800680430064314928927d62e2c00dc59b000f0894010801b00920054003815708923eaa003c0070082008400d801508922a12003c0210036001c00a84491835010600d8485081a012419b83bf0036012400380150c12181405c8001045e112c6b9402180924c7c020401b8082006c0ea8af9011e0124020800701060cdc8b08143014a29bc0d38b1c803701240208337124a503c1008b76800f01040038af9003625740248007003616f400a844b068a018a00dc0410092001c57c8609002a2ea42258b76800f001c0248225002a006c5d2895510221f8c0108b8721560112010c0150036001c0248041044a1754307940f16ee141422480f28037010400385d50c1e0d14642801b18d219ec100401b809208940038015016a393463a40078092001c3038096800f08ec02480070c0a025a003c08f003201040248225000e0244339833306de0e5448a801b0041024600c8eea800f01243398225066601041b78091046e001a048c22500920ccc020836f01220e5478e80f709d902463e5801480a74ff405d4021802a16f4024844f0041013e00c8b228093013c0248c34809f0d0c1a58b3a8093006404e8099008202ac0248547260608aa024cbab012201942de804103ce0424027805300920cc413e40ab813a02645d5809100ca1b4c5d4409d803202645d580910b7a01044c7854726062c2204cc67308aa024204bcba7068a321a048c08f047e02440208b5f1b62025c1a2820d18b5025e0208b5f09750246043823a811f32141a28ba4810b112c00a407980322232036cd3b03520ef44ad4063990a182464440459c9a2e52020c041068a4972020c9c706a62cea013d4e3255e24e200cca13004e1b9c3408655003100f61f78014804f009c35386a50cfa1852013c6a70d4a1844013868f0dce31fc35386a50c2a011433985f5252e1a9c10f803d002a009c37486a50d52367c6c78d99086628c403083e90022366c0558d950a1a05841df858f1b1216846c6840d0a9603c40dd806d10a100f6013803d21261a9c3528e7d0c2900f60208015004e1a9c35286a900ea0fbc1df8e07081a18542868673008a19f42c7821f1c1237a40318429007a026203ac3eb00290106353826b043e4a5c135804100c61a9c35286150cfa19cc3088015004e1a4434786a91b0a363c6cf8a31085200440558d95281a18046cc82ab00c20fa48c08d9b131e0e2c6c6850d081a365c07884af0b1e01b6153824e80c7005401386e90d4e1aa4373806307d636bc3b983be80c71a9c35286150cfa184400a86a70d221a3c35483eb281a180402882ab078a46040198e0107164eac73d404184d6024435486a7077e1a9c35286150cfa184401386e90d221a3c37387732999009e013814d00c6009c02080190d1e1a54195838b065d018e013814d004e0104031929706623652031c041004e1a9c352806b00c60cc40b58de503c6455a031c0190bea0bfc2a58027008217bc70686a70d2a1a940f18a31015644cc97340279426010400c85d509421a9c34886a5008a0b4c16d821f126a19f4031838b00da4da41ee80dd029601d40138a3080eb37546e38de71be2378c2148cf280db1a9c35490e522c5018e00c80150cfa01043538045043e1a4434786a50d52379451880650a0e13cc70180630c02380429483eb1b29018e02086a7008a087c3528de51462079c25e8e051bb64ec402bc59501e501060208057008a284a02bc0570d4a0ce435386a9043e3794518898b015a00441c180ab06be37fa020c04100af385c52b40418d2a010415682ab10c9010617c84a10d4e284c022943f2302087c16e949d2222037c0a68b0b002a015c6c28d8f1b1a36240208303011e06ec2249439012d015e5098045293a50fc8888b0b029a015c00a918105f21ba403183ef1bbe059c0da93c680c70054353821f2302128435480631b4e371c1f78db31bda1d440b383bf0e6236f4206893880c7) (q (ReplayFast.packedGroup 6 0xe436284fb034a052c0cd808d28061bac34082bd020e11c4a3984512a5254e40ae939d0192014c0ec89a1015e2ad41098bda815f02bc05d80e7132d02bea6d8781069625944d6905d13b5023636280cd09f600c40d2814b016e183c0019403020e4e7409f81d524ad00c605b84fb019a1144a94940321de03cc083847128e6066c303810d096a052c0ae9539025200c416680af05be076407d808d02a20b2a094c0cd08e213ec08684b5029649649ce84510c0e500c079810728e6066c09580c91466014c4e693c6821b033427d8451016e54a4914847100720bcc08640cd819a12741d340cd88e213ec0f280cd03b612d2066c4710d8a13ec0cd80b702ce079406683db0f8a04a409885b5016a023c04941e5816e183a0f1cf1b00ea387a0f0c18d007a38720efc18d007a395a0a8cf09007a09d205bc60508e21b1427d8151016e0ed4a6581db82b24e220b3c4fb033611c40b3415188e23dfc1db86c509f6066c37583bd076a17440d2814702a24f1a0ecc92d007a245a0a8cfeb02a200d201cc8a30072028a0ebc18321790756220812a81130224607411d82120472067c0d90192033c21b41d3809e02720e8d31f009e028a0dbc5f902d9066608381a683270044083849e832321b40c28d38802b0fc400a418f888600520c6c3e9002906161f6801483070f4400a417d89d200520bac4ef002905c6287858c829b143c241412b8a1e1622090c50f21e5046e287818e800f14cc00341198806001a08ac523000d043e2bd8006821314ec00341078a6e001a082c535000d03ce2e88a9481df038c5ef40dd84320482046c08d01b903ae1d1817c8157092cac440a18006123a043c285028501b608c911680a713f45444021838a02ea001c02100060e1c1e38021070e021c33d909c800701b400a860900420e1c043804300a618d4a89800708ca000c76481cb1af24ff2001c003020a0082029d491004301b402983ad0041014e04380a10cf600540558635020e001c84e84650086000c01080eb16ae35e402940eb81d642ac18a8cc681d71f84407834501ab255461d40ab8c123b22050c021075a0f1a043c02105063d8a03ecfd70dc63f7a03ccac113150086010806d0d82010c28180eb00fa182405083c6804301f4010806d0d82000c03c407d80da066c284806d0d82066c30486e300fa032406c878d252a02c483e9585182901f603686c113fa01f40cd86e3022a19f41ca407d80da18241df402180da1b043148657004201f40c2861e80fb01b436080210afa07dc76a860d0d3a01f406e80ab15260b6489e407d80da1b043148cd1008901e67138edf004101b60048055810e028a021c0430c0e028a021ca2d0c0e0022001c07902c2000c02a804306a201b2021c161010e03a403e4003a9a2058420685310006368c314865700861e2c0fb908b010e02aa021c40d01de035402140ef881a53440778003021d03be314928a808753444fa8e271b46010a073c449002903567c88002810f0b5c31a808715421a02004c00916b5028e00487a8813b0024416407d8012471a036c00915ed01560048b80808f0024651403f88be046a008c473000d0026004803f0021010e31782650cb6422a008c043001218bc023953305ae040c08381e703f20424051807c8013002402186d500220354073401b8a8e0342008c01b10cd002600483c7008604ac008404381e6296401fc01b0daa0154309402581de07f200dc01b00da11dc021801b007e0092036c0250306006c07340258036010c55280250036024407940258036010c552801b0086009400d804304ed00fe0278950804b19549f08ec8803716cc00d802500da05c401f87b9013a492a01fc01b004a00fc69d86a1029a2c441ed85012aa50536138817480db08d401fc03f0036009403681ff1a76269a036c01b004a01b4008800d0c561b440c68687128221fc695814d0d423b4405589570bda53ca0c6c191003501b61d8806c830b146c0224127868a07ca079c04312a1039e0218aa4808f3b24021c047036e010c2bc80e6812718bc1458093051d010e0db8127008627ac0958047808e20d40db804f01cd011e0c28047107e202c02181b70d06171410589eb009e03ca0c2c185008606320c2cf9d030a06dc7c6804f089a3eaa0c2c047107e202c0c2820b0b8906160c98047107e1f7400a8185000e166c84e4185836e010c0c289ea83271b4c0db40438332010c093c047107e082ca6d4043832606dc7b18e451056099c093812d0085064e0db85bd0daa270c3ca8193083239f2066d381019907162278014836f0f1c2de898f020629620d5c107000d010602080068353151c02241a78a56001a0d0c899000d067617c8be318c9040e2a3810282d305a410f8e7282d30054727816302d2057410f8ef91e8e3fdc7ba8fbb004e03fc272873a814300c445780a1077d06562728014832718cc02241858c6a041a0c1c63b0a7e01120bec49720f9018e2f485f300c505e636080b082cf3dfc9e340dd81ba2ba4a2e41618a164c7c0e440058ab200142d2401980323c7a075c01901d5054600c862c8287006441d414180322a72099c019126d047600c922082330064885411780320a5a087c0190f2d043600c9098820f00649f541038032480a078c019219903a600c845281cb006492140d180324c0a05cc0192acd) (ReplayFast.packedGroup 6 0x6940868043001d03ae01890e480cb019408680c521ca03ac0188039036d05c611c82b70b4a05c41718ecf02fa0b32046c08d007a065e03a8008811302240f181971f6601d472c408983c2065c0ef406581e609c404780650582032406280c701120a3a173c14d00810b961728eb1031a3ad2172c03d00ea4162171c54d0aae337a036c06d1a710b860b0826f00a9028e11a82cd139e028a05ac5d1016902be4a280af20f9075e31986370c1d01f61a281d6802f005ca224055802e0152004c07d001102360468008801b003400440d5802e035203cc01700f102a600b80a8830f061c0044093802e024a0cec0170339098600b82608203005c08042df8c1200220e7c1cf0011070600b81c08397005c0e54069802e01a2152c009002e0a9216ec01711b6002216dc0171d310b5e00b8a3285ab005c52842d394460022168c56100110b3e00b852e859b005c1ac4239802e08e2165c01717c50b2600b8ec8858b005c7b642c1802e0f1a15fc017169d0af64ba800885772c0c00442b9802e45c215bc01711c50ad619e80088567005c43042b1802e23d2157c01712250a9e00b898a8543005c236429fa34a002214ec0172a450a5e00b951e852b42140044293802e50fa148c0171b010a36a2c80088517005c1624287a7c60022142c01725bd0a0e7f280088503207c004427fa712002213ed0c7001109de285800884eb1b8400442738d8e0022138c6c3001109be360800884db005c5294269802e3382132c01713b5098e00b8c2e84bf005c663425d802e32ea127c0171695092600b8cbc847f005c65f423b802e264a11bc01713b908d600b837c8463005c674422b802e0b8a113c01706f5089600b8b568447005c5ac4221802e28e210ec01716a9086e00b8b5c8433005c6764217802e2c6a106c01717d5081600b8bee8403005c16f41ff802e29a20fec6e3001107e6372800883ef005c54b41f5802e2b7a0f8c01715c107be00b8adc83cf005c57141e5802e2fa20edc01719c5076600b89bc83af005c5e641d5802e2cc20e9c0171871072600b8c3c837300e402241ab943a2c9a069c12f01e5025e04b80d2834b0cd400441a3802e35320cdc5d104510666284800882f302ec0b0c161001105de00b94c3291105ce00486050451059e9c1800882af140c004413f99be0714691412d80ea401a008c03120ae0042094c0090b5a18ac3028609043a168a089c017149d042e018947a81e7005c7b14099802e2f92036c18d0d9d007684e801780120cdc00e80170b3e00240368609013101b6085806d003a183c08980f31312005a089c06d0c1e249410f410b825208a40048017042601b4726947b1ff601d40898e7481e7042c036c06d01e5049ea2890a881e70024303801d10b902be2e382688133007442e806d838a00240b080171f6a00760368103003a013c0938016803b0e441ca82ad00da43d40818129077e01b41c883951e6200241ca806d1832040c1c882ad05c21814a0d920d013204a400e83c1001201b40bc8a6e813300240818129214e50f41c8806d06e227e41e693bd013206ac7268ec30242014a00ec01d072204b44fc406d8012503c004860902520efa00bc00903de02ec00b806d0c1206e2036c00903de02ec00b80af03720024094801703de02ec03680e716e501b60048607000607bc05d813f03361384036800903de02ec00b813f20da00240f780bb066e005c0cd84e121521f844078f2f01ce249454d40af801204a409f819b09c2290451f8a4721521f8440780af0c0e255452440af801207bc05d8077838a030a00bc009015e002400b8091281e3ca200bc077002e04347c54077801201dc057c1c502ad01de52c801700ee2eec30e800880ef002403b80af14b204fc0cd84e10c1208d45ce89a517822f242ce80bb0d76154402480f30fce1fa43ee87f3100605cc98b407780120cdc0a883ad00ed05460048161004102be004801702522e2c304823500422e3a03bc0090006288c03b800080db2e645dc8bbf0d6e054200bc009002e525452c4017801202bc0cd84e1009245bc3ed87f10fc2203c0368003027e07bc54680bb066e181c2de81290452104c20d947b0f2a277c2a6917502ee014c7ff80170edd02be057806c82af07bc05d40af801204a419b8925130101b600481ef0176071400481ef017604a409f819b09c22e745c7846309121f843ed880f20d2055c0618f2f1552525403680491792383c0578a3a82af16f430741518aa2075a09fce4d001104ae71780751eb904a60ab80088247000c307411b81ce02145874119838a021453a410d8c0a0022051c1a3182e357c6b18447150101ee74e8ff904a240ca02ac26300f6482472340398a8a00e2026c009210a066c507823904c205f4824404797da3f8c80585111f4d00e60e4800980720022008d093002100e605181d3008e01541a28038808f015402381c50099041e08c801081e7060c979401180220662066c119083d02de0ba8b46815f0fcc2898118813b05d48b7407b9c8e01ec546408d9cd20634732400d877e18ec18a833529b208a4ac285470092104c636863b001a25e495d811b151a014e551807520963ebc2889046807302ec0e281228063434404e80cd2806041c27d939d016e1b14018860f034a000c0a58039241a04ac92b4039816e033487780310c1e)))) (q (q (ReplayFast.packedGroup 6 0x1fc005814900f6014c0cc802301b6001c546802b05be173416b8041006500ae21c83bf0c1e075c02480a1083e021c1494007809a01fc0ad800b00f604ac0a28149033200ac1df840d006a4bfc003402b8046036c026807f02b601ec095805305be173416b8033081a00aa019c04d033250f401989be8057050c01a4023801601fc0a4858b009a056c03d812b028a014c011840d005600d4395800780a204f40034035811a00d403a8ea51b72561c70d4035a0963c4c2ca9586800f001c94e81210a8e069a015c00b009a01ec029807f0292162c01181d7028a06641d983bb0b8e00ac01b884b01ca0a140a6820900923bb401a4037809a002c1dd8273064e33bc177893d1962022c003402b80f60134005805300fe05242c5802307760ecc0eb8145033209cc17380968047002c0a4804d033209cc1df943d05be04fca5781f3137e00ac18e831f26fe30fc121809b00460aac028820f0512046c049402b8002177414b82b90046054c126835b006e00aa03fc07f009a06641df82df00cd01fe005804d00f6075c0cc827302d606a4057407b801601340af807705a2031c94a407785224a52029c5d1008b01340cc82288067090c2ee400780a6001a012c15f0099006e0e280e7047d005e08481328017006c005804301e601fc15f810d0176005c0488033010a52a200bc201043e0c0c00b8ff302fe076a00bc201043e0c0c00b8ff28037068c00d800b01e601fc026819900860714022810d004a024410080791fe60d2c44f404580860d2ca5740259126087a00dc04d0036066400e401b8016006c0d1804d02ae097c02184e1021a07141188213024d006e0058043038a088a005c07f0146002c00d82df009a06641df401b812a000416987191ba6546c4b7809f018601ec01282cc801701fc07980a30036011415f800b0246024416982010189006e00d80f2808b033403b800b81e6151c0518235017e418c6e9896f21e201ec158800b083a011205fc091040202fc2ee40cd81e6028c09182d30122080403b80c58ba21772051c04d033201fc079816501460b7c055ce4f079e0efa051ce4f252a031c1238001079e025204fc1c5059a238204ac095013e04640e281811a5d027e0618d33045e302204ac0e7010a07ec061409395e6071457a408f83320132044c961146901fe13b804c80f312340e14061a52a003a02ec1ad01e5013614081f880670d2c0ed402f831640d2015c219038a09a2013c00f05ca0b8c11c402581ce03aa00fc1870455003e007803d031a3aa2009c1771252086a007ceab00ea414a004c033000a002416f8309000a002402180c9001e05740b18003002643f401983e101ea031401780310a62064c818858b2a7200ac15b89cf141e2812007c0090086032400280c70026091c00190fd00660f8416f80f5018a00bc13f800f00720ad4298858b2452041ca9c8171009a0004778896c801f0014004803305be0c22004c013001e001407a80f901be031c0f48033003e058414a806905ba2204185815d004e00240de8025031a165c03c80bb1f5601740308f591ea20e2417e81e480c306f4077811f2afa3c348b4809480bb3b5c792943d081a08b2012c0251e4e3b647ca80611f09009602e807f20263d4c7828025204901fe0de82a305fa022478d8f6529ea063c03f408985fa0a8c0de842504b6094c03f819b2212060c79180ab1eb5002604480091fa63d147b98fcb084a0a640e380ff05fa0902044c18d00f23f447b88fc902f6066c1258fbe80f306540be8faa804f001400f829502ba00cc06382dd110201a40628227001e03d40178309287a1734206806505c2048425088cb00f202240138fd9031a3f6a013c027045a165c7c740899ec206347af40799e2e063478c40658092033200fc00f000a00cc00f810d061101860308025884a067c012401f800a007c0ae8275001e032401983e10c1e015c2ac85a5020a36740944057818e032406282270aa6162c0518a0f054209840ba90590b2a002200fc01f001e03240628033005e059c0fc83df02aa09c40b7813503a2162c02b400f805e0314002800f032601a40328031019200e42d2858b03120682034c16305290196007812f0325015e14a80c705220b4402680a2808f266c07381c513ed003e01c8dad001d00ae496818d10d1003e06480050072169406280311c8e00cc07a80f900d6007c914840d005618ec20a800f10b606d434c8d2903f2087c023807919d5011e10f876f008e05a4508828b130d003e0028163001d00ae0028039018a00bc09080f501f207ac0d88a58800b0014009c273036d00160028057018e0314113826f0c560a0c14a801f005600bc708806500d206e4009943d011e49b4209804480cb0014064803300ca0f842e88057018e0b7c123802f003e02340498019076e027c09a401982c209bc0628019007230a4097899b011203dc03689be81270194064803307c2007c015802f1c220b7c0638247038a030c036820104ce024a02bc00505be0314064803300ca0f84017805701f605542c580a305ca165404640fb800a00c40e0943c813f0b7c5af809f040203ea02bd02b00ad03ae0ce82cb1819015e2ac943c800b001406280650c1e03ac06480030b1600cc1f082e500ae0232032c06503be18ec16041df80ca010c4068066836f06940fc406580ca) (q (ReplayFast.packedGroup 6 0x1cc00740238036097404281da8023003406d80d9044e0a32007c009001a09bc058800f009626a41e1400f801200341378031033200a46b280d302d9002600681990066163c00482350062003c5468a0e801f08d40c980110056003a004c00901a6064a004c033006208e401c858f151a15340128023252a030400481be804700cc01882390a9a163c5468025050200e411a816d0bf203640114025806600c411c817d050200b401584971d6a02d416a8dbb2016029c07882510bea0092019c531017614c405e402f808600040e54015a072085a002c34b00f9000600680150c7e00cc2ea860f004e000401c80d08003005400680011f8609b2000c2290c7a17540068015000200143078629010201ac01386ef032200dc1df80ad005e0b64159823500c100de01e812c805f18f4402800d000200142ea860f0c5201ac01386ef046a003c1e281770542014456880651022119401e88d8800b175431e81ed0c1e0f2401386290082187c31186810d3e04ec022827b005a27bc07940018c7a175400a800d000a07b408580e101320f2401386ef0c52010430f86230d023edc34f85b902760aa402292c1028e00b4000814b23fe09e413d81390b4603f44f7818902ea022467889b2800b18fc01d802f0c7a1bbc31f8015001a001401d8049046a175431e80ad05aa2cbc7548245006d01260618629154d00ee002800d002a18fc2ea86ef0c7a00ec024860f015a18d455340498002393c015820b0502009c16f88e71656083c0259297252a2ae44e680090b4a3acc02b403b801a005431f86ef00920b7c10290b7046a2f741ad803a8093001400680150baa1bbc31e8049041a02b45978245046a2aec01d4049800a003400a86ef042602b42ea863d165e091411a801300750016002863f002a003479682df043e18f4597933680670b7c7964005801a00543238649004e1754002860f216e00cc01580011c9e01242ed818d1fd90016002802b0002393c0248183031a3f047bd8eff01c60852024cf4b1f7e3de477e80ff01c606ec12040058baa00cc8318245048e080c00280d702490116314828101061a0414983e080830f9411e80ce80773aa401bc5db1d0500ce73785db1cf1005601980150c7e088c31e803585be087417c86b50baa1bbc1108101006a07dc5978245046a05dc0ea864d004e1e9c810881b031a1d5201ac2df05f217541358255135e084410f8183030a097c01380311fda43941224033802a18fc1a1835f05f217543778717058218bc02780bb1ed603440198109036628dc546854f046a36d2019c031009e02ec0688109016e2cda00ac34b0066005474381a2802b009c01985bd0c7e005400e80310072097c4aa8035058a04cc15340158502009c01985a908c6097c00a85db026e20244aa401588c6097c14080270b520ba435a8015026e178c404881d0e3e0c041b28036802b119c23485bd00be08bc11989551022204c3e187e30f3e010400a849101da00ec03882070e490106243817505ee0a9c2cf804f03fd00fe2d481950ef100de2ea80d4806b20244098eb70f3e01640c940338c7e0d2c16482df068a0722017c2df018500060ae8000805b0564000402b82c60002013c1fd000100965588a5d14b6361a011c141004d00360d28000800f001c127400b94b226a409781990399001e2268222800300040b080070006019a003c1c10002000c005804d0056001c0ad81230cde003416d805c801b023c8728007004a0114011800c804b000400591ef063e09f2011c025000f023c87280010016001c13e91ef0649001e02681570002048c6e28023257600040b0800b06f2001c091827300de391c05c81150579008e04795850002002c139804d051a00b42bf8e410882043c0918023000e02e41d1814c8047023c00080c9252a000c16b82290016008c146402d8002000ca3382868057023cac283bf0002073c081818880470c7c006c5dd0345001e00580070221000602682770001001e44e800a800300b44998007009a00ac086804309c2003473080010bea065a006c02f001a001c026802b021a06640118033009a001c0ab804305ae4aea011c00b04e600bc0068ccd000e0134015810d02ae066401680432b0605ac7178229077e05242ee840d05ae0804043858b00690036003800b009a00ac0868157033200b413985f502e639d4ac283bf0152560c31d800d02d638bc18e802300c6045c5468114805f001c026810d033200b4017894507cd00be01580070086043400085f502d600bc0954001809a055c0cc8001049a00dc03a92bb009a06641148ffa806f0b5c019c2290bb900be02680070332010c2fa803305ae05cc03a802e8067001c005804d00560c742fa8149021a055c2c58023809a06640058273004500b602680070332043408183be8057001c026802b021a06640b280aa805700ac026815f000e002c2f78077053d00ae003810d009a0664015802d061100ae026800702be010c0058033006e016c0154037853a0abc156829e8067002c139804d06d200fa015ce4f19a6001c02180c3009a05940af802b00160be47f98f571f9e3c2c7c0848d256100ae00380430186393c026816502be00ac05980788057002c17c8f491eee40047de80ff037610a414d8240800f01340ab800680470efc052840d00a200d2003d47b009a) (ReplayFast.packedGroup 4 0x1a2c1c0400b8582002c16280070e2e013c05d800706860244990400b8006002c81d800680170034160802f000e010c00a928f10aa215c3ee88190b0e002c05d804f0e2d002e0048b8d000e02741a7811d1345001e0048221000e07dc00e800f043a0b7c08682230402009c161800b02c2003416980bb020205d4809400f801e088400381f7059e171440987850b7a087c021822304020b0c15d803d04b1003e2de82250032048c10d40078016058405d8003000e024411d834903a9002e10d800b05be08840868225044607540d7800e8017002c10d8221043a004402182250002009c00682170202161c01a881d0cfa0c2c3c29013007a095a005c21b0026006c112800d0086002c111401b843a00661108001001a085c2c3881d0e3e2b940ea401385be00460a88222801f003410b400b8346003c1638217021a002c00981d505da19d435c80110cf2092c2e24011804e202483486f30a9607142d180ba801f2f24163821a8017291c163821c801300c4004826f02c2000c0068011001e050400d802700160a940348131076e02342e889bf0032007c036401b804a0024137800d0062004400781410006058401383b7001601a4046804703ba006a005c009001e0034013800b0072058413780310326127c02a83bd0d42032c06e8eb2804b))) (q (ReplayFast.packedGroup 3 0x1a000c0011da60584003834b038a07ba000c001000a001c16f8003193900065108001001a330a000c00706a2001c002800105f21bbc158400180020ba411790ad088e0d440fa82df03cd0016004801d000e002c00680048017001c00585d50b7a183c007814f00021af417485a9102e21542ef928f0796097c8868281004e118497584d4801f000c0898e8708ca159c00b89728017001c174803e800f068c003800b021a072a005c00b004e003c2d2854112a1003e005800f00422eea007c00700160b7c0218bb8800f05e400382df038a0b12003c0070baa002c3078003177e00040068b2703560d7c947867910ae) (q (ReplayFast.packedGroup 2 0x2440038353068a0762000c001000e0d141314001810a001c0018001004e0d4c9898236800300040038043000a03a41a881f0800b0004003835304c9000e00080230006039c02182488007000402182688003000c0008005000e0d140e940018006000407982df16be520c01140038696001a000c00106a2) (ReplayFast.packedGroup 0 0x1c1a580010582)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37012 : (runProg 6 (evenMask 217) (s37012,get4 s37012 0) p37012).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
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
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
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
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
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
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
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
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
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
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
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
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h40 h64 h76 h80 h84 h90 h93 h98 h100 h104 h116 h117 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u94 := (R u30 Z1500 30)
  have u34 := (R u98 Z1712 98)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s37012 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3759,(R Z7530 u28 28),(R u1 Z4 1)⟩,⟨(R u65 Z851 65),Z5020,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u117 Z1903 117),Z5455,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2665,(R Z6542 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4126 u84 84) u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1114,(R Z5158 u84 84),Z1114,Z1114⟩,⟨(R u121 Z2128 121),(R Z5558 u93 93),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z2928 u104 104) u128 128),(R Z6808 u28 28),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4411 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1363 u28 28),Z5275,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u76 Z2275 76),(R Z5669 u100 100),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z6961 u28 28),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z623,Z4927,Z623,Z623⟩,⟨(R Z1603 u93 93),(R Z5371 u90 90),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2446,Z5852,Z2446,Z2446⟩,⟨Z3509,(R Z7238 u28 28),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3821,Z7601,(R u65 Z23 65)⟩,⟨(R Z913 u84 84),(R (R Z5059 u84 84) u93 93),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1977,Z5491,Z1977,Z1977⟩,⟨(R (R u117 Z2767 117) u125 125),Z6728,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨Z289,(R Z4199 u93 93),Z289,Z289⟩,⟨(R u7 Z1145 7),(R Z5200 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2189,(R Z5580 u93 93),Z2189,Z2189⟩,⟨(R u121 Z2963 121),(R Z6842 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4487 u100 100),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1385,(R Z5317 u90 90),Z1385,Z1385⟩,⟨Z2330,(R Z5705 u100 100),Z2330,Z2330⟩,⟨Z3341,Z7037,Z3341,Z3341⟩⟩,⟨⟨(R u30 Z664 30),(R Z4946 u90 90),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u98 (R u65 Z1692 65) 98),(R Z5389 u90 90),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨(R (R (R Z2504 u80 80) u104 104) u128 128),Z6030,(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩,⟨Z3572,(R Z7298 u80 80),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3860,Z7727,(R u1 Z41 1)⟩,⟨(R Z964 u84 84),(R (R Z5079 u84 84) u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2023 71),(R Z5520 u93 93),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2832,Z6750,Z2832,Z2832⟩⟩,⟨⟨(R u71 Z318 71),(R Z4283 u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1193,(R Z5224 u93 93),Z1193,Z1193⟩,⟨Z2222,Z5606,Z2222,Z2222⟩,⟨(R u121 Z3045 121),Z6888,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R Z518 u12 12),Z4622,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1473 u61 61),(R (R Z5335 u90 90) u93 93),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u126 Z2390 126),Z5760,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3386,(R Z7073 u80 80),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z716 7),(R Z4968 u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R u98 Z1760 98) u100 100),(R Z5409 u90 90),(R (R u98 Z1760 98) u100 100),(R (R u98 Z1760 98) u100 100)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6130 u28 28),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3656,(R Z7407 u80 80),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3931,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1047 u53 53),(R (R Z5112 u84 84) u93 93),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z2083,(R Z5539 u93 93),Z2083,Z2083⟩,⟨Z2860,(R (R Z6783 u28 28) u80 80),Z2860,Z2860⟩⟩,⟨⟨(R u7 Z335 7),Z4346,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1231 u84 84),Z5242,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2242,Z5633,Z2242,Z2242⟩,⟨(R u116 Z3106 116),(R Z6922 u28 28),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u76 Z582 76),(R Z4906 u84 84),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1562,(R (R Z5353 u90 90) u100 100),Z1562,Z1562⟩,⟨Z2427,Z5800,Z2427,Z2427⟩,⟨Z3446,Z7141,Z3446,Z3446⟩⟩,⟨⟨(R Z780 u12 12),Z4990,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1814 u100 100),(R Z5431 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2635 u52 52),(R Z6338 u80 80),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3712,(R Z7471 u80 80),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3775,Z7549,(R u1 Z11 1)⟩,⟨Z859,Z5031,Z859,Z859⟩,⟨(R u117 Z1914 117),Z5461,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u116 Z2703 116),Z6650,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4135 u84 84) u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1123 u94 94),(R Z5172 u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R (R Z2157 u34 34) u46 46) u58 58),(R Z5563 u93 93),(R (R (R Z2157 u34 34) u46 46) u58 58),(R (R (R Z2157 u34 34) u46 46) u58 58)⟩,⟨(R u57 Z2945 57),Z6814,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4421 u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1369,Z5289,Z1369,Z1369⟩,⟨(R u76 Z2284 76),(R Z5673 u100 100),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R Z3263 u125 125),Z6978,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R Z646 u93 93),Z4931,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1614,(R Z5375 u90 90),Z1614,Z1614⟩,⟨Z2451,Z5962,Z2451,Z2451⟩,⟨Z3519,(R Z7250 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3825,Z7627,(R u65 Z28 65)⟩,⟨Z917,(R Z5063 u84 84),Z917,Z917⟩,⟨(R u40 (R u7 Z1987 7) 40),Z5502,(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R u126 (R u117 Z2800 117) 126),Z6734,(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨Z294,(R Z4255 u90 90),Z294,Z294⟩,⟨(R u71 Z1158 71),(R Z5205 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2202,(R Z5588 u100 100),Z2202,Z2202⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6849,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4506 u100 100),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1390,(R Z5322 u90 90),Z1390,Z1390⟩,⟨Z2339,Z5725,Z2339,Z2339⟩,⟨Z3355,Z7054,Z3355,Z3355⟩⟩,⟨⟨Z687,(R Z4951 u90 90),Z687,Z687⟩,⟨(R u65 Z1700 65),(R Z5394 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2509 57),Z6050,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3579,(R Z7322 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3864,(R Z7750 u28 28),(R u65 Z64 65)⟩,⟨Z969,(R (R Z5083 u84 84) u90 90),Z969,Z969⟩,⟨(R u40 Z2041 40),(R (R Z5524 u93 93) u100 100),(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨Z2843,Z6757,Z2843,Z2843⟩⟩,⟨⟨(R u71 Z322 71),(R Z4291 u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1203,(R Z5228 u93 93),Z1203,Z1203⟩,⟨Z2228,Z5611,Z2228,Z2228⟩,⟨(R u121 Z3055 121),Z6892,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u76 Z525 76),Z4654,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R (R Z5340 u90 90) u100 100),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2396,Z5769,Z2396,Z2396⟩,⟨Z3413,(R Z7085 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z723 7),(R Z4972 u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R u98 Z1764 98) u100 100),(R Z5416 u90 90),(R (R u98 Z1764 98) u100 100),(R (R u98 Z1764 98) u100 100)⟩,⟨(R u116 Z2590 116),Z6182,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3665,(R Z7416 u80 80),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3955,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1070 u93 93),(R Z5120 u84 84),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u57 Z2093 57),(R Z5543 u93 93),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u117 Z2865 117),(R Z6789 u80 80),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4371 u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1239 57),(R Z5247 u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2247,Z5640,Z2247,Z2247⟩,⟨(R u126 Z3205 126),(R Z6932 u80 80),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u76 Z592 76),(R Z4911 u84 84),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1571,(R (R Z5357 u90 90) u100 100),Z1571,Z1571⟩,⟨Z2431,Z5817,Z2431,Z2431⟩,⟨Z3471,Z7157,Z3471,Z3471⟩⟩,⟨⟨Z811,(R Z4997 u100 100),Z811,Z811⟩,⟨(R u40 Z1823 40),Z5436,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u116 Z2643 116),Z6374,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3719,(R Z7491 u28 28),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3782,Z7581,(R u1 Z15 1)⟩,⟨Z877,Z5039,Z877,Z877⟩,⟨(R (R (R Z1949 u34 34) u46 46) u54 54),Z5470,(R (R (R Z1949 u34 34) u46 46) u54 54),(R (R (R Z1949 u34 34) u46 46) u54 54)⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),(R Z6716 u80 80),(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩⟩,⟨⟨Z247,(R Z4150 u84 84),Z247,Z247⟩,⟨(R Z1128 u94 94),(R Z5192 u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R (R Z2162 u34 34) u46 46) u58 58),(R Z5567 u93 93),(R (R (R Z2162 u34 34) u46 46) u58 58),(R (R (R Z2162 u34 34) u46 46) u58 58)⟩,⟨(R u121 Z2951 121),Z6822,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4467,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1374,Z5296,Z1374,Z1374⟩,⟨Z2310,(R Z5680 u100 100),Z2310,Z2310⟩,⟨Z3323,(R Z6992 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4938 u90 90) u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R Z5380 u90 90),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨(R u40 Z2459 40),Z5978,(R u40 Z2459 40),(R u40 Z2459 40)⟩,⟨Z3528,Z7262,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3830,Z7669,(R u65 Z32 65)⟩,⟨Z930,(R Z5071 u84 84),Z930,Z930⟩,⟨(R u7 Z1995 7),(R Z5511 u93 93),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z2809 126),Z6739,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4263 u90 90),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1167 71),Z5209,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2209,(R Z5595 u100 100),Z2209,Z2209⟩,⟨(R u57 Z3021 57),Z6866,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z481 76),Z4555,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u76 Z1426 76),(R (R Z5327 u90 90) u93 93),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2346 u125 125),Z5736,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3373,(R Z7058 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z4957,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u98 Z1743 98),(R Z5398 u90 90),(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨(R u121 Z2542 121),Z6086,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3613,(R Z7359 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3880,(R Z7763 u28 28),(R u98 (R u65 Z68 65) 98)⟩,⟨Z982,(R (R Z5088 u84 84) u93 93),Z982,Z982⟩,⟨(R u40 Z2048 40),(R (R Z5529 u93 93) u100 100),(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨Z2850,(R Z6764 u80 80),Z2850,Z2850⟩⟩,⟨⟨(R u71 Z327 71),(R Z4307 u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1212,(R Z5233 u93 93),Z1212,Z1212⟩,⟨Z2234,Z5618,Z2234,Z2234⟩,⟨(R u121 Z3059 121),Z6898,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z535,Z4670,Z535,Z535⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5344 u90 90),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2407,Z5788,Z2407,Z2407⟩,⟨Z3424,Z7100,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z746 71),(R Z4977 u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1773,(R Z5420 u93 93),Z1773,Z1773⟩,⟨(R u116 (R u98 Z2602 98) 116),Z6238,(R u116 (R u98 Z2602 98) 116),(R u116 (R u98 Z2602 98) 116)⟩,⟨Z3690,(R Z7437 u80 80),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4060 u90 90),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1082,(R (R Z5131 u84 84) u100 100),Z1082,Z1082⟩,⟨(R u121 Z2112 121),(R Z5549 u93 93),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2876,Z6794,Z2876,Z2876⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R Z4379 u93 93),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨(R u121 Z1277 121),(R Z5256 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2254,Z5650,Z2254,Z2254⟩,⟨Z3231,(R Z6937 u80 80),Z3231,Z3231⟩⟩,⟨⟨(R u76 Z596 76),(R Z4919 u84 84),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1586,(R (R Z5362 u90 90) u100 100),Z1586,Z1586⟩,⟨Z2435,Z5827,Z2435,Z2435⟩,⟨Z3489,(R Z7195 u80 80),Z3489,Z3489⟩⟩,⟨⟨(R u1 Z823 1),Z5005,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1842 u34 34) u52 52),Z5441,(R (R Z1842 u34 34) u52 52),(R (R Z1842 u34 34) u52 52)⟩,⟨(R u116 Z2647 116),Z6398,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3733,Z7508,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3787,(R Z7591 u28 28),(R u65 Z19 65)⟩,⟨Z897,Z5050,Z897,Z897⟩,⟨Z1959,Z5480,Z1959,Z1959⟩,⟨(R u117 Z2758 117),Z6720,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z270,(R Z4178 u84 84),Z270,Z270⟩,⟨(R u7 Z1137 7),(R (R Z5196 u90 90) u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u98 Z2173 98),(R Z5574 u93 93),(R u98 Z2173 98),(R u98 Z2173 98)⟩,⟨(R u121 Z2956 121),Z6836,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4477 u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1378,(R (R Z5313 u90 90) u93 93),Z1378,Z1378⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5691 u100 100),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3333,Z7005,Z3333,Z3333⟩⟩,⟨⟨(R u30 Z655 30),(R Z4942 u90 90),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u1 Z1672 1),(R Z5384 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6002,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3550,(R Z7293 u80 80),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3840,(R Z7694 u28 28),(R u1 Z36 1)⟩,⟨Z940,(R (R Z5075 u84 84) u90 90),Z940,Z940⟩,⟨(R u71 Z2018 71),(R Z5515 u93 93),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z2816 126),Z6745,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4271 u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1174 71),Z5219,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2217,Z5600,Z2217,Z2217⟩,⟨(R u57 Z3031 57),Z6884,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z506,Z4578,Z506,Z506⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5331 u90 90) u93 93),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u126 Z2382 126),Z5752,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3380,(R Z7068 u80 80),Z3380,Z3380⟩⟩,⟨⟨(R u7 Z707 7),Z4964,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u98 Z1756 98),(R Z5403 u90 90),(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6106,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3645,(R Z7398 u80 80),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z88,Z3884,Z7827,Z88⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z5102 u84 84) u93 93),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u40 Z2053 40),(R Z5533 u93 93),(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R u117 Z2854 117),Z6775,(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4316 u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1224,Z5237,Z1224,Z1224⟩,⟨Z2238,Z5626,Z2238,Z2238⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6913,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z575 76),Z4722,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1554,(R Z5349 u90 90),Z1554,Z1554⟩,⟨Z2418,Z5793,Z2418,Z2418⟩,⟨Z3430,Z7121,Z3430,Z3430⟩⟩,⟨⟨(R Z754 u80 80),Z4985,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1791,(R Z5425 u93 93),Z1791,Z1791⟩,⟨Z2629,(R Z6306 u80 80),Z2629,Z2629⟩,⟨Z3696,(R Z7454 u80 80),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4086,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1103,(R Z5148 u84 84),Z1103,Z1103⟩,⟨(R u121 Z2121 121),(R Z5553 u93 93),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u116 Z2905 116),Z6799,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4392 u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1341,Z5268,Z1341,Z1341⟩,⟨Z2269,(R Z5663 u100 100),Z2269,Z2269⟩,⟨Z3254,Z6948,Z3254,Z3254⟩⟩,⟨⟨Z609,(R Z4923 u93 93),Z609,Z609⟩,⟨Z1598,(R Z5366 u90 90),Z1598,Z1598⟩,⟨Z2440,Z5842,Z2440,Z2440⟩,⟨Z3501,Z7208,Z3501,Z3501⟩⟩,⟨⟨(R u65 Z843 65),Z5012,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1895 u53 53),(R Z5447 u100 100),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨Z2655,(R Z6454 u28 28),Z2655,Z2655⟩,⟨Z3753,(R Z7522 u28 28),Z3753,Z3753⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3760,Z7532,(R u1 Z5 1)⟩,⟨(R u65 Z853 65),Z5021,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u117 Z1905 117),Z5456,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u116 Z2693 116),(R Z6554 u28 28),(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4127 u84 84) u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1115,(R Z5163 u84 84),Z1115,Z1115⟩,⟨Z2131,(R Z5559 u93 93),Z2131,Z2131⟩,⟨(R u57 Z2939 57),Z6809,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4415 u93 93),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1364 u28 28),Z5278,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u76 Z2278 76),(R Z5670 u100 100),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R (R Z3259 u125 125) u128 128),Z6964,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z625,Z4928,Z625,Z625⟩,⟨Z1604,(R Z5372 u90 90),Z1604,Z1604⟩,⟨Z2448,Z5868,Z2448,Z2448⟩,⟨Z3512,Z7241,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3822,Z7602,(R u65 Z25 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5060 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u40 (R u7 Z1981 7) 40),Z5492,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R (R u117 Z2769 117) u125 125),Z6731,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨Z290,(R Z4200 u93 93),Z290,Z290⟩,⟨(R u7 Z1146 7),(R Z5201 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2194,(R Z5584 u93 93),Z2194,Z2194⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6844 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4490 u100 100),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1386,(R Z5318 u90 90),Z1386,Z1386⟩,⟨Z2332,(R Z5706 u100 100),Z2332,Z2332⟩,⟨Z3351,Z7039,Z3351,Z3351⟩⟩,⟨⟨(R u30 Z666 30),(R Z4947 u90 90),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R Z5390 u90 90),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),Z6034,(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,⟨Z3574,(R Z7300 u80 80),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3861,(R Z7738 u28 28),(R u1 Z43 1)⟩,⟨(R Z966 u84 84),(R (R Z5080 u84 84) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u40 Z2031 40),(R (R Z5521 u93 93) u100 100),(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨Z2833,Z6751,Z2833,Z2833⟩⟩,⟨⟨(R u71 Z319 71),(R Z4284 u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1195,(R Z5225 u93 93),Z1195,Z1195⟩,⟨Z2223,Z5607,Z2223,Z2223⟩,⟨(R u121 Z3046 121),Z6889,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z519,Z4630,Z519,Z519⟩,⟨(R u62 (R u30 Z1504 30) 62),(R (R Z5337 u90 90) u93 93),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R u126 Z2391 126),Z5765,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3388,(R Z7075 u80 80),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z719 7),(R Z4969 u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R u98 Z1761 98) u100 100),(R Z5410 u90 90),(R (R u98 Z1761 98) u100 100),(R (R u98 Z1761 98) u100 100)⟩,⟨(R (R (R Z2584 u34 34) u52 52) u58 58),Z6142,(R (R (R Z2584 u34 34) u52 52) u58 58),(R (R (R Z2584 u34 34) u52 52) u58 58)⟩,⟨Z3658,(R Z7408 u80 80),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3935,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1049 u53 53),(R (R Z5113 u84 84) u93 93),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u57 Z2086 57),(R Z5540 u93 93),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2862 117),(R Z6784 u80 80),(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u7 Z336 7),Z4350,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1233 u84 84),Z5244,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2243,Z5635,Z2243,Z2243⟩,⟨(R u116 Z3117 116),Z6923,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u76 Z586 76),(R (R Z4907 u84 84) u93 93),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1564,(R (R Z5354 u90 90) u100 100),Z1564,Z1564⟩,⟨Z2428,Z5801,Z2428,Z2428⟩,⟨Z3449,Z7152,Z3449,Z3449⟩⟩,⟨⟨Z782,(R Z4991 u100 100),Z782,Z782⟩,⟨(R Z1815 u100 100),Z5432,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2637 u52 52),Z6350,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3713,(R Z7475 u80 80),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3776,Z7561,(R u1 Z12 1)⟩,⟨Z864,Z5034,Z864,Z864⟩,⟨Z1919,Z5462,Z1919,Z1919⟩,⟨(R u116 (R Z2713 u100 100) 116),Z6713,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4138 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1124 u94 94),(R Z5176 u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5564 u93 93),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u57 Z2946 57),Z6815,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4422 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1370,Z5292,Z1370,Z1370⟩,⟨(R u76 Z2287 76),(R Z5677 u100 100),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3317,(R Z6982 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z647,Z4935,Z647,Z647⟩,⟨Z1637,(R Z5376 u90 90),Z1637,Z1637⟩,⟨Z2452,Z5966,Z2452,Z2452⟩,⟨Z3521,(R Z7254 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3826,Z7631,(R u65 Z29 65)⟩,⟨Z922,(R Z5066 u84 84),Z922,Z922⟩,⟨(R u7 Z1990 7),Z5508,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u117 Z2803 117) 126),Z6735,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨Z295,(R Z4256 u90 90),Z295,Z295⟩,⟨(R u71 Z1161 71),(R Z5206 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2204,(R Z5590 u100 100),Z2204,Z2204⟩,⟨Z3018,Z6852,Z3018,Z3018⟩⟩,⟨⟨Z473,(R Z4510 u100 100),Z473,Z473⟩,⟨Z1391,(R Z5324 u90 90),Z1391,Z1391⟩,⟨(R Z2342 u125 125),Z5730,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3357,Z7055,Z3357,Z3357⟩⟩,⟨⟨Z696,(R Z4952 u93 93),Z696,Z696⟩,⟨(R u65 Z1701 65),(R Z5395 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2535 121),Z6054,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3591,(R Z7343 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3866,(R Z7751 u28 28),(R u98 (R u65 Z65 65) 98)⟩,⟨Z971,(R (R Z5085 u84 84) u90 90),Z971,Z971⟩,⟨(R u40 Z2042 40),(R (R Z5525 u93 93) u100 100),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R Z2846 u53 53),Z6760,(R Z2846 u53 53),(R Z2846 u53 53)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4294 u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1205,(R Z5229 u93 93),Z1205,Z1205⟩,⟨Z2230,Z5615,Z2230,Z2230⟩,⟨(R u121 Z3056 121),Z6894,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u76 Z526 76),Z4662,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5341 u90 90),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2401,Z5772,Z2401,Z2401⟩,⟨Z3415,Z7088,Z3415,Z3415⟩⟩,⟨⟨(R u7 Z725 7),(R Z4973 u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1765,(R Z5417 u90 90),Z1765,Z1765⟩,⟨(R u98 Z2596 98),(R Z6194 u28 28),(R u98 Z2596 98),(R u98 Z2596 98)⟩,⟨Z3670,(R Z7419 u80 80),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z141,Z3963,Z141,Z141⟩,⟨Z1076,(R Z5121 u84 84),Z1076,Z1076⟩,⟨(R u57 Z2095 57),(R Z5544 u93 93),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2866 117),(R Z6790 u80 80),(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4374 u93 93) u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1242 57),(R Z5248 u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2248,Z5642,Z2248,Z2248⟩,⟨(R u126 Z3207 126),(R Z6933 u80 80),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R Z4913 u84 84),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨Z1578,(R (R Z5358 u90 90) u100 100),Z1578,Z1578⟩,⟨Z2432,Z5821,Z2432,Z2432⟩,⟨Z3472,(R Z7173 u80 80),Z3472,Z3472⟩⟩,⟨⟨(R u1 Z814 1),(R Z4999 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u40 Z1825 40),Z5437,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u116 Z2644 116),Z6378,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3722,Z7494,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3783,Z7584,(R u1 Z16 1)⟩,⟨Z879,Z5040,Z879,Z879⟩,⟨(R u98 Z1955 98),Z5471,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R u116 (R (R Z2717 u84 84) u100 100) 116),Z6717,(R u116 (R (R Z2717 u84 84) u100 100) 116),(R u116 (R (R Z2717 u84 84) u100 100) 116)⟩⟩,⟨⟨Z267,(R Z4154 u84 84),Z267,Z267⟩,⟨Z1129,(R Z5193 u90 90),Z1129,Z1129⟩,⟨(R u98 Z2164 98),(R Z5569 u93 93),(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R u121 Z2952 121),(R Z6829 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4470 u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1375,Z5300,Z1375,Z1375⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5682 u100 100),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3324,(R Z6994 u28 28),Z3324,Z3324⟩⟩,⟨⟨Z652,(R Z4939 u90 90),Z652,Z652⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z5381 u90 90),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨Z2461,Z5982,Z2461,Z2461⟩,⟨Z3530,Z7272,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3833,(R Z7688 u28 28),(R u65 Z33 65)⟩,⟨Z932,(R Z5072 u84 84),Z932,Z932⟩,⟨(R u7 Z1996 7),(R Z5512 u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z2812 126),Z6741,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4266 u90 90) u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1169 71),(R Z5210 u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2210,(R Z5596 u100 100),Z2210,Z2210⟩,⟨(R u57 Z3022 57),Z6868,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z484,Z4562,Z484,Z484⟩,⟨Z1427,(R (R (R Z5328 u90 90) u93 93) u100 100),Z1427,Z1427⟩,⟨(R Z2347 u125 125),Z5744,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3375,Z7059,Z3375,Z3375⟩⟩,⟨⟨(R Z703 u94 94),Z4959,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u98 Z1744 98),(R Z5400 u90 90),(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6090,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3620,Z7379,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3881,Z7778,(R u65 Z69 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5089 u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u40 Z2049 40),(R (R Z5530 u93 93) u100 100),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R Z2851 u53 53),Z6766,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4308 u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1217,(R Z5234 u93 93),Z1217,Z1217⟩,⟨Z2235,Z5623,Z2235,Z2235⟩,⟨(R u121 Z3060 121),Z6900,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z538,Z4674,Z538,Z538⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5345 u90 90),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2408,Z5789,Z2408,Z2408⟩,⟨Z3425,Z7103,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z748 71),(R Z4978 u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1787,(R Z5421 u93 93),Z1787,Z1787⟩,⟨(R u98 Z2605 98),Z6266,(R u98 Z2605 98),(R u98 Z2605 98)⟩,⟨Z3691,(R Z7440 u80 80),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4067 u93 93),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u30 Z1084 30),(R (R Z5136 u84 84) u100 100),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u121 Z2115 121),(R Z5550 u93 93),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2878,Z6795,Z2878,Z2878⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R Z4383 u93 93),(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨(R (R Z1282 u90 90) u93 93),Z5261,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2256,Z5652,Z2256,Z2256⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6939 u80 80),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R Z4920 u84 84),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨Z1588,(R Z5363 u90 90),Z1588,Z1588⟩,⟨Z2437,Z5829,Z2437,Z2437⟩,⟨Z3495,(R Z7198 u80 80),Z3495,Z3495⟩⟩,⟨⟨(R u1 Z827 1),Z5006,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1871,(R Z5443 u100 100),Z1871,Z1871⟩,⟨(R u116 Z2648 116),(R Z6410 u28 28),(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3735,(R Z7512 u28 28),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3789,(R Z7593 u28 28),(R u65 Z20 65)⟩,⟨Z909,Z5056,Z909,Z909⟩,⟨(R u98 Z1968 98),Z5481,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u117 Z2761 117),(R Z6721 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z285,(R Z4191 u90 90),Z285,Z285⟩,⟨(R u7 Z1139 7),(R Z5197 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u98 Z2177 98),(R Z5575 u93 93),(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨(R u121 Z2957 121),Z6838,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z436,(R Z4478 u100 100),Z436,Z436⟩,⟨Z1379,(R Z5314 u90 90),Z1379,Z1379⟩,⟨Z2323,(R Z5692 u100 100),Z2323,Z2323⟩,⟨Z3335,Z7018,Z3335,Z3335⟩⟩,⟨⟨Z657,(R Z4943 u90 90),Z657,Z657⟩,⟨(R u1 Z1674 1),(R Z5385 u90 90),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2481,Z6014,Z2481,Z2481⟩,⟨Z3564,(R Z7294 u80 80),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3854,Z7698,(R u1 Z37 1)⟩,⟨Z942,(R (R (R Z5076 u84 84) u90 90) u100 100),Z942,Z942⟩,⟨(R u71 Z2019 71),(R Z5516 u93 93),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z2818 126),Z6747,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4275 u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1175 71),Z5221,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2219,Z5601,Z2219,Z2219⟩,⟨(R u57 Z3032 57),Z6885,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z514 u12 12),Z4594,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u30 Z1450 30),(R (R Z5332 u90 90) u93 93),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R u126 Z2384 126),Z5754,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3382,(R Z7069 u80 80),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z710 7),Z4965,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u98 Z1757 98),(R Z5405 u90 90),(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6110 u80 80),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3647,(R Z7400 u80 80),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3885,Z7837,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1023,(R (R (R Z5103 u84 84) u93 93) u100 100),Z1023,Z1023⟩,⟨(R u40 Z2054 40),(R Z5534 u93 93),(R u40 Z2054 40),(R u40 Z2054 40)⟩,⟨(R u117 Z2855 117),(R Z6779 u80 80),(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4322 u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1228,Z5239,Z1228,Z1228⟩,⟨Z2239,Z5629,Z2239,Z2239⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6918,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z576 76),Z4726,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1557,(R Z5350 u90 90),Z1557,Z1557⟩,⟨Z2423,Z5794,Z2423,Z2423⟩,⟨Z3441,Z7124,Z3441,Z3441⟩⟩,⟨⟨Z761,Z4986,Z761,Z761⟩,⟨Z1805,(R Z5426 u93 93),Z1805,Z1805⟩,⟨Z2632,(R (R Z6310 u28 28) u80 80),Z2632,Z2632⟩,⟨Z3707,(R Z7457 u80 80),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4094,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1105,(R Z5150 u84 84),Z1105,Z1105⟩,⟨(R u121 Z2123 121),(R Z5554 u93 93),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2908,Z6802,Z2908,Z2908⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R Z4396 u93 93),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨Z1355,Z5270,Z1355,Z1355⟩,⟨Z2271,(R Z5664 u100 100),Z2271,Z2271⟩,⟨Z3255,(R Z6949 u28 28),Z3255,Z3255⟩⟩,⟨⟨Z615,Z4924,Z615,Z615⟩,⟨(R Z1600 u93 93),(R Z5367 u90 90),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2441,Z5844,Z2441,Z2441⟩,⟨Z3503,Z7211,Z3503,Z3503⟩⟩,⟨⟨(R u65 Z845 65),Z5013,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1897 u53 53),(R Z5449 u100 100),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2656,Z6490,Z2656,Z2656⟩,⟨Z3754,(R Z7524 u28 28),Z3754,Z3754⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3762,Z7546,(R u1 Z6 1)⟩,⟨(R u65 Z854 65),Z5022,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u117 Z1909 117),Z5457,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u116 Z2694 116),(R Z6558 u28 28),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4130 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1118,(R Z5165 u84 84),Z1118,Z1118⟩,⟨Z2136,(R Z5560 u93 93),Z2136,Z2136⟩,⟨(R u57 Z2940 57),Z6811,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4416 u93 93),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1365 u28 28),Z5284,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2280,(R Z5671 u100 100),Z2280,Z2280⟩,⟨(R (R Z3260 u125 125) u128 128),Z6967,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z629,Z4929,Z629,Z629⟩,⟨(R Z1605 u93 93),(R Z5373 u90 90),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2449,Z5954,Z2449,Z2449⟩,⟨Z3515,Z7244,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3823,Z7614,(R u65 Z26 65)⟩,⟨(R Z915 u90 90),(R (R Z5061 u84 84) u100 100),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u40 (R u7 Z1984 7) 40),Z5493,(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R (R u117 Z2770 117) u125 125),Z6732,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨Z291,Z4231,Z291,Z291⟩,⟨(R u7 Z1148 7),(R Z5202 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2196,(R Z5586 u93 93),Z2196,Z2196⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6845 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z464 u12 12),(R Z4494 u100 100),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1388,(R Z5320 u90 90),Z1388,Z1388⟩,⟨Z2334,(R Z5707 u100 100),Z2334,Z2334⟩,⟨Z3352,Z7046,Z3352,Z3352⟩⟩,⟨⟨(R u30 Z669 30),(R Z4949 u90 90),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z5391 u90 90),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨(R (R (R Z2506 u80 80) u104 104) u128 128),(R Z6042 u80 80),(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R (R Z2506 u80 80) u104 104) u128 128)⟩,⟨Z3575,(R Z7303 u80 80),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3862,(R Z7740 u28 28),(R u65 Z62 65)⟩,⟨(R Z967 u84 84),(R (R Z5081 u84 84) u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u40 Z2035 40),(R (R Z5522 u93 93) u100 100),(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨Z2834,Z6753,Z2834,Z2834⟩⟩,⟨⟨(R u71 Z320 71),(R Z4286 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1197,(R Z5226 u93 93),Z1197,Z1197⟩,⟨Z2224,Z5608,Z2224,Z2224⟩,⟨(R u121 Z3047 121),Z6890,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u76 Z522 76),Z4638,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R (R Z5338 u90 90) u93 93),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u126 Z2393 126),Z5766,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3390,(R Z7078 u80 80),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z720 7),(R Z4970 u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R u98 Z1762 98) u100 100),(R Z5411 u90 90),(R (R u98 Z1762 98) u100 100),(R (R u98 Z1762 98) u100 100)⟩,⟨(R (R (R (R Z2586 u34 34) u52 52) u54 54) u58 58),Z6154,(R (R (R (R Z2586 u34 34) u52 52) u54 54) u58 58),(R (R (R (R Z2586 u34 34) u52 52) u54 54) u58 58)⟩,⟨Z3661,(R Z7412 u80 80),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3943,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u117 Z1053 117),(R (R Z5114 u84 84) u93 93),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u57 Z2089 57),(R Z5541 u93 93),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2863 117),(R Z6786 u80 80),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u7 Z337 7),Z4358,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1234 u84 84),Z5245,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2244,Z5636,Z2244,Z2244⟩,⟨(R Z3120 u128 128),Z6925,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u76 Z587 76),(R Z4908 u84 84),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1566,(R (R Z5355 u90 90) u100 100),Z1566,Z1566⟩,⟨Z2429,Z5802,Z2429,Z2429⟩,⟨Z3469,Z7154,Z3469,Z3469⟩⟩,⟨⟨(R Z783 u12 12),(R Z4992 u100 100),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1816 u100 100),Z5433,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u116 Z2640 116),(R Z6362 u28 28),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3716,(R Z7476 u80 80),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3778,(R Z7568 u28 28),(R u1 Z13 1)⟩,⟨Z866,Z5036,Z866,Z866⟩,⟨Z1924,Z5463,Z1924,Z1924⟩,⟨(R u116 (R Z2714 u84 84) 116),Z6714,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4142 u84 84) u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1126 u94 94),(R Z5181 u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R (R Z2160 u34 34) u58 58),(R Z5565 u93 93),(R (R Z2160 u34 34) u58 58),(R (R Z2160 u34 34) u58 58)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6817,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4423 u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1372,Z5293,Z1372,Z1372⟩,⟨(R Z2289 u100 100),(R Z5678 u100 100),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3318,Z6985,Z3318,Z3318⟩⟩,⟨⟨(R Z649 u93 93),Z4936,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z5377 u90 90),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨Z2453,(R Z5970 u80 80),Z2453,Z2453⟩,⟨Z3524,Z7258,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3828,(R Z7633 u28 28),(R u65 Z30 65)⟩,⟨Z924,(R Z5067 u84 84),Z924,Z924⟩,⟨(R u7 Z1992 7),(R (R Z5509 u93 93) u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u117 Z2806 117) 126),Z6737,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨Z296,(R (R Z4259 u90 90) u93 93),Z296,Z296⟩,⟨(R u71 Z1163 71),(R Z5207 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2207,(R Z5591 u100 100),Z2207,Z2207⟩,⟨(R u57 Z3019 57),Z6863,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u76 Z477 76),Z4526,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1392,(R Z5325 u90 90),Z1392,Z1392⟩,⟨(R Z2344 u125 125),Z5731,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3359,Z7056,Z3359,Z3359⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z4953,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u65 Z1703 65),(R Z5396 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6062 u28 28),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3609,(R Z7353 u28 28),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3868,(R Z7755 u28 28),(R u65 Z66 65)⟩,⟨Z973,(R (R Z5086 u84 84) u90 90),Z973,Z973⟩,⟨(R u40 Z2044 40),(R (R Z5526 u93 93) u100 100),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R Z2848 u53 53),Z6761,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4295 u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1207,(R Z5230 u93 93),Z1207,Z1207⟩,⟨Z2232,Z5616,Z2232,Z2232⟩,⟨(R u121 Z3057 121),Z6895,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u76 Z529 76),Z4666,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5342 u90 90),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2402,Z5773,Z2402,Z2402⟩,⟨Z3417,Z7091,Z3417,Z3417⟩⟩,⟨⟨(R u71 Z742 71),(R Z4974 u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1768,(R Z5418 u93 93),Z1768,Z1768⟩,⟨(R u116 (R u98 Z2598 98) 116),Z6206,(R u116 (R u98 Z2598 98) 116),(R u116 (R u98 Z2598 98) 116)⟩,⟨Z3672,(R Z7427 u80 80),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z157,(R Z4050 u84 84),Z157,Z157⟩,⟨Z1077,(R Z5125 u84 84),Z1077,Z1077⟩,⟨(R u57 Z2097 57),(R Z5546 u93 93),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z2868,(R Z6792 u80 80),Z2868,Z2868⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R (R Z4375 u93 93) u100 100),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨(R u57 Z1248 57),(R Z5251 u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2250,Z5644,Z2250,Z2250⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z6934 u80 80),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R Z4914 u84 84),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨Z1584,(R (R Z5360 u90 90) u100 100),Z1584,Z1584⟩,⟨Z2433,Z5822,Z2433,Z2433⟩,⟨Z3475,Z7179,Z3475,Z3475⟩⟩,⟨⟨(R u1 Z817 1),(R Z5000 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1827,Z5438,Z1827,Z1827⟩,⟨(R u116 Z2645 116),Z6386,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3725,Z7497,Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3784,(R Z7588 u28 28),(R u1 Z17 1)⟩,⟨Z882,Z5044,Z882,Z882⟩,⟨(R u98 Z1956 98),Z5472,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R u116 (R (R Z2718 u84 84) u100 100) 116),Z6718,(R u116 (R (R Z2718 u84 84) u100 100) 116),(R u116 (R (R Z2718 u84 84) u100 100) 116)⟩⟩,⟨⟨Z268,(R Z4162 u84 84),Z268,Z268⟩,⟨(R u7 Z1132 7),(R (R Z5194 u90 90) u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u98 Z2167 98),(R Z5570 u93 93),(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨(R u121 Z2953 121),Z6832,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4472 u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1376,Z5301,Z1376,Z1376⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5686 u100 100),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3326,(R Z6998 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z653,(R (R Z4940 u90 90) u100 100),Z653,Z653⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R Z5382 u90 90),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨(R u40 Z2463 40),(R Z5990 u28 28),(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3545,Z7274,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3835,(R Z7690 u28 28),(R u65 Z34 65)⟩,⟨Z935,(R (R Z5073 u84 84) u90 90),Z935,Z935⟩,⟨(R u7 Z1997 7),(R Z5513 u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z2813 126),Z6742,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4267 u90 90) u100 100),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1171 71),Z5215,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2212,(R Z5597 u100 100),Z2212,Z2212⟩,⟨(R u57 Z3029 57),Z6878,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z491 u90 90),Z4564,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u76 Z1430 76),(R (R Z5329 u90 90) u93 93),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u126 Z2377 126),Z5750,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3376,Z7061,Z3376,Z3376⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z4960,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R u98 Z1746 98),(R Z5401 u90 90),(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨(R u121 Z2547 121),Z6098,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3642,Z7380,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3882,Z7779,(R u98 (R u65 Z70 65) 98)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5096 u84 84),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u40 Z2050 40),(R (R Z5531 u93 93) u100 100),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u117 Z2852 117),(R Z6769 u28 28),(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4311 u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1222,(R Z5235 u100 100),Z1222,Z1222⟩,⟨Z2236,Z5624,Z2236,Z2236⟩,⟨Z3071,Z6901,Z3071,Z3071⟩⟩,⟨⟨Z545,Z4698,Z545,Z545⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5346 u90 90),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2409,Z5790,Z2409,Z2409⟩,⟨Z3427,Z7111,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z749 71),(R Z4979 u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1788,(R Z5422 u93 93),Z1788,Z1788⟩,⟨Z2613,(R Z6294 u80 80),Z2613,Z2613⟩,⟨Z3692,(R (R Z7444 u28 28) u80 80),Z3692,Z3692⟩⟩⟩,⟨⟨⟨Z164,(R Z4068 u93 93),Z164,Z164⟩,⟨Z1088,(R Z5141 u84 84),Z1088,Z1088⟩,⟨(R u121 Z2117 121),(R Z5551 u93 93),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u40 Z2888 40),(R Z6796 u28 28),(R u40 Z2888 40),(R u40 Z2888 40)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4384 u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u30 Z1305 30),Z5265,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2259,(R Z5653 u100 100),Z2259,Z2259⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6942 u80 80),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R Z4921 u90 90),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨Z1589,(R Z5364 u90 90),Z1589,Z1589⟩,⟨Z2438,Z5835,Z2438,Z2438⟩,⟨Z3498,Z7204,Z3498,Z3498⟩⟩,⟨⟨(R u1 Z830 1),Z5007,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1893,(R Z5444 u100 100),Z1893,Z1893⟩,⟨(R u116 Z2649 116),Z6422,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3737,Z7515,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3792,(R Z7594 u28 28),(R u65 Z21 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5057 u84 84) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u98 Z1969 98),Z5485,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R u117 Z2764 117),Z6724,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z287,(R Z4192 u90 90),Z287,Z287⟩,⟨(R u7 Z1141 7),(R Z5198 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u98 Z2180 98),(R Z5576 u93 93),(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨(R u121 Z2961 121),(R Z6839 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z440,(R Z4485 u100 100),Z440,Z440⟩,⟨Z1381,(R (R Z5315 u90 90) u100 100),Z1381,Z1381⟩,⟨Z2325,(R Z5699 u100 100),Z2325,Z2325⟩,⟨Z3337,Z7019,Z3337,Z3337⟩⟩,⟨⟨(R u30 Z658 30),(R Z4944 u90 90),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u1 Z1675 1),(R Z5387 u90 90),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2501 u104 104) u128 128),Z6018,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3568,(R Z7295 u80 80),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3858,Z7714,(R u1 Z38 1)⟩,⟨Z943,(R (R Z5077 u84 84) u90 90),Z943,Z943⟩,⟨(R u71 Z2021 71),(R Z5518 u93 93),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2825,Z6748,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z316 7),(R Z4276 u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1182,(R Z5222 u93 93),Z1182,Z1182⟩,⟨Z2220,Z5603,Z2220,Z2220⟩,⟨(R u57 Z3033 57),(R Z6886 u80 80),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z515 u12 12),Z4602,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u30 Z1455 30),(R (R Z5333 u90 90) u93 93),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R u126 Z2386 126),Z5755,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3384,(R Z7070 u80 80),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z713 7),(R Z4966 u93 93),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u98 Z1758 98),(R Z5406 u90 90),(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨Z2560,Z6114,Z2560,Z2560⟩,⟨Z3649,(R (R Z7401 u28 28) u80 80),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3903 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1044,(R (R Z5104 u84 84) u93 93),Z1044,Z1044⟩,⟨(R u40 Z2055 40),(R Z5535 u93 93),(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨Z2856,(R Z6780 u80 80),Z2856,Z2856⟩⟩,⟨⟨(R u71 Z333 71),Z4334,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1229 u84 84),Z5240,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2240,Z5630,Z2240,Z2240⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6919,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z580 76),(R Z4904 u84 84),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1558,(R Z5351 u90 90),Z1558,Z1558⟩,⟨Z2425,Z5796,Z2425,Z2425⟩,⟨Z3443,(R Z7130 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z774,Z4988,Z774,Z774⟩,⟨Z1808,(R Z5428 u93 93),Z1808,Z1808⟩,⟨Z2633,(R Z6322 u80 80),Z2633,Z2633⟩,⟨Z3708,(R Z7458 u80 80),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4099,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1106,(R Z5151 u84 84),Z1106,Z1106⟩,⟨(R u121 Z2125 121),(R Z5556 u93 93),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u116 Z2911 116),Z6803,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z387,(R Z4399 u93 93),Z387,Z387⟩,⟨Z1358,Z5271,Z1358,Z1358⟩,⟨(R u76 Z2272 76),(R Z5665 u100 100),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3256,Z6952,Z3256,Z3256⟩⟩,⟨⟨Z620,(R Z4925 u100 100),Z620,Z620⟩,⟨(R Z1601 u93 93),(R Z5368 u90 90),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2443,Z5845,Z2443,Z2443⟩,⟨Z3505,(R Z7217 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z847 65),Z5018,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1899,(R Z5452 u100 100),Z1899,Z1899⟩,⟨Z2658,Z6518,Z2658,Z2658⟩,⟨Z3756,(R Z7527 u28 28),Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3763,Z7548,(R u1 Z7 1)⟩,⟨(R u65 Z856 65),Z5027,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u117 Z1911 117),Z5459,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u116 Z2697 116),Z6638,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4131 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1121,(R Z5170 u84 84),Z1121,Z1121⟩,⟨Z2140,(R Z5561 u93 93),Z2140,Z2140⟩,⟨(R u57 Z2941 57),Z6812,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4419 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1368,Z5285,Z1368,Z1368⟩,⟨(R u76 Z2281 76),(R Z5672 u100 100),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z6972 u28 28),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z632,Z4930,Z632,Z632⟩,⟨Z1606,(R Z5374 u90 90),Z1606,Z1606⟩,⟨Z2450,Z5958,Z2450,Z2450⟩,⟨Z3517,Z7245,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3824,Z7615,(R u65 Z27 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5062 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u40 (R u7 Z1986 7) 40),Z5498,(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z6733 u80 80),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨Z293,(R Z4254 u90 90),Z293,Z293⟩,⟨(R u7 Z1149 7),(R Z5203 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2198,(R Z5587 u100 100),Z2198,Z2198⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6847 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4502 u100 100),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1389,(R Z5321 u90 90),Z1389,Z1389⟩,⟨Z2336,Z5716,Z2336,Z2336⟩,⟨Z3353,Z7049,Z3353,Z3353⟩⟩,⟨⟨Z683,(R Z4950 u90 90),Z683,Z683⟩,⟨(R u65 Z1698 65),(R Z5392 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2507,Z6046,Z2507,Z2507⟩,⟨Z3577,Z7316,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3863,(R Z7748 u28 28),(R u65 Z63 65)⟩,⟨(R Z968 u84 84),(R (R Z5082 u84 84) u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u40 Z2036 40),(R (R Z5523 u93 93) u100 100),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨Z2842,(R Z6754 u28 28),Z2842,Z2842⟩⟩,⟨⟨(R u71 Z321 71),(R Z4288 u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1200,(R Z5227 u93 93),Z1200,Z1200⟩,⟨Z2226,Z5610,Z2226,Z2226⟩,⟨(R u121 Z3048 121),(R Z6891 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z523 76),Z4650,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R (R Z5339 u90 90) u93 93),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u126 Z2394 126),Z5768,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3412,Z7084,Z3412,Z3412⟩⟩,⟨⟨(R u7 Z722 7),(R Z4971 u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u98 Z1763 98),(R Z5415 u90 90),(R u98 Z1763 98),(R u98 Z1763 98)⟩,⟨(R u116 (R u98 Z2589 98) 116),Z6178,(R u116 (R u98 Z2589 98) 116),(R u116 (R u98 Z2589 98) 116)⟩,⟨Z3663,(R (R Z7413 u28 28) u80 80),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3947,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u117 Z1056 117),(R Z5119 u84 84),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u57 Z2091 57),(R Z5542 u93 93),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u117 Z2864 117),(R Z6787 u80 80),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),Z4360,(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨Z1235,Z5246,Z1235,Z1235⟩,⟨Z2245,Z5637,Z2245,Z2245⟩,⟨(R u126 Z3204 126),Z6928,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z4909 u84 84) u100 100),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1569,(R (R Z5356 u90 90) u100 100),Z1569,Z1569⟩,⟨Z2430,Z5806,Z2430,Z2430⟩,⟨Z3470,Z7155,Z3470,Z3470⟩⟩,⟨⟨(R Z784 u12 12),(R Z4995 u100 100),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1817,Z5434,Z1817,Z1817⟩,⟨(R u116 Z2642 116),Z6366,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3718,(R Z7483 u80 80),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3780,(R Z7578 u28 28),(R u1 Z14 1)⟩,⟨Z875,Z5037,Z875,Z875⟩,⟨(R u40 Z1928 40),Z5466,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u116 (R (R Z2715 u84 84) u100 100) 116),Z6715,(R u116 (R (R Z2715 u84 84) u100 100) 116),(R u116 (R (R Z2715 u84 84) u100 100) 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4146 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1127 u94 94),(R Z5182 u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R (R Z2161 u34 34) u46 46) u58 58),(R Z5566 u93 93),(R (R (R Z2161 u34 34) u46 46) u58 58),(R (R (R Z2161 u34 34) u46 46) u58 58)⟩,⟨(R u121 Z2949 121),Z6818,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4442,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1373,Z5295,Z1373,Z1373⟩,⟨Z2295,(R Z5679 u100 100),Z2295,Z2295⟩,⟨Z3319,Z6988,Z3319,Z3319⟩⟩,⟨⟨(R Z650 u93 93),(R Z4937 u90 90),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5379 u90 90),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2454,Z5974,Z2454,Z2454⟩,⟨Z3525,Z7261,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3829,Z7639,(R u65 Z31 65)⟩,⟨Z926,(R Z5070 u84 84),Z926,Z926⟩,⟨(R u7 Z1993 7),(R Z5510 u93 93),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z6738 u28 28),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨Z298,(R (R Z4260 u90 90) u93 93),Z298,Z298⟩,⟨(R u71 Z1165 71),(R Z5208 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2208,(R Z5593 u100 100),Z2208,Z2208⟩,⟨(R u57 Z3020 57),Z6865,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z479 76),Z4542,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1393,(R Z5326 u90 90),Z1393,Z1393⟩,⟨(R Z2345 u125 125),Z5733,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3372,Z7057,Z3372,Z3372⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z4954 u100 100),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R u65 Z1704 65),(R Z5397 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2541 121),Z6074,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3610,(R Z7355 u28 28),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3875,(R Z7758 u28 28),(R u65 Z67 65)⟩,⟨Z976,(R (R Z5087 u84 84) u90 90),Z976,Z976⟩,⟨(R u40 Z2047 40),(R (R Z5527 u93 93) u100 100),(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R Z2849 u53 53),Z6763,(R Z2849 u53 53),(R Z2849 u53 53)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4303 u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1210,(R Z5232 u93 93),Z1210,Z1210⟩,⟨Z2233,Z5617,Z2233,Z2233⟩,⟨(R u121 Z3058 121),Z6897,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z531,Z4667,Z531,Z531⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5343 u90 90),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2404,Z5777,Z2404,Z2404⟩,⟨Z3422,(R Z7097 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z745 71),(R Z4976 u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1770,(R (R Z5419 u93 93) u100 100),Z1770,Z1770⟩,⟨(R u116 Z2599 116),Z6218,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3689,(R (R Z7434 u28 28) u80 80),Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z160,(R Z4059 u90 90),Z160,Z160⟩,⟨Z1079,(R Z5126 u84 84),Z1079,Z1079⟩,⟨(R u57 Z2099 57),(R Z5548 u93 93),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2869,Z6793,Z2869,Z2869⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4376 u93 93) u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1276 121),(R Z5253 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2253,Z5646,Z2253,Z2253⟩,⟨Z3211,(R (R Z6936 u28 28) u80 80),Z3211,Z3211⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R Z4915 u84 84),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨Z1585,(R (R Z5361 u90 90) u100 100),Z1585,Z1585⟩,⟨Z2434,Z5823,Z2434,Z2434⟩,⟨Z3488,(R Z7193 u80 80),Z3488,Z3488⟩⟩,⟨⟨(R u1 Z821 1),(R Z5001 u100 100),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u40 Z1836 40),Z5440,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u116 Z2646 116),Z6390,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3729,(R Z7502 u28 28),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3786,(R Z7590 u28 28),(R u1 Z18 1)⟩,⟨Z887,Z5046,Z887,Z887⟩,⟨(R u98 Z1957 98),Z5474,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u117 Z2757 117),Z6719,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨Z269,(R Z4172 u84 84),Z269,Z269⟩,⟨(R u7 Z1135 7),(R Z5195 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u98 Z2171 98),(R Z5571 u93 93),(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R u121 Z2955 121),Z6835,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4474 u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1377,Z5302,Z1377,Z1377⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5688 u100 100),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3328,Z7002,Z3328,Z3328⟩⟩,⟨⟨Z654,(R Z4941 u90 90),Z654,Z654⟩,⟨Z1659,(R Z5383 u90 90),Z1659,Z1659⟩,⟨(R u40 Z2472 40),Z5994,(R u40 Z2472 40),(R u40 Z2472 40)⟩,⟨Z3547,Z7275,Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z35,Z3837,(R Z7693 u28 28),Z35⟩,⟨Z938,(R (R (R Z5074 u84 84) u90 90) u93 93),Z938,Z938⟩,⟨(R u71 Z2016 71),(R Z5514 u93 93),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z2815 126),Z6744,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4268 u90 90) u100 100),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1172 71),Z5216,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2216,Z5598,Z2216,Z2216⟩,⟨(R u57 Z3030 57),Z6880,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z493,Z4570,Z493,Z493⟩,⟨(R u76 Z1439 76),(R (R Z5330 u90 90) u93 93),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u126 Z2380 126),Z5751,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3378,Z7064,Z3378,Z3378⟩⟩,⟨⟨Z705,Z4961,Z705,Z705⟩,⟨(R u98 Z1755 98),(R Z5402 u90 90),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u121 Z2548 121),Z6102,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3644,Z7392,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3883,Z7791,(R u98 (R u65 Z71 65) 98)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z5101 u84 84),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u40 Z2052 40),(R Z5532 u93 93),(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨(R u117 Z2853 117),Z6772,(R u117 Z2853 117),(R u117 Z2853 117)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4315 u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1223,Z5236,Z1223,Z1223⟩,⟨Z2237,Z5625,Z2237,Z2237⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6910,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z574 76),Z4702,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1553,(R Z5347 u90 90),Z1553,Z1553⟩,⟨Z2413,Z5791,Z2413,Z2413⟩,⟨Z3428,(R Z7118 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z751 71),Z4983,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1790,(R Z5424 u93 93),Z1790,Z1790⟩,⟨Z2625,(R Z6298 u80 80),Z2625,Z2625⟩,⟨Z3694,(R (R Z7446 u28 28) u80 80),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4082,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z1099 u54 54),(R Z5146 u84 84),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u121 Z2119 121),(R Z5552 u93 93),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6797,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4391 u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5266,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2264 u12 12),(R Z5661 u100 100),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6946,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z599,Z4922,Z599,Z599⟩,⟨Z1597,(R Z5365 u90 90),Z1597,Z1597⟩,⟨Z2439,Z5841,Z2439,Z2439⟩,⟨Z3500,(R Z7205 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u65 Z840 65),Z5009,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1894 u53 53),(R Z5446 u100 100),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2651,Z6434,Z2651,Z2651⟩,⟨Z3750,Z7518,Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3818,(R Z7596 u28 28),(R u65 Z22 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5058 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1974 u104 104),Z5488,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R u117 Z2766 117) u125 125),Z6727,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨Z288,(R Z4197 u93 93),Z288,Z288⟩,⟨(R u7 Z1143 7),(R Z5199 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2185,(R Z5579 u93 93),Z2185,Z2185⟩,⟨(R u121 Z2962 121),(R Z6841 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z459,(R Z4486 u100 100),Z459,Z459⟩,⟨Z1384,(R Z5316 u90 90),Z1384,Z1384⟩,⟨Z2326,(R Z5701 u100 100),Z2326,Z2326⟩,⟨Z3339,Z7031,Z3339,Z3339⟩⟩,⟨⟨Z663,(R Z4945 u90 90),Z663,Z663⟩,⟨(R u98 (R u65 Z1689 65) 98),(R Z5388 u90 90),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨(R (R Z2503 u80 80) u128 128),Z6026,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3570,(R (R Z7297 u28 28) u80 80),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3859,Z7715,(R u1 Z40 1)⟩,⟨Z958,(R (R Z5078 u84 84) u90 90),Z958,Z958⟩,⟨(R u71 Z2022 71),(R Z5519 u93 93),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2830,(R Z6749 u80 80),Z2830,Z2830⟩⟩,⟨⟨(R u7 Z317 7),(R Z4279 u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1191,(R (R Z5223 u93 93) u100 100),Z1191,Z1191⟩,⟨Z2221,Z5605,Z2221,Z2221⟩,⟨(R u57 Z3034 57),Z6887,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z517 u12 12),Z4610,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1461,(R (R Z5334 u90 90) u93 93),Z1461,Z1461⟩,⟨(R u126 Z2388 126),Z5759,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3385,(R (R Z7072 u28 28) u80 80),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4967 u93 93) u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R u98 Z1759 98) u100 100),(R Z5407 u90 90),(R (R u98 Z1759 98) u100 100),(R (R u98 Z1759 98) u100 100)⟩,⟨(R (R (R (R Z2581 u34 34) u52 52) u54 54) u58 58),Z6118,(R (R (R (R Z2581 u34 34) u52 52) u54 54) u58 58),(R (R (R (R Z2581 u34 34) u52 52) u54 54) u58 58)⟩,⟨Z3651,(R Z7404 u80 80),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3915,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1046 u53 53),(R (R Z5108 u84 84) u93 93),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u40 Z2056 40),(R Z5536 u93 93),(R u40 Z2056 40),(R u40 Z2056 40)⟩,⟨Z2859,(R Z6782 u80 80),Z2859,Z2859⟩⟩,⟨⟨Z334,Z4342,Z334,Z334⟩,⟨(R Z1230 u84 84),Z5241,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2241,Z5631,Z2241,Z2241⟩,⟨(R u116 Z3105 116),Z6920,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z4905 u84 84) u90 90),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1560,(R (R Z5352 u90 90) u100 100),Z1560,Z1560⟩,⟨Z2426,Z5799,Z2426,Z2426⟩,⟨Z3445,Z7138,Z3445,Z3445⟩⟩,⟨⟨(R Z779 u12 12),Z4989,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1813 u100 100),(R Z5429 u93 93),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2634 u52 52),(R Z6334 u80 80),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3710,(R Z7470 u80 80),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z194,Z4114,Z194,Z194⟩,⟨Z1108,(R Z5155 u84 84),Z1108,Z1108⟩,⟨(R u121 Z2126 121),(R Z5557 u93 93),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u116 Z2917 116),Z6807,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4403 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1361,Z5272,Z1361,Z1361⟩,⟨Z2274,(R Z5667 u100 100),Z2274,Z2274⟩,⟨Z3257,Z6955,Z3257,Z3257⟩⟩,⟨⟨Z621,Z4926,Z621,Z621⟩,⟨(R Z1602 u93 93),(R Z5370 u90 90),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2444,Z5850,Z2444,Z2444⟩,⟨Z3506,Z7220,Z3506,Z3506⟩⟩,⟨⟨(R u65 Z849 65),Z5019,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u117 Z1900 117),(R Z5453 u100 100),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2659,(R Z6534 u28 28),Z2659,Z2659⟩,⟨Z3757,(R Z7528 u28 28),Z3757,Z3757⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37012 ok37012)
