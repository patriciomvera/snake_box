import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s32470 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 6641530511643681980440) (lf 114362765934666) (lf 90117)) (node (lf 56628540203047) (lf 131952938975276) (lf 56628540203047) (lf 56628540203047)) (node (lf 14027399305) (lf 8486484164185122619456) (lf 14027399305) (lf 14027399305)) (node (lf 7986798647) (lf 138001058758704) (lf 7986798647) (lf 7986798647))) (node (node (lf 139271) (lf 864774699795087384) (lf 139271) (lf 139271)) (node (lf 3154468903) (lf 900818886621462580) (lf 3154468903) (lf 3154468903)) (node (lf 1728709) (lf 1026943867054456908) (lf 1728709) (lf 1728709)) (node (lf 3260687) (lf 8191047997842755108872) (lf 3260687) (lf 3260687))) (node (node (lf 1253401) (lf 6715425576528734748700) (lf 1253401) (lf 1253401)) (node (lf 105015642742935) (lf 900819989488533558) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510338081) (lf 1080987064327864416) (lf 6510338081) (lf 6510338081)) (node (lf 3211591) (lf 7674566191972782178324) (lf 3211591) (lf 3211591))) (node (node (lf 35736342732825) (lf 1116978477548535836) (lf 35736342732825) (lf 35736342732825)) (node (lf 9445602263833815416992) (lf 15033172044) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1957999) (lf 1130512368188047382) (lf 1957999) (lf 1957999)) (node (lf 864776894657298443) (lf 104464611000356) (lf 864776894657298443) (lf 864776894657298443)))) (node (node (node (lf 872488965) (lf 6715389545532692463640) (lf 872488965) (lf 872488965)) (node (lf 12416589989) (lf 8043744281021662281772) (lf 12416589989) (lf 12416589989)) (node (lf 44535388921925) (lf 1080969471202246720) (lf 44535388921925) (lf 44535388921925)) (node (lf 17249018041) (lf 1130514569895690302) (lf 17249018041) (lf 17249018041))) (node (node (lf 1543675923) (lf 1080947480969445400) (lf 1543675923) (lf 1543675923)) (node (lf 11216124835161333678096) (lf 8412679166894570913844) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14430036119) (lf 1117024657037197388) (lf 14430036119) (lf 14430036119)) (node (lf 3326235) (lf 104462731952136) (lf 3326235) (lf 3326235))) (node (node (lf 101715094446217) (lf 7896026204447548293148) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953526453) (lf 9150548930943806783542) (lf 12953526453) (lf 12953526453)) (node (lf 15504023779) (lf 1130485978969063432) (lf 15504023779) (lf 15504023779)) (node (lf 3178845) (lf 87970996813846) (lf 3178845) (lf 3178845))) (node (node (lf 15101075617) (lf 981870489130188828) (lf 15101075617) (lf 15101075617)) (node (lf 55530236715075) (lf 125358956118106) (lf 55530236715075) (lf 55530236715075)) (node (lf 16108085478) (lf 1130517866014703642) (lf 16108085478) (lf 16108085478)) (node (lf 12214255627) (lf 891813893100847152) (lf 12214255627) (lf 12214255627)))) (node (node (node (lf 11074183301) (lf 8486313005409049673752) (lf 11074183301) (lf 11074183301)) (node (lf 10994736874783047434250) (lf 7084369478396991160372) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 7449731147) (lf 8486484168583169130568) (lf 7449731147) (lf 7449731147)) (node (lf 17249018049) (lf 1130525566220091472) (lf 17249018049) (lf 17249018049))) (node (node (lf 29139004465171) (lf 8412724187497681911832) (lf 29139004465171) (lf 29139004465171)) (node (lf 1482805) (lf 1035926878798266420) (lf 1482805) (lf 1482805)) (node (lf 6376087627) (lf 8855464093750886432854) (lf 6376087627) (lf 6376087627)) (node (lf 3522861) (lf 7674539165976971395084) (lf 3522861) (lf 3522861))) (node (node (lf 18143888236565) (lf 10469851164) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738356211759) (lf 1026920779055136822) (lf 35738356211759) (lf 35738356211759)) (node (lf 125909249589412) (lf 1130484879725854732) (lf 125909249589412) (lf 125909249589412)) (node (lf 3441003) (lf 7674755344256643710998) (lf 3441003) (lf 3441003))) (node (node (lf 11476983971) (lf 1116978477548781596) (lf 11476983971) (lf 11476983971)) (node (lf 47834058006599) (lf 15435907174) (lf 47834058006599) (lf 47834058006599)) (node (lf 1153054011731837136) (lf 1130534359092019232) (lf 1153054011731837136) (lf 1153054011731837136)) (node (lf 15033171979) (lf 13154844740) (lf 15033171979) (lf 15033171979)))) (node (node (node (lf 109961364447364) (lf 123155503644696) (lf 109961364447364) (lf 109961364447364)) (node (lf 103915460059301) (lf 125356405981236) (lf 103915460059301) (lf 103915460059301)) (node (lf 16107839688) (lf 1117002667207360584) (lf 16107839688) (lf 16107839688)) (node (lf 3514795) (lf 8191020976244990836744) (lf 3514795) (lf 3514795))) (node (node (lf 6641530511650192507012) (lf 83571340296216) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 846777897163456660) (lf 864791189114060854) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 53332690034775) (lf 8855464095949909688410) (lf 53332690034775) (lf 53332690034775)) (node (lf 3522871) (lf 7231979437793722482700) (lf 3522871) (lf 3522871))) (node (node (lf 846764701413228684) (lf 7896107269240841109532) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 106115691421873) (lf 12885770304) (lf 106115691421873) (lf 106115691421873)) (node (lf 135805189808295) (lf 1130493676355878932) (lf 135805189808295) (lf 135805189808295)) (node (lf 3449251) (lf 936849888300892192) (lf 3449251) (lf 3449251))) (node (node (lf 99517413499043) (lf 7379517379178834346028) (lf 99517413499043) (lf 99517413499043)) (node (lf 44535120453701) (lf 9150485886046581620800) (lf 44535120453701) (lf 44535120453701)) (node (lf 2056419) (lf 1130512369261789222) (lf 2056419) (lf 2056419)) (node (lf 123151745384459) (lf 107764890763326) (lf 123151745384459) (lf 123151745384459))))) (node (node (node (node (lf 286731) (lf 7379400274593406222360) (lf 130856782774366) (lf 286731)) (node (lf 10847144912193109417990) (lf 8043645201829859950636) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 58829040083011) (lf 8412724209487914467392) (lf 58829040083011) (lf 58829040083011)) (node (lf 16712130743) (lf 1130525564072607792) (lf 16712130743) (lf 16712130743))) (node (node (lf 9961593105863934033926) (lf 8412616101106624823320) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 7449468967) (lf 8855337974269622157364) (lf 7449468967) (lf 7449468967)) (node (lf 14094467220) (lf 1117015860944044108) (lf 14094467220) (lf 14094467220)) (node (lf 3277077) (lf 87970057289736) (lf 3277077) (lf 3277077))) (node (node (lf 18143619751945) (lf 810733699934355484) (lf 18143619751945) (lf 18143619751945)) (node (lf 9076653869361651925158) (lf 1026920777310109750) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 17248821471) (lf 125352782151780) (lf 17248821471) (lf 17248821471)) (node (lf 3408201) (lf 936849887495585812) (lf 3408201) (lf 3408201))) (node (node (lf 53328528744465) (lf 8412679153700431380508) (lf 53328528744465) (lf 53328528744465)) (node (lf 5033746499) (lf 16107044940) (lf 5033746499) (lf 5033746499)) (node (lf 62129856929839) (lf 16845553686) (lf 62129856929839) (lf 62129856929839)) (node (lf 85769020735499) (lf 12349390886) (lf 85769020735499) (lf 85769020735499)))) (node (node (node (lf 1409392645) (lf 8264916047727113371672) (lf 1409392645) (lf 1409392645)) (node (lf 828759099600830600) (lf 9150548925446248644652) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 42336231399437) (lf 981894675969966152) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056429) (lf 1130534361105285182) (lf 2056429) (lf 2056429))) (node (node (lf 10134659219) (lf 8265105198911463276568) (lf 10134659219) (lf 10134659219)) (node (lf 16174817457) (lf 8265123228703135580212) (lf 16174817457) (lf 16174817457)) (node (lf 2040023) (lf 8412697199984778100822) (lf 2040023) (lf 2040023)) (node (lf 3277089) (lf 108860778528776) (lf 3277089) (lf 3277089))) (node (node (lf 12416458905) (lf 8486322014807327686684) (lf 12416458905) (lf 12416458905)) (node (lf 16711622837) (lf 8486484158687564480566) (lf 16711622837) (lf 16711622837)) (node (lf 15504007331) (lf 1130494775062216712) (lf 15504007331) (lf 15504007331)) (node (lf 3318163) (lf 855785094336987158) (lf 3318163) (lf 3318163))) (node (node (lf 1008911880453062808) (lf 8855446047466539712540) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 11953832472922519257092) (lf 14630764634) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1974385) (lf 1130493677161185312) (lf 1974385) (lf 1974385)) (node (lf 1026920777309929479) (lf 114361021104176) (lf 1026920777309929479) (lf 1026920777309929479)))) (node (node (node (lf 188423) (lf 7084369463003828371480) (lf 188423) (lf 188423)) (node (lf 11544125602) (lf 8043600170231632674868) (lf 11544125602) (lf 11544125602)) (node (lf 1712209) (lf 981894678385999944) (lf 1712209) (lf 1712209)) (node (lf 1157561459784024256) (lf 16846274670) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 10182728842672787832836) (lf 9150593950447406153752) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1387137825643986964) (lf 109963377180726) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122610245001371) (lf 1080981565830152278) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260721) (lf 828752500785184780) (lf 3260721) (lf 3260721))) (node (node (lf 18143888187405) (lf 7379562406379015110684) (lf 18143888187405) (lf 18143888187405)) (node (lf 1432213955031851054) (lf 1080963973644107830) (lf 1432213955031851054) (lf 1432213955031851054)) (node (lf 65428391780391) (lf 1130493675819008012) (lf 65428391780391) (lf 65428391780391)) (node (lf 3309935) (lf 7674566195271317061658) (lf 3309935) (lf 3309935))) (node (node (lf 15235113123) (lf 1116978477951549468) (lf 15235113123) (lf 15235113123)) (node (lf 98530627489893313900199942) (lf 16107044970) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1153054011731607728) (lf 138001058660388) (lf 1153054011731607728) (lf 1153054011731607728)) (node (lf 868363) (lf 1071965575314260038) (lf 868363) (lf 868363)))) (node (node (node (lf 614411) (lf 131951596797976) (lf 614411) (lf 614411)) (node (lf 103915460010125) (lf 136351522422836) (lf 103915460010125) (lf 103915460010125)) (node (lf 6107619411) (lf 1035945568885194828) (lf 6107619411) (lf 6107619411)) (node (lf 3211529) (lf 828744803935240200) (lf 3211529) (lf 3211529))) (node (node (lf 47832446984211) (lf 6641602571436743295004) (lf 47832446984211) (lf 47832446984211)) (node (lf 34638307581975) (lf 8412580088802280210486) (lf 34638307581975) (lf 34638307581975)) (node (lf 69825364451407) (lf 1035947769519194202) (lf 69825364451407) (lf 69825364451407)) (node (lf 3350935) (lf 130851279847436) (lf 3350935) (lf 3350935))) (node (node (lf 1319063) (lf 8486403079600620503068) (lf 1319063) (lf 1319063)) (node (lf 141300197744817) (lf 13422395464) (lf 141300197744817) (lf 141300197744817)) (node (lf 1108012517094375590) (lf 1130507970007253012) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3187075) (lf 104464342564896) (lf 3187075) (lf 3187075))) (node (node (lf 11611185285) (lf 8412535047308448284716) (lf 11611185285) (lf 11611185285)) (node (lf 1477224663142154308) (lf 1026926274868248640) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 1859763) (lf 16845684774) (lf 1859763) (lf 1859763)) (node (lf 1026938369496236043) (lf 114361960628286) (lf 1026938369496236043) (lf 1026938369496236043))))) (node (node (node (node (lf 1204357) (lf 8264843990133075312664) (lf 1204357) (lf 1204357)) (node (lf 15503646887) (lf 8486403088396713525292) (lf 15503646887) (lf 15503646887)) (node (lf 99739700883462732043010058) (lf 1008911878103760960) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1117028512710705334) (lf 138001998348358) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 5435957261) (lf 9150485864056349065240) (lf 5435957261) (lf 5435957261)) (node (lf 62126769446959) (lf 981883680853688372) (lf 62126769446959) (lf 62126769446959)) (node (lf 12618104422856248672326) (lf 1080989262411497548) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3277079) (lf 936849886690279432) (lf 3277079) (lf 3277079))) (node (node (lf 1261025489527668744) (lf 8412526031313100505116) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 9076653868811560468630) (lf 1116992771199696950) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 17248821409) (lf 9150666050922397696102) (lf 17248821409) (lf 17248821409)) (node (lf 3195211) (lf 7674737328758622568468) (lf 3195211) (lf 3195211))) (node (node (lf 10625756967207516209168) (lf 9150548916650155622428) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 14161584323) (lf 123159664394326) (lf 14161584323) (lf 14161584323)) (node (lf 69826572574799) (lf 1130494776270176282) (lf 69826572574799) (lf 69826572574799)) (node (lf 11543085067) (lf 828759099868315690) (lf 11543085067) (lf 11543085067)))) (node (node (node (lf 4630814725) (lf 9150359763266782461976) (lf 4630814725) (lf 4630814725)) (node (lf 101166882275464) (lf 9150566939844758159404) (lf 101166882275464) (lf 101166882275464)) (node (lf 5167947789) (lf 1117002666804346952) (lf 5167947789) (lf 5167947789)) (node (lf 1941693) (lf 1130517868967493702) (lf 1941693) (lf 1941693))) (node (node (lf 12013723795) (lf 8855401009271242670104) (lf 12013723795) (lf 12013723795)) (node (lf 3557187619) (lf 8412724202890844700724) (lf 3557187619) (lf 3557187619)) (node (lf 2040033) (lf 981902374967394390) (lf 2040033) (lf 2040033)) (node (lf 3227943) (lf 130851011411976) (lf 3227943) (lf 3227943))) (node (node (lf 10404368996933625331722) (lf 105563585773596) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 12953559221) (lf 8412724203990356328502) (lf 12953559221) (lf 12953559221)) (node (lf 195719848542276) (lf 1130507969201946632) (lf 195719848542276) (lf 195719848542276)) (node (lf 3424613) (lf 999900282413105174) (lf 3424613) (lf 3424613))) (node (node (lf 3422855203) (lf 1026906484061798428) (lf 3422855203) (lf 3422855203)) (node (lf 15369543875) (lf 131956428636256) (lf 15369543875) (lf 15369543875)) (node (lf 1657386792661942320) (lf 138001058627616) (lf 1657386792661942320) (lf 1657386792661942320)) (node (lf 1080963973643681803) (lf 936853188446388286) (lf 1080963973643681803) (lf 1080963973643681803)))) (node (node (node (lf 13745036271621) (lf 8412535036313332006936) (lf 13745036271621) (lf 13745036271621)) (node (lf 26941055131661) (lf 8855256909476329340980) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388905489) (lf 1035937872572366920) (lf 44535388905489) (lf 44535388905489)) (node (lf 3219847) (lf 5534689829625983565832) (lf 3219847) (lf 3219847))) (node (node (lf 12147925139) (lf 8855464059666025971736) (lf 12147925139) (lf 12147925139)) (node (lf 103915996995733) (lf 123157516910646) (lf 103915996995733) (lf 103915996995733)) (node (lf 794715) (lf 1117010363788755030) (lf 794715) (lf 794715)) (node (lf 3424565) (lf 828759097855049740) (lf 3424565) (lf 3424565))) (node (node (lf 88521223397525) (lf 8265006121918684200988) (lf 88521223397525) (lf 88521223397525)) (node (lf 12886466742) (lf 1116992771602710582) (lf 12886466742) (lf 12886466742)) (node (lf 13208400238163494748198) (lf 138001058463756) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3457393) (lf 107762474844186) (lf 3457393) (lf 3457393))) (node (node (lf 55528894275619) (lf 810742496027377708) (lf 55528894275619) (lf 55528894275619)) (node (lf 127007083520195) (lf 16107159664) (lf 127007083520195) (lf 127007083520195)) (node (lf 811091) (lf 1130514568150859812) (lf 811091) (lf 811091)) (node (lf 1035933474257108999) (lf 13960151120) (lf 1035933474257108999) (lf 1035933474257108999)))) (node (node (node (lf 81000833945388945089052676) (lf 864774696439644184) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8707655931444491223180) (lf 7896071253637961613364) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1794259) (lf 117656200593484) (lf 1794259) (lf 1794259)) (node (lf 3178765) (lf 7674521149379438624776) (lf 3178765) (lf 3178765))) (node (node (lf 10256777044238889312262) (lf 7379472334386467536924) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 11437512780695877238806) (lf 864791192469504054) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12913288357932668993614) (lf 1117012562812010586) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 3473729) (lf 7305586274501646270484) (lf 3473729) (lf 3473729))) (node (node (lf 1564827) (lf 900805695837372444) (lf 1564827) (lf 1564827)) (node (lf 106115288670369) (lf 125357748158536) (lf 106115288670369) (lf 106115288670369)) (node (lf 1630363545429098570) (lf 1130491477466808342) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3383707) (lf 130852622024736) (lf 3383707) (lf 3383707))) (node (node (lf 15369281669) (lf 105564659515436) (lf 15369281669) (lf 15369281669)) (node (lf 1477224663142137864) (lf 105561572606016) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 8523817079) (lf 1130507971483648042) (lf 8523817079) (lf 8523817079)) (node (lf 1026940568519524363) (lf 111063828348996) (lf 1026940568519524363) (lf 1026940568519524363))))) (node (node (node (node (lf 1597587) (lf 8855139800492854706200) (lf 1597587) (lf 1597587)) (node (lf 11208532105) (lf 1008900880974053420) (lf 11208532105) (lf 11208532105)) (node (lf 1663170) (lf 1026926276613275712) (lf 1663170) (lf 1663170)) (node (lf 25233924214) (lf 2056376) (lf 25233924214) (lf 25233924214))) (node (node (lf 3288604689) (lf 1008889885857775640) (lf 3288604689) (lf 3288604689)) (node (lf 62126769446929) (lf 1080962874132234292) (lf 62126769446929) (lf 62126769446929)) (node (lf 14430134471) (lf 1117019159478976588) (lf 14430134471) (lf 14430134471)) (node (lf 3162395) (lf 7231979435594699227144) (lf 3162395) (lf 3162395))) (node (node (lf 10805780631) (lf 100066027552796) (lf 10805780631) (lf 10805780631)) (node (lf 106115288719513) (lf 8412679167994082541622) (lf 106115288719513) (lf 106115288719513)) (node (lf 7181475939) (lf 136347898544234) (lf 7181475939) (lf 7181475939)) (node (lf 3440973) (lf 122055723565076) (lf 3440973) (lf 3440973))) (node (node (lf 12953329821) (lf 8486484144393913319452) (lf 12953329821) (lf 12953329821)) (node (lf 15235342531) (lf 131955757547606) (lf 15235342531) (lf 15235342531)) (node (lf 61030076833839) (lf 1130507970409906202) (lf 61030076833839) (lf 61030076833839)) (node (lf 98961147199495) (lf 1071957877793341482) (lf 98961147199495) (lf 98961147199495)))) (node (node (node (lf 13221568645) (lf 7379508360984463310872) (lf 13221568645) (lf 13221568645)) (node (lf 58827026571307) (lf 1035922480751755308) (lf 58827026571307) (lf 58827026571307)) (node (lf 6376005711) (lf 8486466154184659615816) (lf 6376005711) (lf 6376005711)) (node (lf 1720444884563640382) (lf 1130517869235929162) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 7748434236364146507923) (lf 981868288764755992) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12148170899) (lf 8486529193584326639668) (lf 12148170899) (lf 12148170899)) (node (lf 2039961) (lf 8855446079352376918102) (lf 2039961) (lf 2039961)) (node (lf 3195179) (lf 7231799293808627335180) (lf 3195179) (lf 3195179))) (node (node (lf 14698127515) (lf 119857237147676) (lf 14698127515) (lf 14698127515)) (node (lf 12685058205) (lf 1008906380545622070) (lf 12685058205) (lf 12685058205)) (node (lf 125909316706469) (lf 1130517864806744072) (lf 125909316706469) (lf 125909316706469)) (node (lf 3359079) (lf 7453367393773962166294) (lf 3359079) (lf 3359079))) (node (node (lf 11208532131) (lf 8855473069064303984668) (lf 11208532131) (lf 11208532131)) (node (lf 15369543813) (lf 15301689444) (lf 15369543813) (lf 15369543813)) (node (lf 141303419363505) (lf 1130514567882424352) (lf 141303419363505) (lf 141303419363505)) (node (lf 622603) (lf 891820490707484740) (lf 622603) (lf 622603)))) (node (node (node (lf 9740205138888510980100) (lf 819738703521300504) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1351106279510458380) (lf 12080218164) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 101553310987325458780586000) (lf 1080973869248757832) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3293443) (lf 828743704423596040) (lf 3293443) (lf 3293443))) (node (node (lf 99516339626117) (lf 8855473066865280729112) (lf 99516339626117) (lf 99516339626117)) (node (lf 846777897163571364) (lf 131953610063926) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 794653) (lf 8855446081551400173658) (lf 794653) (lf 794653)) (node (lf 3359031) (lf 909828289194442764) (lf 3359031) (lf 3359031))) (node (node (lf 103914386186389) (lf 8855301932278463594524) (lf 103914386186389) (lf 103914386186389)) (node (lf 175926223028256) (lf 119859653066816) (lf 175926223028256) (lf 175926223028256)) (node (lf 127008828350631) (lf 1130534357749841932) (lf 127008828350631) (lf 127008828350631)) (node (lf 3252619) (lf 96767761055776) (lf 3252619) (lf 3252619))) (node (node (lf 10773348923200854310916) (lf 9150395803058917769260) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1035945575462789314) (lf 8412616123096857378880) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 2056439) (lf 1130496976098770982) (lf 2056439) (lf 2056439)) (node (lf 105561572507659) (lf 15973417070) (lf 105561572507659) (lf 105561572507659)))) (node (node (node (lf 10470137988) (lf 8486367048604578218008) (lf 10470137988) (lf 10470137988)) (node (lf 3288719403) (lf 8486367063997741006900) (lf 3288719403) (lf 3288719403)) (node (lf 14430134467) (lf 119853881704524) (lf 14430134467) (lf 14430134467)) (node (lf 3293453) (lf 6272586614173472079880) (lf 3293453) (lf 3293453))) (node (node (lf 14429659287) (lf 8486276978811053899804) (lf 14429659287) (lf 14429659287)) (node (lf 105015777091735) (lf 8486403093894271664182) (lf 105015777091735) (lf 105015777091735)) (node (lf 14967070935) (lf 1035951066711900256) (lf 14967070935) (lf 14967070935)) (node (lf 3178821) (lf 7674539170375017906196) (lf 3178821) (lf 3178821))) (node (node (lf 1827007) (lf 1026906483658948636) (lf 1827007) (lf 1827007)) (node (lf 9445602264933595545776) (lf 136352864600136) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16175177957) (lf 1130500273559961622) (lf 16175177957) (lf 16175177957)) (node (lf 83567984181255) (lf 96768029491236) (lf 83567984181255) (lf 83567984181255))) (node (node (lf 125906229436549) (lf 119858310889516) (lf 125906229436549) (lf 125906229436549)) (node (lf 114912455614601) (lf 963875880487796800) (lf 114912455614601) (lf 114912455614601)) (node (lf 8523800679) (lf 1130517867088445482) (lf 8523800679) (lf 8523800679)) (node (lf 1080989262411497483) (lf 7674755370644922777670) (lf 1080989262411497483) (lf 1080989262411497483)))))) (node (node (node (node (node (lf 155653) (lf 6715317487938654404632) (lf 130855440597066) (lf 155653)) (node (lf 10846928735012479320070) (lf 136350985551916) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 936859236700815496) (lf 981890278997311552) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7986667575) (lf 1130507971886301232) (lf 7986667575) (lf 7986667575))) (node (node (lf 385041) (lf 900803493458673688) (lf 385041) (lf 385041)) (node (lf 4228243499) (lf 8043681235024925491252) (lf 4228243499) (lf 4228243499)) (node (lf 1728661) (lf 1035951066443415628) (lf 1728661) (lf 1728661)) (node (lf 3293455) (lf 84671522357256) (lf 3293455) (lf 3293455))) (node (node (lf 18143619768341) (lf 98966515908636) (lf 18143619768341) (lf 18143619768341)) (node (lf 135802505322663) (lf 963870381587398710) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332689952801) (lf 1117015861346893920) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227975) (lf 87970862596116) (lf 3227975) (lf 3227975))) (node (node (lf 53328528777241) (lf 85770363306012) (lf 53328528777241) (lf 53328528777241)) (node (lf 1597507) (lf 15301640268) (lf 1597507) (lf 1597507)) (node (lf 62129856929895) (lf 1130514567211335702) (lf 62129856929895) (lf 62129856929895)) (node (lf 85767007469575) (lf 114360215797796) (lf 85767007469575) (lf 85767007469575)))) (node (node (node (lf 1409359877) (lf 94568200896536) (lf 1409359877) (lf 1409359877)) (node (lf 11879620745) (lf 8412679162496524402732) (lf 11879620745) (lf 11879620745)) (node (lf 5436448843) (lf 1116998268758081600) (lf 5436448843) (lf 5436448843)) (node (lf 140754200477880) (lf 1130517868430622782) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 1812111379) (lf 1116976278525280280) (lf 1812111379) (lf 1812111379)) (node (lf 12953460909) (lf 8486466143189543338036) (lf 12953460909) (lf 12953460909)) (node (lf 9076798001593970114710) (lf 131949851967564) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3178785) (lf 107761266884616) (lf 3178785) (lf 3178785))) (node (node (lf 10268876937) (lf 8043600157037493141532) (lf 10268876937) (lf 10268876937)) (node (lf 106115288703129) (lf 963870384271835190) (lf 106115288703129) (lf 106115288703129)) (node (lf 15369789635) (lf 1130488177992351752) (lf 15369789635) (lf 15369789635)) (node (lf 3162463) (lf 828755799991205910) (lf 3162463) (lf 3162463))) (node (node (lf 106113677893785) (lf 8412724189696705167388) (lf 106113677893785) (lf 106113677893785)) (node (lf 55530505150531) (lf 14630600794) (lf 55530505150531) (lf 55530505150531)) (node (lf 1966319) (lf 1130525562596212762) (lf 1966319) (lf 1966319)) (node (lf 864791188308672523) (lf 12349472816) (lf 864791188308672523) (lf 864791188308672523)))) (node (node (node (lf 13221666949) (lf 8855247886883911794712) (lf 13221666949) (lf 13221666949)) (node (lf 11544125602) (lf 7379517383576880857140) (lf 11544125602) (lf 11544125602)) (node (lf 6375989319) (lf 981894677043822664) (lf 6375989319) (lf 6375989319)) (node (lf 17248952545) (lf 1130534362313244752) (lf 17248952545) (lf 17248952545))) (node (node (lf 29139004497941) (lf 8486511163792654336024) (lf 29139004497941) (lf 29139004497941)) (node (lf 29140480991253) (lf 98964503085108) (lf 29140480991253) (lf 29140480991253)) (node (lf 6376087579) (lf 1026938371241181270) (lf 6376087579) (lf 6376087579)) (node (lf 3178801) (lf 7010483400919983849484) (lf 3178801) (lf 3178801))) (node (node (lf 18143888236557) (lf 131951865233436) (lf 18143888236557) (lf 18143888236557)) (node (lf 69823350956087) (lf 1035927976967716918) (lf 69823350956087) (lf 69823350956087)) (node (lf 1062975421309026468) (lf 1130485979237498892) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3457387) (lf 114359276273686) (lf 3457387) (lf 3457387))) (node (node (lf 12013854883) (lf 85770363551772) (lf 12013854883) (lf 12013854883)) (node (lf 56630151028807) (lf 131956831289446) (lf 56630151028807) (lf 56630151028807)) (node (lf 1153054011731837104) (lf 1130494776941264932) (lf 1153054011731837104) (lf 1153054011731837104)) (node (lf 15301640203) (lf 1071964475802632260) (lf 15301640203) (lf 15301640203)))) (node (node (node (lf 106507) (lf 125354526933016) (lf 106507) (lf 106507)) (node (lf 95119232770189) (lf 126455917625396) (lf 95119232770189) (lf 95119232770189)) (node (lf 16107962577) (lf 981902372551442508) (lf 16107962577) (lf 16107962577)) (node (lf 3547567) (lf 81372987424776) (lf 3547567) (lf 3547567))) (node (node (lf 1237015) (lf 9150666008041444212760) (lf 1237015) (lf 1237015)) (node (lf 1499191) (lf 7896071254737473241142) (lf 1499191) (lf 1499191)) (node (lf 69825498701915) (lf 1026940570264436826) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244351) (lf 104463000387596) (lf 3244351) (lf 3244351))) (node (node (lf 846763051944411276) (lf 8043681221830785957916) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115691421857) (lf 131954281152576) (lf 106115691421857) (lf 106115691421857)) (node (lf 1108016365720846534) (lf 1130494775867523092) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3473785) (lf 999900283084193824) (lf 3473785) (lf 3473785))) (node (node (lf 125905692565667) (lf 819749695282135084) (lf 125905692565667) (lf 125905692565667)) (node (lf 40136939708425) (lf 963875879145537600) (lf 40136939708425) (lf 40136939708425)) (node (lf 2056403) (lf 1130514568285077542) (lf 2056403) (lf 2056403)) (node (lf 125351037075467) (lf 7674737351848366751806) (lf 125351037075467) (lf 125351037075467))))) (node (node (node (node (lf 286739) (lf 702645109854011416) (lf 286739) (lf 286739)) (node (lf 88859811120685952352403462) (lf 8855301941074556616748) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 58829979623499) (lf 8486511185782886891584) (lf 58829979623499) (lf 58829979623499)) (node (lf 16577781975) (lf 16845766704) (lf 16577781975) (lf 16577781975))) (node (node (lf 1140957193) (lf 8486403077401597247512) (lf 1140957193) (lf 1140957193)) (node (lf 7449600047) (lf 9150485879449511854132) (lf 7449600047) (lf 7449600047)) (node (lf 1761367) (lf 123153758814284) (lf 1761367) (lf 1761367)) (node (lf 3162391) (lf 6494019600652427411464) (lf 3162391) (lf 3162391))) (node (node (lf 1261025489527685140) (lf 7896017197248293535772) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 9076653869361651925142) (lf 1035927976699068470) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101321377) (lf 1080989263351119972) (lf 15101321377) (lf 15101321377)) (node (lf 3457353) (lf 999900282278887444) (lf 3457353) (lf 3457353))) (node (node (lf 53330676293657) (lf 8486466129995403804700) (lf 53330676293657) (lf 53330676293657)) (node (lf 97322144410151951708749891) (lf 16643981388) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 69826572574823) (lf 1130534358420930582) (lf 69826572574823) (lf 69826572574823)) (node (lf 1080949679992307719) (lf 104464745218086) (lf 1080949679992307719) (lf 1080949679992307719)))) (node (node (node (lf 2483134469) (lf 8412490000317058220056) (lf 2483134469) (lf 2483134469)) (node (lf 101166882275492) (lf 963864886713696300) (lf 101166882275492) (lf 101166882275492)) (node (lf 5436448837) (lf 1008916274136842312) (lf 5436448837) (lf 5436448837)) (node (lf 2056381) (lf 1130525565414785092) (lf 2056381) (lf 2056381))) (node (node (lf 10403094675) (lf 8412679151501408124952) (lf 10403094675) (lf 10403094675)) (node (lf 131954281685164) (lf 8412697181293080428596) (lf 131954281685164) (lf 131954281685164)) (node (lf 1761433) (lf 981902373625217110) (lf 1761433) (lf 1761433)) (node (lf 3195173) (lf 111059801817096) (lf 3195173) (lf 3195173))) (node (node (lf 6789122479188201341064) (lf 819740901202378780) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12953526425) (lf 981884781439172662) (lf 12953526425) (lf 12953526425)) (node (lf 1035953273856082082) (lf 1130496974085505032) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3514795) (lf 882806692101259286) (lf 3514795) (lf 3514795))) (node (node (lf 1335331) (lf 9150593952646429409308) (lf 1335331) (lf 1335331)) (node (lf 11953940559313576148996) (lf 125359358771296) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 62129856716849) (lf 1130494776672829472) (lf 62129856716849) (lf 62129856716849)) (node (lf 1026920777309929483) (lf 130853695766576) (lf 1026920777309929483) (lf 1026920777309929483)))) (node (node (node (lf 319495) (lf 7379517368183718068248) (lf 319495) (lf 319495)) (node (lf 1400994) (lf 8264961099116549947444) (lf 1400994) (lf 1400994)) (node (lf 62127843434569) (lf 9150593976835685220424) (lf 62127843434569) (lf 62127843434569)) (node (lf 3162371) (lf 5460866824533992112136) (lf 3162371) (lf 3162371))) (node (node (lf 10182836931262867980292) (lf 1008889887871205400) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 169328347742228) (lf 12214435894) (lf 169328347742228) (lf 169328347742228)) (node (lf 1126021967331868874) (lf 1117010363385987158) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3309873) (lf 90169349013516) (lf 3309873) (lf 3309873))) (node (node (lf 2214830101) (lf 864776895462899740) (lf 2214830101) (lf 2214830101)) (node (lf 11732696719620923899950) (lf 1116992771199942710) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 61029808136231) (lf 1130494775330652172) (lf 61029808136231) (lf 61029808136231)) (node (lf 3375473) (lf 87971265249306) (lf 3375473) (lf 3375473))) (node (node (lf 8338730055520019054755) (lf 6715425585324827770924) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217785703672605851654) (lf 16643981418) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1153054011597390000) (lf 1130507971080994852) (lf 1153054011597390000) (lf 1153054011597390000)) (node (lf 16107044875) (lf 936859785516154954) (lf 16107044875) (lf 16107044875)))) (node (node (node (lf 1155085) (lf 136349643374616) (lf 1155085) (lf 1155085)) (node (lf 130303739076749) (lf 12080627764) (lf 130303739076749) (lf 130303739076749)) (node (lf 5839151171) (lf 117654858416204) (lf 5839151171) (lf 5839151171)) (node (lf 3227913) (lf 7010438362724686807048) (lf 3227913) (lf 3227913))) (node (node (lf 10256632912558071889926) (lf 6715389547731715719196) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 65425170161687) (lf 8486367065097252634678) (lf 65425170161687) (lf 65425170161687)) (node (lf 69825364418639) (lf 1080983764853407834) (lf 69825364418639) (lf 69825364418639)) (node (lf 3375425) (lf 6493929535256949604372) (lf 3375425) (lf 3375425))) (node (node (lf 1564833) (lf 900805694495195164) (lf 1564833) (lf 1564833)) (node (lf 141300197744801) (lf 117661166649416) (lf 141300197744801) (lf 141300197744801)) (node (lf 1108016365720617126) (lf 1130525562193559572) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3219847) (lf 108862389141536) (lf 3219847) (lf 3219847))) (node (node (lf 15369347237) (lf 8486322023603420708908) (lf 15369347237) (lf 15369347237)) (node (lf 12101424440460528091144) (lf 1035933474257207360) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 1728691) (lf 1130534359494672422) (lf 1728691) (lf 1728691)) (node (lf 1080981565829988359) (lf 122058542137406) (lf 1080981565829988359) (lf 1080981565829988359))))) (node (node (node (node (lf 1335429) (lf 8412417942723020161048) (lf 1335429) (lf 1335429)) (node (lf 126456052375714) (lf 9150485875051465343020) (lf 126456052375714) (lf 126456052375714)) (node (lf 99740291233317385855918090) (lf 8486529200181396406336) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2039929) (lf 138002266783818) (lf 2039929) (lf 2039929))) (node (node (lf 2214731785) (lf 900803496814116888) (lf 2214731785) (lf 2214731785)) (node (lf 35737416605713) (lf 1008905279020564532) (lf 35737416605713) (lf 35737416605713)) (node (lf 12618104422856248672278) (lf 125352782102604) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3293463) (lf 999900281473581064) (lf 3293463) (lf 3293463))) (node (node (lf 84122774184073) (lf 8486313007608072929308) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115288719541) (lf 100064014467126) (lf 106115288719541) (lf 106115288719541)) (node (lf 1153045214564843680) (lf 1080990362862747750) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3244363) (lf 108861583835156) (lf 3244363) (lf 3244363))) (node (node (lf 10625756967207516176400) (lf 963856090620674076) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 15235326147) (lf 125358687682646) (lf 15235326147) (lf 15235326147)) (node (lf 69826572574767) (lf 1130496975293464602) (lf 69826572574767) (lf 69826572574767)) (node (lf 963864884028997639) (lf 96768432144426) (lf 963864884028997639) (lf 963864884028997639)))) (node (node (node (lf 9463472261) (lf 774702707247513624) (lf 9463472261) (lf 9463472261)) (node (lf 101166882259080) (lf 1026915280154820652) (lf 101166882259080) (lf 101166882259080)) (node (lf 12248998395249496195084) (lf 109959619117128) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 140754267504828) (lf 1130525565549002822) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 14161207443) (lf 9150548914451132366872) (lf 14161207443) (lf 14161207443)) (node (lf 3557187603) (lf 8486511179185817124916) (lf 3557187603) (lf 3557187603)) (node (lf 1843353) (lf 8412724221582542372950) (lf 1843353) (lf 1843353)) (node (lf 3260711) (lf 7010429357724455305228) (lf 3260711) (lf 3260711))) (node (node (lf 1270064574820999178) (lf 109961632350236) (lf 1270064574820999178) (lf 1270064574820999178)) (node (lf 12953559213) (lf 8486511180285328752694) (lf 12953559213) (lf 12953559213)) (node (lf 195719848542244) (lf 1130511267736879112) (lf 195719848542244) (lf 195719848542244)) (node (lf 3457381) (lf 12349259798) (lf 3457381) (lf 3457381))) (node (node (lf 2886000675) (lf 8855464061865049227292) (lf 2886000675) (lf 2886000675)) (node (lf 15369576645) (lf 136354475212896) (lf 15369576645) (lf 15369576645)) (node (lf 202317723467824) (lf 1130507970812559392) (lf 202317723467824) (lf 202317723467824)) (node (lf 12885426187) (lf 999903583229689918) (lf 12885426187) (lf 12885426187)))) (node (node (node (lf 40133852274697) (lf 8486322012608304431128) (lf 40133852274697) (lf 40133852274697)) (node (lf 24741897609229) (lf 819754096684089396) (lf 24741897609229) (lf 24741897609229)) (node (lf 62128917192781) (lf 8855473093253559795784) (lf 62128917192781) (lf 62128917192781)) (node (lf 3227907) (lf 5682263782215928414216) (lf 3227907) (lf 3227907))) (node (node (lf 99516339658901) (lf 9150611964845915668504) (lf 99516339658901) (lf 99516339658901)) (node (lf 99517816152213) (lf 125356540198966) (lf 99517816152213) (lf 99517816152213)) (node (lf 745549) (lf 8412724223781565628506) (lf 745549) (lf 745549)) (node (lf 3473717) (lf 96766418878476) (lf 3473717) (lf 3473717))) (node (node (lf 88521223397517) (lf 8412580074508629049372) (lf 88521223397517) (lf 88521223397517)) (node (lf 1581121) (lf 109964048269376) (lf 1581121) (lf 1581121)) (node (lf 13208400242012120989734) (lf 1130507969470382092) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3482023) (lf 114359544709146) (lf 3482023) (lf 3482023))) (node (node (lf 29140078338053) (lf 7896017206044386557996) (lf 29140078338053) (lf 29140078338053)) (node (lf 127008023044291) (lf 16644030584) (lf 127008023044291) (lf 127008023044291)) (node (lf 811059) (lf 1130525563267301412) (lf 811059) (lf 811059)) (node (lf 105560230330375) (lf 1071971072872398928) (lf 105560230330375) (lf 105560230330375)))) (node (node (node (lf 81000834017446539126980612) (lf 7896071238244798824472) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8707709976289488486540) (lf 8043645206227906461748) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1728707) (lf 1008926169741606988) (lf 1728707) (lf 1728707)) (node (lf 3195149) (lf 8191029983444245594120) (lf 3195149) (lf 3195149))) (node (node (lf 10256777044238822162438) (lf 774704902915325980) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 105015777091763) (lf 900819986133090358) (lf 105015777091763) (lf 105015777091763)) (node (lf 12913288357382577635406) (lf 1026943867457142880) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 3522881) (lf 7674521155976508391444) (lf 3522881) (lf 3522881))) (node (node (lf 1826971) (lf 963856087936237596) (lf 1826971) (lf 1826971)) (node (lf 141300197695649) (lf 126457259802696) (lf 141300197695649) (lf 141300197695649)) (node (lf 1630363545429098538) (lf 1130493676490096662) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3408255) (lf 828755800930730020) (lf 3408255) (lf 3408255))) (node (node (lf 99517413499013) (lf 109962706092076) (lf 99517413499013) (lf 99517413499013)) (node (lf 114912455614661) (lf 8043744292016778559552) (lf 114912455614661) (lf 114912455614661)) (node (lf 8121147495) (lf 1130511270018580522) (lf 8121147495) (lf 8121147495)) (node (lf 1080983764853276679) (lf 114362363281476) (lf 1080983764853276679) (lf 1080983764853276679))))) (node (node (node (node (lf 1597603) (lf 9150287705672744402968) (lf 1597603) (lf 1597603)) (node (lf 12416589991) (lf 1035922479140929580) (lf 12416589991) (lf 12416589991)) (node (lf 1786059) (lf 1035933474525855808) (lf 1786059) (lf 1786059)) (node (lf 3080313) (lf 138004682702958) (lf 3080313) (lf 3080313))) (node (node (lf 5436088337) (lf 1026904284635693080) (lf 5436088337) (lf 5436088337)) (node (lf 11215908654132681342992) (lf 98964502839348) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14430134423) (lf 126452293746764) (lf 14430134423) (lf 14430134423)) (node (lf 3195163) (lf 7305766411889671651336) (lf 3195163) (lf 3195163))) (node (node (lf 101715094462601) (lf 7084369465202851627036) (lf 101715094462601) (lf 101715094462601)) (node (lf 136902151184567) (lf 8486466144289054965814) (lf 136902151184567) (lf 136902151184567)) (node (lf 6778806339) (lf 1117024657439916144) (lf 6778806339) (lf 6778806339)) (node (lf 3178833) (lf 828747003898052630) (lf 3178833) (lf 3178833))) (node (node (lf 15100813469) (lf 981870487788011548) (lf 15100813469) (lf 15100813469)) (node (lf 14161633475) (lf 136353804124246) (lf 14161633475) (lf 14161633475)) (node (lf 69826438324303) (lf 1130511268944838682) (lf 69826438324303) (lf 69826438324303)) (node (lf 98961147199499) (lf 7231979454286396899370) (lf 98961147199499) (lf 98961147199499)))) (node (node (node (lf 10000375941) (lf 810731500911099928) (lf 10000375941) (lf 10000375941)) (node (lf 10994466657705893576714) (lf 94566456573996) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 7449747535) (lf 963880278534307912) (lf 7449747535) (lf 7449747535)) (node (lf 1720444884563509310) (lf 1130525565817438282) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1220629) (lf 8855419023669752184856) (lf 1220629) (lf 1220629)) (node (lf 12282388643) (lf 8855464075059188760628) (lf 12282388643) (lf 12282388643)) (node (lf 1117015867253129368) (lf 9150593984532266614870) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 3244331) (lf 7453160222693544607756) (lf 3244331) (lf 3244331))) (node (node (lf 120407060603027) (lf 123155772080156) (lf 120407060603027) (lf 120407060603027)) (node (lf 12684992669) (lf 8486529194683838267446) (lf 12684992669) (lf 12684992669)) (node (lf 130307497435301) (lf 1130525561388253192) (lf 130307497435301) (lf 130307497435301)) (node (lf 3424615) (lf 7674728322658879438870) (lf 3424615) (lf 3424615))) (node (node (lf 11476967587) (lf 9150620974244193681436) (lf 11476967587) (lf 11476967587)) (node (lf 1026930679425286276) (lf 131956697071716) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 132507191877809) (lf 1130517866417356832) (lf 132507191877809) (lf 132507191877809)) (node (lf 14630469639) (lf 909834889216999492) (lf 14630469639) (lf 14630469639)))) (node (node (node (lf 9740205143287027277830) (lf 105563317338136) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1351104630041640972) (lf 117659824472116) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 132506252353737) (lf 109959619362888) (lf 132506252353737) (lf 132506252353737)) (node (lf 3318163) (lf 7305577260705321746440) (lf 3318163) (lf 3318163))) (node (node (lf 10537312389) (lf 1035911485635477528) (lf 10537312389) (lf 10537312389)) (node (lf 846777897163571348) (lf 136351656640566) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 630813) (lf 9150593986731289870426) (lf 630813) (lf 630813)) (node (lf 3408183) (lf 936849886958714892) (lf 3408183) (lf 3408183))) (node (node (lf 88521223348365) (lf 9150449837458353291292) (lf 88521223348365) (lf 88521223348365)) (node (lf 1441187619047604256) (lf 123158187999296) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 135805726941383) (lf 1130485979774369812) (lf 135805726941383) (lf 135805726941383)) (node (lf 3375481) (lf 855785095008075808) (lf 3375481) (lf 3375481))) (node (node (lf 11611185315) (lf 810742499382820908) (lf 11611185315) (lf 11611185315)) (node (lf 126458200129735) (lf 8486403099391829803072) (lf 126458200129735) (lf 126458200129735)) (node (lf 2023651) (lf 1130500274633703462) (lf 2023651) (lf 2023651)) (node (lf 109958276907019) (lf 7305793463174249873470) (lf 109958276907019) (lf 109958276907019)))) (node (node (node (lf 11543879812) (lf 864774698452910104) (lf 11543879812) (lf 11543879812)) (node (lf 3288719399) (lf 864790091615698996) (lf 3288719399) (lf 3288719399)) (node (lf 14430134419) (lf 1080983764853276748) (lf 14430134419) (lf 14430134419)) (node (lf 3162383) (lf 828747002958528520) (lf 3162383) (lf 3162383))) (node (node (lf 118209782145171) (lf 774704904928591900) (lf 118209782145171) (lf 118209782145171)) (node (lf 101717107859607) (lf 900819988146356278) (lf 101717107859607) (lf 101717107859607)) (node (lf 123160269373654) (lf 9150621011627589025888) (lf 123160269373654) (lf 123160269373654)) (node (lf 3195205) (lf 84672327663636) (lf 3195205) (lf 3195205))) (node (node (lf 999903581619568790) (lf 1035913683047907356) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 9445602264933595545760) (lf 13422805064) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16175177901) (lf 138001058545686) (lf 16175177901) (lf 16175177901)) (node (lf 1080947480969019403) (lf 999900283352629284) (lf 1080947480969019403) (lf 1080947480969019403))) (node (node (lf 8412526040113556504708) (lf 123156845821996) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13490512009) (lf 8855401031261475225664) (lf 13490512009) (lf 13490512009)) (node (lf 8523800663) (lf 1130525563669954602) (lf 8523800663) (lf 8523800663)) (node (lf 125352782102539) (lf 114362497499206) (lf 125352782102539) (lf 125352782102539)))))) (node (node (node (node (node (lf 286725) (lf 85772107743256) (lf 122059750096976) (lf 286725)) (node (lf 10847144907794593103878) (lf 11543756844) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1663051) (lf 8855419045659984740416) (lf 1663051) (lf 1663051)) (node (lf 16712130791) (lf 1130512369932877872) (lf 16712130791) (lf 16712130791))) (node (node (lf 385035) (lf 8043681219631762702360) (lf 385035) (lf 385035)) (node (lf 7449468971) (lf 8412616116499787612212) (lf 7449468971) (lf 7449468971)) (node (lf 14161584277) (lf 123152416637004) (lf 14161584277) (lf 14161584277)) (node (lf 3178773) (lf 828750301493461000) (lf 3178773) (lf 3178773))) (node (node (lf 13745439023113) (lf 7084360458003596869660) (lf 13745439023113) (lf 13745439023113)) (node (lf 135801968320663) (lf 981884780365316150) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510223393) (lf 1080989262411546724) (lf 6510223393) (lf 6510223393)) (node (lf 3260743) (lf 855785094202769428) (lf 3260743) (lf 3260743))) (node (node (lf 53330676293661) (lf 8043744272225569259548) (lf 53330676293661) (lf 53330676293661)) (node (lf 4765294659) (lf 15435874380) (lf 4765294659) (lf 4765294659)) (node (lf 69826572574827) (lf 1130517865746268182) (lf 69826572574827) (lf 69826572574827)) (node (lf 85767007469579) (lf 130852890460196) (lf 85767007469579) (lf 85767007469579)))) (node (node (node (lf 2483101701) (lf 7379472332187444281368) (lf 2483101701) (lf 2483101701)) (node (lf 12416491657) (lf 8486466138791496826924) (lf 12416491657) (lf 12416491657)) (node (lf 44535388921869) (lf 105561572851776) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056411) (lf 1130525565012131902) (lf 2056411) (lf 2056411))) (node (node (lf 3422724115) (lf 83571340050456) (lf 3422724115) (lf 3422724115)) (node (lf 16174686381) (lf 8855401024664405458996) (lf 16174686381) (lf 16174686381)) (node (lf 1843415) (lf 136347898544204) (lf 1843415) (lf 1843415)) (node (lf 3211553) (lf 7674737322161552801800) (lf 3211553) (lf 3211553))) (node (node (lf 12416393365) (lf 8264961085922410414108) (lf 12416393365) (lf 12416393365)) (node (lf 136902151184565) (lf 8265123229802647207990) (lf 136902151184565) (lf 136902151184565)) (node (lf 15369789603) (lf 1130491476527284232) (lf 15369789603) (lf 15369789603)) (node (lf 3211615) (lf 828759098526138390) (lf 3211615) (lf 3211615))) (node (node (lf 123708011454621) (lf 8486511165991677591580) (lf 123708011454621) (lf 123708011454621)) (node (lf 55530505183301) (lf 131956025983066) (lf 55530505183301) (lf 55530505183301)) (node (lf 16108085478) (lf 16845586458) (lf 16108085478) (lf 16108085478)) (node (lf 963870381587218443) (lf 1071957878195994672) (lf 963870381587218443) (lf 963870381587218443)))) (node (node (node (lf 13221798021) (lf 810731504266543128) (lf 13221798021) (lf 13221798021)) (node (lf 11544125602) (lf 819754093328646196) (lf 11544125602) (lf 11544125602)) (node (lf 7449731143) (lf 8855419050058031251528) (lf 7449731143) (lf 7449731143)) (node (lf 17248952513) (lf 16846143582) (lf 17248952513) (lf 17248952513))) (node (node (lf 29138736029701) (lf 1008889886529028120) (lf 29138736029701) (lf 29138736029701)) (node (lf 169328347856932) (lf 9150666023434607001652) (lf 169328347856932) (lf 169328347856932)) (node (lf 6107521051) (lf 8855473100950141190230) (lf 6107521051) (lf 6107521051)) (node (lf 3211569) (lf 7674566187574735667212) (lf 3211569) (lf 3211569))) (node (node (lf 2214830107) (lf 136349911810076) (lf 2214830107) (lf 2214830107)) (node (lf 69823216672815) (lf 8855473083357955145782) (lf 69823216672815) (lf 69823216672815)) (node (lf 129757741613220) (lf 1130488178260787212) (lf 129757741613220) (lf 129757741613220)) (node (lf 3539307) (lf 130851950936086) (lf 3539307) (lf 3539307))) (node (node (lf 15235080355) (lf 9150666010240467468316) (lf 15235080355) (lf 15235080355)) (node (lf 56630687899719) (lf 136354877866086) (lf 56630687899719) (lf 56630687899719)) (node (lf 1085498367919390896) (lf 1130496975964553252) (lf 1085498367919390896) (lf 1085498367919390896)) (node (lf 15435874315) (lf 999907981276201030) (lf 15435874315) (lf 15435874315)))) (node (node (node (lf 221195) (lf 126454038577176) (lf 221195) (lf 221195)) (node (lf 97318390243469) (lf 12080463924) (lf 97318390243469) (lf 97318390243469)) (node (lf 131956429430984) (lf 1008923970718318668) (lf 131956429430984) (lf 131956429430984)) (node (lf 3383707) (lf 5682272789415183171592) (lf 3383707) (lf 3383707))) (node (node (lf 47830433718291) (lf 1080947481909264408) (lf 47830433718291) (lf 47830433718291)) (node (lf 34638307680279) (lf 8043645207327418089526) (lf 34638307680279) (lf 34638307680279)) (node (lf 69825498701911) (lf 1035947768177016922) (lf 69825498701911) (lf 69825498701911)) (node (lf 3277119) (lf 7674737324360576057356) (lf 3277119) (lf 3277119))) (node (node (lf 846764701413179532) (lf 8265042150715703230492) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 106115691389105) (lf 136352327729216) (lf 106115691389105) (lf 106115691389105)) (node (lf 1108016365720846502) (lf 1130496974890811412) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3506553) (lf 12349341728) (lf 3506553) (lf 3506553))) (node (node (lf 125906229436579) (lf 7896026213243641315372) (lf 125906229436579) (lf 125906229436579)) (node (lf 44535120453641) (lf 981890277923455040) (lf 44535120453641) (lf 44535120453641)) (node (lf 2056371) (lf 1130517866820010022) (lf 2056371) (lf 2056371)) (node (lf 7114162187) (lf 108864402407486) (lf 7114162187) (lf 7114162187))))) (node (node (node (node (lf 548883) (lf 7895909108658213191704) (lf 548883) (lf 548883)) (node (lf 12282290339) (lf 900814488574951468) (lf 12282290339) (lf 12282290339)) (node (lf 58829979639883) (lf 1008911876761583680) (lf 58829979639883) (lf 58829979639883)) (node (lf 16577781943) (lf 1130534360165761072) (lf 16577781943) (lf 16577781943))) (node (node (lf 2214731789) (lf 900803495471939608) (lf 2214731789) (lf 2214731789)) (node (lf 1450033) (lf 900818889976905780) (lf 1450033) (lf 1450033)) (node (lf 47834326425623) (lf 1035953265466703948) (lf 47834326425623) (lf 47834326425623)) (node (lf 3211543) (lf 855785093397463048) (lf 3211543) (lf 3211543))) (node (node (lf 1261021641035644936) (lf 8043591149838238384156) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 9076626847213796245654) (lf 100062672289846) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 17248821457) (lf 1117019159479009382) (lf 17248821457) (lf 17248821457)) (node (lf 3490121) (lf 12349243412) (lf 3490121) (lf 3490121))) (node (node (lf 10625612834976674545680) (lf 963856089278496796) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 13356277955) (lf 1032268) (lf 13356277955) (lf 13356277955)) (node (lf 62129856897103) (lf 1130491477735243802) (lf 62129856897103) (lf 62129856897103)) (node (lf 1080949679992307723) (lf 114360350015526) (lf 1080949679992307723) (lf 1080949679992307723)))) (node (node (node (lf 4630618117) (lf 8486276976612030644248) (lf 4630618117) (lf 4630618117)) (node (lf 96768164659336) (lf 8265123224305089069100) (lf 96768164659336) (lf 96768164659336)) (node (lf 44535388872717) (lf 109958276939848) (lf 44535388872717) (lf 44535388872717)) (node (lf 2105581) (lf 1130534361507938372) (lf 2105581) (lf 2105581))) (node (node (lf 12013707411) (lf 8486466127796380549144) (lf 12013707411) (lf 12013707411)) (node (lf 1466419) (lf 8855419039062914973748) (lf 1466419) (lf 1466419)) (node (lf 15101255881) (lf 8855419057754612645974) (lf 15101255881) (lf 15101255881)) (node (lf 3162407) (lf 114358336749576) (lf 3162407) (lf 3162407))) (node (node (lf 1269787) (lf 8855256896282189807644) (lf 1269787) (lf 1269787)) (node (lf 16711688377) (lf 8855419040162426601526) (lf 16711688377) (lf 16711688377)) (node (lf 1876069) (lf 1130500272620437512) (lf 1876069) (lf 1876069)) (node (lf 3375461) (lf 891813891356016662) (lf 3375461) (lf 3375461))) (node (node (lf 2617548835) (lf 1008892086894460956) (lf 2617548835) (lf 2617548835)) (node (lf 13490495683) (lf 126458870415456) (lf 13490495683) (lf 13490495683)) (node (lf 202317723713616) (lf 1130496975696117792) (lf 202317723713616) (lf 202317723713616)) (node (lf 100062672109575) (lf 882809992917844030) (lf 100062672109575) (lf 100062672109575)))) (node (node (node (lf 581639) (lf 819738700165857304) (lf 581639) (lf 581639)) (node (lf 1417261) (lf 8412535051706494795828) (lf 1417261) (lf 1417261)) (node (lf 53331750395977) (lf 1008916276150272072) (lf 53331750395977) (lf 53331750395977)) (node (lf 3187075) (lf 5682227753418909384712) (lf 3187075) (lf 3187075))) (node (node (lf 99516339626131) (lf 8486529178191163850776) (lf 99516339626131) (lf 99516339626131)) (node (lf 101716973740181) (lf 117659958689846) (lf 101716973740181) (lf 101716973740181)) (node (lf 1126021967331868826) (lf 117656200757334) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3375413) (lf 828755799320117260) (lf 3375413) (lf 3375413))) (node (node (lf 2214830093) (lf 7896071240443822080028) (lf 2214830093) (lf 2214830093)) (node (lf 1432213954964668462) (lf 100064014712886) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 13208400242012121219142) (lf 1130496974353940492) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3408241) (lf 96767358402586) (lf 3408241) (lf 3408241))) (node (node (lf 1351717) (lf 98967589650476) (lf 1351717) (lf 1351717)) (node (lf 98531217821732469624815622) (lf 1032298) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 974947) (lf 1130511269615927332) (lf 974947) (lf 974947)) (node (lf 16643981323) (lf 13557497930) (lf 16643981323) (lf 16643981323)))) (node (node (node (lf 42334217805837) (lf 10201579544) (lf 42334217805837) (lf 42334217805837)) (node (lf 6936768500368374268044) (lf 7379562419573154644020) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5839151123) (lf 1080981565829988428) (lf 5839151123) (lf 5839151123)) (node (lf 3260681) (lf 7305586267904576503816) (lf 3260681) (lf 3260681))) (node (node (lf 10256777027746147745798) (lf 94568469331996) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 11437512784544503578662) (lf 864791191127326774) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12913153249393756520526) (lf 119855224012890) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3408193) (lf 828744804740546580) (lf 3408193) (lf 3408193))) (node (node (lf 1826977) (lf 8855337961075482624028) (lf 1826977) (lf 1826977)) (node (lf 106115557171377) (lf 119860189937736) (lf 106115557171377) (lf 106115557171377)) (node (lf 9076870067985174806694) (lf 1130534358286712852) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3416479) (lf 114359947362336) (lf 3416479) (lf 3416479))) (node (node (lf 12148056197) (lf 819749697295401004) (lf 12148056197) (lf 12148056197)) (node (lf 1477220814650114056) (lf 105560230428736) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 1126035161941164210) (lf 1130500274902138922) (lf 1126035161941164210) (lf 1126035161941164210)) (node (lf 1080981565829988363) (lf 7674737355146901635140) (lf 1080981565829988363) (lf 1080981565829988363))))) (node (node (node (node (lf 1597573) (lf 8486204919017992585240) (lf 1597573) (lf 1597573)) (node (lf 11879637157) (lf 963864884029259820) (lf 11879637157) (lf 11879637157)) (node (lf 99740291233317385788735498) (lf 1026926275271098432) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 25233924214) (lf 138002669437008) (lf 25233924214) (lf 25233924214))) (node (node (lf 3288473609) (lf 963853888912982040) (lf 3288473609) (lf 3288473609)) (node (lf 62126769446957) (lf 1026919677798481972) (lf 62126769446957) (lf 62126769446957)) (node (lf 12618104419007622332438) (lf 126450951569484) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3408153) (lf 12349145096) (lf 3408153) (lf 3408153))) (node (node (lf 101715094462613) (lf 8855247889082935050268) (lf 101715094462613) (lf 101715094462613)) (node (lf 12416639157) (lf 8043744286519220420662) (lf 12416639157) (lf 12416639157)) (node (lf 1859683) (lf 1117019159881777254) (lf 1859683) (lf 1859683)) (node (lf 3342667) (lf 111060607123476) (lf 3342667) (lf 3342667))) (node (node (lf 87046201075363972785569808) (lf 8265123215508996046876) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 13624729795) (lf 126458199326806) (lf 13624729795) (lf 13624729795)) (node (lf 69826438324327) (lf 1130500273828397082) (lf 69826438324327) (lf 69826438324327)) (node (lf 12080021515) (lf 891813892698193962) (lf 12080021515) (lf 12080021515)))) (node (node (node (lf 10000343173) (lf 6715425574329711493144) (lf 10000343173) (lf 10000343173)) (node (lf 1400875) (lf 9150611975841031946284) (lf 1400875) (lf 1400875)) (node (lf 5436465227) (lf 8043744296414825070664) (lf 5436465227) (lf 5436465227)) (node (lf 69826438225983) (lf 16845946950) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 12013756563) (lf 963853891597418520) (lf 12013756563) (lf 12013756563)) (node (lf 12282405043) (lf 8855446060660679245876) (lf 12282405043) (lf 12282405043)) (node (lf 2040009) (lf 8486511197877514797142) (lf 2040009) (lf 2040009)) (node (lf 3309863) (lf 81373255860236) (lf 3309863) (lf 3309863))) (node (node (lf 1270064574753816586) (lf 10469605404) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 12953559197) (lf 1008906379203444790) (lf 12953559197) (lf 12953559197)) (node (lf 1603336999258325028) (lf 1130512367248523272) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3506533) (lf 1071957876451164182) (lf 3506533) (lf 3506533))) (node (node (lf 3422871587) (lf 1026906485403975708) (lf 3422871587) (lf 3422871587)) (node (lf 13490495621) (lf 15033417824) (lf 13490495621) (lf 13490495621)) (node (lf 132507192107217) (lf 1130511269347491872) (lf 132507192107217) (lf 132507192107217)) (node (lf 13422362635) (lf 12752191550) (lf 13422362635) (lf 13422362635)))) (node (node (node (lf 9739988966106397196292) (lf 819738702179123224) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 26941055082509) (lf 105565196386356) (lf 26941055082509) (lf 26941055082509)) (node (lf 62128917192777) (lf 9150620998433449492552) (lf 62128917192777) (lf 62128917192777)) (node (lf 3252619) (lf 5903624711100845686792) (lf 3252619) (lf 3252619))) (node (node (lf 10537345173) (lf 1026904286380720152) (lf 10537345173) (lf 10537345173)) (node (lf 101716973625493) (lf 126456051843126) (lf 101716973625493) (lf 101716973625493)) (node (lf 745501) (lf 8486511200076538052698) (lf 745501) (lf 745501)) (node (lf 3506485) (lf 882806691430170636) (lf 3506485) (lf 3506485))) (node (node (lf 103914654638235) (lf 8486367050803601473564) (lf 103914654638235) (lf 103914654638235)) (node (lf 35738356162593) (lf 12885524544) (lf 35738356162593) (lf 35738356162593)) (node (lf 131407143526599) (lf 1130514566540247052) (lf 131407143526599) (lf 131407143526599)) (node (lf 3359091) (lf 130852219371546) (lf 3359091) (lf 3359091))) (node (node (lf 55528894341157) (lf 8264952087519248678956) (lf 55528894341157) (lf 55528894341157)) (node (lf 117661167575234) (lf 900825483691229248) (lf 117661167575234) (lf 117661167575234)) (node (lf 679987) (lf 16845668388) (lf 679987) (lf 679987)) (node (lf 105560230330379) (lf 14899675230) (lf 105560230330379) (lf 105560230330379)))) (node (node (node (lf 95118293049477) (lf 8265006119719660945432) (lf 95118293049477) (lf 95118293049477)) (node (lf 8707709974640019669132) (lf 8265006135112823734324) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1728659) (lf 1026940568519524428) (lf 1728659) (lf 1728659)) (node (lf 3244301) (lf 82472499068936) (lf 3244301) (lf 3244301))) (node (node (lf 100615582834835) (lf 7895981168451274506268) (lf 100615582834835) (lf 100615582834835)) (node (lf 101717107957911) (lf 7896107283534492270646) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101321435) (lf 8855464099248444571744) (lf 15101321435) (lf 15101321435)) (node (lf 3547567) (lf 82473304375316) (lf 3547567) (lf 3547567))) (node (node (lf 1564823) (lf 981870486714155036) (lf 1564823) (lf 1564823)) (node (lf 141300197630113) (lf 13422641224) (lf 141300197630113) (lf 141300197630113)) (node (lf 1630363545428901930) (lf 1130494776001740822) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3441023) (lf 93469494558756) (lf 3441023) (lf 3441023))) (node (node (lf 125906229502117) (lf 11543347244) (lf 125906229502117) (lf 125906229502117)) (node (lf 13490512069) (lf 8412679173491640680512) (lf 13490512069) (lf 13490512069)) (node (lf 8121147479) (lf 1130512369530224682) (lf 8121147479) (lf 8121147479)) (node (lf 123153758814219) (lf 122058944790596) (lf 123153758814219) (lf 123153758814219))))) (node (node (node (node (lf 106663500726404) (lf 702645113209454616) (lf 106663500726404) (lf 106663500726404)) (node (lf 11879637129) (lf 94565114150956) (lf 11879637129) (lf 11879637129)) (node (lf 14631395522) (lf 8855473088855513284672) (lf 14631395522) (lf 14631395522)) (node (lf 17249018103) (lf 1130511271360757822) (lf 17249018103) (lf 17249018103))) (node (node (lf 5436219409) (lf 1035911484024651800) (lf 5436219409) (lf 5436219409)) (node (lf 11216124826914795126800) (lf 8043744285419708792884) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14967038151) (lf 131948912394316) (lf 14967038151) (lf 14967038151)) (node (lf 3244315) (lf 7674701293364533772296) (lf 3244315) (lf 3244315))) (node (node (lf 10268893321) (lf 7379517370382741323804) (lf 10268893321) (lf 10268893321)) (node (lf 12416639129) (lf 963870382929657910) (lf 12416639129) (lf 12416639129)) (node (lf 7181492323) (lf 1130480481410842632) (lf 7181492323) (lf 7181492323)) (node (lf 3244369) (lf 828750302432985110) (lf 3244369) (lf 3244369))) (node (node (lf 12953329817) (lf 8855419025868775440412) (lf 12953329817) (lf 12953329817)) (node (lf 15235375299) (lf 14362329174) (lf 15235375299) (lf 15235375299)) (node (lf 69826438324271) (lf 1130512368456482842) (lf 69826438324271) (lf 69826438324271)) (node (lf 963869282075574279) (lf 107763548586026) (lf 963869282075574279) (lf 963869282075574279)))) (node (node (node (lf 11074117765) (lf 7896017195049270280216) (lf 11074117765) (lf 11074117765)) (node (lf 90068884478223274941366282) (lf 1116987274044571692) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5302214727) (lf 963880279876485192) (lf 5302214727) (lf 5302214727)) (node (lf 17249018097) (lf 16845979722) (lf 17249018097) (lf 17249018097))) (node (node (lf 15944596496403) (lf 9150566928849641881624) (lf 15944596496403) (lf 15944596496403)) (node (lf 12282388627) (lf 1026919679543509044) (lf 12282388627) (lf 12282388627)) (node (lf 1794139) (lf 8486529212276024311894) (lf 1794139) (lf 1794139)) (node (lf 3309867) (lf 7674521151578461880332) (lf 3309867) (lf 3309867))) (node (node (lf 119857237680274) (lf 125354795368476) (lf 119857237680274) (lf 119857237680274)) (node (lf 864795044384964764) (lf 1026920777712959542) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 129757741859012) (lf 16845438984) (lf 129757741859012) (lf 129757741859012)) (node (lf 3457383) (lf 107762206408726) (lf 3457383) (lf 3457383))) (node (node (lf 12013838499) (lf 1035913684658733084) (lf 12013838499) (lf 12013838499)) (node (lf 1630279) (lf 136354743648356) (lf 1630279) (lf 1630279)) (node (lf 132507057660081) (lf 1130525562998865952) (lf 132507057660081) (lf 132507057660081)) (node (lf 14630469643) (lf 936856486981271620) (lf 14630469643) (lf 14630469643)))) (node (node (node (lf 13490004101) (lf 109961363914776) (lf 13490004101) (lf 13490004101)) (node (lf 97318390292645) (lf 119858847760436) (lf 97318390292645) (lf 97318390292645)) (node (lf 131956429430984) (lf 9150666034429723279432) (lf 131956429430984) (lf 131956429430984)) (node (lf 3449251) (lf 7453151213295266594824) (lf 3449251) (lf 3449251))) (node (node (lf 12147990677) (lf 1080947480969691160) (lf 12147990677) (lf 12147990677)) (node (lf 828761849185206420) (lf 12214845494) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1567305452923486236) (lf 1008926171754922074) (lf 1567305452923486236) (lf 1567305452923486236)) (node (lf 3424567) (lf 12349177868) (lf 3424567) (lf 3424567))) (node (node (lf 720662262378037388) (lf 864776898818342940) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 175926222913568) (lf 125357211287616) (lf 175926222913568) (lf 175926222913568)) (node (lf 135805726941351) (lf 1130488178797658132) (lf 135805726941351) (lf 135805726941351)) (node (lf 3408249) (lf 882806692772347936) (lf 3408249) (lf 3408249))) (node (node (lf 12148056227) (lf 100067101294636) (lf 12148056227) (lf 12148056227)) (node (lf 126458200121538) (lf 900825485704495168) (lf 126458200121538) (lf 126458200121538)) (node (lf 2023635) (lf 138001058676774) (lf 2023635) (lf 2023635)) (node (lf 119852807847943) (lf 7674728344649111994430) (lf 119852807847943) (lf 119852807847943)))) (node (node (node (lf 11544002701) (lf 8855301930079440338968) (lf 11544002701) (lf 11544002701)) (node (lf 4228259887) (lf 8855301945472603127860) (lf 4228259887) (lf 4228259887)) (node (lf 14698569923) (lf 1117012562409111628) (lf 14698569923) (lf 14698569923)) (node (lf 3211535) (lf 7305604282303086018568) (lf 3211535) (lf 3211535))) (node (node (lf 14429905047) (lf 8855211860285916020764) (lf 14429905047) (lf 14429905047)) (node (lf 105015642841255) (lf 8855337975369133785142) (lf 105015642841255) (lf 105015642841255)) (node (lf 1843297) (lf 1117015860944126048) (lf 1843297) (lf 1843297)) (node (lf 3227973) (lf 828750302298767380) (lf 3227973) (lf 3227973))) (node (node (lf 1318945) (lf 85769021128732) (lf 1318945) (lf 1318945)) (node (lf 9445602264933595480224) (lf 14362001484) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15906676909) (lf 1130507970141470742) (lf 15906676909) (lf 15906676909)) (node (lf 774704900767711243) (lf 12349374500) (lf 774704900767711243) (lf 774704900767711243))) (node (node (lf 1368103) (lf 125355869110316) (lf 1368103) (lf 1368103)) (node (lf 114912455598217) (lf 8265123235300205346880) (lf 114912455598217) (lf 114912455598217)) (node (lf 8523800631) (lf 16845717546) (lf 8523800631) (lf 8523800631)) (node (lf 131948912394251) (lf 122059079008326) (lf 131948912394251) (lf 131948912394251)))))) (node (node (node (node (node (lf 286727) (lf 7084252369413516525592) (lf 130855843250256) (lf 286727)) (node (lf 10847144912192639614982) (lf 7379562415175108132908) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 50032947060803) (lf 981890280339488832) (lf 50032947060803) (lf 50032947060803)) (node (lf 16712130775) (lf 1130514568956166192) (lf 16712130775) (lf 16712130775))) (node (node (lf 647175) (lf 8265042148516679974936) (lf 647175) (lf 647175)) (node (lf 4228243495) (lf 8486403092794760036404) (lf 4228243495) (lf 4228243495)) (node (lf 1613973) (lf 1080987063388209228) (lf 1613973) (lf 1613973)) (node (lf 3195157) (lf 7674566185375712411656) (lf 3195157) (lf 3195157))) (node (node (lf 18143619768329) (lf 7379508363183486566428) (lf 18143619768329) (lf 18143619768329)) (node (lf 7010591510958326464662) (lf 1008906378532192310) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101321425) (lf 1117018059967381604) (lf 15101321425) (lf 15101321425)) (node (lf 3293511) (lf 891813891221798932) (lf 3293511) (lf 3293511))) (node (node (lf 35736342700049) (lf 8265105201110486532124) (lf 35736342700049) (lf 35736342700049)) (node (lf 5033730115) (lf 868428) (lf 5033730115) (lf 5033730115)) (node (lf 62129856929871) (lf 1130525562327777302) (lf 62129856929871) (lf 62129856929871)) (node (lf 1026906483658555403) (lf 999900283486847014) (lf 1026906483658555403) (lf 1026906483658555403)))) (node (node (node (lf 4630585349) (lf 774702703892070424) (lf 4630585349) (lf 4630585349)) (node (lf 12416589961) (lf 963864885371519020) (lf 12416589961) (lf 12416589961)) (node (lf 5167996997) (lf 1080969472141819968) (lf 5167996997) (lf 5167996997)) (node (lf 2105595) (lf 16845881406) (lf 2105595) (lf 2105595))) (node (node (lf 1812127763) (lf 8043744270026546003992) (lf 1812127763) (lf 1812127763)) (node (lf 132504104607917) (lf 963869284760207412) (lf 132504104607917) (lf 132504104607917)) (node (lf 1761481) (lf 8265123247394833252438) (lf 1761481) (lf 1761481)) (node (lf 3244321) (lf 8191246156226359771144) (lf 3244321) (lf 3244321))) (node (node (lf 10805780617) (lf 8412535038512355262492) (lf 10805780617) (lf 10805780617)) (node (lf 12416622745) (lf 8412697182392592056374) (lf 12416622745) (lf 12416622745)) (node (lf 15504007363) (lf 1130493675550572552) (lf 15504007363) (lf 15504007363)) (node (lf 3277151) (lf 7674638250666331865110) (lf 3277151) (lf 3277151))) (node (node (lf 123708011454617) (lf 1008892085552283676) (lf 123708011454617) (lf 123708011454617)) (node (lf 55530236715013) (lf 136354072559706) (lf 55530236715013) (lf 55530236715013)) (node (lf 1958118) (lf 1130534358689366042) (lf 1958118) (lf 1958118)) (node (lf 1008906378532012039) (lf 104465416306736) (lf 1008906378532012039) (lf 1008906378532012039)))) (node (node (node (lf 73735) (lf 100065759117336) (lf 73735) (lf 73735)) (node (lf 1409195) (lf 7896026217641687826484) (lf 1409195) (lf 1409195)) (node (lf 7449862223) (lf 9150566955237920948296) (lf 7449862223) (lf 7449862223)) (node (lf 17248821441) (lf 1130534363252768862) (lf 17248821441) (lf 17248821441))) (node (node (lf 83417800140907063963435012) (lf 8855446045267516456984) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 169328347856916) (lf 105565330604086) (lf 169328347856916) (lf 169328347856916)) (node (lf 52232909840411) (lf 1035945570495938646) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244337) (lf 87970325725196) (lf 3244337) (lf 3244337))) (node (node (lf 15944730714125) (lf 10470015004) (lf 15944730714125) (lf 15944730714125)) (node (lf 1432179870104207406) (lf 1035927978309894198) (lf 1432179870104207406) (lf 1432179870104207406)) (node (lf 1892455) (lf 1130491476795719692) (lf 1892455) (lf 1892455)) (node (lf 3285391) (lf 7010483408616565243930) (lf 3285391) (lf 3285391))) (node (node (lf 12013887651) (lf 1080949680932519964) (lf 12013887651) (lf 12013887651)) (node (lf 56630687948871) (lf 15436071014) (lf 56630687948871) (lf 56630687948871)) (node (lf 9445818464107209818288) (lf 1130500274499485732) (lf 9445818464107209818288) (lf 9445818464107209818288)) (node (lf 868359) (lf 13289062470) (lf 868359) (lf 868359)))) (node (node (node (lf 352267) (lf 10201415704) (lf 352267) (lf 352267)) (node (lf 130304007577741) (lf 131953475846196) (lf 130304007577741) (lf 130304007577741)) (node (lf 1728595) (lf 1026938369496236108) (lf 1728595) (lf 1728595)) (node (lf 3178761) (lf 6493929528659879837704) (lf 3178761) (lf 3178761))) (node (node (lf 47832447000599) (lf 1116976278928293912) (lf 47832447000599) (lf 47832447000599)) (node (lf 30239992635415) (lf 8265006136212335362102) (lf 30239992635415) (lf 30239992635415)) (node (lf 69825364451415) (lf 8855473103149164445786) (lf 69825364451415) (lf 69825364451415)) (node (lf 3309887) (lf 108861046964236) (lf 3309887) (lf 3309887))) (node (node (lf 1319067) (lf 8412616103305648078876) (lf 1319067) (lf 1319067)) (node (lf 106115691389089) (lf 12885934144) (lf 106115691389089) (lf 106115691389089)) (node (lf 1071983720075411622) (lf 1130500273425743892) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3539321) (lf 1071957877122252832) (lf 3539321) (lf 3539321))) (node (node (lf 12148121765) (lf 8043600165833586163756) (lf 12148121765) (lf 12148121765)) (node (lf 44535120437257) (lf 1008911876090331200) (lf 44535120437257) (lf 44535120437257)) (node (lf 1859795) (lf 1130525563401519142) (lf 1859795) (lf 1859795)) (node (lf 8456339467) (lf 8191291221909447508030) (lf 8456339467) (lf 8456339467))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8043483061248158040088) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15503515811) (lf 7896107278036934131756) (lf 15503515811) (lf 15503515811)) (node (lf 58829979607107) (lf 9150593972437638709312) (lf 58829979607107) (lf 58829979607107)) (node (lf 16577650871) (lf 138001461477438) (lf 16577650871) (lf 16577650871))) (node (node (lf 3288473613) (lf 8855337958876459368472) (lf 3288473613) (lf 3288473613)) (node (lf 35737416622125) (lf 963869282075770932) (lf 35737416622125) (lf 35737416622125)) (node (lf 52232641372183) (lf 125351439925324) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227927) (lf 891813890416492552) (lf 3227927) (lf 3227927))) (node (node (lf 1261025489527685128) (lf 8264952078723155656732) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 9076653869361651826838) (lf 1080963973643862070) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101206689) (lf 126452293779558) (lf 15101206689) (lf 15101206689)) (node (lf 3162443) (lf 104463537258516) (lf 3162443) (lf 3162443))) (node (node (lf 10625756950164750401552) (lf 8855401011470265925660) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 13624713411) (lf 119861129461846) (lf 13624713411) (lf 13624713411)) (node (lf 62129856897071) (lf 1130493676758532122) (lf 62129856897071) (lf 62129856897071)) (node (lf 11543085063) (lf 130853024677926) (lf 11543085063) (lf 11543085063)))) (node (node (node (lf 2483200005) (lf 774702705905336344) (lf 2483200005) (lf 2483200005)) (node (lf 101166211170440) (lf 981879283881033772) (lf 101166211170440) (lf 101166211170440)) (node (lf 5436448781) (lf 1080973869248512072) (lf 5436448781) (lf 5436448781)) (node (lf 2105533) (lf 1130514570432561222) (lf 2105533) (lf 2105533))) (node (node (lf 14161191059) (lf 963853890255241240) (lf 14161191059) (lf 14161191059)) (node (lf 3691421747) (lf 981883683269722164) (lf 3691421747) (lf 3691421747)) (node (lf 1843401) (lf 9150566962934502342742) (lf 1843401) (lf 1843401)) (node (lf 3211559) (lf 122054918258696) (lf 3211559) (lf 3211559))) (node (node (lf 1270030489893355530) (lf 819740902544556060) (lf 1270030489893355530) (lf 1270030489893355530)) (node (lf 9150449853405433594008) (lf 981884782781349942) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 55531981545509) (lf 138001058430984) (lf 55531981545509) (lf 55531981545509)) (node (lf 3391845) (lf 936849887629803542) (lf 3391845) (lf 3391845))) (node (node (lf 2885984291) (lf 8486529180390187106332) (lf 2885984291) (lf 2885984291)) (node (lf 125907571876035) (lf 15033253984) (lf 125907571876035) (lf 125907571876035)) (node (lf 202317723713584) (lf 1130500274231050272) (lf 202317723713584) (lf 202317723713584)) (node (lf 100062672109579) (lf 891817192172601406) (lf 100062672109579) (lf 100062672109579)))) (node (node (node (lf 1122313) (lf 8264961083723387158552) (lf 1122313) (lf 1122313)) (node (lf 26941055131685) (lf 8486322028001467220020) (lf 26941055131685) (lf 26941055131685)) (node (lf 62127843418185) (lf 1026930674659786824) (lf 62127843418185) (lf 62127843418185)) (node (lf 3195139) (lf 5903588682303826657288) (lf 3195139) (lf 3195139))) (node (node (lf 10537312403) (lf 1026904285038542872) (lf 10537312403) (lf 10537312403)) (node (lf 103915996995749) (lf 119858981978166) (lf 103915996995749) (lf 103915996995749)) (node (lf 1126020317460381850) (lf 1080981566769725526) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3391797) (lf 93467883945996) (lf 3391797) (lf 3391797))) (node (node (lf 1946329101) (lf 8043645193033766928412) (lf 1946329101) (lf 1946329101)) (node (lf 12953575607) (lf 1080963974583681078) (lf 12953575607) (lf 12953575607)) (node (lf 13208400242012121219110) (lf 1130500272888872972) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3441009) (lf 12349292570) (lf 3441009) (lf 3441009))) (node (node (lf 29140078338083) (lf 7379508371979579588652) (lf 29140078338083) (lf 29140078338083)) (node (lf 98531217821735768159698950) (lf 136355548954736) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 974899) (lf 1130512369127571492) (lf 974899) (lf 974899)) (node (lf 1026926274868150283) (lf 999913478834339920) (lf 1026926274868150283) (lf 1026926274868150283)))) (node (node (node (lf 80999653353768227677749252) (lf 7379562404179991855128) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8707709976289488486564) (lf 864790089602433076) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1761491) (lf 1117010363385823308) (lf 1761491) (lf 1761491)) (node (lf 3293449) (lf 7453160220494521352200) (lf 3293449) (lf 3293449))) (node (node (lf 10256777044238889312274) (lf 7084324429206577840156) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 11437512784544503578646) (lf 8855301946572114755638) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12913288357932669026382) (lf 1080983765792981082) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 3440961) (lf 7010438369321756573716) (lf 3440961) (lf 3440961))) (node (node (lf 1269911) (lf 9150485866255372320796) (lf 1269911) (lf 1269911)) (node (lf 106115557105825) (lf 123158724870216) (lf 106115557105825) (lf 106115557105825)) (node (lf 61030076604459) (lf 1130488178931875862) (lf 61030076604459) (lf 61030076604459)) (node (lf 3359103) (lf 122056528871456) (lf 3359103) (lf 3359103))) (node (node (lf 15369412773) (lf 819749698637578284) (lf 15369412773) (lf 15369412773)) (node (lf 1477224663142154248) (lf 1080969471202000960) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 2023543) (lf 138001058709546) (lf 2023543) (lf 2023543)) (node (lf 1008926169741606919) (lf 108864805060676) (lf 1008926169741606919) (lf 1008926169741606919))))) (node (node (node (node (lf 1335443) (lf 702645111867277336) (lf 1335443) (lf 1335443)) (node (lf 12416508069) (lf 981879282807177260) (lf 12416508069) (lf 12416508069)) (node (lf 14631395522) (lf 8855464081656258527296) (lf 14631395522) (lf 14631395522)) (node (lf 25233924214) (lf 138003608961118) (lf 25233924214) (lf 25233924214))) (node (node (lf 5435957257) (lf 981868287690899480) (lf 5435957257) (lf 5435957257)) (node (lf 62125695672337) (lf 1035926877187440692) (lf 62125695672337) (lf 62125695672337)) (node (lf 12618104422856248573974) (lf 1080990361923141708) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3490073) (lf 1071957875511640072) (lf 3490073) (lf 3490073))) (node (node (lf 88520954929289) (lf 810733703289798684) (lf 88520954929289) (lf 88520954929289)) (node (lf 12953526455) (lf 8265105215404137693238) (lf 12953526455) (lf 12953526455)) (node (lf 6913040483) (lf 1117024657037197418) (lf 6913040483) (lf 6913040483)) (node (lf 3391821) (lf 114359142055956) (lf 3391821) (lf 3391821))) (node (node (lf 10805813401) (lf 8412697168098940895260) (lf 10805813401) (lf 10805813401)) (node (lf 14161600707) (lf 14362165334) (lf 14161600707) (lf 14161600707)) (node (lf 61030076833871) (lf 138001058578458) (lf 61030076833871) (lf 61030076833871)) (node (lf 900818886352863239) (lf 12349423658) (lf 900818886352863239) (lf 900818886352863239)))) (node (node (node (lf 11074084997) (lf 98966247473176) (lf 11074084997) (lf 11074084997)) (node (lf 25841543503907) (lf 1035922479409578028) (lf 25841543503907) (lf 25841543503907)) (node (lf 5436465223) (lf 8265105225299742343240) (lf 5436465223) (lf 5436465223)) (node (lf 1720444884563640414) (lf 1130534361642156102) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 14161240211) (lf 8265123213309972791320) (lf 14161240211) (lf 14161240211)) (node (lf 12148170915) (lf 1008905281033994292) (lf 12148170915) (lf 12148170915)) (node (lf 1646745) (lf 1008923971389489238) (lf 1646745) (lf 1646745)) (node (lf 3162411) (lf 828744804203675660) (lf 3162411) (lf 3162411))) (node (node (lf 10537361555) (lf 117658213859356) (lf 10537361555) (lf 10537361555)) (node (lf 12685058221) (lf 8855446061760190873654) (lf 12685058221) (lf 12685058221)) (node (lf 195719848296484) (lf 1130514566271811592) (lf 195719848296484) (lf 195719848296484)) (node (lf 3539301) (lf 104463671476246) (lf 3539301) (lf 3539301))) (node (node (lf 6644097059) (lf 1035913683316555804) (lf 6644097059) (lf 6644097059)) (node (lf 125907571875973) (lf 126459138850916) (lf 125907571875973) (lf 125907571875973)) (node (lf 132507192107185) (lf 1130512368859136032) (lf 132507192107185) (lf 132507192107185)) (node (lf 622599) (lf 1071961177267748926) (lf 622599) (lf 622599)))) (node (node (node (lf 79791760533807327459983364) (lf 8855256894083166552088) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1351106279510458404) (lf 109963242962996) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 62127843385361) (lf 1035937873914544200) (lf 62127843385361) (lf 62127843385361)) (node (lf 3285391) (lf 6493920521460625080328) (lf 3285391) (lf 3285391))) (node (node (lf 12147957909) (lf 1035911484293300248) (lf 12147957909) (lf 12147957909)) (node (lf 103915996881045) (lf 12214681654) (lf 103915996881045) (lf 103915996881045)) (node (lf 794701) (lf 1008926170412744794) (lf 794701) (lf 794701)) (node (lf 3522869) (lf 891813890684928012) (lf 3522869) (lf 3522869))) (node (node (lf 86322065875085) (lf 864776897476165660) (lf 86322065875085) (lf 86322065875085)) (node (lf 175926223028272) (lf 117660629778496) (lf 175926223028272) (lf 175926223028272)) (node (lf 131407143526567) (lf 1130525561656688652) (lf 131407143526567) (lf 131407143526567)) (node (lf 3391859) (lf 93469226123296) (lf 3391859) (lf 3391859))) (node (node (lf 55528894275589) (lf 8486313016404165951532) (lf 55528894275589) (lf 55528894275589)) (node (lf 126457260597442) (lf 7896107289032050409536) (lf 126457260597442) (lf 126457260597442)) (node (lf 1666396739890462770) (lf 1130534359360454692) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 1080969471201902603) (lf 1071978769453793374) (lf 1080969471201902603) (lf 1080969471201902603)))) (node (node (node (lf 94568470126724) (lf 8412580072309605793816) (lf 94568470126724) (lf 94568470126724)) (node (lf 8707709976289488437388) (lf 8412580087702768582708) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14698602707) (lf 1035947767908483148) (lf 14698602707) (lf 14698602707)) (node (lf 3260685) (lf 5903651732698609958920) (lf 3260685) (lf 3260685))) (node (node (lf 12282175639) (lf 8043555121041219354652) (lf 12282175639) (lf 12282175639)) (node (lf 105015777091751) (lf 8043681236124437119030) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101321431) (lf 1026943868799320160) (lf 15101321431) (lf 15101321431)) (node (lf 3490115) (lf 7010456383720266088468) (lf 3490115) (lf 3490115))) (node (node (lf 1826967) (lf 1008892084881031196) (lf 1826967) (lf 1826967)) (node (lf 7121298999747529801888) (lf 131954818023496) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1630361895557480490) (lf 1130496975025029142) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3539327) (lf 828759099465662500) (lf 3539327) (lf 3539327))) (node (node (lf 125905692565637) (lf 117659287601196) (lf 125905692565637) (lf 125905692565637)) (node (lf 14027399367) (lf 8486466149786613104704) (lf 14027399367) (lf 14027399367)) (node (lf 8121147447) (lf 1130514568553513002) (lf 8121147447) (lf 8121147447)) (node (lf 125351439925259) (lf 130855037943876) (lf 125351439925259) (lf 125351439925259))))) (node (node (node (node (lf 1089541) (lf 6641602569237720039448) (lf 1089541) (lf 1089541)) (node (lf 12416508041) (lf 94566456328236) (lf 12416508041) (lf 12416508041)) (node (lf 14631395522) (lf 1035933475868033088) (lf 14631395522) (lf 14631395522)) (node (lf 16712130745) (lf 1130512370872401982) (lf 16712130745) (lf 16712130745))) (node (node (lf 1204243) (lf 83569997873176) (lf 1204243) (lf 1204243)) (node (lf 91882494649641645491191824) (lf 8265105214304626065460) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 16577650887) (lf 8456585292) (lf 16577650887) (lf 16577650887)) (node (lf 3293467) (lf 8191210127429340741640) (lf 3293467) (lf 3293467))) (node (node (lf 88520954912905) (lf 819740899189112860) (lf 88520954912905) (lf 88520954912905)) (node (lf 16711622839) (lf 8855401025763917086774) (lf 16711622839) (lf 16711622839)) (node (lf 7181459523) (lf 1130484879457419272) (lf 7181459523) (lf 7181459523)) (node (lf 3359063) (lf 7674566193072293806102) (lf 3359063) (lf 3359063))) (node (node (lf 15100813465) (lf 9150566931048665137180) (lf 15100813465) (lf 15100813465)) (node (lf 1613893) (lf 123159932829786) (lf 1613893) (lf 1613893)) (node (lf 110621361578709332299202606) (lf 1130514567479771162) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 12214255623) (lf 111062083518506) (lf 12214255623) (lf 12214255623)))) (node (node (node (lf 13221601413) (lf 8264952076524132401176) (lf 13221601413) (lf 13221601413)) (node (lf 10994736874783114616842) (lf 100067638165556) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 6375989323) (lf 8265123239698251857992) (lf 6375989323) (lf 6375989323)) (node (lf 17249018081) (lf 1130534361910591562) (lf 17249018081) (lf 17249018081))) (node (node (lf 29138736029715) (lf 981868290106933272) (lf 29138736029715) (lf 29138736029715)) (node (lf 819754100241744018) (lf 8855473082258443518004) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 6376087635) (lf 1026938369899003990) (lf 6376087635) (lf 6376087635)) (node (lf 3391789) (lf 7010456379322219577356) (lf 3391789) (lf 3391789))) (node (node (lf 1286173) (lf 126454307012636) (lf 1286173) (lf 1286173)) (node (lf 1564735) (lf 8855464076158700388406) (lf 1564735) (lf 1564735)) (node (lf 129757741858980) (lf 1130534357481406472) (lf 129757741858980) (lf 129757741858980)) (node (lf 3391851) (lf 108861718052886) (lf 3391851) (lf 3391851))) (node (node (lf 15235063971) (lf 1080949679992946716) (lf 15235063971) (lf 15235063971)) (node (lf 47833655337027) (lf 15301853284) (lf 47833655337027) (lf 47833655337027)) (node (lf 141303419117745) (lf 16845635616) (lf 141303419117745) (lf 141303419117745)) (node (lf 15033171975) (lf 999906881764573252) (lf 15033171975) (lf 15033171975)))) (node (node (node (lf 13490135177) (lf 10201169944) (lf 13490135177) (lf 13490135177)) (node (lf 97318390292621) (lf 123157382692916) (lf 97318390292621) (lf 97318390292621)) (node (lf 15034097864) (lf 1080973870188331080) (lf 15034097864) (lf 15034097864)) (node (lf 3482023) (lf 7674512142180183867400) (lf 3482023) (lf 3482023))) (node (node (lf 12147925125) (lf 1116976278525526040) (lf 12147925125) (lf 12147925125)) (node (lf 846776247694688404) (lf 7379562420672666271798) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1826911) (lf 1026940568922259546) (lf 1826911) (lf 1826911)) (node (lf 3473719) (lf 1071957875780075532) (lf 3473719) (lf 3473719))) (node (node (lf 846764701413228692) (lf 900805692481929244) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 106115691421881) (lf 126456722931776) (lf 106115691421881) (lf 106115691421881)) (node (lf 131407143297191) (lf 1130491477332590612) (lf 131407143297191) (lf 131407143297191)) (node (lf 3424633) (lf 891813892027105312) (lf 3424633) (lf 3424633))) (node (node (lf 15369281699) (lf 7084369473998944649260) (lf 15369281699) (lf 15369281699)) (node (lf 1646665) (lf 8855337980866691924032) (lf 1646665) (lf 1646665)) (node (lf 2023603) (lf 1130507971215212582) (lf 2023603) (lf 2023603)) (node (lf 123151745384455) (lf 8191237178713918963774) (lf 123151745384455) (lf 123151745384455)))) (node (node (node (lf 94568470126724) (lf 9150449835259330035736) (lf 94568470126724) (lf 94568470126724)) (node (lf 7449485359) (lf 864790092957876276) (lf 7449485359) (lf 7449485359)) (node (lf 14698569875) (lf 119855223881804) (lf 14698569875) (lf 14698569875)) (node (lf 3244303) (lf 7453178234893030866952) (lf 3244303) (lf 3244303))) (node (node (lf 963870386017198226) (lf 774704906270769180) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 100617327796375) (lf 9150485880549023481910) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510338129) (lf 9150666047623862812768) (lf 6510338129) (lf 6510338129)) (node (lf 3162439) (lf 7010483405318030360596) (lf 3162439) (lf 3162439))) (node (node (lf 18143888220177) (lf 1080949679992700956) (lf 18143888220177) (lf 18143888220177)) (node (lf 9445602264933327044768) (lf 14630469708) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 131957302001836) (lf 1130511268676403222) (lf 131957302001836) (lf 131957302001836)) (node (lf 864776894657298439) (lf 7231979450987862016036) (lf 864776894657298439) (lf 864776894657298439))) (node (node (lf 56628540137507) (lf 11543593004) (lf 56628540137507) (lf 56628540137507)) (node (lf 13490495625) (lf 8412697187890150195264) (lf 13490495625) (lf 13490495625)) (node (lf 7986798679) (lf 1130534359763107882) (lf 7986798679) (lf 7986798679)) (node (lf 6346382606463792283672) (lf 130855172161606) (lf 6346382606463792283672) (lf 6346382606463792283672)))))))
set_option maxRecDepth 524288 in
private def p32470 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e0338251011e001a043c625010e11042238445210a43be8298e32a1db1adc86390eb848e37f2874c68f01d5439e223816d1bf5439602a800301d50a7e14f8088a16f1dac36246b7a16e085c85b81c11ada18ac313817902ea05c40b5838106a20b8c10c8d7b0d6e3802871d0db01111ade86f86b6984f1d643474c1d984e30842ca8c1ca1c318a431385c2a1b71a3c3ac867e8d6f34bc024827f012a36c46cb90db020e029c340904501d50a7e341829f0cb7196c365400784fe189414d909b0d86001c024804d0c9a35dc6c086b720a608f42b78d82a1bf01940338d92a1b343646e450dd82b6423286cc24f1bdd43463b4868aa16f18ac31481c104de35b40bc817502e205ac6fe8067050a43446e38d731b1e36a46e98099088e436485b81071b92087c69350d9827e050403b803b1ac143466b681c11bfa0a14033816b02ea05e48688daf1af2382422390d721b234b285bc049216d436610f8e00a1af01240128093020e425602a8089212a199a868cd6d038243446fe81af050a019c0b5817102ea05e4315862904de18942f085d9049e435c86c82f706a2084c1a9829b0ac61b0c829864d0d6e08f42b78d830092421286bc6250102026486b841b1b71436e6bd8e170092111c04450d98c4a35ec02490d70836384a86bc28500ce1894220856f145e08f435c86510cfa022404c8d8d098e36f2868c0130c5618a40e090ab84de01ea6e6cdcd1a4e0f8c6e75085850a019c7038dd11b7238ec1278099088e426a6b6c62b0c5235b484290ab21a2435613781c18382092a868d0ab21a2386a869c547079d43461b290c985ee0d42855cdeb21a238348698d6d2192097c6ff828100ce012c0bc8e472116022433f86550d62427417190aaa1a74344706816b1b82024c69f817521a642ae8558350a1a717942ec8227061943468428dd71bd606b46b6824d02e2369c03290d1219e02640b58dc0a1a3422c0bc8e46a19f09ec0258089213619fc1a9865506a21ac41718202a10b43246b6824d04c609946ff8e0d00ce09e40bc817502d6391c6c58dc12116012404c80890cfe195435890851bd6426c84e835305c60d42842d0c91ada098c6ff806704ca383413c81791c8e422c0ba8d8b009205ac6e08099011219ec32686c3049a0a6c1a9908506a142b685686aca19b1da435650c99ab235b4863816b1b820234031862b0c5243246ff827502f205d40b88e471b16369c0a190cf020e4332867c049211640cc0448281042a37aa866c2231a7d432e3b5869aa19335646b690c702d637040468063049a189412e824b1bae006c01581711b4e050c03786710c9a1a640bc8175083e391c6c58e3f014e131c09850c78c5618a4862c273218709dc860c1bb049542fe3b486fea17b1a6c85dc76b0cf935b66b68e1aa067029c02490329adb091c6ff816b1b8235b4706836506a20b8c17c82f71b1637ac02481b30502088411382031bae34fc35680250126041c85cc64d0cce01526b6c2471bfe35b41278dd704a2356401e8dc1044a34fc85c813f00ed42e6023809904f2019c0bc817502e2391c6c58da72116041c85bc0a7011240ce33d867d0cfe193432886550d461a6c347818f0262138407646578132012c0c686a30d4e1aa432686550cae19ec356866b0d920224102805b00aa0a842a383c30896009c71b8e43206638b285ac20321671a44858c7470d6542be07580550d1642b63b48666a1071a943b586869adb420c31285e30bb205e40ba817102d6391c6c58d6d1c7e414c71b84a3091e2882855c3651c3542a6019807aa14f196c35a50a5834a144a851d05309451dce3b9873f8eda1cfa850c6b5213f022432d8682a13b06cc101509b8536426604490978d8642563b4867aa1270e3c29e4d6d9b4e37046b6862b0c4a131c47b909182c2423e0af803b00f535b609f8141028635b46ac908d807601da845c625088610fc844ce3720a638fa3a8c31f0c45197e32f8750a10f07bc828501d8be24072842c2f71c35420e0bc81711c8e130c6d346e18b4e170a331c6630dc1070e0e181c50bd91996332876ea10317c431d507f8c320b1c83ec75d0d9f1db4367465d8ebe197437783568ccb19943ad8618a0f717fc1e28490a0f30ad416d507781760b1a83ac63d0c4541ce2f88618a0e3410c00e506f8bfa18ea836c18b06b141ae37586d98ee21b62368c6d106b219743775069855e0b1a34bc0e705dd19863308696a0cf197436e82ee8e3f1dc438f50658ec21b42831c017003214aa830c60320bf039c249505d8532061c1ae505b8c6e16b43b787710e9541662fe834305d9415e0dd82610485415616980ad01c1414e1ca841ea0a30c84827c33105b1413605480e0a0970a74824c6ad0ed21b0a823c3330c65047e08f8060a08b1d1c3485043837a06fc2f65041824e40fe2008060a07b049c81dc3ff00c140e60b690368e471da439150379a6e131c69d503583de151220bc38f082d40ce1f9838d07ad40c61fc83d6a05f0ff4030502d87f20f52815c1f903ca0072814c33b0c65409e19a8632a04b070412150238c2e14cc810c75d0e5f1db4397501f8bd617740b781710615407630b86390eb6406e3b8876ea03317d430c50178bee186280ac47308ea0072809c2950b6540460e08212a01f11348054257852a095a806c44f08aa3222805c3c507d1) (ReplayFast.packedGroup 6 0x168c6c386351b1545863a38680a29f16ec2d1504b86ca0d423afc7610ebd37563418088851f36640b78d7c818f031c147904b229e37547135153849637c26eac16f0c56189c8b5862b0bca176431489ff05ce0c4418581c11ba90b9e1738bcca29f412c6cc828f018e18ac31391611b22453c1bc837d062e454a8b0c1c10c5618a44ff826f042e365a8a9c62502d205b40d08d6f1b460ba45a68b2b09c62cd28a7d04b22a6453c0b48d8ca2a736446cc85e50bb235bc18882e915ad453e1478d9520963664899c35516c1412e14780c7047a05c46ca91331b22012c13d914f06a2169c171816b0a8e168c6c682090b520264825514f851e031c0b88d95226608f41a98d9104f6012c312816b02f236348a18da30132414c6cf8069087e426a899d10d0c5618a40e091331bab085c137428f818e17942ec8bcd13fe0a8c5b0828f1b4a05bc6ea830b22c937565e685e50bb2086c1888ad70686389a147c171051d031e8a780c6851f365c0b58d8d0c9a089c0ba916110cd031e1478bcd0bca178431480c71b32365c1108d8f0a7e2ee40ea8a6520a20c545b082e786862b5a063cbcd0bca17640b780c706162b5c8a9916316c1031e0b7828d179a17942f085d90c52086c11083110a7e2b5c5dc80c716c20c846ea8a64818f0934123816f06860d5c6be8df11bbe1bb414082e70d9e031a147cbcd0bca17842ec8629229e36940b79167051e380c8b48b6106862b5c1888315042e29946e3853f03aa2ee28b4c62b0c4e45a2147c62b0c4e0a3c8b5cb6122d3059c1be5159a0fa0b12147d16702de2f342f285d90c4e18a414a8bc9051e0d0c56b831104221b82147c293051e0934123816f0f921f1c6be8df122b2093c1288ddf1b96354c0d98225229609046988d690d76453408287590cd601528b3c16f179a18ac2f285d90c4e0de41858b6122cb2b5c8b1c3431c1d453e126824702e2364c6cb864d02d605d48a788671b1a45866b781071a45457e2fd84e50c7545762d3823ca2b7383c8acc2170436372c1278e02818f05c412682471be2019c0b78d7d1c1e031c1278e03044e34c40b981671c4a36cc86b9157887e45268768e20818f383c1268dcb058a08941108d311c06031c6a982511be2436e0dd8248818f02548a6816f1afa452c6b480a1020a436c8a480c6a2ab091c6c94dd583aa37528a9c62b0c4e45460b3837aa29f089c1128d95049e363a063c625229635a4063813f027a004403b514b8c4a452a8a6c6250042008c6a98d69229702ac0ab813ca10310fc8768d9e8edf1dc43b79080a2931a1c3b58668a06f364c2b78d9e946340dc6914a299462139c51451478b96168a886d10d051a18ac3139147226e0d428a3d10d226617942ec914582ea0c328a1c5e10bb245062b485a6a27f09e413d8dd8a2670a3411e862b0c4e44cc89bc16b070144ce1a882110b4d4436123828d221a08f40b5817502e205e42d385a321be16a4899821f0abe152489f8d771a42361c13c8047226e426289fc549227544f62219098a27701246fe8279213244e67229137888610fc89ad0ed1c5d44ce31285e10bb235d46ec8dab1bce15a402482790132414c84c843f1bc54216221843f2109350689991351a8205046a251358292050c6ae51339abe36340a38d46a21b193488651318132351a886d133224e05ac0fe82470bc21764898808f013a02642d38d471b7644342b44d619ac2040c6b95133a24e05ac1238549226309ec0fe804b0bc217640bc85a70b4616a40b8856921be0ef48989099225a10fc6fd513184f6012c2d385a30a8e16a482590f0a24f0a3411e5125a24e44946a6512f820e0152896c6251bee414c6fa512b8eb21ac2893c25504a23712890c6a7223f1d6433550eb8c4a34dc8298d34a1b7012c89050cf8c4a110422290859bc6414c6f04c1d8092022486d80f2847b08f4561d0ed1c791946312824b0036107a2a4c099012a349211ece0b210a152404c823d06ce36fa11ec549223e43ac0d98d6d0ade012c0348e0b04fe18a4313835105c6427435786510d7208f414982970b8630822a4cd6d21d615bc8939085223e110403485491c15195660d8c1d0b163092326c32b063a0d422a4c1b3009609fc8678089049e19ec33f864d0caa1b0c35890f1213a152417182e706a20d4c19683210542162c5618d19058a44a683e8616a1d743ac6fe824d223e35b422080691c16092c0b581ab219e02646df512782ea3622842c00702ea05ac8425125849e352208fc035023d448e5a68b490b162d0a890c02300a9447e0038de8a23b378c2a58e2ea2371dac3395099a1320a7288cc54b1c69445e3128d911b3e152c8298d9ca22b02640b68daaa227406c3965111807a01da887c76b0d71443601983f900c1442e0d28380a21300f403d51078286022403891058cf61da43385103806601da880c585137943fe5e385851781045e31590fd00c2045c089815ea1fb18ac019803502c543ee22084451c5d43e633f80888e0f1ad43948706a1ef012c0268de0a1eb0814879c1ab049543c60d98204a1db189420d50858c56189c2f285d9061a0e041a846b78712123c1e740878c4a11042228e0720a63812003cd6d21da1adc0b58e19050a019c8638247042e0bdc10f835106a605e40ba8087210a001c6a38d431a92435c68e50859b5e371c69690d71af1)) (q (ReplayFast.packedGroup 6 0x388c2518e1f2173140c2478b909ab7011c85c47059a8e452c6af46ff825a031c0b38093012e36ec87687051b710f360e0823901e2059c0b98171008e38946de8dfb0126019c14183cd011219ec33f87690eb21a8c3478d5b06aa385c10d8e08879b05cc89790ed1c7508e6078808502ce05cc0b880470c4a0b8c11c8de71c4a36f40e08093020e37ec70b80670506085c6e98025035e435c02a86670ed21bfc325912f1c76414c20f8e3300360e0c1c78213001e38ac2a380e907c60f32897c43d088238cc72386738abe169a11cc0f1010a059c0b880470c4a08e48c18ddf1b56041c6e8908521e63764123824b049a005c00d813d083e04fc6f18069225e1dac339806f1a96097c6ed835504fa426a897c67d0d4a02241a0818ca1e702148428dd101e2059c6d5810702e2377c8c1804700ce0a0c84a50858042008c6a5914b1ac5374631290848473189411c8dcd887e111c221908b0b4e157c20d8e2e847303c40b38171008e373437f87690cce08e40128dd121e636ca6e8c239004a373437f87690cce07040788167008e37446d690f3812644ba6e8cdcd0e061d6433f8167008e013c033828321e6022404985491b8b086c6d747058ade453c6e042399b9a1c0c3ac867f02ce05c40238239042e37146e58da900ce0a0c6e842399b9a1c0c3ac867f0382059c0b88def0472019c8798dca847305c407881c11bde373438287470d221c0c3ac867f05c604b4063816702e606e4109821521da384c034856f232e168c2af85a921e636cc8c98e03012608e489d50f3808e0a0c6d88dd1812602226e7c3550541373607890f322c6373410b8e189b9b011c02786251ba2414c20f8dcf07060e3c2478dcd079137160e08def042e37128b1c0f1008e05c417190f321a607048b18dfca1a718947109053083e387c00d8383091e434c109516380ce03c40b3828321ae36fa879c1c101e204b4063816702e201a4879856f1be236b41458def042e435c6e250f385c603c402390f322c6151c35b91970abe373c10b8e10a32f375c10b8e1aa2c7084c2d381b91bad43ce03481c101e2059c0b891630b4e01a40e080470a8e1adc2af8e1f1b6e43cc6fa51639c5237046ff90f38506435a6bfc0470c4a414c20f8d8100360e0c1c782131afe151c3d1c3e3079503c60b78d88810b059c0b9817102de011c04280f11ae235f46c38093050e465c3d19199011219fc3ac86b1213a080c8798d768f4705bc0b880f11afa0a1c0b38d71012602142f285d903fa0c44023862b0c4e0df46bc83550f46458a078c167009e467c0789173812615246d740f1810a059c0b9816f008e03c414390af22de041c6af8dbd2296351c03191ab0d6a1ca48b951aba13a080c8d3d0f31b5942be02390e50e521ad4101800b000a42ba8cfc08502ce05cc02380f1050e469c8cf8dbd020e439439486b5213a080c8d4d0f31bf54396023866f0d2643928d3c0f1050e02140b380470126022c6a3914b04be357c6d681050142427485980eaa33f03c41438085008e467c3a386810d66080c10480090a8e02242d384472115467e042919f2342059c6df519f810a05bc0b885e50bb207f418891a481e302140b781710bca17640fe831102ce05cc0238625229a36cc7128093020e0154333866b0cda1da43ac87470d161a9c8d080eb01e22cbc04f84e5233d46963128acea34736e48298db6a3431aa434880470c4a041c07580f1013e13848cfc13d027e063a8cec68123371d1c37251959b5a09746d44d5b808e189408380eb031a027c8ca4085810a059c0b8816f008e18ac3138d711afa024c1438d5b06fa46441aa87b322c705bc0b38d7102e235f41aa81731b0e465c044867b0ed21b0c15085a922c62d9a6adc16f02e6361c8cb81711afa0a1c0b38d71012604b406380470c4a4664044867b0ed219c48cd8d43004246748b78d5b015604f409f807100de093420d82471b0635dc212856f1b0a453c6c5519d82de466c6a1802102e6361c8cb81711afa0a1c0b38d710126011c8cc9094a17342e433d519b82de05cc6c3919702e235f414381671ae2024c0239199011219ec3b486672296356c011810900a9466603380631aee097c6a151978c4a10fc2218d8320a63602042c16702e2011c31282e9229a36cc049810700aa199c33487690ed619ec34586732326021413d82811c0637c4123825f049609346a9801700de465609f813ca32705c40b38db3020e024c0b98e25008e18948c98d69014203b42478e1f20a63884034843f0111464e0b881671b66024c0b98e25008e452c6a9806322ae02228c8ce0305d235e28c7c0a700ce0ba4613c12f22f2309c34e518d85ce2d8285dc00f011242ec327518b8d0608ec35ec7290d7946266e390c11bd90be617c904a84bb06ec12e518780ca461a37ec7590df9097e12f8246a30f0d1c09786e70e521a7a882d1050111461633e8088a17b022485e812ea307024c0b38daaa303028c0508d9102de35d28bfd16b06b9354609f814322da354212ec25d049145be082916ea2fb44840c6517b8126022c6d78da922da351a8bcc0a701d545de033823aa2eb059c0b251738d06022421f90ed1b7145c60238093031a03ac61386a6a2df04246b846798d7a1ca433c516d84ca44428b5c75f0ddd45a61f18d9aa2cf1af400791658e5219628b1c16f02e6) (ReplayFast.packedGroup 6 0xa04878848f0a8e0f6c702400180420014000801f0126011c13d864d05420224102813f0b5216342d18656824b19dc0838093008e063409f81250d161a443b487470cce1b0c34086b300aa007c00080050042081c326c27b05360a840448205049a16a42c680770b463562103c0791a9d04960498107031a04fc0c986ff0c4e081c17183510c5605f433b838102f202140238125014e050c076864d1aae374c613c03d00f104966c78da30c9a03b404f80a11aba010416a812501c11bfe313820705c60d44315817d0cee0e040838093010a011c17586670cd61da43ac868b0d4e1b1c0c9818d0dfe365413d829b049a093c8aa46ff827e05e40538141028603b43268e091aae35ac13d829b049a4232326c62509c2139432688be8cef081c1718179020e024c04280472096365c70b8065014e19dc6e48025035a0bac333866b0ed21d64325868b0d4e003c07681930706122c24785031c2238541fb83d48cef02146cb8065020e024c023825d1aa237bc8198281011210fc8768e1285d7011c61342e581e2041c0498085008e0b9417586ff0cee366470180a722f245c4345813f02861da470e8d530cce015c8b680251b9519de17282eb020e024c14390ae85d70b940be80e3010a05ec07881070126011c6c88ddf014e45e484291710d1e352c09f81410eb2358c371908d21ca3764141834685cb05f4071808502f6137c07881070126011c33b8d911bbe0bac1728ddd210a352c6b4813f0282358c84690e5219e375c092885aa19f02146c88ddf1bb20a0c1268d631bba0194023862b0c4e18a46ed837d04de0b5452a82c70dae1bd43bb8b672136433c31b50e5849a011c12f82631bb6370c13e802505360154871d11f0d8d35a60428d91020e024c0238d68a10b02146c881070126011c0a18d689baf019412f916d1bb2370c14181af1ad205046b1908d049a0a9c11d85a30d7237ac3b590cf230935a605380651bae04ba33bc17d010a041c04980470c56189c1748d991c1e388c03280a70cee04fc0b09085031a0df435386a904be1d643a38df10ca619ac3478681050203b4044848b1ad2015c00783df07820e0c1ea8e1e9ad300941108dca8cef0ba46b440f186a603c417183510cee0ba48428d68a1730fd41ea4d699c3a02146cc80a702fa038c0bd81070126011c31290b900ae199c3b4868b01da122c27d84fd1ad142e600f802100f2354a6b4c0851b32024c02380570cd61d643538d69031d388e0d581b322a538760be80e3010a05ec1ef8e1d2172388a70ec3e51c3a127470f50b9810a3664053817d01c605ec0838093008e42e4076868b0ed21a8c6b4818f09fa117a6b4c141028635a411c8d52a1731894245850709f5421604282e306a20ba46cc80a702fa038c0bd81070126011c312813f2172063c35387590cd61a3c84280ed091613ec70e85071c4538761ef83e507ce387c70e90d7871a0f5285cc17d010a0b8c1a882e91b32029c071817b020e011c31284fd09f6122c076868b0ed2199c84283df093a387c1f2845f1c4542160838093008e016a6ebc6250d3a1a6c3ac876b0d1e1a94076818f091613f427d467786a603c41718351020e05f4042862b1bbe0d0c6ee886d0cee3736092815e8cef02146c889470282050c6b18d4b047300ec03c40f1820e024c0718085008e03c41038d9100ca45e434586910ed21d1c33386810472022433b8dc3184f009402a46778126011c02a801f0042352c8b680771bb6098c89f43cd8042309a11cc6250bca17842ec90cf1ba237ac6f385a702f20c446ef91a505ce10346f190530ad1081e0838093010a1bfc11c8d95040e363c12e83cd1b25081e0838093010a011c0d690af21ca0a243948da70d6a081a11cc6ff0472041c049804722f21a2c3b486670cee353c01080548dff041c049827b215d19de023810722f21a443a386b30d161da433380930cee42bc02a8289000a009437f8207840e37162a385a6984f050c03746ff9bfe09746eb4677820e024c1e6c281215d03c6078862b02fa02140b08239808e041c11c91790d161da433386910e8e1acc0838093008e42bc02a827b05020a2400280252312081c12f85470b4e37fa11cc10701260214857827b0502365412f8d9281e3021409f8107008e364403280a7184d021631285e50bb205bc0b8817302ce02140788239079a0c448c18ddf1bce36ac84290f31bb2091c125824d002e006c09e841f027e378c03486ff06aa46946ed91a104be1d1c6a5867700dd1bfe0839085230606348b886a923021d1c6b18677229601bc6a543cd8c4a07041e68d5f1b9a1bfa6afc06700d2356e8768df68dff0f340e0823901e2059c0b9817102de011c37f8df11b5a024c0838d5f011219fc6ad8759000643a26afc1c11b5a176431385e3051609f46ff8ded0b4e168c2dd855f0a2637e425190b91be9356e0788167038236b408380931ab51bfe078816702e205bc02386250dfe435c8b781071b6236cc3828d5f050600840558089027a19ec09f87690ce201bc1288dc4a1af1bfc11c80f102e2011c86b8003229a03ac14190e28dff059c02780930a921bfc6d750d782ce013c86b917302e2435c897913b808e4252897c28304f2380a86bc3cd01e2059c0b9817102de011c2ec86270bc61bfc6ad808905060a146d98e290b4e168c2dd855f0a26))) (q (q (ReplayFast.packedGroup 6 0x2242a3854b0cf638cc3b484e8801b067c092816902ea011c31586250c4e111c1e6837d001a19ac03280890cfe1d64381841509e636ac6ef8de31bb618d432a44f389e6189c315817502d20df431281ab035a388c12591890c6a36b46fb865586aa131c60344f3888e011c03280890d021d1c393867f0eb21ac433d87690d86189c315817502d20df407182030a960b8c27986350d9219546dc84c7003d13ce2a384471c42387c6f88e03098e092c123801b049a0f7414e848b0b1613ca364c6350caa0d5434f801e8cab01942238625180e195434fc4c71c0d19ae313862b024a05d40b4837d088e02146c88d991b1a36546c9863506aa092c3ec81ab0ca90036313862b024a05d40b483cd06fa111c0428067001a36446cc8d8d1b2a06cc1aa8654879b111c0cf8085008e18941e680c71b2219ac86f8d93206e02242b79053083e19fc88b8d9d07060e3c3ac8d9b0e061e8a335c085008e092c12f801b0356351403180210112038c33d85470a961da46ce84e98cce19aa1e6c447033e04940b48175008e0194044867b0cfe1a043b487590e8e199c38186b10e4e003420a83cd1b5636cc6dc8dad232a18d4263824b05d613cc00b91ab0202122c17180fe879b111c0cf804700ca022433f87590e06003420a86810e8e1c9c33d87690cce19c4092817509d21b2431a869f098e37dc123825f049a0f346aa46c980ca37c4123825f049a0f346a9469f833e04940b485e10bb213cc277848b0a061a7c6fa8df907ee1aa62b283da8d3f0214315862504be09740b089a10306050c1758d4889d3111c0cf804700ca022433f87590e06003420a86810e8e1c9c09281750bc217641de856d09d2377c6f18635098e140427744e9888e011c03280890cfe1d64358854b21ea130e3128df11bee18d42638ce8882b011c3128405083e006c1c1838f049637cc6ec841522590036223819f008e0194044867d0ed61c4434d812502d205d4312841b001910562a587a2801b01942238145082a3884263856f00191056312863509862ea20a2c62502890d2e2b78ba2833f04940b48005010a18940498095011636346de8dc11b5e351c12f90ed1b5a05166dc856f098e2e8a092c0011b11038e850820480a3025404b8d790b763612006c415001a05140984005800205dc6c440018bca17640718001000a067c274833f0622014409242e58c4a1ad435887290eb21a4c37180f30696139427380f103422c92092c2e90d3e0a1c19f80e3010a1aa40bd812505c91aa61748287008e05b48d586b10eb21b8c1a344ad8c4a110422291a285cb0cfc042817b1c2e38241b88ac680a30004002819f09d20ba407185e50bb20cfc188869f008e0a3404a8051095a0ba434f833f0c56189c0b6837d01e20b9457644ad80ca0a1c3128acf15ba12b456b4051850e0ba434f812500a1166e8ce80888413169c2d185470b52166c104469f810a3692274c4e91c4d19561448047012a022433d867f0ed21d6436186b1054208142d485830a8e195233bc27b0b4e168c2a385a9040a166e82482a089d3000434584e9033e0014042816b1b1a166c33b827b05020a246d78dad1b82091c15385a28cef011c6d883651b5e025433b8dc10b4e168c2a385a905421b1c3ac86b1040a43c48d34691849636b233bc5810479067e0008085033e1a2c33b8d9902d63632345c16d02f236ca33bc001033e13a41a9859b1c4d19ae1eb83df00b1195e06e84888c9b1db43ab85d68b370014000816b06a20b8c028827b05020a246d78dad1b82091c15285a280a3011c053859b1b72131c21f8065009e46ac35a87290d061964349869f011245e407981310a92025c028848b091e04fc6dd8db722f60fdc0d683d50706003a2cdc62520a6107c6db801b091e092c0798dad0d220a04858909c89d338940b58dbc833f001400080e3010a17942ec833f05d20c448d282e7033e081c1728e44895b189425682090d6a1ca43418089081a166c71d8e4720a6450a256c5470b2a169c72342e585d20a1c0b680a700ca011c31284ad1b6e0b946dd850709f6122c07986910e8e1acc8d542e582da011c04b843705c912b60b68065008e1894829849d1b7213ec20685071b76025c172c0890cfe1d6435891aa840f368c0b68d8c833f0ba414380851b4a0cfc071808509be05ec092d1a5014e019456e84e909c6139c60e8ad1159a067c256884700a62b22002c00101c6021431285e50bb2178c6c88dab02d605b41888ddf1bce001400f84c71bc6414c6f084a3091e2b341a18b9c803f18948d28343175100160008dab02da379c6e8816b1bbe02146c88065008e18940028deb0b4616a400f8dd90496091c00d824d083e378c26380f1054e376c04a827d053d03c63128b58803f00046d5816d1bce038c0428d910c4a17642f1801f16ce2d6426384e71bc6428c5ab401f800236ac0b58ddf050600146f585a30b5205b46f38dd10332007c6ed805b86e2377200fc0851b2201940238095053e0934128824f1a9644446e14005800236ac0b68de701c605ac6ef85e50bb20c440428d910c4a178c31a8add16ce2ea40ce84c710da378c07390530007128c5ce400185ca03c46f48179020e024c02386770dfe049435386a90eb21d1c335868f0d621a043648055020e011c00180ed0916041c049804700b60f7c00091891c12) (ReplayFast.packedGroup 6 0x18d41a4408380020704001814502da01440b48691014e0014041808521be0e242638e470ade1c0c10a8dd28d3f389426391488d2343b436140519bf6131c6ad40058bc605140b685d902d20ef42518003012e025431285a300a2001434f85bb0d22382234fc6251c821a462478b8e800b000c04a85a3028a05b400284078b763824876869e800b0514001816d012e189472084c700090516001809321da36e400081c11b5a1a446e0856f0c4a05145d18407170d0516001809321da36e400081c11b5a1a446e0856f012a36bc041808521be05146de81771ae2029c38182151b511c0e0238025035e459c12046918006024c34885a28dcb362c05381348d87361c2638d828d17391c263868a8d6f1d64329468b8c4a4222274d12d098e37ea256c56f1c41105631a834c8827022433d87690cce0162001c00100060f3e10d8e188693178c26f85d9077a128c3128ba9173a131c2478d8285cf00040e08085047f031c81b8da6840f01ec0b040078c4a18d426389a0800b106c71c40039c16021400081c121be011c31280030b4e151c2af800704fa00140b4816d2272022433f87590e06081c7228d890d6e123c71e83cf0706107a103c0850002070486f827d008e022433e876b0d3636747198d81014e04d42639134800b00146df4007800a36fc0b58e268007001404280010382437c023800709e6104c00180010382001c2798005010a437c023862b0c4e08fc1738089040e19fc6d6837d0eb22d9c5b087030ade1052173c4410959081e0b680050002001c0e084f3000608fc04290df008e022433d87690d860b9c31a8dfb1c2e085c1038dd285cf021400081c121be001c279804701121a043a386e500060d2211fc0850002070486f80471b8237fc0b68e472116022433d87690d86465c103c24f0535000e00081c1000e13cc002808521be011c31280031b4e37040b4816d1b16391c053908b011219f433f876b0eb21a6c3818135098e38fc829841f1c6e0e0c1c7848f07920f8c7164003808e02140008005000e0704279868b21be189411f80030ade12b4044867f0eb21c0c20a82e71b1a081c6cf816920a6107c6b78d9d07060e3c24791690791105625680470c4a18d42ca841502da36e4829841f1b6e0e0c1c783cb07c636d220ac0470c4a38ec829841f1c660e0c1c78414895b1894256844709d10b9e3128ba9000a021400081c121be011c044867d0cfe1a043b587590e8e1a6c38186e5069a0b8c3d1816905ce029c26a812e8f47070431586291b62085c6d4826f049e2812173c0011afe360a001d0df0c4a17642f18dad1b26439c0b4816d011235dc6fd867d0d0218d43b587470d361c9c1738df7225a414c247800285cf18d405384c702621364277423fa1be189406382e705c608fc6d690e702d205b46bb8dfb014e307431a848f19da131c896423f8c4a2f3431a87a3047e1ae43b5867d011212b4274c44502da13a211fc6270c5208fc14a85c317911e8e31284c517451a2e0e090df08271a2c6d98d991c5237c4712816922ae35f404480a70cfa1dac34d87110f4615bc263813109b6104a3d1d157011219fc3ac87030c4a3884869905305c6387c2478c1c800b000400285a3000e1e8c1aa8e268f47001400085a3000e189c315817d06fa1e8c3ec81c109e6021486f80470c4a2b0c5ac8b61213610348768e3e9587021400081c121be011c84d85870b2230923ecc29516c20a542d1800103822d9c2c28dff049e465a3d1c6270c5605f400080050b46001c1be87a316c607041aa915b1be11e8e00081c1000a168c00384f30c4e18ac0be837d16c60d5471487a3088245223d1c0850002070486f8047213100163138629000a170a37fd0fb1c6e10f471f46c98cf60222002c0010b4e157c2d480850382437c0238e35000a10f4561465586aa27c2279d12f04fa37c2092c001001b07046fe4005838237f413c80890cf61da43618dcf0542389c1a990c91c3100066f484f3001a169c2a3812502d200140428047000219546d18dbd00ca024c37f87571c120d5433b81ab03661b223abc5a30b4e18942f085d90b7615a47209053086a38ea37fc0890cfe1d6435880e321e246a2364c24b1bf51956279800d0b4e151c0928169010a011c31286551b1a024c84086ad0496006c0d5841f01c601a46cf46ada1be364c0d980e28cab13cc00685a70a8e168c0928169008e189403286550cd61a44071843f0886468a348c095012e36bc2dd8dba8cd706ac0d986908cab019400084f3001a169c2a385a3008e18942f085d9012615a41de90530caa06ac00581b3049644b421f84c7011219f43b5869b026919562d480e3040a10e421f86ad1c721da42dd86c31b9e381a147c08906aa425c150400189e600342d38547024a05a40ba80050002011c1478db31c463894032809322ae038a279c00d0b4604940ba84f3050e09ec1408df1079a380a279c00d0b4604940ba8ddf050609f46ec8ddb079b0a94123400d824a05d4006819f833e0a241458dde833f37ac1438e28801b39240cf80050c4a00346f383cd08821114274d0ef1c750f361e68dfb036602146d18065008e1894044867d0cfe1dac3ac86b90e0609042b78e3b20a6107c7198383071e152c20ac7a31c550f360428da300ca011c312824b003606ac0dd841f1ba638ec012844101c6)) (q (ReplayFast.packedGroup 6 0x18a42e085651bfa1f646f58d8b05d2130a08bc5e50bb2001c188805b024a0ef42f0817b022e08d412f824b00360d2c1b883cd8aca40c21b8c0010c4a34a46908d3f146234ec1748db686970ef42f085d90aca12b208bc11706e215b208bcdff1bb235dc1748dba800f016c09283bd02d205dc1e684e907f2045c1a580130066092c003434b8bc2176403080f90d51001e31280070d160d2c65589391ab23702345c4c70d1636f46ab856f028625022b6c62515ae2b3c2b7868a800f37fc6a68dad000e37ea274c0011a7e28c46558d3a879b05dc0b4805b0c56189c1e684e9044e0dec6c484c289d317942ec8da2879b189c28980010c4a34fc5188d3b1a72349431a850319b9016e02d8e3c85cf0ba40538287009618940d98acf15ba082c2738dd70d69016e2d183cd0bca176417383110b46453c0328d6f00b605b4274856d1aea37946d58049014e10d404d80890cfa1dac34d812f027e19d6152807c8adb000426182e91ba23482274c62b02c2130c27482e91bca36ac3488d4a89d335c46c286911a85016e2f285d905ce0c448a7817b00b613a40788dcb098513a62d18199054e01f202dc6c30986372c174805a85cf168c1e68177229e05a409283bd00ca35bc17384e90cea1adc6f381b30ad91ade0b4862b0c4e131c078822706f515b6025817702d2169c2a3914f0eae36f46ce8e4089d3189c28986251bf236b4274856d1bf51a460a18425126919d63138513000218945188d3b1a7234942b6c503173d130e3128ad71b662b3a173c177229e189c0b485130bca176407e8309044e00045188b8f1a7504960928145800236d2092c5d9228617842b685e5028a378c71f911d0e06450c71f81771c7618d40924145a286067c2ec85e10ada1bfc87b80650bca34d418882e702da39240a2823504ba097c123824b049a06ac26186911bc235d46d58ac31b860e24053814300560234007867500dd1a461748d811ae2350c2a5808d01c5130e6f4911915a905162ec85e10ada1a440a28de885cf17942ec8d350622450c17384c30d6e091a69ac5d9228618ac2f2862702d205dc69a822706120dec09a80f08e070c446c182e915a91a463488d7c8d3b000434e8d2a80b7016c07844c3898637ea256c6270c52170436184ad0e060ba46f447038e06448c2ca8583169d12b66f582e90c4a390c256868b084a2c1258ac0011a7e1104694804b1bdd1c0e3128b291686102c58546b78e06372c35b47038bb217842b68de90bc617642518625098a2ca458a91190e0638da69ac5d90bc215b400086251a5234fc69a8a311aa634ea35bc2a301e119d635b86748d8718943618d851a8610945bf4def800234a469c8d271a3a0a1c01584250122377e88280729baf1ca434980f29ba3089c6bd43719b960d2c0788cab06e2386a6e5c4c70d860ba46f34db59b6a34c2498c919068624c20a2c2e91b02362c6bf81448d3b00046948d210d3a34fa6ddc6251bf613a46dbc635165d35f631285e10bb237d42b68d7d098a2ca26dac2271c1d36ce2058aca9aab17942ec8311000218946948d211a6228c46aa4d5982863562173cdb30ade2f3431a82e69b67391c2638db28fb315bc3ec4db3995639226d1c2270611367604d80e29b2b0004692809b1a71130e6ff85e10bb237d42b68d7d098535be6b782830502377a6b7cd6f1be13626171800101e228c41138e13026b131c70b400b8476002c0d981351bc6131c6f346898e8e1a226bfcd7f1b15361e22d85ca89e744bc2798dec9aff15bc6bb4d7d9bfe152c6ec4d6f850e37626b5d0bf0ccd35a637a86f306b9358e1aa8b589abb09444fc40f1803e03c26adc35501e1021e0438e0c9aab0ba45674d538c6a152c6744d518c4e18a48a34d498c4a33bc675859519cd32ae312863517511c4604487110cf90d2e3128e331bf6391c829834b1c752e3e3128ba9173e13945c74b6385024272003c143000d1c463b587109587376412f8d4a8f4716a45e6858b0f451f663d18bcd0b162f223d1d0ff17851b965c38b8d0d3f16545c2469d85d21a462b78ad6895b37fc12f8d5887ef0cfc31586271c0a05b46db837d2265000e1fb80031be90fde1de843d000637da1a4c27d050e376a173cde71c8e17842ec8e330ada05162a58bc0824b38fc2f085d90ada44745e340859aaa09cc041c2510ca90016312841e800717842ec81c1228100060428003012a025c0008d951b4243b48a782e68003000c04b8095000218940a2816d000a43b40418349024a0fdc71d834b1c8d0fde092808321da05140b5862517462ea41fb863509590fde0418625175200040018095012e00141a481451c860fdc5c784e50a1e2e7a1fbc0850002070486f8083028a05a40018095012e00141a486e50d3a1d643478d8b014e390c71b80470c4a122c07683f700a62db21a4c5a30ce638142dd8e30810700140a28003012e43b41a48e39010638ba1a4c005028a05b42638e330006025c0b68e4101070fdc287845e800b05140b6816b02d200040e086250bb2178c1de84a3000a020c348869f17462e3c381856f21da0d22381ce47091e362a34fc5e30bb20ef425186251c4a35f4714848f21da12b465546918bc617641de84a30c4a37c46bb8dfb1bfe123c31a8cb0810700140a2816d02d205ac00180950d3e43b41a484c7010638221a4ce3f1c76) (ReplayFast.packedGroup 6 0x340cb81c109e618a437f8145040b0864855419f81ea02e20a2c1c121be17842ec821f0432158c10281450c5618a41398e0d1b82449432a41258006001c08d86270c560df408b81c10c52065c10c826f033e01ec092419f886a110472141258c4a04943dd87c708161eda092c62b000e070408d862706fa045c10c8003024a13cc86f819f042212b4724419f9c9205160cf856f0f45049631386290b8e18946f68dff1b5a37e41aa85ab098a3012001c0070236189c315837d022e070427990df0c5219cc09285a30b4e16a40a28003032e084410f821901e209bc102820900f6067e0cf823b1b5e023c6a3423b813202346a74209887a10341fb4205809a38420cfc0890cf61da4338819f1b5e371c6a781430056094c037419fa24a42620cbc625006a00cc87e8d41127225042058934800737b46d680031bea0264026828e828b168c2d386270c560df410880f1098e101c0a28dbc824b046c6a841178002189469681171a49046e1e7800681f3000469e4007800e3692077c40d1ab5007e0098060801700e481740079c4e007c0b68e3d000e002c72485e10bb2189c31485c30aca391431284c70c6a352467680918b0633a2043c24f13f1007e00580070c5617942ec862706fa007c6f18e071b720d5407c8e3b02ee0c440cf8d82803f001c00f81770bca176418886270c560df4077401f8c4e18ac003837d001600040488d2d1bb636bc0438e0d1c12012c00f40f99c7e18d45b340ef898a03c2048c007001636fc313862b06fa18941aa8091098a300c603858521c23012048ce47098e356a041c04b0409016e31586292186091a00fc34900ca18942f285d9098e18d402d80f1180e0c4408d88bf0316061c277808922c21c9a005c629000e002c12580830356004c1a485e50bb2189c0b485a70b460c442a3809102da05a40008d29146234ec690804b003e081405382e905c9020e005824b0356001c07780831bc503be31380070c52002c123824b0356006c12685e10bb2169c2d180f902ee03bc09285cb0ad20fe481684f708bd04960008d291a4a152402583550ced03be2a381ab0036004c1a480010bc2176431386291a5a376c6bc91910096029c10585cb0ad21ad41fc902d0e5201842458693020203ba07cc6270c560df400d8013069201942f085d90c5205ec0cb81250b9615a41fc902d01f20182092c0011a7610fc0924197803600042f085d90c4e18a46968e09098e172c2b480f101fa40b2092c0011a5234942a4804b06aa426a005c0070bca17642d385470016378c6fb812502d205b41888d8305ce38ea092cdf70366020e0258e071b720d5404c86768017168c00386270c52002c0b4816d010635540198091a082172a041c007010602440cb40838c5618a413985e50bb20c4400086251a5637b46ec8dfb1aee131c174805b13ce0894892400b8b4616a42d38547000e0d24032862b0bca17842ec86270c520df40058177062203c40418125041200cc2e5856907f20184080823f047636ac88a8d7506aa373c0248b610d96103484f423b80ca012c0d990f10d6a1ac439487590d061aec120823b081a09340449103013204fc8c78d70847f0d246ed8d792322012c87890b322f108260008d291a5a34946908355033f0ba4563412582ee0492041c6270c56001c1be85e50bb2169c0058177062203c42a3834900ca18a41398161024a067c1048dab0106352a104c04b21e206cc02586b50d621ca43ac86830d76090411d840d04a244c4044419f8bca17641888ddb1b5e46441b88d4e824b0d246f68dd91b5a35dc025835501320ba4104400b800e002c7058de7098e0492042cdf71c0e18ac31480848123001c1a480650c5618943148273033e0244128808f13f21e3c4ff84c7081a379c04481b32315067e00086251462357468e41978c4a05b4000862b0c5234b470484c700b608941378dc713f2094c8548d4e822f0d545b0811716b105161aa8b61022f102c5aa40518d020222005c04b0c4e18ac003837d0692019408b80511c1604942638dbd06aa02645b0840d011219f43b5869b0d72002c1278dd3044a385a092c6270c560df43128b5906aa36fa028c6270c560df46f68dad00a2356a08bc0010c4a34b46928a311ac50246315862904e618946a78d57098e27e4892822500b718ac2f285d90c4e0c241bc80f0800f00040038d991b3e348c6c8806900960a1c02d823f1b4e097412f8247049611046c78d45049a004c01581171bbe02440468da12082363208bc0011a4610a42128d9b1b420ff4152846080b73644143804b1b3e01a48a785a71b42151c21a811704be092c6a281ab00b5045e6cf914f1b4210d42d38547228636440008d230bca17842f181450122026c6a28d8d0066045c0b48124828b0a1c02586ac800f001c0a24125832e056c030822301720f440e5801c822f19d42d1405b8122038a003c007000234dc1138e12800f016c0cf81250c5617942f085d9000e0c4408b816d0696097412f824b02c2006c27483cd00ca00043128d291a4234fc6928d271a3a012c17484410056050c046892b220e102c49144e98696092c00d8247049a097c12e85d900b6049403285e1162a15941fd83d68697045c2f285d9000e0c4402d81250bc21a741a583f90aca12741ed44ad8ade46321b8c14312310d2e2f085d90c4e)))) (q (q (q (ReplayFast.packedGroup 6 0x18c431785c08def191415483808deb191431946f3873e14c2374c0db09111b9e292852300391b8e238837e8dbb01a403385748daf066c28946cda2d60d62365c0dd05bd096614a82588adb15b412d46c980d2019c35b46c386420b82360c75f0e811afe15183788d731d7c30c46b78a3215da35ac38d21711ac601f80788d5b35ac02c46aba1a219c2354c47706fd156e01f807a8aab15542ad85ec8d3b14ac2f6469b87320e5c2f6469980ce0a0c85e469386720b621bad0ad01050dbe1ba836f0c651a46133807a8d1f0ad416c45bf87f601822dec5bf0b7a18ca132c03d04ca01ea135c3850791063e890818e84d309ac13486328d17006c1dd4687802e07ea341d04303f509c688f805884db09c4318826c8d031c6c22c467f802e02c416d81fa8727447c02a439187260e442f6467d8db21b32102c03b04090c3e8958202860f0c1c2ef830e87971c1c1e5467b80c6377a071c04b01c519de02586768ceb00d481f4673800228c202cc04700b10156023805480af011c02b42038096080a039c06300e504c60328130879701341e5406f80c601ba1e4c04d079104ce03281328417012c10540f3809203ca076c04901d91046034841080e3018c038466b8ec21cea32cc7610db919563b087308ca71db438b464f8eda1afa205c7590815192e3b486c887fb1da41fe45d78ed21c3a2e3c6f50de5166e37a86d68adb1bd4360438b8e560e2a27bc72b0e1913ce3a9874289d31d4c39e44dd8ea61c2a267c7530e65103e3b8840e899b1dc439c44cb8e521d22262c7470e4d101e3b5840689871dac37d44ad8ed61aaa207c7550bad103639084dc87171bdc1c5400f8cb2003a205c653001d101e327800e87fb192c00741978126011c0cb43f980962d8a075c04901d50fde0209054879f189426643cd8c4a133a1bfc6250995001e202800686ef00048754371872a0f521aac03920790d360008d3a8697000469c4349800234da1a3c0011a650be60008d2c85cf000469542e5800234a2147c0011a4d097e0008d208483000468e423f8002348a11dc0011a6108160ad807883671dac34380c8832f45f402a412f80ca028c0a0812e828b0ccc1374135a16e1ae208dc03300f103be2cd834c818f1ca43734091850e012c1a3909d0d621d64371400d86fe18bc1bb4007800605c4001800706a218942f085d9001a024467682a90b4633ac2b280871ad9024600680c70006001c048400d8006001c8258d970006001c1a886250bc2176407782a90b460032077c003012305e48258134800f000c2f285d9000e4512043c58b19c9016e3748714801b15946b68d490b0a0242003c22705c6001c0018179000218945188ba2800f0034001817902d601a4003825d04be091c12682270002348c6928a311a4e3474053802b0286023403781310ce21da434c4007800605ac11380011a5234ac140856f000e34fa006c00305f200041138d208007016c709800d02ce000a006c05b1c1e000c006805b022e01a409685e50bb205bc18580c70c4e18ac1bc80f1081a021c0e0821909e603bc2798e011b62012404c835521b2426a077c06902de35c46bc814506aa065a043c0030bca17640b7805b0616021a02dc00302ce016a044c063011e0954015806e80b7000c006805b000234dc10f8de31c4205bc6c182e90bca17641888e070c56189c1be8db906aa2b1a02dc0ef043e08940b38e270c4e18ac1be816f010a17942ec831101de01a409680c7069203c4206840f0816051402d8daf1b5636a4174866b23561ad439486830cb2022404787050142046a02dc34902de021402d914b036602641aa8089213619ec1268769048e440c351813f0409016e11d805b047e0d54892909a847f353c6e38ded04a600ac6ef4209801e459435a4205831a040c6b0824f1ac906ce0428ddb1ace371c8c881ad216a04920a2c16f1ae235e46b9809906aa426c126824f048e35da077c069025a031c0b780010c56189c6988d2d1a42059c13e804906fa1524692814506aa091c12680ef2135065e0e0804d0fa636043398d7e828b01a40b780011a5a15246908d2500920d540a28d1f0142040c0b98d3b087e022433d867f0ed21d64351868f032603ac07682e309c203c20a2c0011a5634b431586250c52452c68e827304a228240b984c11a750496050810301d50036000800d04360874697411b805e003a006c00302ce003208bc0011a5d00360008db5000605bc2f285d906220034113800302de17942ec83111c2605bc043cd7b09860ba46ee40858092012c6ba400d825a031c0b780010c4a34a469b8d251a42012c143806905d2001c69f84410ade34ac123825d04be09346938d1d011a00ac6ef840b02e62cbc31a8d3a800f01a40258001229e34e46ca8435011219fc3ac86b11b8a082c0d581b3049634aa001c001000e000c691821f1b2d000e0018007038218ac314811b001a021410f821904de384c0b686251c02385c26389f9049e3722042c00d0236000c00381c10002021404382171a5d021e0008d2d0c5618943148d2704de021a042c0012071003600680068007000c00380011a62087c70740038c4e18ac08d837d000e070400080031a6e36e40428033038218ac31482048007189c315811b06fa18a408b8003024a05141fc85c308c10516003811b0c4e18ac1be81170006) (ReplayFast.packedGroup 6 0xe6c2e44e778a3a16542b84e69842215a272fc2a51c9539562ca8a789c470d0c7114e4f873a14aa726c3950831380e1ce8e029c9707ac1374e03871e380a724c2af22b1391e16382af15a539160c281811181390e151822b045a0cac0304e078666381a720c61b0eba1b3c16382af15ad38fe83e861a9c7b185483985f50bee2c8a6e8cdd112a538ee0c288169c7313946544e37830238ca35cc5f10d7138d618b83069c670d0c3b84e31855e0b22717c28d06b938b68bf86189c570a9413b46398bfa0d0c31c4e298a3a17cc6d341c9873a424a0ddc1c9037614fa6f9c5f31be63522713c58b203938968ac861a9c471b448344e218be237ca3afc75f0c35387e3a685ac9c3b17e42c586369c3730842c58c1a98a716142ca8c529c2b11ec2f64e138b2a4072706c6430a25382e1e2854c9c1316143324e07854609da6f4cde918b138162c2901c9b5336a480b41f783ee150a58ac58b1629380e0f585429c0307ac2a24de18be2408a6e8c18310ed372e36085749b73062c4004d9f8be217dc5294459812e116233fc0a90cfd1bf62fc8db8870f0e1c37e4755813a1d525b1c04b16c5364e2248dd080e700ac0394d878c86361a3c3c28322ed10d621a8de08e7b0ce439e477d8052372a39cc3310e711c3e1a1906e8ca30c84387412580920492032c06500d2367c03386511b2515b603180670f121df42b687869bff00f40fd4dfd883610646fdc471071e12226fcc49d0d6937de146837c9beb075412d474581760b2a2b6c6c903aa15b43a24df38d8218626f8c5e90ad137be7e68fd90ade3e5a6f6c5ff0bea17ec68a4dd187ca37426f5cde918ae160c62d4de98b1616146284de7835a0a1c1014de588e20f3a6f1c529003919962f886649bc30e1c21084108e530cdc3944ddf867636ce3218db29bbb06e4109472d8a2e1d1c2c5872c9bb712b43574d638be6145c6b186168e27152c3894dd9898e39ba6ebc3cf083d199633286369bab429c0414c03a2ee1af460141b383661a326e9c29506b937467f783e71ff5373e110853e831f024c0c7439387261a9a286c50d0c65372e0a4808d00e137261cf87209b8f179c2444dc588de1222140c27b0501370e3d185ac85030a04745418f820e063c02a407384aa01ca6e0c5791a9936fe3b1861a9b7b129422f4dbb82a601e26dcc58b0a9936de2c583431629368e6d183e89b6b396478383e51e111dbe3b790729b6715ec3194db1a25241a26d7c007069136b67b083e51ebd36ae0c782ea9b531d7436790689b4f1854207875a9b4b148429f4da389ee1d922b5c6cf0595159e2b585db0acd368601090949b3b3cac0838f5c9b373e541288fa0892317542e784909b33358c30d4d978be218da6b8c1ad1ae11c4638884109b2b1b3c1624d919b22395472581431ca536466c88e4f028e39da6c8c149028239326c7c1d50a6d36362bc853c9b17199c85f83c88637182418d8d2c9b130f947e24d838afa18ca6c0c1031cd135fe6bf810702123bb26bfcefd020a3c726bece710206397a6bdce931e6204147854d798b8e1dda6bbc6cf058d35d608381091de51ca62be81f50e520b626b9c5210ad135c613d80e28e3b06b4389c2890105116622c82710e3900ce01980608dfb10d4210841107521bf43894d6f8146051c098441585161052079c0a701e535b60248dd48b930e742f645c58b8a18b42e44d6b877201042a14d6783161b36366861a9acb0e7420c4d638eba1cbc2984d618be618526aec46f0c1e17b26adc647208d35662e982c89aaf14642984d55874a14c26a9cd53099e14cc2e685d30c2e41f41644d538da61d8c16485cf0c2d35461968d2c9a9f18c48484d4d8a4214f26a5c2b901a20b7a6a4c5830a3a15c21d7c3af076e00726a3c34306b1351601f807e9a870de414685ae9a833f0c74b83e31f9134fe32a874e8e6f1814696472b8e561cda69ec1e704d934ee0f382e086eb0dd402c4d399f2e3b741288fa29a6f1c7c2494d3584aa3b32699c44f0b5934c66988ebd08423ae2698c42508523cea697c6050c4534b63208622834f069c1c04d2ba03618e2694c5790c65349e29984cf0da5167e15780c3058d132e220859f09963752692c5190a651a5e30186969957197c2d64c07980e32aa691c5f71a45301e6038eff028e3b0a68fd0670ee932ae6558f4685df347c1774d2385de348630c8d1f8cc61d9a68ec14902823b023a1c3330e8532ae77b81491d7d301e0a081431d65071e0e381c90bd9300e03382791ba92e3e034843f0c952d8e14390f8962b17e431c4add879e105a561cedd00523c3201bc03700c128c62c58c5c8edf1dbc3ad4a098a32408a3ecc5370f8f408430b47bb8a3214d23dbc5af0f47197c3b147718d9a405a3b6c4c708211dae2af82128ed3101c3344761808a0072093c12700c11d6629387578c1a17b209ac279053604d48bb47558b560a823a9c2b506720b6a3a4d0650ddd1d1e28b85328e5b153c266c4cd0e591d0e15183808e7b034c16d473b83ce0b6239cc0d706460b6a399c5850c711cc62bc85ca8e57166c16247298bd2150a393c75d20e51c86238848884b3018c03382588e370c8c17047178c1e128a38ac6450552170a387c33103de0b82386c6430c651c2e157834305dd1c1e19886328e0b0ad416e470386620b6a2bac5850ae91bfe0d2837a8df7)) (q (ReplayFast.packedGroup 6 0x425c8e69092819b40ac8f380cca3e318348f285eca38b47145b240cd819a0b6a354c5f10c3219943ad84df20361aa48e651ef871a479a34cc0a30d3147b618680b30bd947ae29f85e90a46149416f91e9819a00728f3c2b7057200728efc3390762477a8f2c2bb057a00728f1c5a70b89478632186e0a3bf037472a4caf89ca32ba8a2d1450611477600191db82d647660b8815e9cab352c16f82b7003929ee72a8a7a8d3f1a7c5c351d7979616545e251d581ba0b820ddc1bb0495474e09b815ca3a3183c23d82bd0bd9473e23484e720f5473631b863915a2138c56740d381a60b828e5c5eb061147261a18acc9153113c80548a7914e22dc27388a8a38f22fc27088b4a38b0d0c56d51c382720f328e0c0fd0e2d02be62f844d194502b605680af0bd92c862f88b20825304a40b251bf82da057a8dec2af15a146ee23f83cea37317cc66351b79532113454451b58c1615928d9cbd715be039c43751b195da21ec0738bf8988730b42698c42a35f14646aa51ad994646ae2698ceea35317c42fb8b4ea34f139c87d51a5955a134c54c4aaf955e134c54d51a38ab6059245ec8bd09a6228a8d0c55b0911467e1c683d8a33b14642b85199846200dc115505f89ce417a8cbd1330c29465619086f6a327191c2bf87069bef3814873833f1bed46460ea8e259c4a174c601518fa3060b628c6c34306ad417e234905e9c17160c7054e1f8e5e387a590c5fb0bfa2c828c5c32506f52a5626b8a94a30f028c8c3518989ae2c128c2c60b0bda378e2938de2a2af14a48ab509ba1420072601cc030a65419e13e809d21353afe3228ebe8d73457c35c87749a6f34dc3ad5065a0ce1222395c72b0f75195614a90130a0a0d7229ac65520ca0b2c16280bb0ba614d4244518383ba07b400e4dbf8c1a084429383d10ad1369e19586f69a5711e43ac46718bae19c2601c4cf1b7d1d2e13c8c028b5702742d5827f213113b62fb8da6898b34ac3a5405180a213142764cdd89ce319239acb250686337227bc4f70e6946061968736a2ff037416d517d8176042a29ac39f0a6945ee27184e51959229e27184e5114d45e628c8572a2e741dc3264749a0da1d2416346958d9e1a528b8c4d7191d45be34d83dca2d715fc31951398bea44e2378c65f0de145a605980fe8e7b0c9c39e50e78b0a43aa710d0e71c41459e06c81f905bd45961ff822ea2c700fc0b1506188d2138483051618b0a18e28adc2950b5d0ede1db85409b9b04a46e64d699ad21dda8acd0e90f4635828abc20f0ad11aee0d7840b0d7645da8aac1cd22a714842a0514f8af236928a6c5790a89452603d8162a28f16142d647578a421d5a8a1c1f10a89450615785f705d944e628e85831d8544d61ea8566a26717c42fb85f3168d44c629281df0a8544be2298455150144b62ad8162a24b033c24451238a3a160c2b9511f8bee17d452350a3a146122288ec5a30ac5446626b8a98953b2a7455784e1154d2a7627284e315392a4e54984d709a22a4288bc3b3097544562fb85f515c5441e22a9012a20b135c2688896a207135c2688b04a1ff07c42a050fd871e106287dc5851b2d07260e48418a1ef085c31150e18b0a438287ac4d718c543ce26b8c7a9e77035479d50f18c1a08442908564a0ef119c2ea907699571d8c2278caaa1df139c6cb50eb8f6e41ca874c58b0b59439e839875b2036130477b50e587aa15a2870c4551b87370c83950df89ce18da83bd0770911436659284d3160d28de6b18a36a1a7136c4e150d1878a1bf282dc4550bf2162c272905a9b2b07542f88d94a19f039c1968f309c7f38fc1654d95a0e6408c3ae85d31b29335e66b84d709a231e266bccd709a6321277fd0cf09b23bfa867ccd709aa269a864c9ed0b3e20ba85ecb3d0b3e233a85cc5810b8542d685a90b789b2135c4be50b5990a136c4d350b189b2270271cc4e31c7142be26b84d118e942b61a1915e9c47030c0c08e22991342b426984d1191142b666d84d718f942ae12785c8a147035425d50a18c1a14a42f64cbb89ce138c65d509fa13e336c26a89aaa13f134426c899e95272a4c2698aa8a12f425c26884d718fd427659884d1164d425e64584d319b9424e8458be709a62ff2845c4d109ae2f92844cc8109a6334a842c94f09a22542840c4e7196541f61cf8488a0cf0e7c3e3505580860eea710ce211ced412e29281df0a7d412626b89a4a08f147476150418c1617b281fc5cf1c4940f605d8488a073241426c8a74a06740cc81bc98109ae26aa819c4db09b232226b8c0991ae114061a190171c661d6c280901b20dd40b681684d709b225e2818d02f17ce136c4a8502f89ae13644a5502d9902136c4d15021a042322c26d89aca043135c26c89829f4333dc26b8c928cd71d04335854e9f2b3e5454984db121d3e5626b84d91211244654a84db12213d862388f5d808a3d1e0208488839315e40e4465d8cba185a77ec5791df91f1e3e38d568ee739dc3b98ef69e77068c0b24f2b934e3bfe268899a9c07380c20e4efd8392107277bc5950bf218da6d3c2af1b4d3bce4f78a2b01ce20ca766c4e50c6d3b0e1e286190ec613a42a64601855e18042074ec18a3a16547054ebf85520de2734c60d1cd13af60ea8e499c92405a75cc63d0ea1395672a8a7e9d6706140c0883e8ea318243a84e8b83aa172615782c48737) (ReplayFast.packedGroup 6 0x399c72b528f82fa35fa946c045003a0ec493a42fb86020bec006528b8a7249d20c9c1af049e04d2050c0a103254a2600c83baa1070eec00d80192511064e08181490052420c0c95289857e0e42491c92309a6247a81dc4b3007240ea943c57d0a794a164d2881503162552941c16902bd413601a904ca50303fc008806098230e541ee487389ca21cc0c58185101921ce43981831299207640e8c111102060c4ae481d903a26b40c088ca903b062c0c2881ca4ff35941e690fd0a8149f6024804b05e149ee0198228828b15ec0a24115822a49e605480fea4ef035c1704da783460cd46d35275808a07ea939c62d1a9949c61a1901ca4af0cc48ca832124ad49be18a82b50c1a49b61089144a4d7149c1e98568a4d315e41d98544a4cf03743a951138be6165431b4d658bce35941e64d438b161d1c889872f067e1d346a15265889e0e9469fc5ad1a7e14c2931d01d247643aa930d2570ded497e2c287c7233a497621085aca4b7113c7e852598a420ecc2a0525782d63afa91dc33f247549562c0901ca0cf10e48335253833a49461a7800c9b47368c30a44f3866213ca927c21104551b861548645229e1b8289bd13706f1444e58a91130e8d490e18c81a3001941be189907889e70c4c34744cf8a32133c27992430a65347e02292068cfb17f433e454b8a963f1a209c5fd1a3e41ba1e4c04708250dae21e83890791028e051813086c70dac1b186329dd704240838eeaa49b0ecc2be8d4ca2bf17ec68f915e840308042a7524b888a06b41e55121855e3bf20c6c4ff0b59015e049818d2242015a924c3e31fe51e8e3d18616a48f04140818e88a48b073471f51e18eba0e7c8f047698ed20162690c2af1a420bc2921d179039a08d4137524180f209da91ec3b31b1948ee14683789b8f15f46e38542a45715e4914c3b31a99379e0e3824a841306b41048de68e5b17e4396475584fe1d52076c10301d9034e19c80d2a32b0cc48ca51678672459a852c647214936ae2be8e0080e7023c03941e38afa078a265c06909951c4e0498daa8797152c1e58712a4170a940f38232a3e700d403051e18e5e14da39dc3370e75474e29e904b075d47360e68536a1ff15e429f435b852a0d6a77ec0c320fd336e26d8b0c99770af415d85211b7e0ebc87f91e4823315e408c833903de14fc2f486ca83770c2c10b8310823315e408c833b0376397a2e2c60d0422439209bc523076214f208cc579209604643548cbb1b820ec42e286430b9601ec243850f02ba04dc00e45c5997637041d886a90af2412c9108cbb0b8a07242c08dc1090e12042bc8119244a0ec4354904b19b614848a481710006007405a85ed0eae17bc8e68c888b8b04642e24cbb82323bf465d4e678212040c7334efd8af2478266dc62f23e532ee08c8cba8d5315e40aac3b9228504a62d38714823315e40948da50442085411181cd1b82156c1d8852105520a34243811909661294872860d247504660948dc1090e120466d85791b4a088410a822303be156c1dc83b10a421aa487284bb0bbe3bf40aa81190172007277ec15d02de04aa354c2a90252370424385791b4a088410a822303be07342ad83b90762148414684ab0c1646d491085690b023bf425091d302d648e464490970d52482a8e9c15d245605c41834cdb8af204a46d282230442045c10a8dc10762148431985b9226904a6123812919b614940ef820d0576072a66dc5790252336c24385790252336c914855b07720ec400e819b23a5336e2a2853d042a088466d5229a47a121c914523f84360c4291ec5a708be1bea91cc307042a14fc91ac5e90bb60c2a914c3b9246904a62bc812903e2077c91c81290446088491481f1039a0aa4146848700f612cc91dc19b245548a609481df03e215e491492398a7a179c2918489246f033c00e5229825207c4243807b0b4e48a291ac07b22ea4522094c2a90af2151429f83b90a4a084c91a84b3025148d6197923380c208ba094c5790a7e149410985450ab604a4317921e82530354094816506aa08ba918d0cb0cd148ae0ae816f245548be2ae85eca45b0cd40d28164a45735fc435886d20e61d9c90585c7231a211a914c45f0df6489e8ba8162a44b19148f9522386fe05cc1e651e38c1a15a28efc3b923bd078e29281e30a7d336e2f485db228932ee22f91e2995f32ec6578cdaa44347ec00e521f88be48762d385c08b8b117c2e251b9893e1a6a6f6cded23713a161258274819b07e40664e59856a1d626c0cf7d1dba094c7cb4d7f9afe3a146c08e58a21b11c41e681590911420e84180c884830be48868240a437106c0015219876211cc2445217a42e2e7c2698b80a42f134490ac4d716fd484e4fa84d713f53e4626b8b8a9c2b182c70a4f738c5e059269acf911a6a3dca908cfad1f7e18d47e1520f8c5e170a906c34313b9482e52a8e49158d46ee09d91baa26b46d489a5209817638fa886c247221a09441735207871e0072902c41d0a460e3c2a140ed814203b2901c2a704ed4806153824b04dd47fe00d8171000b001400141b9891217742f5901503724512368c6d10589461e1419186819b0ce406651fd826e057c0b480b88e1717f43854dad9b5a3a128fdc47f027647e620c83cca3ef10641bf467d8b9219f438551f582720f3a8f9c45f0b950bbe2f882ef20e5473630c875b2036))) (q (q (ReplayFast.packedGroup 6 0x1904198918a95bb2b7409e4f399a623ce2035c06b04a234d284dc69b07a9362e2c291788edb2dbc0c58b5286d70f8c1b546ad887e1db22b0c561086e362a1b5c6ad06d54256023827b2129396615a8e5921354aae199857b0d1d07d637381f506e94aa619b81f51ca91a56061810b0d2a41a2953c69b07b14a9657384d715c1340e6578d02a54713d48fa52a1824647ca6a7c57b1a9d034e19380d2a53f1b9c2a051d388a616b26acc72f0d9e35642994e2b8af607a4715514388de11cc2e243afa3a6412c37383af22854a76322857b054e172a94dc5410a8a17a431882de8e370cc438d43b78a420eda837c33109e60104837529983021b3294bc33b02bd4a5630d810b0cc21d92949c52707a6158a658c5f10bea12946584f75866e079c1c94ecf889e31ca1adc29506b61bc42d74ecb803200540704ac59eea3b4c765824f1d9d27164e280c315893c26316863106f13a467978f09020a3a42906c4e1199d33be66c917b19dd445e46484d711450c2e2ee85eb0615154e1e285528cd739dc28e866a8dff191c19a86fea133018c13c8251213141962bd84609a7f145c69f4d2188e217c483246cb8b0616b21bac57d0a850b2630582c917210bbe19c86ca859348345da860b0c0a17bc2ee85472526218407390190eba1d9436786610592445c5d742c98912428c05d80dd07be042c0868a5f01260abc69082c905de0a1c0d6802506e9445e94985ef0c1618141cf91170f8e2eaa949cbb50c1618142ee84b721462dbc1cf90730ec6197c5d78e61175604645d8929197024a3e2c28d32a4bb026484c522f81ce0bba8e6c39f239948363068ad0a39707cc06f82de9f2715f40f58da48c9710e432546f5866a1bd213fc09904fd3c6e78d81431d6d216e423886d0686216a7bcc33506f916fe01a85be9eeb3dd47c982531ef13dd612a82511ee916ee2dd82aaa38b0cc4837456187ca471213fc27f21f115662ac85610bd9471e2ab922e88b3009c22c50b387c209aa105c20b216603ca3b0c3910ec1471604b805898eb135463a4d6f88de35ba6fcc57b054a37e28abcb5d06862b4a5afcb5f06862b5224cc49f093217b286bc9f1219748345024ddd9bba08ca85fd1c517a5421628b8550872f0e5c244503d86862b4281dc34315913c6658184db12413c5e62684d718653c566bf8efb9106135c4434ef195e6136c48e4eeb87ca0f847514ed788de4102740c211046139fe0f78da49cfb02740c9470f8a4212942e241ab83561c3a73dc5df0bd2158a73ccf5b020e3ca2739c1051e091b862bc86e09b37366c76b4e71890217b2737c3ff0a8937c62ef8df08d7f0ccc35f4e6d8036006415f4e6584220a94115822d063a00cc00fc26d003e092a730c5f50f8d397672d8b9f09b224e272dc4d509a224ea72bd08509b213545fe4e5394b22e2c7248aca9ca3135c26d893a83ef15f41dc81f69bf30cdc0f3826e81830acc06082c6836b06b40da82c49bb3174c16248cb84f6020a37cd0bf0df1229e45391c7119535e630683109adf128c25383d6971f160c92e8d4895bb05cc1bf468b80261a2a175c09505d523de01d801d019e01fa406d03d05911e8e2be853e8d4f113c2d946a58af2170202fc22b045a017c19746a385620b1a347c6250c65175626989728ae700141c7800289e316142b944c9832645e21e5c4db00e50e4e18a868e86db17748e543138c16455c935801c84e3022c02c42378baa12520d5cd791a8d065622283ca832305240a38f4a82671e8c2d94029890e00a2097c01701c104b626988f68147134c45d40a1814e04c204fc33502c100a6099808d2076053427e83530142065404f850702ee0d4c27e8e71005202340c886a52196446c03884251cde105c25e84c91ade399204fc481095e04cc138808d2076053427e8353014206540be84a500c6191c28990d7013e39cc12f8e6d1afe013422181910d4a1a8c865864b014639940b88e6b04fa0db472b40a39ce604b40518add1bb1027e25784a521ae1204099808d029a13f41a9816f15ba027c0c886a5219604ba04fc08d207612cc252816f026609c40ca802900d648b40a6806306a613f47408e7d1cf639fc026838903221a9c35286a322362e3c037824d013e102c0d58237048a39e204fc09f017e03fc189890284e30534035922d096620120cac4fd06a602340998029029a04241c98194826740ec25984a5029a04cc257827109e20084323817d0a2637e440681771dd520361a981968b7b3c5c1f28f1289e340ec73142718c8e05f4289806b245a0d4c404896104e205dc728928f01ce0c5c48e4271811a13f401082708267023481d814d00d648b409984f100420d4c27e8271832209c435344f18a0e129473084af0902435c4b08e5b091e39440b78e531bca2b7472e896282671124046903b096601ac91684a5029a0d4c1cf84fd026605bc25885071de206442de86a31ca239843918443091e13c44c885f10c321d8c26e83f08b7b05bc2de880d1deb041c77a45bd82de0f7c86b85bd1de93bc60b783df21ae396c7788021031d04ce1a9808d029a13f477d81910d4a432c2838de5082e3c540994e5d898e397278acf19098e3c522decf19091e3c4a14dc25104f20a6a121c1c704850db61b685bd08c10fce1f990d6a51310141bf4eeb820e35d41f28ef09ccf00449444e579dd6) (ReplayFast.packedGroup 6 0x3f2c5bb87b51592295c5bd8b53203a17dc7129141162a1dc432e85911ae14bf64b884db18654bee23090a4940f3b6c5bb8b7b25fa4bec19f8a071c594bf65bd8fcb25f738145ba52f9854649ec7034f798c8e06947bc4733a0e61d6c80d85f70e662dd2361c1cd0d85069e32381a6a5ef16148ce52e98c2e41cc2fb8b00a0770a548c6418f804a063a7e5d03b16a5257e97484188f0f1e1c4af4fbd9012136c4414ed989b2221a4b6ced912d922162fb8a83224222127ddc0e71e650c8e06b832292cb11bc8c249638302374a4afc96309a6257a0f9c1f309b6136461541f392ca135c4af41e1866e1224840847508e607cc0f0801c9db724cc26d8b689db3136c617496f9862136c4b74ed59292136c5ea44259db63b6421284211da93b667dd842d1db13b6e76d8fcb08523ef297ac1711ef1311e61884d3188d4bce1cf92f1a0ee13b2716ce2d16dd3af656489f31d7a295a977d1e506194abe92990a2a50730c426b8c4aa49708bc8f4c03900c1450e84d84a30975426e0b792828ea703743a94ff19cda426a7a8c5e7228535ae1aa803302c9015e0108056941f118436b483986420cc415181e71071281e19086fe907334ec119811f07011e1e26d84d518511bc67fa8ff1098e3d4233cc3b91ad6122221dc07f1a8a00ec244428b8c1612ea099c83903aa2222077ca07104a283c0c088f08137374c378915a80df1edc099828b0876026c077402b8056094c0d7806f0cf21e1a781c0d923d132ae65586149c1714747054191832205347815249870a0ea28f0c3852495458e3228730a217191c19a910aa1033fb416f4ff981ba3fe283cc58322b50a461488f38a0d712f420f4ff985de3fb62f584889eb315f48144f4d83ce0bba7a0c18125813ce62f985830f6d3c6606e83391dd712242f582da8e73010c8b1471ba0fa14da0cec32b0662067437b4323865634ec38d81ed064612e425990330e3607b41958d3b064612ac19890790e7217d42fb8f188e731c6c0f6832b1a760c8c25981cd0e7240b430a91e108fd3b966c98ead24923fea6c9cd931dd63aa2769ced316d2114c5bb4ed3889a11545c44ec589b624f2716c4d716d10c8e19880d7064645240d181651ac305bc8354739856e1ce2554c1871c5a02540884773880a1dca05bc0b72291161e2c3844b0b592a7e2c181479ac216b20a0c141028e050c78041419d6a050476249ad932a261c27389ac953b2a7454f8aa8823b04749404ec9849e3b224cfcee51ff210a47f649919392267c27389909d773d6476981431e992d462fa8b509b0f15ec6c3447fa02a122223ec47f08fa0072698cd311e723aec2168f409ce739cc7464d3b866e34ea6d0c1051b4126a64d4897f09b2321a05cc47f017124c64988946953f2adc2738a9e9f3b420467b4c3d89c6138461e4d61884215c2360cd610d82448a2b7cff71f3a15bc7f840518fbe0142507ca0f104a27844e792af11e134567ec854b1f1134466888d148ea70c543a952ed8bd611cc23a918305dd4bae2ef85e90ac94ba67658dfca5cf145c6aa52e586762512700c4d3133d067e15e819e85db0bb41ac46b1854a0cec31881eb0d623802971c35d1c5a1bb42e78d76a07740ec5bd52e1838e09b296fc4d712f54b7649d80c310c14b6e49980c310b94b660f582a5229a1ac60f186b125712f9607d80b892972f944a784d312952f9626a84db17c94b5e0ed81e900394b4e25292d2a5ab358c5d552d386764aaa968c4a920654aae7288b8109b224d24e2c9c511c526a626b84db13514a4e72684a29e433c0c9238f20a517062c0c0893a9c7717dc58949a79c7630344d381811189455e8ab8bbea4d7177c2f285eb1bcd2d462fb85f116452c86590860316a133c66578cf09d9f115476751cb99a60e946394ecd8bf63b3214dc08f053542162f99084a18f191495550b3886e42ca2dfc60b2525048e09185bea09b0cdc8e54241a18e0902089c113209906fe0df928a828b0a9c0a24271804209c2929c60b24d50c6618c92529bdb184c6f64e5f8af6397a967c401254147ae19c91eaa40315ec90052cd88ee488a8f6c2bd23d9480e2bd8e848b5710ec2d550a18bea3b0a82fc5fb20bd19fe008867e9bdb17c46f64e5f8666480a624c57d1cbd30fe15d90a0872f0e341cb4c35986a31242728c3e9bbb37741185071808241c21b4c03f071e0eea1b0c36106d218ca965c5db0bd2178495352c981b6033c6f14e3b9c76060c0c589569c7738ec43d458f8522163c2d752c78b0243c2962ce4d0dc5403e22485b289ef13dc80752c38af640a2960c0e725294afe3028da5042e35ca69bcd370c291ede3db86169f4b0f847d24e35842238d287bc6050a42369487b90e4a57b039485d4fa58a2e1532725c57d06660a8c7254edf9f323b7c1288fa49a234af468885951a2d4af62c2858b1a19345668a8d1b0b06346273cce791d193d9e7b38f35020e3a5a6d0c063008e022c6d043cb8d5e446c1e5808889f313e48fa52bb8a52092a95cc24b04d94ade8a785a6a56b0ccc9304e1f8b0a387c6ab47078c8e1c1a262c4c50b594ace2c58d3ea083148482052b19cda1a6a957c0e70d2941ae854812a85db41ac1764d5983aa35626ecc1d50e5e1b3c6ec8532a55b0124023810e8b7310143714197820e065a2dbc5b90b6e18ca831cecb0a56418c00980e0a317)) (q (ReplayFast.packedGroup 6 0x13546048cd31c8a45f68be8720a7134e244c4451f8db2039c34b82f1035a0a1c04186af080e147c235840ea4e31614938539389ae29629c8cb2d09a62c3a9afc62d0c5e09ba59bd35f166d07e66d48e490176073424485e70a81079606e8ff9091207e40f2538f90ae3924421538d81ce1c2a9c5c4db114131d6190833103ce0a8c39d926b04dd25e64bc84db18e90ede0f883b6a713136c633538789a225da9c2cc9109b626ca0d3c3330546069a9c1c4d9131d4e0639080bb1b514dfe2fa85f7163d3e761d98daa9d1703740f083b5075a079c72a467b84f619ea613c333054a15ec6138e8b049538e671c8f9c8b374dfc2cd87670c3217dc2f98b3aa6ff1724569405f80be40441374e2b867601d471550d5a1aa08b2920c27303b6092a745c01303b64902613c3330af6309c0a24b5f96be2f1a4fbcb9313ee3a2c5665367867a34a2892c5f326cd05562bc923d076605542f391250dcd4df61909378a69f4d3c9a5537b855237729bcc0dd06723c6416d9377876a0eb48f3537595a24dce26b8acaa6e32ed426b8b8c8deb15e437a4f0381b207b40ee8f028d2705e425140d986721a4c17080d923cd3c0e19c8f0323ce0b6a9a5d34b26e1213e0c0884ea6e3247c26b8924a6df12bc8164be997d2136c4a9536d83de421a9b5c59524e14da619b857b1bf2079c152901104ee08b411583270065412626d9048a6cf17d42fb8b1a99ab134c26b8cd4a6634cc440a53279252136c585515582321b0a6b0cc2704dd313e24091551c9107960f29014933b0cac6b04959a1f616e42ba48fd8c261b0a3ddc7bb189d1e3692591528147028c450478b8f1625fc269899c8f17136c26a8c7a8813136c4508e3719450e2e5f784db12b1072e29081ef264e36941dc83b10c6239548f39303041e091c0e54345a6ca46a48ef8547055e36a472493670c3200bc0e6878d137e23f43c5897f1032271c3ad8765094a454c0e780bf0db2263c1cf869701ce0d1417880830d5e101c28f83bf08d610241c553678bee136c89088a0a6cb2c3c26d892ca3bf2a6426d8914a10f477c9934651a64e1944843936387620adc98153619762135c5c4535f89ae2c3a9aec1ef24ed358619a80d5034605946b0815ea6b74d5419792b9041e08aa9acc03304594d5e64984db13694d561979353806608ca486c90909a624329a8c4db09aa2c129a5c4d926954d3e7248f94a69b43f4988534b89b62c1a9a4cb1309b624ba9a3ce3302fa468a9a2cb0909a62c9a3b8cbab0ee2062c4315343913638dc649534189b62fa24afc47112be0f328b8d17119e54cfe98c8baaa67b2cc426b8b08a4bb17dc89084db1135170649384db16110fce2e182150b820fcc2b3459d868649c43b7859d202e1d9c2e39271088e38cc92e918c833b06741a8533b843208941864a7594ea135c53753398c2612ea738c5391ce131263588c48807b00f40208164a66f14846b9838d21c94cd655984d7152d4c9e0f79326a66731a426d898aa663136c44e48c389b2230a1d7c0cf075d4cbe25990a288fb11f41bf532d83de0e4a995c1f103be0072994c5a321e14a2626f9288a64f150494d85230a4a4c0a387c579026e1c3a992c4d509b631da991ca8109b6241a986d30d00054b7e0e0822ca50b4a140c081851185269696f89a4984f309c13953218c8a0cfc1b290b920394c7e1dc86e6a2c70aa48b1531d92aa136c5f54c8d935e136c6464ce989a633a298cc4d71705269698c89a4a637135c634531989b6320a96fc4d925bd3cee19a8f3aa62f11bc2514f9d9f3a334a98ac169060d13e60cc833502721cca23bc47709f14c4e0cc837aa62311c4911530f8c4a11c42f6530d9b5e090255bca9b09ae2ada985c035091126b606189aca41f18c49074275a5a609d2981c0df2605361e1528d868b73137c2dc530989be37945cf530787fe11fa852d0a518111a0e238868292c313644b04ab1869e0c2207bc31d0422183407b4a95952a2ac2982c3ad003903de15a80f706194466055813c8dd30ed43744ab5a2322ad2981c0d100394c062d1856692f3265c2698978a5ff0cd40d283170c8e0d3c1bd51d389a6324a05cc13b017130fe3128471187e12241da83ad2441461626b8c909ec30ffc24446838c4a3d84341515f819e11fa852c4d717d1423e054830ca01f13943324edba30613ca75ec5f122161bfc146833f0c2a1dbc3b184df0cbe403c852447988f24612616cc2d09b625aa5b6ceb100663ba25b4c58523a5069e19581a695eb0cfc7bc48f191e2136c506496796f21b0e3618eda9113106491147bb92ce2f6471b88888e67423c04f46c3a2be1ccc57a8b7b16e22dbc3618ebd218e13445b646c3866a2dd4839875d0e5e03742688b6d08e212241cf86c30f752bd68af873315ea2dec98090730eb61b64259876f09be129442e8b6916d61a5c26982af16da295c57bc6e301ba37f257ad15f0e662c0497f833f0ede129457a84e7140e2bda980c33f25ff0aa47bc52e9986a138c2738c36a2bf3f2c5648b7b16a6457c5b786b916d612ac42e876d0ee1457e5b484d3140e2db2399c73316f14506073915e9ae3039c2738412940f11c495147338e66281c5648a570bee0abc83f81f30f6b12cc96d4733940e1ed45b88b771592295c5bd8d9513e61ccc151833f1ef238b23daca0716e24ba43ad86d92036) (q (ReplayFast.packedGroup 6 0x24ac4c6905f13351b0e26d892a8ac73fd47fe83e31d5d12167f28ea107c63f82204c89f09b6205a1c5ccd71aae4222166d3a512f903de20c931081a702e406980f7047331d4316883881ef02e419b81e701a603dc2bd82a5039743540cec03304ed03de05c81e7033a3fe47ba80d303961cec93580f7051a08e45a886150ece171c204871b0716439c5b041cb8172079c0ce8ff91eea072c11cc4a50ee1072e30980b91eea2d4430b875d0e5e3e4c0f38337033a0b3416f904d1ff2034c3618483039608e47269311274e25e41d282ef96fe135449a42398ace070410d82391a79072e03080f90aaa1184772419d81a602e47c9868b033a092c6fc419d8172067430980b91f26034c1cf8f750d860cdc0f3848501ba0bbc2ef85e924d6186c3ae872f0ac616044da84a5039637f4371849d2239158e2f485df0aca158c10d91ef00ea34f24dac61b0eba1cbc4da8bc91aae455c80e8d0a936b2d446558b871aae4e7c6494485873e4e741cf84a516a2185c3ae872f269a4e9a166c5eb059a12220e5c39f0c261b0c9138cd700ea355c1dd909d215e16fc2fb8bbb19021604655419d890e34ea07bc1e726a634f2069c0b903ce034c190905105464df4119926b023634f2069c0b903ce034c7fc8f75095e1dc2069c3b5075a0e7c05c8f93066e079c7ba8f4d1caa12142538b510c2e1d743978889274d02e60e5926f01ee02e406983270662067475f40d3817212cc069473d8bd611d4239918305b9034e05c832706a2034c4da934a81a712ac5a886130c2a1d7439784b701ae0c9c39e80d325da4cbc78181cd073e0e5c29b8e7b1f42455c92a49b5a06240841a18fb4817303dc92b80b90c2612945a884af0d8618dc19c80dd25da12241cf89b515a61f1c56b49b5873e2d444da934716ba1f1c5b049b596a22efc3e38bcc8c6f18dc4d9c5c111a22484495891f074a3982468c4db159510261ae840906ad18de5a8863717d22d5426d83a50f8e255a38dc95d09b62fc231bcb510c2a1d9c2e383510c6e0d0c719918d00fa3b8c0a6893d11da250412a8a088c6f2d445df8b8d09b60e943e389c2817318dc30980b9136a1dc205cc63716a218543ae872f0c261dc419c80dd25da426c24484bb26ee0eb417788d123061c6c16480b91366422a3b8d021269640c471985012516218231bc4a70c2611bc30587710672037431b8f03072e16fc8a1858109be19949b846378ee203742378489073e0ce484d860b0c361d743ad872f203623442f48dfd0c6e424c1bf84df093a158c2c08d97177e355c61246378c1626cc2988d570b9a335c1bf84df093a158c2c0863726e126ce0c98ad291a3037424482ef044a1c6c07c93aa8ee341f481881a906a23ed47b2840996ce216a0c9d1570ee103de0c980f70811064e204819311a212cc9bf8327177618543ae872f1366250c06991cd1e3126ce26c8bb091a312ac204d26f0811216660b88d1253226ca204ca3b0812064c3098b3910b20374695c94309b62e2242cc32110b21c0a59ccbb109b2250c9be84ba947710241908193235212945d884d709b2250c78c8573073e07343ec8c908813064c8d486170eba1cbc5dd840901ba4bb4244839f1aae2f22204c94315b210241c548bb9176134446349b5a6f212ea2b9c33923a9064e9378192861b235460c929913690a5e15a860d062a084418680fb1a56460a0c9d18f0c26259c2b98297064628ec0c984b316a218543b385c727622b5a51dc32316a22efc25986150ec6197c59c80d714752ce659c89ef220e2bc251dc6150ece171c90b8721073e1f1c51d42978ae60a5c99c471b839a0b5438d4ebda17611b424a4297852e4ea419883210c8e3af491d93b792824ed626d8b86a477381491d90e6a753064c56b8b510c2a1d9c2e38b61275227fa14bcb51052e2f345df8a09039a414442cc5e523250a5e5a886150ece171c5df8297169a21644f78af10f8e282414a839f039a0d5c6e98ff916cf060449842978c2a1d9c2e38a05052e1f1c504839f039a3fe45b38dd3128e060443653398ae6463c99c53b392ae136460653b196c214049d489fa852f30943b385c7275228120c9d0730eba1cfc2f88e050b0a439c8ab90d722f20a5c5048295032515ce2528572a73f455c7028bb8947728ec9d48c248ae711bc305857325560ce406e8f191e060f4c896816f02e6128a2b9c613064219241a8846f20fa03742448573067245aa83ec61b0eba1cbc237860b273e40b483e930f1cb941f628a85270a5214c4981907ca75f07b402182e0a75b4c0c8c182e0a75703741778391230602e4844539f859a4e7c24453a9852a46345e6423781ce08dc34b518fa31e0ce406e92ed095e12241cf83ad076a186c72a875d039a460c397853723f642228c7c4af255540ee19083310bd611d4239918e943b287426d892b11f6255c81d89c2943b2fb464f8a1d20762c329d3c9791aae4e944cd84d312f94e9626a84db18f14e8e6e989eca7430e7c9a5902d0bee1f1c85a517d8c921a3a4cbc99722f94e7e1cf939d8c361d74397902d1aae42d29cdc1eb054608ca982c50723ed02de31485ed015a02da7a6cf4d1ff2352c15b83b526094e6659984d7161542268579088a7032a849c08ca8a72f02fc28f53958b0a3b328bec8c109b2204a4cbc0e7272a268c4a984d1031645f44cb539589b2) (ReplayFast.packedGroup 6 0x404c98289e6831f184c1978f9303f2392424381cd1b4a18c46b580cb855608ca062c0091f2602e430d87630cbe03145208a51148629142af89ca818b02e404180090c260cbc38184d300de0ec42408a570c2602e419784bb0132031453e8a73089e4c147e840c58172121c30984bb1f26186c3b385c70ec6197c06280cb031e207c2af938e831f039c799817723ee2972065caa50abe274a062c4fd039a36943188d6b031e38bc119406f9f26454c7e0843122123b72004c61312ce020c062806f0196002459f8b190bea2c24655858516810026041861312ce031403780cb0c361d6c2a385f71c9206c400480e38f9e21dc12c8bf48013151c00481cf055e1d9c2e3875b0db21d8c32f875d0c9e038c0ec886304b300bc36c82af24fa4e5a0ecc2590ff1038e45587e91982161c82e915b1ba6162408180e305e100264158009144506c61268e490bee184c4b380cb0c36218c5c98009805e1d6c36c82af24fa1d7439f80bf01ce147c17880090dba1c746ed81d88197186c3ae86cf0e5e1d6c28c8d571a4a46bc1a2839f058641dc20785f5160501be062861312ce020c30d87670b8e1d9433087630cbe1d743678da90d460b1c2e985cf01962cfc57487a910a21eac2c38aa9036227a48ad8dd3052a1614037865c83631ea430d875d0e7e09345a090e70e9613c2065c61b0eba36a439791af1595029605d875b0e3e1d7439f872f027e14646ab8d250d920e841cf80310912119c20781b1014a032c34283fd0092013424a879c818b184c4b380c501722982062c61b0eba1cbc04191af01721c0c041c0b90c361d7436780990c260cbc53280830a423e4c25d830d01760a1c0e680c51b4a15048d88631225a05bc79942878b922b5a062c4fd0ece171c0e68da50c621e840c793a31691020e30989670172299430d87670b8e1d6c36c87630cbe1d7436785470f3e0a1c60a8cbf0fee2cf44678d050bea0abc72480e720ba031434b82f1068206d404180e30d5e112c256901303b10a1e05c80990c26259c3cf8a650c361d74397832f0a8e464471281d703a20b0c1d082870a3627fa143c61b0eb61b6488a91b110f62bb43ea87d31a460bc405f800f050e375228dc0b90b2229921d0c3a10a3614c22c8c33b0176186c3b385c70eba1cbc3d08855163a2d243d787ad161a417405f85f5169a32ac6aa85910b26146c85d47a18f4205f47198bcc908f134c67647a182ca057c019816f1afe219a3cfca650c361d74367872f1b520b1c59e85d31aaa2c323b8cc15197e2cf446780e70e16342231bc0bb017229948c88e2513fe184c05c832f097613f404c833b031e066c7b2418f827e05f40b2815f006605bc74a818f1e6509e64a988130316268a04cc0b90132184c19784af03523d9430d875d0d9e09e41d99153039a3e542e4934a84f3269c13c84eda05a0d1427688491236060c57344ed89da136442744ed924a062c4014279a072053e7598db9121d026630984bb01720264309832f09da38640a782618c864d9a0a7c0b90132098427682790a42184c197861b0ec6197c0a793651de20c343b8863712351dc626d80c3109918de475891f0abf113c809430d9c7e3c340e684870a81053e30d875b0db21d7436785f7055e17246d48c4f039a02ec2448d4524963b740fe9025029e0bc46c087ff01ce23d213cd11f0c2a1d9c2e3830d0c260cbc2af8f0d04f2241426d8a6e84f31d9c2e3827909b6052c2e1ca991ba627422afc613065e121c8a98fc103e201fc76e84310e0513b613080990a8e157c30d875d0e5e13b477885c1232246bc4f144ed868a39246d485f70c361d6c92e84ec8abf02e488f86150eba1cbc130855f1de215b652691af1489157e05c809904c2447c30a875d0e5e157c31b8a848abf4c8c55d91af01762424537883b1e822a3a276c02f0db20abc93e8813131215b49cb43458c361d74367872f0a324bcc6ab430d948229444e5883512c6240213cc905122a49c448b426181720264309832f14ca0c3430d82790eba453c35486cf039a01fc13085c91dba24ac0368b0c84f3186c3ae86cf04f10c3604c8c2d0172299430d875d0d9e09e43b385c7143a0d1213cc261232242f44d84261a19223ea04cc6130976093405c8613065e0c342d4857b054a190c2e585c31c323e8c286850f0a0e4d6c1308f651faa00dc8cc8f9701323a542af806704f2011c89e8fc6861b1e7c7c987a10ee21e847c9861312ce13b48ab830d1c0a21623b8c0b914ee1dc45dc4839818625023b8c61b0eb61c7c3b88721073e186c3ad86d90eba1cbc29b82c31672219a3d0c0b91f26184c4b3891114c91e7e05c80bb14ee3e4c30989670c361d743b187670e5e1b3c32f85c7107238fc6d48e470d4624645668ad9158e211c3cf87a103ae355c2c3905d03024a641d092e3252a09f495e4839817202ec53b8f930c361d7439786131072259a53bce4114c920e641c8a7689db146430d875d0e5e1b3c8d78d57073e1c8483b84ed26a2247a488d11f0c2a1d743978911157746bc6ab8909073e1c8451d4a77957a293455d927114ed1dc63b880c309aa22e259ccb511dfa26344958957271a270a51dc4d5152126d67e08fc707c23f4241cd1af0e072a645378a4524e22a6a191c32126ba0c8a069d27901fe0ae438140b98172034c193833703ce49da3b8c9c3102e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cbc2568813235e202a256c6150eb61c7c3ae872f095a4b9c49e44ad8a3a13f44b983c501ce428424b84950b2a165c25f84ef0e461032220c72f12d226bc8d7897a87ff0a4c12786b722f2110438843fd92860ba632f84e90b06020c8ad88f4821f002489286150eba1cbc0878bdd18360ffc60a410fa24a1854087875d0e5e0ba489286150eb61c7c309818112ce2f045dc8b971ac60f1407392c1073e125405d846709110ba646b888d07fa233a161c0bb2581043e3ae872f12d626dc4d892e712f9031e0048613018e15ec152810f0d6207ac13b936926a9043e08788d11231043e30980c712ce12b41978009224a0b0c2b0810f039a28242cd8a60821f043c04c834510c5043e30a84db054a1d94330876309d2298c28e85cf03fa08a40278a6f106e060494c82e9021d173e2a883c5151d16462bd82770e1a00cc08b456192060d1449e454f92260d144d742c38c2a1d74367872f14ca0b0c6d485cf10720ff2256c0c70c26124625d82098af60cdc386835103eb43b400140c78c2607d4197820903d6002489286150eca19843ad871f0ec613a4256854f264e14742788afd15de29444968b1f10ae1ec41e28ec32532060477e80c30922165c20a859902162aa40638d6c8a9f18543ae86cf0a9e299c4a1859f2715153e0f586150eb61d8c27484f10f8a298c7248da92666096499844f18a3a1b042c18f39046a153c146826d03fa49ea256d1250c2a1d8c2748a65095a2bec4958b431692215458e83c51dfa2d342e986fc895b36a405d85910b9e371c1cf84ad09e2237404c89be89e31d8c26e88a9185912b644f809912f907d610481eb03ea10c61d883b9090e4aa20fac3371a9607d406f90808413002489286150ec613a43ae86cf11fa12b4104859309e20b0e4d888cf0b3e2992104c613001212b419788fd224a18543b184e90eba1cfc367872f0cd615841d08d251aae1b241d382c315de29444968b1f168a215c06083c52532082484242c3a24a18543ae872f1aae0e9c39f86c91a4a0e843b385c70eca19843b1865f09d2161c2188a4f10a624a45758b1b03a2060482e929901860d74085827d058519ae30a876309d21d74367872f0cd634946ab81cd0d0a1a8c35783c5210a3f1c0fe83d9002a48ca357c52f15491a8e2978abe8d0b18543ae872f235e355c3b1865f09d210c41a28a968cd729946d485910a5e3f048cf85cf0c6f0f147e345cf936e030c46b452f9c920e7c29792f08b23263406188ae895b23f400491250c2a1d8c27484ad0b22164e59f8b3b167a020c58c459191fa449430a87630cbe13a43ae872f0ac216266ab91af161e10c4585456196862d2458e851721a22d3213cc2791c8a374460444ad91fa002425684f11771146e6098c1701062fd2278d1250c2a1d8c2749389270a020c64644ad83ce0cdc47e8009224a18543b184e90eba1cbc9db8d57235e0e7c84080bb095a2f8c5f7808317d512b630a875d0e5e46bc2568c6d12fe3d0445044ad8c2a1d743978d57235e1d8c32f84e9086231a444e92c1030225ea218c5831f4a1b2a1ffd2e717d90ff6973889e86d717d4590432386620c8a186c01923f50b2631586291d090b0e02492bc8413012c1044287808e1da2047c08f213106c604a90948263165433540e38666480206cc3e50ac10336013836a813317dc890406b851a01aa041c5ff1c1501be06680d88013002405c8613065e020c1d99153039a01bc729408381720264004808301ca038c309832f095e4cf4257861b0eba1cbc28c8d571a4a0e7c70c861b0eba1b3c3ad9077026217d420782ad05863c3424192c90bda4dcc16441319606135c58b40e381720264004808301ca184c19784af07be2bb442a8b3d163a2cd40c58e2509a2073407181b081cb184c19784af07be299488f8a41148e20d4525818b09a2292423880e309120e7c1d987c71499038e7b2861b0eca198409f80bb02b6054494a81111dba3d3c0728271246204c2041c009017212bc071922b076607e40418a5a81c717dc00480b90c260cbc257861b0eba1cbc3ad8547061a0a1c6d48e49068a064c07142878172184c197861b0eba1cbc143830d94ca296c1a88fb510b6455c0738d571e660e7c93c80ff08ea1222143ce49039a36a405d80090172184c19781b1013107668c889fe836312bc66b8721075a0ed41ff91fb003a083c117418fa4f2426a041ca650c260cbc549872124f21c0c79984d701ce20fa004c0990172184c1978009097604640418e19017228fc0c7861302322b4a0c7cddf018b46444ee40838a8e186c3ad85f7010636a472480c5068a038c0d884d3031d06c63f18c6704b2226a0c7c3451c9207346d482af0bee186c3ad818f10c61b642a380e704b21c2c3fd418f8c2602e4197861b0eb61b649c0924b03fa416466140c58c361d6c36c86370ee1020e04c8613017212ec30d875d0e5e299447e8a59235e134c5038aaa801302e404c8009018a063c7c980830c361d8c32f81b113c22bf456f915b0b0a2c020d8c099001202e4309832f0a42031418680bb2432063c25d81b115de2b8422784d300de3f445728481260906c605c8099001203140c78f930106186c3b1865f03622c3c4f1915b0b0a2c4a0d8c099001202e4309832f0a42031418680bb2432063c25d8f930c361d8c32f84d300de120456c844f1fa2) (ReplayFast.packedGroup 6 0x43e0878bfa85d7002489286150ec613a406080c701d2184c08581330eb61f140f0c879085e2fda085c76309d21d7439780dd03ce12440f09087073e355c28d40e9a24a18543ad871f0db221ec8d88bf90cd6306a063c0c10676002489286150eb61d8c32f84e90eba1cbc30980c701d20cbc085857b054a0464175851d07fa0fbc1e290a10b2a21141ffc71f0db2184c0738495046e11a4078870d09750ff63ae86cf0b9207342c884ba87df2a848d78a8e85d7184c08c85c30c26046489287c50c2a0b0c12c8a6285872a8c1a28cbc8217184c00491250c2a1d74397876309d2197c3ad86d90182031c074832f049a1b3c08582c30d5e0abc2e4927d039a13c43bd859d11c90b0e08586130012449430a875d0e5e1d8c274865f0182031c074832f224a147412686150eb61c7c3b184e905860f1407384950aa2125c23481ff0b9e147485085990b2e16543b184dd0eba1cfc26b84ef0e4a443c8bb85770846109c80542e99e66152c93c839707b10b0e126810f0fd61fb42ce8cce821f147430a87630cbe13a42c186cb09e2153465581cd03d60f843ec8c6682170024063810b11b249c446d410b821600243e28613224a18543ae872f0ec613a432f80c1018e03a41978259157e043c54b42598eba1b3c3ad85c904b241a2087d1250c2a1d7439791af06761d8c32f844f0b660a345db81eb0afa0322085c009018e33149388cc681d34bb406e81e709221224843839f1aae2edc0748083177503a66608c670b0634ca063c0c10676002489286150eba1b3c30980c70af60a94248832f14ca17240e680c984de09dc808927a818f030419d813f0012449430a87630cbe13743ae86cf0c26031c1978a650b9241a405d802f17822e5c1e280ef01ce03a4064889f11ba1a24227866d0b660bac1f740ef8eb61c7c3ae86cf092a119c83b919f1e5a03fc05891fc818f1d8c26e800925da03740f38489210e0e7c5e08d63191e32fc4548d048183002489286150ec613a430980c7021e0cbc07782c309b62b840778ac90012043c06380ef224a18543b184e90c260cbc16184ad0c260cbc06088511042464441a40c1a24a18543ae84db0ece171c3b286610ec613a4367818125320d74146827d148a03040618efd05962aa4088810b0ba60734027822903fa0ba42a883c507861e9460e42e993d6464459d42c3a24a23ac4808921125224ac48e83ff23220f1428e89270aa215342bc854b039f04dc1ec40ef821e073c26d80ef14de0264438413394e229e40418a7c81df184c25d81330012449430a80c7021e073c17482c301de1354442862504c21d8c32f83fd111641e444743fd8ece171c3ae86cf0b3e06046e98a88858704cc0e780c7021e0024892861505d2136c309832f0ece171c1618579026e1a141ec83fd03023f1c1e288948587185426d87670b8e1d8c27482c30d461582357c843010620f22b0c84111b220b46d4814b1ba50b0e2b086148267073c08782e909b604cc5378099068a21da099c009224a18543ae80c7021e073c174872f05861eec0778d25232204cc71b8a8c8587073c0878009224a18543ae86cf05d2136c161468586ba3d94146850f1bba0f6c1aa89b48b8721041a288cc8587170c2cf818112220b0c54745c391360d1441d45618ece171c3ae86cf0b3e06042e143fd952e026444e42e994ca026420441cf821e031c00491250c2a1d6c38f83fd0ac214741748949120a23bc4a68781100e1dfc7248da90c02074c0e783c51d8611a423580e7017e101c24b85950b2e1c9481784ee85d3184c25d810f05d2241c96d8da88b371d74367875b20ee18022b0c7c51226262c40a842f9c9209646d442e9885e002489286150eb6184c087832f07fa031c3b1875d05d2190c70c936685d3197c36785610a3a0ba440c898f122a1e2c07383c50c02257c83b816f233e3cb22b0c68511f110be00491250c2a1d6c087856107fb166c4b5410f8012043c1fe842f095a136c57044ada24a18543b385c70ec613a466d84db15e621345818b0b09b20604041851d160e0d749b290a10c860a342bc90b8885f0ff40048921125224ac48e851d2142165449743fd895a043c0638009224a18541fe842f09b62d52217c7670b8e1d8c32f84db0d6210bc3578a0d20f230ba358c1ef0af21aa403f904b0492217c0c089f506ba0a3456246af89b61d8c27485cf085d1a8e44a80831141173e5c4808316f910be44e8181085d0ff61fe8932895b4ed42e7896a885f1d9c2e38c971ba6286a1fec5cf001244941fe8955129a147425643fd818e043c2e781ef0012449430a893f07fa15e435490ff0a8a4b2c03f839f0ec6137449a8937078a402c2178ee687fb18541fe87628d0b26e42af897a8cd70f1411b8497092a174476186351849173e00491250c2a1d6c9da859b8e3e1b644ab8817136e26341e282370686270a087c613021e12ea220d38712e9043e087844089972ba48d78ae0888326cc47e43ff925a2484041892886834b9c586410f818e002408788fd068211049a091250c2a1d7439791af16a90d0647e844109b64d0c89286150eba1d9433087670b8e110426d873f0e5e34941d084d510be1b240c0929906ba4ab41a083ff21ad12fe0c0929906ba38cc95683410526093c35b84cb22f112b6761859512b9110689286150eba110447e86150eba)) (q (ReplayFast.packedGroup 6 0x136443a417f81ce4b04086817f07910626073895120c2253c39080bb258204340c483c8830f136c26c889881d703ac07392c1021a061c1e441b58a3a165c1e3854c8267136c26c8c64821f14742cc820082174b0426c88c4818f12bc02540c1931a13642578cb6817b012c00491251782030405e931d0c2a1d74397873f0eca19843b385c7018e323430a875d0e5e355c1cf84af014a03ae05d80e98e423972063ca2517ee262c4568cbd030234946e984be8183449430a875b018206542a7834509b212bc55940c193162a8c04c88ac817b002489286150eba1cbc3ad8bc10f8a012c19b81e7266603044aa88790fa2304c6928d570062031c05d80bd05be0ab428f40c7a582060c2578c0a8183002489286150eba1cbc5e0933303ce0cdc0258bb71aae0e7c84080bb095e029694292c111862052025c0c10012449430a87630cbe13a430980a500962b7c57c8afb11fa4db419780c713c241e408c8afc818f184c0f5811909e22bf2025c0a50182002489286150ec613a430980c7065e042c074804b01d62b8c04183c5021e2bba075c009224a18543b184e90182029430980c7065e042c074804b01d6197c09983c5021e029408580e90012449430a876309d2184c32f80c1018e0cbc02580eb0266020c56c413393ca41e408c8b1e821f15e409b83d91f8d03ae28e91250c2607ac08c84f1163e42842ca8b4e809703ac51f804b13be4644574404b8a3a449430a876309d2043c1e28551009613743ae86cf2142165c2cc81b504061acc89590a7233603143d589e902660e7c80583ed012e43e2099d0a1078a18543ad871f0eba1b3c83b907b092a35b420a82930cb9043e58c919113c903ae309832f224a18543b1865f09d21d74397810f0b5204cc0e980eb0995074e1cf919f1aae2c641e28e111bbe12ea075c24d0a3a1d6c38f876309d21d7436790770c9a0acc15881d3078a428483d8551092a166410186b3225641148cd86c701d6105432e86cd030e0a720e9c72f163246bc58141338e5e15b2087d1250b12164a074c10b0c2602940608009224a18543b1865f09ba2bb458e80e9021e27b40998119169104ce8ad858b1699043e0878119073e2d244548b0c81d344940748614821702940608009224a18543ae872f02162d0c89286150ec6197c3098119168a2c2c6998585168d043e2be81eb06ea371c898852301b648da085cb43167646bc58540c78182002489286150eba1cbc97680dd26da12241cf80c701d2355c56940e98eba1cbc1a08b3c818f2cec6ab8b42814b030400491250c2a1d6c36c8613014a03a419780c714da2f745ed91b3055e392428e82f1039a166c077c1fd2495031e30980090182031c05280e9224a18540778b7511fa04643b1865f13e641e45bb40ef821e3142074d36d11f9029606380c10012449430a875b0c26029407480ef03c22d5c08581190a3a18543b184e9078a15440ff804b1d86165c041875b0e3e1b6426e813310fa1f5c5058601046e39240e9859b08da11ac205839f16c6402c2288bee821703a428e91251d8629ec28e91250c2a1d6c300846908ce184c1a28bff254612ea077c6150eba1cbc97680dd26da12241cf8d5718262fd428e8ec30b2a3062052c0c10c26029408c80ef021614740638009224a18543b184e90586020c850859517a10b0e89286150ec6197c5cc85831956456c50a40a58c260b0c19780ef0216147406380c1027e002489286150ece171c3b184e909ba1d7436782eb078a42842a885970b32012c0fe81ff014a29842e490690b3607341cf83ed0976013c27e8229051a0d740848712814b18543ad871f0eba1cfc3978d570d920e841a280a5106e0e9c96080e7030e3af2175c75d0d9e0ba44fb8aa085d30d1452d42c381de042c28e80c10012449430a875d0e5e4bb406e936d09120e7c6ab8b93214216545df410b81de031c0608009224a1854309810b04b204643e286150ec6197c3ad82c305d210bc46c882d2026113c44e42e98ec6197c55f89d72026113c54b42c38ec6197c5128cc52026113c63442598c2a1d6c1618195068a298a0cac7c5119a10bc55c410b8eba1cbc97680dd26da12241cf8d57176d03be06380c10012449430a861302160cbc5328da903b202ec5e080ef02322ee2077c2af0ec6197c0ca921907b209641e284bb01de039c417889f0abe2372077cf2d01de05dc3178a0e84b3289c664855f18d506563ad86d90ec6197c4678cbf14663414073915b05d20bc2085d2ed01ba12241cf8bc126da358c5dc40c78182002489286150eb61b643b184e90c260cec063810b17ba2f6c5eb91b310de147412c832f14da0abc30082f108d607fc175857b054a04641ff8bd9032a133a175c8fd17be07ac278425983ce421c47e410b818e030400491250c2a1d6c309810b22aa1d8c27491250c2623f40f59087065e043c2788b76821f1f14543888b04b230e2085c6d9203600243098c5118762234073810b092229943858c5a821731646db8c5a818f030419d8009224a18543ae872f0eb6184c06380e90216043c2bd811905d614741f783c51d860ffc2ca888087df2fd48d78be285d7449430a875b03c31f140f08a78821f184c00491250c2a030406380e902160cbc3ad871f0ec613a409982af05d638a4233810f01060f14234887d180a039c24b84df23e9) (ReplayFast.packedGroup 6 0x4dd2007c0bb1b91002600484b3001212ac2fb80e90c2e1d6c80d800f021e135c5d7410f990a327c8568c6a81d3003c0748133181903a6007819281931b248ce86b7050a1aea007c0090966003a037c4d31271003e004800f019201bc007810f0172080a037c06f03ca421c19c8dcd076240ac09d92168193003c00480d7019240b42fb87c7073e03a2064c5f7001e4cfc3e380c91411076626d84d309ae26520a7c14f1219003e09981d9021e003c55a927114d5003e0ec8f95001e002430984b70231076600484b32556003c0ec810f0bee185c00484b70ec6197c0fc829309ae2ec49388bb485272e045c489f51da6404a0fcd217067615f4309917c83b3003c90b8e49039a17dc30b875d0d9e41a405d8721061a0ee437390fe829f136c51d400f801212cc0a785f70c2e1d749d0902d1f2a1464007414f801212cc99f80d50bee0d143e38dc9152504ce2598008821f002425981d881cb11c48fc40c9839a0e7c7fc40c786a2383a037cf19076201ba02fc0db019e1b9a007c6cf055e45ca004c0090266003c08784a51669003e0648133269600242528133001e03ac1cf936d0c361d7439780c6801f032402f800f0266002495284a70c361d9c2e387630cbe2b6456880e51096441c41040e58316359c6e990ca818b440c86c405f8c26002402f800f02662b4c0628a3e801f003c064c4a50011003e00492d30266003c30d87630cbe184c197814f03d615f47c980e501920a3459b8f390b662be4599844d1615053e0048133267a186c3ae872f094e23f48d79373160d003e9698613001e186c3ae872f094e053c0e68d2515a5074e2c290e71c0a43ec83385ac82ff270c2cf88e0826704cc0bf80088327135c5f6417f894a2ebc0a5c4d7170d04ce0a580b9026600240bf84a50405052e09980090c260cbc0c985f70c2a1d7436784a7094a11747ca81f3035226a47e890691eca1154227814b12ed064e0998193001207e48a781cd1c92074a0fcc13302fe0024309832f094a06a47b2928526d620720bfc13302fe0022099c1f902660024252829324e24dc2149cbb10a02135c651425988aa1b2a0fcc009094a07665aa84d716b504ce00481930c26017e2538118801f07ac7c9800f25a60cbc152857b00be04ca0c9c009094a076405c81f90326080e810936b1349064e0fc90170eba1cbc00480eb094a0e7c6ab819283f317dc00481f9094a42920fcc6150eba1cbc0048d57073e03ac0bf41e1847a000a0ecc00903b217dc30a87670b8e078425288631756455c83641e1868a129452f850114d507665ae85f70c2a1d743978d57073e11bc3678489017641a452a41d3894a3e520cac195192206d622a8c80832b135c2278cf4831347cc0c3c3e31d2905fe2529030829f0a942bd935504ed04ce152857b0191003e2be853f0bd2003a072cf9303d636ac0f1821322c9029683c8a14809715e481a400fa2ce47aa004c0a50096002489286150ece171c00783b3095e36ac072885515da2cd44f6818b09a2374c5958b4909b21c842bc83af1255039602584af014a4d2c00480a5001e012c257936d01ca44949cc86150eba1b3c1d990771c524dcc8de400f814a003c02584af166a043e26b8b0c801f003c052804b095e4d2a085d3511245003e00780a50096002489286150eba1cbc25780eb073e031e6ab933c801f003c052804b095e031c48084d91495031e0d48613065e13b47b2400f809612bc00740bd8b06352421185ac801f0294025933d001e0314072400f849a029400493990012449430a875d0e5e355c1cf8d250062029439f86cf017a074483b8e2905664dcc36487a7160e0e8c213800f233a1adc35e859922ed02f605280e50095029602580a5017a0ecc9b684af03f203069c98a5e817b031c052804b0012449430a875d0e5e184c05e810b021e0cbc12c8133073e030407f830d071504ce28e859b106e297c7dd84d101fe05dc8dd8a5c821f03ac1cf8d57267d042e5c98d5705d20e7c07540c18c2a1d74397839f1aae1d6c0ca851d152a18041fa8f33091a3f1a05ec0c7014a002405e8bc1018203ac53281d9177103ae976865681830e7c6b19170817b02940258009224a18543ae86cf0c260cec0c78b97017a0cbc5328f3301ce235c467852f1ac502f619d8e8a814b012c00480bd095e030481891250c2a1d8c2748133076612bc05281b5030e14740d483b30eca19843b1865f0eba1cfc309859b01d60cbc0a78f6481d7039c28e83b307be07bc94d9269017649e44d492c1021a3cf42c185ad153e062c22c40a58352184c9428f65065e07bc94d80bb0149030602580bd0c2612bc0d483b30182269c7b2832f03de4a6c05d810b128102f60258009224a02f40f080eb04062fa430a876309d206d408783df0eca19843ad871f0eba1cfc3978d251aae1b24018839f095e06240e986150ec613a40da810f0eca19840bf80bb0e42395a0c4c189100d080e4a684db17c503ae0f080bd0096002489286150eca198409980eb018e4e844cb40eba24a18543b184e9036a043c1ef87650cc21d7439f872f1a4a355c3648031073e12bc0758187830e080640884d7101507fe0ff84db09aa225a0ffc80f09a6202a099c4af0266261c26b897283c3012c0f089b1095e136467941e18096030405e80c7134e250408580bb1ac60e7c3908efe83a7))) (q (q (ReplayFast.packedGroup 6 0x4f460382008b23084c919458988ba26d2293cd111fad13c665284db1391124621283319302135463e43219036136c45140d981b212bc06941238a4e10940738c6e81b30c8406c80d306620b6c2f5937709110366198832101b2048c1a78ebe8247037409143d1a62a0032091c0d3096a0c8406c8491024607bc1a781cd07a20c1c0fe8215001a15cc4d49021205a1cb41a243d182d213b400640d986620c8493080d8873b05d434940d989e203641e880d3096a184406883310246077419093ad05a63974987839d262115ce0b3816d1bc90f46190873707a202e42b9436b86d6238a2b9c589001a05c40bc85728b13059c0b685739bca427a1e8c0d326fa0f42278d37d01a50f4609181dd03da0c8419883d108cd11a674a8f65020e3cca1e8c12301a6129c25a903b05a6088c8b6846907a230441cc8611000e17b2234c3ad044611a2091d257024512fe6578d0319e2138466841238642413c2ef84f106620b842f482b709e612fc091822b223a084a278c0d326fa0c8482785df1a5a13b61468322897f0c8425f832109e613c482782b70572034c19893ad26ee0f44234c46308050c8e85a89a92066439c81040d9894e034e19080d90646034a218c3e11fed034e01b80d281b3034c19892a105c1034e06980d90642079c2b940d381b20cc4190917f0bbe036419080d30662037478c8589225a05bc14bc173262d09067398f2881b3036425280d281b30c8408b80d8800f000c1a48241042a001a06cc43101b20ad4069860f0d360a5c1eb40d988620a5c92b845d086247142c884f31eea444406885a501a6122c76d838307de3ba47ff900701b23ac214bc4f3052e034a218c4310952034a218c43106620c8423481dd03da119c1c6925703de1174276446988d20c842784591890e3b92218c32108d2495c27881ef08ba10c2278d04f045e11ae15b821288d30c84069833108d60f4c2348ed705720adc9d6446b88d60c84069833108d23b5c15c82b7275a00542788215062513c6198832124ae1174170848722a613c2235d2570642034c198859105c20774235833105c207b416d91e70b4616fa2c8c59106420b4c119459181a2037c19080d306620b644b281dd08d516269d791ee81b3008406c456d9ef20be42d1912682871274962402b828600aa02ac27d00a915862638eaa8aa33db41f28f6a8a9f3c840848ef489df153c27783e307ce3f8a2a7cfdd1d320f947ed44799c2a11e400e454ba3723b92192c179262d08e60bc8a0e83770fbc7b340d381a606ec19282391e3106ee0698331064206ec0d286ff01ba4762229cc5d1862114c62540d38642034a29fd2471ce9146e447888308a6221a277ce9b07c23a72069c32306621054069449789de231c227889884730cc469685df090e0b6a069c3310472034c24b904f05c21794383851b26c612fc2bf451b81a6125c82785e50e0e0cc42f486470472146c15485410afd14be0828f2c8a4f34c45c54497892e034c0d091948a3f31bc65284e718f912461088490892f08e406981ef092d146e0d083808a0314843ab86290a7913c64da896687db28a451e42a1884a2c42069c3230976034c39b82a081a70c8c25d861306a6034c1f6443188a2259a1f7c43107dd119e8f3846689df113422a88a089db11644b344cb88223b3c22a8cdc898b315c61c84e7188112fe154823285430c6c9bd4055812a0a848718054895b3b64404449781f2464a24ac5a32269124615a860d156112369748c35187a3132236c02300423ad2218cdeb086111ae109823088b33f4474a83e71f81105601b806101be0b821b5c8b311ce0dac2c284c4879706b41e588ca83770c8c25d40d3896206ec25891810b420c8c18d8b771bd6034c4b08c3681a70c940698f3508b2462c0b6841488b305e420acfd707b6123c7e441bb882a06ea228ce951fa20f947e34415a302168419183250636034c8c0833107b634b42ef82d905b600dc24384508823104420a41bb83764e0c65c41bb86464604192846b231605b41ed816702d2379422c84f3056a18240dd446ba3020c9418d81710646034c0bc8de507b6116622c88ba88d317a4293852908cf4c0c16d445995b2039c79683c5178511466a08f330b06161466388db01ce2d1a218cc5318bd10be2268ca08847160c8804415997234042738cee882345ec9068cee87ff36247e743ed87da0c8c1f683ff064210343238d17066212943288d071c32104427991c520de073424180d11cb234646a18d0c8823332c46f8b4b01a63eea206d0b119f90ffe25890b487fb10c439443ef9bd2316a1f6cc2309624eca1d7c6050652188a1d3c6251b050e8637391e51ab90d0662b8d131472157c64d42df8772036c39042b18f0e0ac41a082f107160b7c76084d513050e2e63184d512e50d1666a8c7709a2320a1a0c4d309b626844c28ec113310bc6992897a85871c6c76a82c309b62534760895485df1104175c4d909aa31ca174c2590106319216fcc7f18523b0463b42c397e22f8c5ea8ec117d504b616184db02590b0e47984d5142d01be17784db00dd0ac62fa8cb109aa175214ecec517050a4e238828581ca0e3c1e64203881a175c20841f98eb2378c8f841338af604ca0f2ce7725123bda0c9c5f5208d04ce152821126b209da087c1cd04b50026099800881d3073471240098012) (ReplayFast.packedGroup 6 0xc9c257846124660ca44da88f08653456c8098ac507de08746c94327a0424bdc85a42dd88e24c3c727922285af162c8ad89fc859f0b3c168c61514121d74397874717810b3e2e68c028573162c8ad4123862a03ae06c80eb000e0ca40f640eb8246001c1948bd3000e0ca40918adb000e03641a882b905ae0ca4091833905a20b3c1938b8b05ba134c5d384af094a037407580b3173635ac0738e6b02123bba16ec329171606ac26f84d315ee2e9a16bc0070652048c0e242d18246001c193832910d50b3e06c80070652048c5b242b981b2001c194800917660364003832900123e42145cbb5207a2d6a0f3c73517f906060c081e7031626aa104c5bd1cc5079e43f818112b507164a2818589b62e2a09ec5a325d5048e06c800881e3061440d407f8a9e14fc731404b9bfa488a003c04b000e0ce406c84b3097204f2025c07f01e2012c0f790ff0bd20b72025c04b024612d400380f1094e18440f383ad0c564ddc39e82dd0bda07742954123800e18c403f804b03ce47a419b83391a8a03c406c83510c5607143458e670e7a0b4c1678d1f0ec22b740918607096203fc0d48d7f0b26301c402412383ce001c318807f009607148f4868b05a618ac73382cf0ec2048c20a41c583de1aa40e241ed801242fa0f3c59701e3121c07841c5a0961642078c00705ae012c31580df01e212bc25884a50c2248cc03082d30906070a078c0070672036407884b5027903c606c8009000e01fc16b83390352037c068914d05a2012c1a8862b24660184169801b01e212a407f83d9095a164c24240f1838a0d444b390bf09761264242404b809612bc078404b81b2001c31783af00fe002485f835101e2012c24391e9094a0cdc31783af0c5618c40f381ef059e0fcc4b384a501b2120435a91c7041211420f3c4a501b237f416e85eb057203fc91182410515012e07880d9000e18bc1d7807f001242fc1a8859701b218bc1d7804b12ce129419b8009067218ac16882d701be49e4919806100ee40940f38589090611ac37d41e79062234c45183a5072903c6233800680ff01fc25a8415095e01fe1fe84b100fe03c2091c4a50c2101fe1fe80070c620d6c03f8e7f12cd01fe03f83fd096600dc003807f05ae1cf46fe9223000e0ff41ad807f05ae07740f781ed096611fc2528e67000e0b5c0f681dd08fe0e7c0f781cd0672036407f8122816705bc0bb8de480ff0ff41ad80d900fe43f4059803909660182059c009217e0d4424384a505ba12cc2f582b9244603fc0f3407f800e0ff41ad80d901660dac06f80d700c201fa1b5cfed05b901fe2528009217e0cdc1a8833901be035c93c931100fe11242c4836a80ff002403f849081670ff425280d906b6002485f835106e212cc05984ef0b2f1cf424444ef81be0182059c4a509de11241b5858902de03fc0bb80b30032375a2c4c50f1cf10dae1b588de899b2b2c1a18b5488d7471c91943fd81b2001c19c83fd06a23ed2233c0d900120ce431783af2065114e0b78add02e64a4a20ac0d9000e0ce409e43fd926240c481084d9207903c62d080d900120d4407843959f363dfc1298ee086b718fc1d7432199f6135c64c42e18a2e1534266853285b73b8c7f4842d1fc1001e0038f19275e037469d914902ce468a16ccb9d23922d5a104c5670b7608c2003c00709660822169c213045d0ade80684528413001c10484b920650a866fd92228413001c06b927703de07342558b511dd60e7c3ec902c8303060c0c08c0e840338e467184d119ed0616464818510fd001e00384af096a0802003c415000d03c685f8d111f6d001e0788d3b0e7617ac06c800709620ff424389670412143c0b3850b079e0814004841b0921082606c8209096234ec252927907fa0d4400490bf1cf2237c46988e711c614642c2926511450a2e00488bc81e3001c06c84a5096203c417082db1dd607340ee81ef03da17ac15c839f240e03fc911812386a2048c85f81e7848222f2091cb510fb225e2078c0070962129406c83510906121c93c80f10a1e059c28590dd0a2207d41e78009217e048c69481ef22a60aac16c846b0451048e004896709de0dc41508123117903c600384b1094a0364004835124f242fc73c8320800f001c69d873b056e4c0c06f8415241603641a882b907fa121c07884a901fe12b40f389b5072a4c4427d828b114e216c7f38fdf07ce3a7a145cd3b01be0ff424380f109521cec06c81a9057203fc23441e7882a482c22e40f18e760adc0f384bb12ce16441e98588800f03640788009000e0b6c2ef90752065001e14581ed00fe117c14581dd03da119c80a80d90012105424382d3003203641ad84ad136a0e541cc80070bda126411d83da8b2711a442d435ba5a203fa145c0f105b2177c83a820181b204f2078c41501e104f6004903281e308040ee81ed08ce006480a81ef01b206a42c980f11afe01fc09e8721240e488a078c0d9040207bc0ee81ed0b2603c42ec835b0c3a45aa11dc605051503c6243820105a603640f781dd03da164c256846706a203c411d869b0b1103c649884d509b203c41cd93110e6a395a1adc1a908d20d6a2c9c46700320d4407f84a90c9207d48b5435b90b6002446f88311036238c47388c910fe16140c2835a8403105410044ad86a206a47e58e790959080611980d9055504f642d83510352)) (q (ReplayFast.packedGroup 6 0x11e400e85eb07a6128a095c0a306d60cd4095857d04de09dc0e0831704520c64019412b86d6184c05182fb06620de431686270256150c2f385230912428c06d80cf074104ae095838a872b357425d412b866a03540d18165215204aa1bcc33106d6184c05182fb066a0de41c0833f03460e2c1a2847108ee428a1a2ccd7212e384c1a2436ba55612946f686e106d60bc6178878a86d7001c1b58331049e1c841c5c3b900c208ca1b5c6e1096612ac6f686150ec61d6c274865f203626a485a81f3204239442c282e918d23b346414331862e028a17dc317221504ae18b822905f604aa0f0c19924a1064e4de89c712e2264c4c1844f078a368a051c0a30c26064c004833126ea0cdc0f0433181460cc41b580c48663028c3098193066e00240d28647066a0e541c584d309f20cc21cac4f927210e2e5868df716250cc65958df7165d028e05192170326028c2fb800706621c8405d8db101810cc600486250dea0ecc9b0833109ae2e1c9b890e11c590cc62fb86170ec6197c9b08bb51c5a4a445d742c393aa135c4e840a38662028c2be82c3001248146ad80030b460dd6151823c8587028c0c9833b0afa0b0c00440a3871617dc0c98009066a06941b580a306ea12cc30a875d0d9e41a405d922d02be42a40b7839500fe22921cac4d300fe22fa1c9c847193d0e2e0c98009066a06941b580a306ea002419a81a50c8e37dc25985f70c2a1d6c38f875d0d9e41a405d922d094a057c854816f071631e444f905f18d50e2e269807f11710dd6323800714ca37dc55740a3800e0cc42fb86150eba064c00484b306d646940d283350d9e41a405180bb245a057c854816f00fd0dae0c984f900110cc60c98331066a00221adc37500be371a19ccdf715190cde9348118866315e438685e121fd0c9e2be827685d72a342278a9a849f3b2c07b41938012064c2be8e0702360a8c7c98e4b202208b20f0c2a31f2615f41998d5b058648142d081e08327002437081931352064c0038e51049e41cc71d8614849f1d8c32f824f12fa24ec4c18e090b0a0632127c75b20361d7439f86cf0c263e54175902126960c8c85a84d90b9225641278a18856302f48244193800e064c1588a99161e25fc04c84b311410ac60c984db1285064e25780070326129471e8b510eba1d8c3ad865f20360b34259873f0d9e454c6a2800705620b74198832713050cc68738959051a08d456289f4864f4d2454d859f11490b76532897d161a167c44f42b1a2a635141cf80070562136c97e88f1185a247448390e706722562158ccab089e16046d185b3077a0a342b39025158a0ac2166ce3d0eb6406c19382cd07160b744c191a712e90b7626a84b305b90c9e71e87630cbe134c3c384db13364a3c4d04193895e001c19384a5232e1d8c32f819306620e7c39080bb066e0fbc21585ac866f44cc0038cab066e136c211433794ca36a43614193894a465c3ad901b0ec6197c3ae873f0d9e0cdc0c983ef15e62a042d785c925fa23c41278958866f0cdc4be4193a32e1d6c80d87630cbe1d7439f86cf0326326c5858a1b152e439c85589588327160c89181930b5e2a3c50a8b030673093c724433794ca2c342cf84b3113d0cc68cb87630cbe13743ae873f22660ca626d8329185a02f44b443299956113c21183e9136e0f144c64327a2661294178c787064e0b34178913907150c9e26d84d3195626642c1899a862b1154626844f19150b765828a910132225a16cc2d91f960f145af42d7943e2fc464d9079193d0b465aa89f50dca456a167c6430d1d0b0e323868e856327d426d88ec83130e4407541238bea34da075d0430d39001e075926f000d02e67e381891f81001e09180b90ea6001a0dac17102d60582098c44f036902e60918007017218240378625056a0ac205cc06f0c4a048c00382b501720ac42f7818503fa4c442028130830b11c406f413189e206144dd813113810ac607b839b2621092619884db1c0107be6ba8d7c83bb129481940d789121a2c1c8852a817302e47ba80ea81a3125c28d40b9817203ac9968631206a02e40f780eb062a121c38240b9817203ac09180d7094a11bc3079267056a408481690b50be228240e687050726034431584530bda359472e40d781d6048c933824901ae073425782cf080a0774988897883bb37b430a875d0e5e282416140d7824603ac6f682490c2a1d8c274875d0e5e499c06b839303ba0b3c202931112f20ac416142cf9bda18543ae873f0e5e0a7416185190ae20b3c73b8b73235e1a7a167d2fd235e2e32161cc2d170e136c97389b6849337b430a875d0e7e499c81090b51cba4c442028e7713490776321863108b6487206fc0d901660c1a06cc17102f20f3a06bc0b9024603ac06b80d9039a499c167897881b3035c0ee81cd01d6036415a82dd0bde18543b1865f05a22efc5ae8bb705ae2eea06bc0eb0246499c06c80d70c26037c3c5894b025a0a54252832281bf184c6f686150ec61e2c4a5812d09d2197c14a9013064612bc3c382b1089e0b3206bc0eb072618ac091870501ae037c93382b501b24c4420280f7073617bc30a875d0ec61cfc274865f058609249ab8c8d05ae39dc68242c38c1e17bc2d090310e3612bc1618e1b1fb1092607b9311071e393412489a9095e11844da896c849303dc00d824926220e3c726908d080a) (q (ReplayFast.packedGroup 6 0xacc064406f89b6251c03792ab1282026669084b3049d012e3908b9e803f001c7ca400f803e028c816801f2042012c00f835320e61d743b1875b0cbe406c04c8e511352003c126812d09b21e143c181d3216d04b6126801f135241cc3ad901b0ec6197c1a987df0fc2074c85a400f9cb61cbc09684d903b2003c479412d8e5e2864639800f9ab2003c6c740998096007c7288099218e0bba04cc01f170213648c888f28097001c7ca801f8966007c04c84f30146012c4bc411b82ee38d200fc099023612bc00f411b823604b48c88a1f09b623fa096c09909e6012c09641238b16428208dc09909e6012c0a7401f862e0a8c11982a30236007a04cc4b301460a740d380a30572048c04c824d06660ae425284af11fa2d4430b875d0d9e001c32382cd03264d2483480bb0e420e7c3e3817e8327185c0c987650cc21d6c80d87630cbe1d7439f86cf000e0d4c16e8df70d92074c0be92ad0ef1064e30b875b0e3e1b643b1865f0eba1cbc26d928f1aaa32ac204892b131a17442e9869701ce064a04cc0a3232212945a880990c2e1d743ad872f0d9e1c7c14884af04b223f2148c82713c6167c479425989b6355465587ff11d623d42e885d301ce48bc0c9c635092502664f788ff013220ca091c0a3034e0ae40038353024609345328d9f0f2a12bc30a87c711fa1d8c3ad83a50cbe406c3cc81d31535048e05181a7057212bc00384a50326096405188fd14b2367c30b875d0e5e136c1488cab1aaa200448085d10ba648bc073812285730b5c8d486150eba1cbc36782df1aae0ba425782b885d32284587859f12fd0b7e46e89bf0b3e2d2216bc00723bd0ae61d288fc825b41cc3ae812d1bb2053a0d3c2a9057215ec1998e5f1b0e069c01990d483b3076422042d189560b4211bc603046d0b4625c932e847318b411c42b9a5560ae4154807d025a091c56242b98966001c025c471049e012a158c58b1a650a466ec84db122d048e31a812284c3245c0368a9a84b323a426d89d0840739b41cd41b7866a1a3a051c0a300a2496430685211b4a08448a98629266e4744142412b8c4a11c48f84087a40e11f2028c08707660ebc02840bd87620ee48f2830d0dce4c3a043c08700a204ac30981190c9202f40db848706b502f60439217000e014405e80870c26028c09584bb061a184c08c82df0dce11c4312861b0eb6406c3b1865f0eba1cfc3678d5d050a0ab439080bb058e2ad453a8a6b061e0ae20dbc57d06763d641d3920523b902f6043921700a2035490c813901c9021e257805104b202f41ad839f094a37b430b875d0ec61d6c39f84dd09d2197c38f8203036e021c13082b105e109866668c5b1a1e22a464f40879bda185c3b184e90eb61c7c0db8ded0c2e1d6c80d87630cbe014419d857d010e43ec8738585051a09bc11a86c1098a34cc5c240878c2e1d6c38f87630cbe021a0dbcded04c206dc8d5420380a202f41ad83b9061a1b9c3d140bd80a2096409584fd027e12946f686170eba1d8c39f84e90cbe0b4414882d71bda185c3ad871f0ec6197c274875d0e7e021c70485850b5a10e405e8b85251e131205ec0bd0a3a37cc2a683890982080a168cded0c2e1d6c80d87630cbe1d7439f847105d20b441878bcd017a0d02187c30f03ca4a3c5b9430f96c22dd42af89fe85d337b430b875b20361d7439f8bc317a207945e442d787260b5c158c0bd19d1021e62183f31a66134c0434291a35a09842698c45195a339c7608cea84c331b46518c9d185e3b0464b425980a2184c19b41b797322f0c5bb91cf1749064e54784db12150146095861304c2186c3b1865f032601441d981b7216a26a48189021064638242c282950b5a13fc6d58a18836f064c130861b0eba1cfc3b1865f216a0ac44d44051832604ac130861b0ec6197c27481b700a207cc4d490b505d22692028c6130c361d6c80d87630cbe122c0f989a9206242d48108323134a09641488e1d0b0e0a6471087e100a106de0c982610c361d8c32f81f3204226a494790b4832712bc130861b0ec613a42528193036e328c64f82f198e2326c0418c32836f064c05184a51bda04ac130861b0eba1cfc3ad901b0ec6197c27482e305e206dc5c291130b7239da0dbcbed0fca32546358c2d193a43a41e28e270b16163c22b844b0dfa154c5b181b7061d064e2528ded04c2186c3ae873f0ec6197c19490d309b6064c4de8b8f138d0ca62528ded04c2186c3ae873f0ec6197c27484dd09b61054194842b22b216b42c289b6882b26fc4b6898f1d8226e2130d2d9000e04ac87f92ab0bc209821f9cc9518f2473c63542b993a22a6415c8a9686830d0460f434583460e02095c34502560ecc1d7c54100bf179c02f8488868b04ac92c83af067e0fcc0958007076610541b58344875f04ac93483f30146184c27683ae882b12dc09543f3895e04aa1d7c31704663c24737428587720ec41d0412b82560a8c3098285075e0fcc90b43fd81b6489a1f9c2df00f63cec23b84ba875f0a1497f80a287170d3c37f4379834a0cd43994331a66e454a142c2850256453c14686130646028c1428317096608443c6428586f204ac146861306460684142834f01450a1605184a5066237b4323837902560e2c1bd863105e211c4142816f24710e2e1bd86310a890de6154812a86d7093c390412b814604ac198924e85f7) (ReplayFast.packedGroup 6 0xc5c02b8091005612b423e932900a23e240f882e304623a5412e8f9707f24334333838b00fa3b7413880290372108c05c40298a7600a41b78f6480af00ac106821100ae086402c805d00a20c6c18b84af076649a480a847f253e13bc055927e80b3086410e8211062e0144256910b0389015e0158057029a0c5c9cd83df042208342968353095e0ecc12281e100a23a547cb8fc1042a009c7d1809500b219a433784c30cb60eac14d838311ee3b72103c3170819078618d831706422eca0a6c31700560c6c10880910976014410a82f081230c5c256838b038a12b202bc02b00ae084410683b3029a0244028414d87661c84257821106360c5c0a682a909dd05361068317046602460f8847e80af0844106802b062e12b490c83d908fa015c02881f1042a405423f91e51ce20c14181800d0a16442c21d84ca80af0c5c256838b062e00ac108820d0636024402b82fd060608cc0f88e7108fd024615485a11a223f6202bc317005612b423e9025042248641ec86470636003402b82332222143c3988451138a16845098deb1dbd015e18b8f0c8057003c2578090804b44a4165400f8122003c02e8317004a36fc10891e508810096048800f062e009401582a3055208740a68057060d05360b78169022642a404f40a99f0e3dec7eb8fc523c23efa015c31700560d3c1e8402b862e02440078025069e0c5c0f08317001a05a4784805d041a405410c8ecb02da059c1e784d5062e409417783dd062e1694247402580ba4c1c10683931ec1003e0488317001e18341088e8105d20a8c117834503f5003e01284ed00560d3c18b82a3060e05bc0b480b30152003c19a80db040d003e18d909f01c20104007402b869e0c5c18380b302d213fa012c4f709da085415482a301224094015802500af15fc1b0402585520a8c1ef83170332169427c84fb1f6a3d9474a8f971efa3f547ec82830126019c0128447079100ae1a782a3211a0f7c18b83530a3600ac0598f6500ae053476e402b862e44647da8f651d2a3e5c7be8edd1e9e024c015451b9d960aa418b816d02d215cc2d283dd091f107c24744f789da0a8c18b84f7066a06640af8165203e468227fc31709f63d9474a8fd51e1a042445344f789da085418d84c4872717741c944ed869e13b2278d191156d13be2d084fb097e149a276c317001a0784276448f9f8e3f547998def091e2e5a276c5731cb913561028e0689973ed47d18e951f8e3f5476e8f331e1a09f42218da0898b01bc819436d85c63ed47cb8f0d230e3d3a048c34f01210c8e418901d1065046e00b801103f502462568647062e131400682a90122046c16ec4610a25024618b800d0552191c1bd86bf1eca132c0488037043a0db41914091862e3ed41a982e305ba08bc7c4905701223e5a265c3db0b4a3f1c2228fd885bb40947cb828300ce3a5410a8f7d004a024c1e4913b07b6042416e8f0c898b0684256c31b0975126627d85a107de12347eb4497842a09ca249c411089e132a248c3b300be14f20a0c1411e92050468e8ef8890b4b5c136447d8afa07ac72581c125f108f62d0823c86530af4194447b8c7e1d420e2c6470ea20712206c34f05dd0c8623c84d719120c8463784f909b22724206931109ca1dca23cc60d197649b2235c60d1b82084499b4467a63e017a22bc6090c4618b46a68da50c4e14841088d7323da0e3499544538c120ba41d381fb24ea3d1a225c60905d207ec6ff83fc888318348a2442f9d960e5a185c0fd02da0c2c38b44239d960f6220ec2a924490bbe15482ef082b3afc204c5a7241d0e6e1cd841c87e718b43188380875f036c39c8488874f18241c9c5eb22890e261d284f725cd0e1e1498c88868b0844306805d076a451411785eb1e8d0ade15b8cff085e31721a0c04103f50cde37c9248865311ec5f24323a49608bc9859232861f01d41fe42f183424942177c00d02d238d2174c2bb041a451216fc26f038208a216ec4870171076e0ed81e922be4b5a040c00701010ae632292c283a70e1c8ce40579eca3a5423480571db904d61518134829717643194135866a0cac1a2408181022e3426b82dd176a02061a982df049a0ae40e98081029604d20e9c35305be093483987630cbe04d415c875b2036135c3cc879b03a6299215cc2b91712135c09ac2dd17020ae416e8bb1175e41cc3b1865f0eba1cfc2f8925e810341cc3ad901b0ec6197c3ae873f0be2439c50486c91b1607440e9808102690b7e16e82df2726464426b89f485bf297c8c889fa85bb12bc16e82a30572064c7bc817925f50b7625782b90a5a15fc0c98647066a409c34792fb08360b5e0bc80028573064c19a86451b4e0ae486392c30836000c8ed929d0cea03e215cc19305720aa419a864505ba0b5c1be833f203a160438a81711a9d0b7655b919114090b5e0cc81928573064c6d38645095e0ae49618e2b00c203e215cc19305523de40b883788327001c074819300de073415c875d0e5e0b366928a648573405c52242919c924d2a12cc48903b3010434380e0834f1a2c93a419389b6064c074c0e900dd064e48b85f100de073483990230eba146439786cf14ca24ac29b8e31073e0e9405d896b0e4212bc795406f80de028c14e417f814601bc7624099842214aa037c007255601bc5c6806f126a13545c3809916fd01be003806e825b))))) (q (q (q (ReplayFast.packedGroup 6 0x46f408a8605230212e47c98b5b10c227ec5c0845d052a113c2548b9100b2039c0ff8f270442086c198419b816618f42bc84a9026e3ae487b81148167001c52f819b176602cc0cd8bb316de2e0475c831f1762117492d4229895200d2059c4b9022a4604059419b97562dbc5c083a5176a17c43e38bae8323358c26d8bad020e24ea08ac191095212d45c88bad15a22dbc1e28114816712a48de886115a22e4407380b304510166430819b00b108a614583511e6d07fe5c8886115a202ce0598bb5051635c45cf41918972218208ac0e7022a04361ed8fc680b32e4456880e7020201640bb8f29021a0a2c0ff893b02da030c78e837b03220ccc0b9908d1e3507fe02c8ad11722039c0bb8f290516043419a9312821b1904145405997222b440738101176a0164317864116b60a2c7118f29031e24ea02ccb9115a2039c08082c1096a2dbc0ff893b0b3e030c34a86d5032205f43309279090e3b2c08683d500b107fe5da8b9103fe2e7c2738fb31e620a2c19a818e83ff02cc6f28f2905160cd48a8419ba37a21845688b9101ce0cfc0ba86970db61b3c2cf893b02f23cc45da84e7173e11c48fa419190c22b445c880e71dda05dc0b78f0b1bca2ed42738b9e82f7162c875414d973621ac0738ada8253135c42f4055800e20da029c033023e027a023c04708e2072427a837e808f12c419381190492028c0f58129068a0cf40518327023215e486d833701f2001c2598229033637041cf870d094a38345a88449090e18543b184dd0f0e0fc41f481cd22222d4430a875d0d9e01542d482a90e2a011c0b7807f03fd011e2c08353008e014c0bd833f06be34e41914053839a05d40294047808e01fa02ac3051d6a0b2c0a6405380aa20042e48802808f05d4023805302123b1c7b78f571ed23d2c0c884430d310d16193870f02530cf42bc8128867b001c19381190c860cdc07c9366866f12cc19382290336190c01b914d0016144a036c99107da01b428f43278452190c0cd845b0a2508a625784b10c86141c2bc85cb054a458c003811902f20cf41144305a0e609763ae86cf0596053a0cdc19b0c8615e428785cb060a088411181171a52097462482a9000e0cf2190c5f90bfe334218ac5230a850c162878643256e1a92181c10700dd06460b7816924f2064217ec7c714c90bce2c28dc285e3179c29c848885df0fd495f42d1896e0b42174d2d3064d0a0e7fb8ee90852400a138d06500f5099631e8d2e84c342cc016842d066d02b60569070831b16140c690fa848b16847ec422f8c961a02114d21b0c6508762488118841b4574001408b8bf6161486f4071800e2992010c02101161ab43388070822b0f7c1ed81011e7e05a408a92811ed63c4c0848ea8825f004c09742079ffe10c48034201897a13ea0fdd23d0975078615783430e9107165188c54833b067472441b983d6028a0dac32d256906760e680a2830b185c83985f318ad058e2a88e8882b3176c2f4923f2469053613089da80ab301c6c88ebb08da015209ec2cb1f29041e06580df8c1a0366065852d0c26084406f91e30aca041c09e848901b603540b1801b1b7e0534125819b0912035406d80bb0b023934108800701b215546ef82ad03f648cc17982f5030a44340ac817b09be199430d875d1aee2aba0c2cddf0c86160438685b70b6a08b436b803309be2b143328a0481b318ac07c80d90005058e10891e323e218ac07c800507f603620a6c2111b7e4aba09ec0cb08e23d44089c4af242d041e24080cb01be08448f18e4d23860e7c35a8d99094a146466b40df8bce4b24244839f0a2a366206cc0330369032e0408008815312fc0408200812f0cac3a1409586a2000a03ecff107a901767808e87020a3c7a02bc42f07b100d602b84bb1d7200d409e8440806b01f401a91f3006612ec304805d0c4500d603e84bb0c12015c04a8113006a3b2c977409589760e9c048d1e9091101f6014805709760f6c75c807d0122121c0c2845d020d0246048833b2136476c18340919d72114c048407d8052015c25d83a707b63ae430480df00fa121c7658095012e4b5c1fb908e812f13ec22e89b5091a169405440958c120ba475c834101230aac114407d805212ec1ed8eb90129015e02b8eb90975015e04884bb0c12188c316862f0196084422e820d00fa015c243848308b212641ed85a104960fbc06c8e971f323f247e98fb71f86009c04b8067050610dc1e44057842212ec304862308ba0f6c228862f2136015c2388f1502da47d203ec45d07b601f2083c9b50931015e22e84fb00ae3a446bd848d0822124c18a40958352117427d8057012a12347498f0b02123d8a065c21d0432067204ac4fb035236b46da881d012a2a744538873135902561ff8e9281230844014809123e612ec304845d23d21c8424484fb0bd64a9c4da848d1fa9024625d80910c12188c317844b0195024622e80911d96415422c81f28123084422e80910e42116424c409188ba467c03ec45103e501763178f7302ce058a02ccd9d020e0f8c796405789f6117406888a71f9d00a60158057005212bc1ef831706a60b8c1d984791b56081c2d0824703c201447c48fd91f2e0fe489590cd0d8e199c02c82231f461d542008fd080b308c474a827104ca3b72014c31700ae00ac01486e1055200dc1184029805602449948051006e) (ReplayFast.packedGroup 6 0xe34969846f238205cc24391be80874b3472e402180420af415d92d308de12940218045076a00fc90184a908ba05946fe806f15ba0adc0a0903680430084093803f010d049e01092d307fa00840438045094a12a40b3806f070d021e01084a5002a11bc24480db11123972010c4a505760af400e83830bca0ad42f482ad08de0874110857b095606a409f84a70952021c17a812702da11dc0b385a32382078c20d838d072e02ec102802105163442010ceb11eaa3ba4801828300424022043c2210af60aec2538463057a05b40b585a305623ed47ec8fd507de18d40939097010e1162158c2bb057a16fc00e4221843a17941109029050f12ac0d4421d862e0aec15e801d056a12ac0cc80e10439088625291e50c5a1794969828706de08849358d6084431794316828706c60dbc1a984ab04424b4c09f84a705620bbc18381c104e636ec1b642ef85fe4662158c62d0bca0a1c1b7860f25a611bc0ad8de704e50a1e25582210c5a4b4c0d482870562056c07e816b24d6125c18342b1844208761cb821c850f0aec25581a90c5a4b4c2378286844318b415e82bb25a611bc1b9801d095608840d482879d0a08140b38397050d088617a860f08de08841cb816d094508861b984ab0352056c31692d304424902150cc890517186c3ae86cf058e2a4a143d1bf238109f61b0815883030a9432440f1830203c2135ca2b0b2a289a130c42f07a9097608f848884ab4b7c136422f84ba186a103c00714cd02361638a64805b1294117808d08be3fdc0169007040e10b41f38eb1044e128424e82251f563d14804821f1f0a012421c8f8f04aa19ea117c48b1fee117c803822f085a3ffc6158503093a4022013c3ef0b423ffc8038ff7086e09ac1c2870109860ea4117802716d909266ec86ed0e9a1952094c007065d0156433805510d621b406f84af0049015612487630cbe0154434813310ce21b4947885e80ab0154023812880ab04a4431886b10ce098402a882284c309243ae872f1b0e04cc8d7885e80ab464402a424990da41cc43541298252009206fc72709b21cfc309824920e61d8c3ad865f20362014882818d08e221a40f280b310ca037c4314249a0e61d8c3ad865f20360634065800909b220144318869220a19142bc81b6828f0c7c00384a9096a00d2099c88d026612c477d41118a420442099c055028e2ddc09980471df504ce7de889116e2224c8398519019637848c88763039a209419d857b054a04cc26785951115051e448824916e2224c83985190be216143ae87630f8e1cfc32f8147110509267de88910a5a224c839858521ce1d8c3ad901d051a197c80d833f031a221c7bc886f22c202f20aad0730b0a439c3b184d9203a199413e84db0cbe05542d6417b8af218f46e08d2f05de05ea117c3e104c102d605a82be843b05ac185421b86760c3a0ffc471054107ce2f9832083c7182c17d40b78c6202da05cc3df017106460c78f2882f715e431e8dc1076243da05ecb71159205ec18f84a90972078c3a8862d209618bc18d860908f606440f981eb1f2636ac7428499077202f403c41f389522dac5bb802516a627cc5ba885d272a0a543b68d6883c711ec78b417b9c5a2dec5bc90730eba1b3c0bd80a3039a1ed4165417b83222ddc0dc81e316f605ec83941e396ee0cd4323831716f64ca41f7926282f71d8c32f8b7b16a627cc14a915b02f616048788b728337135c01241919d72046402381f282ab027421c822e822b078c1258c488223181499b854081930c7c22b40b38af2087202cd2090e41009602c8025175602cc0644025804a016406580c9896a2eca059c19b004b001c52f8059096a2ecc0598025175604443ae856b0d9e0b1c15985d300b212d45d9800714be46440eb81110eba1cfc39787bf170214c41d1842701922eba088d0731769009602c804b096a2ecc0038a5f245649a45d681cd0be60092059c04b000e297c02c80b3175612dc0aa92dc816702ec02c804b096a2ecc5c092171b920642025c04b176612d402c404b976202cc5ad804b000e297c0888bab248a028a088c059094e012c0038a5f1aa6075c0e88b81022a4aac06a8861242e11c431280cf01b601641ef87bf0f822e442fa901920fe1d743b187650ece174c15682b30e5e197c33085c70a6207e482e83a308562eb420582870b5a16cc088858d04fd04560038a5f00b2129c5c885f50c2e41fc3ae85d30e5e1b3c16581cd242e028c39086f31755012e5c0805901764aac2698b9f009630fc1cf83b325aa2eb2059d2ab17620c5c5da85f1022a09240ff821b203a054419f80b3001909262538058843741cc3ad901b172207fc33290ef261107fe2c28bae822b016425b8861066a066408a41cf820a3a5208ac15f02de407c7b08d7e81670a343db405980b22ecc059811503372b44003819d14bd04560038a5f00b22ecc0598b6f022a43c40518581170207340cd8bb1207e32aa0cdc0b302324aaa08ac05901662dbc5d68115176215e40cd8b91039e0f147e3831d0975066e0598bad022a2ec402c8bb30be618543ae86cf00a207340038a5f05962e042bc813720961aa4255886109a6030c5cf92211275045602c8bb30be618543b1865f16de2e041588bb480b302cc5b780590ea20c7c31684570952073c5d68637172101660cd800714be02cc5d88b6f15a2)) (q (ReplayFast.packedGroup 6 0x841f3845f1f6100860998be118c2312c57f81e11515006e25480150956129c000846f094a121c00d8129001242fc063401b8c4a1764029801b073a486a00dc347047e189409f83bd09421274829837704be19cc050845f0d420d2c02d8434802b12a400a80dd02ae033c06d84ab094e0004237801b0042182c6f1802d00c2045c76b82bf037a071c13a857d12ce420c2528027136a0a8c0a1803980123222016c001002a054400d8021005a00241a88039217e383a01cc01501b6033c6f1860b01ba055c000846f1dae00be15f81bd25c100b60b8800c8043005406d84ab094e0184013801b004200540a884ab02de129c016802e804f12940108026805b00b400d8458805f16840dd8132805b121c00a401b894a12ac0008129002a055c25382a3004203740a880cf25a600bc242827304da117400d8629042e089492980b5090e1684016854b07dd00be2558001025200540ab82a302a24b4c0b8837d0c5a430a010c2a5002a15ec0ab92d32189005602280150c8a0a9c010401588de122401c838d094e1294255816f0122021c25384a5007212ac2378489002a01841c683b1008a0e7c254800102de04fc02e802f02a60a8c13690111c8500be22e820906a6058c03f80d11f063ab47a1802f032d021e237848900720e341d8838f094e01141cf84a9094a12ac000816f0546029c01b8086814f12ac0b7809184760a5a043c45d00ba0824043808108a2085c0ca80908133461467a4091a0023fec7568fa91e863e34034843d004604140d8408788ba0adc7568f43020a445a02ecb7116ee23f463081c5056e34fc5e24039894e011423784890952129425582a300720eec08c81eb08ba05bc17480a300c2054c15b911700a307bc02e4039808a0a8c237848900ea3d7401c8254808b000425392d3095200242558129094a05bc8ba8153006635fc88b404381e2064c13c4027894e1172010c16725e900062538001004e010c010860f08de011401f8188808b009c01f80870c1e00842548043004e01140ed84a5044a07346ae869b0a2a36f47728b7118064a0a022c0010956009c0e6804309520084307846f008a357482180eb031214547278399094a12240288205023e117c2128ee51862300c5b84051810e009c021846f0c1e00842558045208600040c48d5d1c9e03ac1cc92d309160144019821902c205c41844087800212ac01380430042183c237803f1aba06240039063091101467b28e951f8e3f340288fc0808b00dc08b403f9c32089407c4001804e07a4237802100021d64307802700860eec244907108de00840008759094a02ac06780448003009c2378f5d000200fc00c8087022e085c0009253007d021e10c8312807f1784307800502f24c5c18085688003000431280270042183c171848b077a0f4c829800502f205c425080652676097c1bb8117069a08fc17b843f014e4c341728daf04c605ac14082f90a923072013c4ab094e009a01dc24b26bd009e01d804309524b4c0108027094a11bc04386290eb212241dd803f244e1312043c46f004e122496981cb25a6010c043803306d2024431981171b5e0bdc00140918076010c01f802108de189c3ac83ba810f11bc021860f04ea379c34582c8808b039472e403b804e010c010860f08de00ec237809101f100ee06b8d5c804f010c010860f08de122c01d86290af635740228087038602642958e4f0722129422e80270172087c7724027804e0fbc2d090031fee108480340998422021e01d857b010e011498040878086008401d86291aba001c83180db010e018411640878086008401d86291aba183c2bd8045000e418c06d8267010e12946b2845d02a216849198227090e3b941f7802c810f1684245839b2466089c252848708ba3b9401383ef0505012634d81c30ab214aa022c60f004200ec3148d5d094a1a6c0a18045019a0122016cf71005a3ba2024c01d019e3972022c0db1cb900ee9698045002600ea022c0430042183c23780451aba012404381c30131021e0248087003a033c25284a90989021e0438021008a357402480cd8a520f5a043c0fd0c1e00841928310809300840228d5d01fa183c1cc9317009205e41884049808a008407e8d5d094a12a4024405181260332024d2d30c660704043935e808b03f49698061090e0b8c245828f068e097c0188049008a006c1c18e852296019411f80f3014e1a3420381ad035e0b940e082e6808b18942378051008a183c6b7405184be045c312860f05c6122c2a380510946414c00182f702e20b946d7823f035a0be413d820a80a31894022c41f05ad010e2be804303d6011407d82850a890116021804500a20a14194817125a600842be80431aba3e7425581eb00a20ee4030815921a90146010846f008641040f5805109520d6c0ee40458086129496981eb008a12a42438d83062e453432440459f3a00840218d5d0a4a15f4969846f03d601141dc8489007700ec74240458042010c6ae852325a615f41d084a501f612ac03084a91b060114043c27d030101162be81eb05bd010e2f081f7094e12ac0218061022d010e7c985e10afa010c00181eb21fe373c11e40438c4a15f47014021895212ac0108477094a010c05d82b5055a0a82010c2b5004212941b58e5c80873714010c4a500420aec15e92070086008415d82bd003a) (ReplayFast.packedGroup 6 0x1d8c32f80e1004a06345d140e1974e2ea402183350c8e06946fb8ba281bb0e9406b40d9889e008206bc4af0041033659380b9165902f65d280471741024e5178d9519bd022e65480b9195901ce07686ab0ef901ae049806a80b72f4c5e785851795008671684b1004100c60268024804303340038e2d00422dc430d875d0e5e01cc1668a8d14ca355c018861b0eba1cbc3ad901b0ec6197c39f84a516d6022c02d8b7680e703340108b710c361d6c80d87630cbe1d7439f872f1c5a38940eb8b7b01d201cc00a8b6b00b62ddc5ba808b9aae16148a3808b03a501ce0398021819a38b4010852d033a02f2010c04716ee001c3cb8a6501ae241c0108a8c81af001c532804716ee035c3238335034a0ce206bc0070372273c532804716ee29b414a90e71519033e01991f302c903366239283140e25ba017cd35005e3b2476840c7829e3924085409f82e2027a060c081205902e625484b502f618f40238579243d02de165893f0186219205ac4b1263632d2056c32d001502a61d88314811308440b78d7880c7186c3ae86cf00c6022405181cd0e8a148490c85c4814f17ac156880c8113186c3ae86cf0146073403182c5055a0ecc280847308ea4caa031c0070112493403184af0585018e2908089247a299c0518063076611e40e6861b014e0c5c2909229249a028c3068a6f09b6241465d83b71b7e02dc99540a794ca1d8c32f875d0c9e456c80982570142160411a8a9b085615ba050c29521ce2992048c9db13a24a3c4e7408fa026451c53f4089800e02242358a66811316a49944087a72a2da4547407393e6001c5bc8b7116f6365452b402180420552036c02104fd01ae010913a80d300842d540678042102a032c021053d018e2908e4d1cd1016e0318303030a1d6c80d875d0e7e001c02d8a8d14ca2a1c77b8e7709be101425286e316d6139c541405b80b6018c32181d500de27cc96182a50c4a106c1064063839a016e02d805d8eba186a02dc72f1a4a2dd202bc0010975014e7e081871f8d013689791b6809334bc3168da4808b075469385c8808724e426d8b7e808311747974039893645a2017cd3500d6094c7bb402b800e00aa016c6410e8619040b586be804f009c16a84af008e3b2c29082170929009e05d81cd05aa121c252804101c202ac76580e503d608bc2578057044a011c3c38ee50a0e04bc80a843b0ac61684688806d1dd1008601c875d0ca61cbc013802d00861f94017802106a600240348063095e1f6c97383a50f8a136c219860d0f12113c06c87fc808700b401780430d9100b63e4802f005a010e3af8740805b00bc0108353001200b43e2804500861b7496387fa808b00b43e287cb0f86453c0348067218207247cf402d80d2019c28e8576804300e43d9875d004200b43e58045000e431c3e1873f0c9e018c03386c90f2237d453240458eba01243f884d30fc500b63ae87cb0c8a15e40238025005a0ccc268868f0f7900b601780a30f22193c0318067021d00863d980450eba0134010802f01021fdc01781b900990086199802f01021cfc03480670aea1fec0108647005900860108d82809b1e443ae864f00ce018c12d81cd005e020405187c2808b1d7402280498e7e1b243e4402b800200aa022c75d0f861f2439f802f00ce1b0436e92c70f89010e017806900ce372c83940398c3600be3e684b1004d00b63fa84d70fcd009e01284d70f71008603291ff0496357a006c00709e2001c6ca80c080170aa40068645020200842e5800b08024662005c02f001a04040058dc1256a091c01382a906a6086420080330059003601792b5004e0aa411982311d02083c01087150aba155c3b58039001a05b40b481a102024c5c2b981fb068202a46bd4039822e04040ba816b0dee35fc19a8ecb090602b2017c2a9082a05ac15484090ded00b67d18edd1f2e34e414d86c522363df40168a3500e602244ec8a1301860e9478684871f8100b67be8073011204fc0bf4027855216a40808eb90e6e41d40da860726f6091c01383db00664a04016802f01ce3c947968f231d6e013401c83c7011d00e6128804d14220f04047402f972a2dac080803307b6091c017826b0072169c7e440398f2616a41e18fa31dba023c7cb402f806634e2016c3db15aa2b340198247005a18dc4f0402d9b360f1456440278e6e3ae49bd82a90c8a10042e5802187e605ac784401b8036005425282868037000400d8f65002a000425284ab0085007620b8488803712ac0944015802a4b4c00d815f033211bc00d8489002a0a4c25284a9000200e200dc48725a6129c255801508de0ebc030801b01ba033c254800100420d4415c801d08c218b42be82a3005a182c013896504d20afc0e1822c805b259c772849f25620f5a010c487094a4b4c25384ab002a11bc1d780610036037406784a90002008415c801d0c5a15f422e896705460df40ad8ee504aa127c9589070804f0004237860b005e259200ec4a7094a006c15c8487002a117496984ab08de0ebc03080dd019e12a4000801d0bd2176c37389671dca4ac402490711c85007600084870952129c29e8967094e129400d82b9090e005422e92d3095611bc1d7806101ba033c0008ee5093e4ac400e90710386390a010c487094a4b4c25384ab002a11bc1d7806101ba02ec25480010252002485f8fad1d1a))) (q (q (ReplayFast.packedGroup 6 0x9bc0e0827700da08ac10286250bc60d9c00e800280db0cd4151806d0c4e0df41ba85a3253a19d48ed406d80ca18a419a82a304de0704313835305f2045c14782e5035a01b41be85490cee449a036c62506ce486a032c627066a01941118225226d019608b81f50c4a09341a98367013e0d9410b817504c60be4042913f224e15240bc834d0b4616a420d8065087e0d22033c4af05463de40d28067066a033c0368ddf218e106c0b8804102f219ca036c1a5066a0a8c7bc8067019e15b411c8d5a80cf191c09a4053831a2efa01ec4d3008100c60038029862e38640144027806212cc0138037013100c604c803d039a001c9a74027807a02640e68007269e026403381df03e200c401e80070c2601b42528053004e11fa029c02104c2014a036c09900ce0ec401e8007039a03dc0634031807a12cc004806d08ba02640e6800706563f441488030807b019c0dc8009133a019c00380990012026c01e8a65106e186c3b1865f00f60bac36585b30b5a2b0414685810a42294c30d875b0e3e1b6455b910b1ef2085c19f8567236a0ef411b8aa680f7186c3b1865f00da001c87391471c0a0a3457a8030807b019c0ce8067013200240e68e3f0176486401e80c5061a4caa01ec335034a00f403d922c813701b456c806d000e299c0ce80668133028c033406d8012019c2bc80470839019e004808100ce01048e9806d00ce02640409073013601043ad871f094a134c633905f1135026e040934481330204844806780ce020499f406780ce01b423880d3254601c6238806f034e0962036c067133a01c2033c06d018201b40408fa100da02042f880990c8a15ec6d381b7008218643ad871f00ce2cc4460905f002a32ca04cc06d01020264010806d010204c41798c8f05e6135c679406d80e2026c0d28647066601b405d8165054601d48858f79067e1dbc26f851304e24c84230406d80e2026c839875d0d9e0694323833300da02045698bb91c6237dc0e68bbb028a038c0e080131c85026e0408bbe80e301b4040806f039a39242e0406d81a602045304067866a19142bd84d10d1e0102021c6090c45010602080d700ce424a020c0710952010c19a806d01360404074807101ae063c5bf80d3004202d45928ca701ce010422780ad19b1010604d80d700e203a4069832d015a010205acba901ae13ec04d8b7f01d2034c0108071089a02d405e84e5065a02b422e8fce817b03a403880d7195202e422e832d1fa102d65bf80e9004211345d4809b00e2034c1d280bd230202b405a92b3195902f65bf80e9004201c45d480d709f601b42728389017a460459440bd80860cd4036809b020201c40c790ce813701c425c80bc812726d4010406d80e20c6c03380eb17e601c418f860920ea30140368c0101d200842588bfd20b62ea2036c06700e201b40648bfe80db019c038806d08f62ff2036c0710a5a001c27e806c81170ec41dc91e480db12e404d4067800e019c03884b11525019e03384b900e1019e0498067011602f4036818b175201c415785fd068601a41769141039a07f42548ca9096a0442049c067012646240364067817a01b40c580671752075403491030a5a0b04038806d09fa026e3a8831f096a189c114408b80ce02f4045806d03162ea40ea809b00d22e940388eb9159d026e03680670492022e05e806d03162ea4038809b055e0d0c6a391410dd612a480d8b95162a022a04dc0bd012601b40c58067175201c40668b290b16026a036c0d70049019e4fc8043002a035c02189f901c201c4076806680d30abc1a186d080cf019c87a8067017a062c5d484e503564622033c0d701c22ea405e835300e2334c65387ef01e22c940f382af01ce1a5c25a867d08261b6c36f86630cb200840e881d709d61b3c26e87770dde41a431c835906ae02fc03691cb021201a403383bf07d503c607080d7008627e403880ed863e12d40a3811704360182075c4a900e1038606b80bd0a5a024c5d4807101c2279c51682af0686450407540e1817a14b4049807101722ea4021833b0afa03b41578343002a12d40c7802108ba03848a090f481c3010c00a807101c2329c76780e71b0a3cbc310902881db024c06240eb8952288205ec89700e2135c25888b68127035c03880bd01263ae46704093817a024c03880b921e6038666c8a2d022a334a05ec0e900423b3c2d483df08ba01c418f8fd08127024c07080bc81d312d403840e1852a09340388353063e0aac7d140d7896201c2049ceb900e32ea407085a9017a01c45d3861b0eba1cbc5bf91af02260082038c0e901ae2e9c049807081d30384059804281af03ac66f8ba701c2010c083861b0eba1cbc0748c7919ca4b9c06b40eb83722e9a070cba701d606e407080ed000e2aaa076cba7175217c4070861b0ec6197c3ae873f01da001c556925f152103b603880e181d609345d3861b0eba1cfc367872f0eb62ea42f880e10fe633ac6708e250a32355c0eb839f18f641dc1d18427025a103a070cba301c22e9c5d48b5921ce0a645d080eb174e2ea487385f10c361d6c80d87630cbe451c87d8439049a1d7439f8e2503a2497c6c587dd0e9503ae5d48ba5174e2e8c8738ba513f20a545ac80e181c22e845d3804301020c5c1c580e9a42a0092072d24300550386070852d017b02f490b40e1974e2ea4839875b2036) (ReplayFast.packedGroup 6 0x48eb403b80022e6a015c00116c900a60008a68804f000468d401f8002329200dc00117a5004e0008b8a801f0004501400d80022f3a005c00115b50026000894480072f2c000c00f00de00340048001008e001c005800f0006004c2598008802701c44bc400d895e00260018009001e40b2004c001001200341788d8c801b006c30d875d0d9e073430983b30a72003416282ad002600fc1ca40138036073430d875d0d9e00341628001063a003c00591111dba0024561810105660b2c2bc813705c6077c3549015265603d40cf8f330026059c7b24013829206cc092400d801e007a004c61b0eba1b3c0e6800f000e02ec09e4001800200240078003053a003c0378027039a186c3ae86cf094a12bc2598063004200340098d2b016e0b2c16280c30ba624dc09189468027003c0038012804f003c955400b801e000c03781eb205a12bc007806f03d6000c4bc800b001e01bc0f481eb000e12cc127836b03fe0eea005c00f00de07ac005401da376010200ac4710081003e0038003005600a418684710c4a186c3ad901b0eba1cfc00784a514c22efc5dc81e5176e005401d801c802b0054013861b0eba1b3c05d80db058e0ab40fc403b802a009c10880310bd237c41cb85c4806305c4044402b80520c3400a80070c2606e405180b3039a077c94680590002186c3b1865f0042001c5338a65007a113c047809080530054309802b023200a2015c041005200c405181f103be405400a802709a2134c012802b007618345c28b871c422e3201ec001000e299c53789d101422a6a01dc03f0bd900ae05181cd03720054013861b0eba1b3c00080070116029c2528a6714ca00ac5374031814606e400381bf00bd00ae013861b0ec6197c274802100c62e1404180a4802b12bc00a80031f3a4cfa00ac015000612bc99f40298082000c2698b82802b001c00080090c361d8c32f875d0d9e129c03180a303e2077c0e683b30c2602cc257847f004a02ec16584d714ce299499a8a7520f22742005c003205900060188001003600a40158317000e000c0058da7002900c6000801b0052186c3ad901b0ec6197c001804b1772014c5dd4001805200ac30d875b20361d8c32f8001000e184c05180b3039a077c01284d1008200c402c830d251900c60038a6714ca0634535402ba55600a600d800709661294014401b804e12bc01380070c26003c05183b3039a077c0f884a716a218549a7875d0ec61d6c23f80b30d9e197c80d80bb059600945338a65010e2ada000c1b90002019c007c00f004900060008027000606e49b7400185460c640008030802b235446080df119d004e52c84db1205003e0019318801b184c02a40038036000c238803c80070034296800700da01bc00a80cb0026019c001800f096e0b44345802a8027186c3ae872f001a01b4037833b003600ec009807501b638ac3748165004205f48d78057051a4ae202bc61b0ece171c3b1865f06ba1a9c610403b8036015c24480bb0076186c3ae86cf0e5e001c00d8d55235e174c046405780da01bc30d875d0e5e006c296839f1aae358c298851500ae12cc25b80d507760e5c26b8e6919f1015e1cf800d0c26020402b83ad0c361d74397801b0a6214546b18d5709ae335c0958cf88103006c036806f09a64a8c020406d8036073430d875d0e5e14dc1d2803b804212bc0cd402b8546000c01581a30076025a00dcb8d0c361d7439f801b170e1614704919d09be101437184c10081017639080408037006c006806d0676005402e857b020e02045f88be317d641cc3ad901b010a1c345f384e522262fb2042c62517da010427391128103000c15c405d801a01b400a801b0a5a2fbc65180810006019c02e833f05460392036cb8900de073430d875d0e5e3494006801b184e2fb200dcb8d06a641cc3ae872f0a5a184c006801b00da2e1c69281cd00de2e240838b7d0d3e403c012406d970e41cc3ae872f001a34940e6806f06762e242bd82cf020e01047108b8480bb31b435c8c86801b00344ff8007001a186c3ae8dd914c9003602e8085001a281202ec05d0102186c3ae872f1a4a0734279806d062e002c042800d00de369c06f8828810b01b402e82a901020c5c30d875d0e5e34940e6910b00dd01b60368a0100da27fc036861b0ec6197c04285ad0b0a281204cc37f0081021602e806d0c361d7439f872f06a628144ff8d251b1639f4873406d8c361d746ec806d010a001c532858514d5021630d875d1bb2081a036c61b0eba3764103805d000e186c3b1865f0b5e16b404e875d1bb21cfc397835314ca1324166405d80da003402e9191010901ee6f2804080db27c402e809b010a281402e8e2503a2186c3b1865f0eba1cfc500878f13fe439c70491471b160a6421c874a80bb001c02e807b09ae01b202ec09b00ba1cbc0838099013e03744fa409980ba00346ec8098813f355c51b409b801a484a04cc007020e026454d8ac101ba358a04cca59095e17c401083a505f90216003861b14ce1d8c32f84af0042273452a855f14b101ee01280070c361d74397806f039a01b406e853680db064c03781cd0c361d74367872f0a5a14cc3a385d3058a2a5c3068683029d019617184cd17190076149872080070cd4313862500820a8c00181a306fa0e040b881790836057c09086728007019431483350546)) (q (ReplayFast.packedGroup 6 0x254020404d801e02540138cb90083162c122400f809a0284010802700520f6c0078041008a3f4402a804f00a2034202ac021008a0134050802107b6002a022c02708bd0106010848708be024a007c0210142003c026804102d60f6c0228053090e024a029cfd1014200841ed816d016601442d2805306aa01d490840539af6090431a8e9680a3028401083db005202042ee8489073e47a404e8066808b009c010845e80833d94799846900824b3c0818f0c80633cb40188f5e80830284026802107b63f447e3803f8042026c7998f651f82040c2438f0c8063040c783400f804200fc026800f0916022c086400f804e008400780a1006100ae012845d00563f42018c02500ca333a007c031004e0094007818b0202014401f80550102176402c8b231986145c0228f331eca3bcc9618040801f003c01480a11169003e0138021007e122c045800f013d0146010803f009a001c5298053000e01440508aa680a3122c04580e700a1014e0148836807f01345e34031806200ee0508052806300c4014803e806300c401d4065811a0192018c04d0061019622e8fd08063039c24580310042022c028c3db1e5901360108069004e021c22e804d1fa2017c0468065161e0abc02883430142027c8a08c6c809b001c22e804d1fa101a6013802480bb17f415780bb0142017479980e70206014c0348343039a03bc176409f8052008422e80d11fa101d604d8fc680cf3ee48f48e8e805f00bc0338fb4801b003403a8b1280cb00ac012404389c2009200ec01d1fe5003600680648003010c0004097801a0b6204ac0b90001012602480008113003404a408784ca0002041cd2f0001020683a800080eb00342664071801a24c2037c00d16bd01b6006885a80cf003486b40618c3e000202dc61d00010166303800080af181400040558c7a0002029c00d16ad01460068bee809700341a84047801a0aaa020c00d035100fe0068880807b188c000403b801a2bc2018c00d183d00b666184e3196500ae04680ae805312e4000402789620002010c4b50001007e18f8000801f0004132810c801b0004196800d001d006e00b811b05a5003e0008d510bba12d425c800f23e61222007c0011aa21774244800100420c6c00f832d2302003c25a80d3097212c4765812f05a6076499580ab0006028c8358179003500860008021003e35442ed85dd23020cb418d800f096a034c25c864106f618c4244853d025e0764169402180020cb48c084b5096202841ed8021055211940494021800235442ee9181065a0c6c25a825d1bb9007e000832d0059003e000832d001d004e0098ea301363aa200ecffb012e3ab200dc0a70de2023c0564013811e02447f7400f8002003c32086230bba122406d8335029606641bd838102e21a440b0400f80020cb4006c001096212d418d8737097247a49bd845d0142467c005c09d1f8d002600086051a5e4cdc9394003800212d405c845c800300240008059095e011c006801301b2134c00a84b300aa000400180851eb212bc19d857d0a1a1424288801d00f6119c0b78679250e121c03080508007001c01580090006021c001800b0002005403d8041015218c40b6909080170004005921901760734041802905961b4c32f80bd001e004c0068057052a03642d8400b80060054005805b0081002e99580008007134c0094001817a01640058003067e00040fa806e8003000c05b8001001e0754005801b0026134c00a801f007a00c200fc067001e07b419f801309a601d404282ad01121d64020400380160024003864300560004050801b0076004c01485fb00da02d4269800f002a075429a86ef0e321d043ba835906ae18ec0be84df0a26026422484050866094435b8002801700040058013001a01b401f400b8016000400f802700da036401087090e5e355c001403f81b20202018c00b0002028402581f305c100ae033802a8017028401d800b0062012c05e808a80170024033800b067607b41a8803f0966016201fc067014204a402981908063006c00580010062073402c8013000612bc0368e65001a036470f4031802602f40008009001602dc09f805909a6021404f803f0e9e003406c80570b59002e05b83bd0002028400781d5003600ec05e808b00960164259800b017e004c26980dd010a01c4156875900620102038c1d500e102fe2f38e688017019c01580a10016014c33e40bd895e016205bc0070051027e00a853480cf027c03380248147005405140b589a602146ef40a381460102059c0910a5e3c1a04ec09d1d29010620c8040815b3d4c80284c72001028e055841915b9028625280250952027e26b801280cf028404f84b100ce028c15480ac80cf05cc0338008815b12bc32382dc814f3abc2b08e82814b3db47b580911d11028e0d280a18962002204fc06702e23de204ec0911fa1026600a809880430fa4010409b87c2008204bc3e3004102461f28020811f0f9c010408d88aa0082045c3c5004101061e68040810f04e402040858c4a0102033c06706f1020e05c80b28103387c0014075808e00040ea80dd00e31cac00140098026136c004406f807e136c009406d874a0082031d2a1091100fe01f8db280bf1134010405b8276010202cc19b002500060008bbc80af000402d405380020532025c001178900fe00092e4807b) (q (ReplayFast.packedGroup 5 0x4004816d00063fac271816700f5000e000806902da0024003804b001600647f584e10005002e0508b9c800300840004009803601a2001c0850132080c20c4001808a00a403484fd0142000410080150026028400c800100d213f41008085001600a40bb804b00060294243800900da14147f4400b800e01f2004c015091247a403f4001805201a427e804b001612042418039002a0024036807f0142012c03484fd003200a400585e30bce17ac240848300720054239800900660004872906b001a4a9c04b805f133d002600480331dc60b6c7f58f691e6e3c3c0218072801700a4034800f0022002c0368017014a000c0c1848700e201fc0b7815d252e156a00bc029002747a4031400b8a8e00a4034804b003a005c01980130002002a00ec01f0149004600c80a1000e0dc4044807c801f00640508007001e30441ec80892561003e0148069009602840088489003a029400f809700da003c75281091e21003e281800f02123a9a00fcfe90a063faa00ec02923d1004624380630021006e26b800c8003087c000401980c2000200bc2270001004e11280008023100c001400f9cc60244789400b9f163b8c7c083cb1f4d00267f08fe9011e3a82002c01f0001000e009801c8003009c050802900420004001852d000a001c01a4001800a189c0004003804a0084004809500063b4c7e8400980420014003800b001200d470b80430059002600280070011002e0028007040200260428034800b00840148005010e025400480070102016408e80ff00360a946ee4005814200a400480ff0022008c317818f00f2002407f8019002e008c31780b102ea001401c805b0bda002c95d818f0a42168c007862d1d0a09cc10a856700420f52007c019002200240028039008e01dc121867f005d002e00480ff0032005c011805b02ea0014058816924f2002c10985a522de003a011c00901fe006400b816902ea49e4005803d00ae084c2d283dd001f3e2468a806f1f6e3a347828faf1eb611141448023021201aa005c0a10012008408e40098042003c04a802708ba003c01880830c5a148429e803b09161ad40078031005600ec24580090432002a018c029001e00ac0f58095008200dc015c00f00920084015904b0a8a00a4109924a805700a4010800f009200ec245862d007a176c2a0919f004e025422e8fd100560344243804b00a600fc0184041808e377201dc03b001e0254013804100ae020c29080490c5a14f40508021090e4cdc04f8f331e1a08640e740418042013c0508b95009a01042688007001e00a401080a1012a2c7c55288b100ba0782027c00f012a009c0154041801e) (ReplayFast.packedGroup 0 0x2804b00d2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32470 : (runProg 6 (evenMask 217) (s32470,get4 s32470 0) p32470).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z516 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4005 := (m.poolC true [11, 37] [2] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4217 := (m.poolC true [21, 42] [2] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4609 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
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
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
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
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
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
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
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
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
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
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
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
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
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
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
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
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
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
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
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
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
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
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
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
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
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
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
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
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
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
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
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
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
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
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h29 h30 h46 h52 h64 h79 h84 h93 h102 h106 h108 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u20 := (R u84 Z970 84)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s32470 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4735,(R (R Z7835 u52 52) u116 116),(R u1 Z4 1)⟩,⟨Z935,(R (R Z5232 u29 29) u93 93),Z935,Z935⟩,⟨(R u108 Z1862 108),Z5627,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u57 Z3033 57),(R Z6496 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4837 u127 127),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u7 Z1141 7),(R Z5352 u102 102),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z5732 u102 102),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨Z3386,Z6776,Z3386,Z3386⟩⟩,⟨⟨Z546,Z4937,Z546,Z546⟩,⟨Z1384,(R Z5453 u127 127),Z1384,Z1384⟩,⟨(R u46 Z2458 46),(R Z5851 u127 127),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3644,Z7077,Z3644,Z3644⟩⟩,⟨⟨Z770,(R Z5010 u102 102),Z770,Z770⟩,⟨Z1658,(R (R (R Z5535 u29 29) u93 93) u102 102),Z1658,Z1658⟩,⟨Z2825,Z6208,Z2825,Z2825⟩,⟨Z4071,(R (R Z7537 u52 52) u116 116),Z4071,Z4071⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4769,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1007 84),Z5277,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1925,(R Z5647 u117 117),Z1925,Z1925⟩,⟨(R u108 Z3116 108),Z6580,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4856 u102 102),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1207 u20 20),Z5384,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u108 Z2224 108),(R Z5750 u102 102),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3449,(R (R Z6854 u52 52) u116 116),Z3449,Z3449⟩⟩,⟨⟨Z586,Z4957,Z586,Z586⟩,⟨(R u84 Z1431 84),Z5479,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u121 Z2535 121),Z5964,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3742,(R (R Z7200 u52 52) u116 116),Z3742,Z3742⟩⟩,⟨⟨(R u79 Z794 79),(R Z5035 u127 127),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1715,(R (R Z5560 u29 29) u93 93),Z1715,Z1715⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),Z6276,(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩,⟨(R (R Z4315 u29 29) u93 93),(R Z7690 u28 28),(R (R Z4315 u29 29) u93 93),(R (R Z4315 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4794,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1049 u29 29),Z5314,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u7 Z1993 7),Z5682,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3303 126),Z6680,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z446,Z4883,Z446,Z446⟩,⟨Z1288,(R Z5411 u127 127),Z1288,Z1288⟩,⟨(R u46 Z2297 46),Z5804,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3534,Z6927,Z3534,Z3534⟩⟩,⟨⟨Z653,(R (R (R Z4975 u29 29) u93 93) u117 117),Z653,Z653⟩,⟨Z1558,(R Z5498 u127 127),Z1558,Z1558⟩,⟨(R (R Z2610 u116 116) u122 122),Z6032,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3805,Z7278,Z3805,Z3805⟩⟩,⟨⟨(R u65 Z849 65),(R Z5052 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1770,(R (R (R Z5577 u29 29) u93 93) u117 117),Z1770,Z1770⟩,⟨(R Z2925 u116 116),Z6348,(R Z2925 u116 116),(R Z2925 u116 116)⟩,⟨(R (R Z4395 u29 29) u93 93),(R (R (R Z7746 u28 28) u52 52) u116 116),(R (R Z4395 u29 29) u93 93),(R (R Z4395 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),(R (R Z4819 u29 29) u93 93),(R (R Z189 u67 67) u72 72),(R (R Z189 u67 67) u72 72)⟩,⟨Z1107,(R (R Z5334 u29 29) u93 93),Z1107,Z1107⟩,⟨(R (R (R Z2079 u72 72) u102 102) u103 103),(R Z5707 u127 127),(R (R (R Z2079 u72 72) u102 102) u103 103),(R (R (R Z2079 u72 72) u102 102) u103 103)⟩,⟨Z3337,Z6745,Z3337,Z3337⟩⟩,⟨⟨Z487,(R (R Z4900 u117 117) u127 127),Z487,Z487⟩,⟨(R Z1340 u122 122),(R Z5432 u102 102),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2402,Z5825,Z2402,Z2402⟩,⟨Z3579,Z7001,Z3579,Z3579⟩⟩,⟨⟨(R Z702 u110 110),Z4993,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1634,(R (R (R Z5517 u29 29) u93 93) u117 117),Z1634,Z1634⟩,⟨Z2659,Z6116,Z2659,Z2659⟩,⟨Z3861,(R Z7448 u28 28),Z3861,Z3861⟩⟩,⟨⟨Z895,Z5210,Z895,Z895⟩,⟨Z1819,Z5596,Z1819,Z1819⟩,⟨(R u121 Z2958 121),Z6424,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R Z4527 u102 102),(R (R Z7774 u52 52) u116 116),(R Z4527 u102 102),(R Z4527 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4739,(R (R Z7852 u52 52) u116 116),(R u1 Z13 1)⟩,⟨(R Z942 u20 20),Z5239,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1877,Z5632,Z1877,Z1877⟩,⟨(R u121 Z3048 121),Z6524,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),Z4843,(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R u7 Z1148 7),Z5360,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z5736 u102 102),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3417,(R (R Z6791 u52 52) u116 116),Z3417,Z3417⟩⟩,⟨⟨Z557,(R Z4941 u102 102),Z557,Z557⟩,⟨Z1389,(R Z5458 u102 102),Z1389,Z1389⟩,⟨(R u108 Z2486 108),(R (R Z5859 u117 117) u127 127),(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3653,(R Z7132 u28 28),Z3653,Z3653⟩⟩,⟨⟨Z776,Z5023,Z776,Z776⟩,⟨(R u1 Z1672 1),(R (R (R Z5539 u29 29) u93 93) u102 102),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2829,(R (R Z6228 u52 52) u116 116),Z2829,Z2829⟩,⟨(R Z4107 u117 117),(R (R (R Z7595 u28 28) u52 52) u116 116),(R Z4107 u117 117),(R Z4107 u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4777,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1017 84),Z5283,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1931,(R Z5655 u102 102),Z1931,Z1931⟩,⟨(R u126 Z3197 126),Z6600,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4869,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1226 84),Z5390,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u108 (R u106 Z2271 106) 108),Z5790,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨Z3472,(R (R Z6867 u52 52) u116 116),Z3472,Z3472⟩⟩,⟨⟨(R u108 Z591 108),Z4961,(R u108 Z591 108),(R u108 Z591 108)⟩,⟨(R u84 Z1435 84),Z5483,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u121 Z2548 121),Z5980,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3756,(R Z7248 u28 28),Z3756,Z3756⟩⟩,⟨⟨(R Z810 u72 72),Z5039,(R Z810 u72 72),(R Z810 u72 72)⟩,⟨(R Z1734 u42 42),(R (R (R Z5565 u29 29) u93 93) u127 127),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2878,Z6296,Z2878,Z2878⟩,⟨Z4345,(R (R Z7725 u52 52) u116 116),Z4345,Z4345⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4800,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R Z1074 u69 69) u93 93) u117 117),Z5319,(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨Z2030,(R Z5686 u127 127),Z2030,Z2030⟩,⟨(R Z3315 u127 127),(R (R Z6712 u52 52) u116 116),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R Z462 u42 42),Z4887,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5419 u29 29) u93 93),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2336,(R Z5811 u117 117),Z2336,Z2336⟩,⟨Z3548,(R Z6949 u28 28),Z3548,Z3548⟩⟩,⟨⟨Z663,Z4979,Z663,Z663⟩,⟨(R (R Z1577 u15 15) u29 29),(R Z5503 u117 117),(R (R Z1577 u15 15) u29 29),(R (R Z1577 u15 15) u29 29)⟩,⟨Z2631,Z6048,Z2631,Z2631⟩,⟨Z3824,Z7302,Z3824,Z3824⟩⟩,⟨⟨(R u65 Z856 65),(R Z5056 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1787,(R (R (R Z5581 u29 29) u93 93) u117 117),Z1787,Z1787⟩,⟨(R Z2929 u116 116),(R Z6364 u28 28),(R Z2929 u116 116),(R Z2929 u116 116)⟩,⟨(R (R (R Z4407 u29 29) u93 93) u117 117),(R Z7753 u28 28),(R (R (R Z4407 u29 29) u93 93) u117 117),(R (R (R Z4407 u29 29) u93 93) u117 117)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4823 u29 29) u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1119,(R (R Z5338 u29 29) u93 93),Z1119,Z1119⟩,⟨(R u57 Z2095 57),(R Z5720 u102 102),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3352,(R Z6754 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z509,Z4921,Z509,Z509⟩,⟨Z1358,Z5437,Z1358,Z1358⟩,⟨Z2415,(R Z5831 u127 127),Z2415,Z2415⟩,⟨Z3613,(R (R Z7036 u52 52) u116 116),Z3613,Z3613⟩⟩,⟨⟨(R u79 (R u71 Z736 71) 79),Z4997,(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨Z1641,(R (R (R Z5521 u29 29) u93 93) u102 102),Z1641,Z1641⟩,⟨(R Z2663 u116 116),Z6136,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3866,(R (R Z7459 u52 52) u116 116),Z3866,Z3866⟩⟩,⟨⟨(R u84 Z902 84),Z5216,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z5602 u102 102),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u121 Z2962 121),(R (R Z6444 u52 52) u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨Z4599,(R (R Z7789 u52 52) u116 116),Z4599,Z4599⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4744,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z952 84),Z5253,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1893,(R Z5637 u127 127),Z1893,Z1893⟩,⟨(R Z3069 u127 127),(R Z6544 u28 28),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u7 Z338 7),Z4847,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1191,(R Z5365 u102 102),Z1191,Z1191⟩,⟨(R Z2210 u44 44),(R Z5740 u102 102),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3427,(R Z6843 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4946,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1393,(R Z5462 u102 102),Z1393,Z1393⟩,⟨(R u108 Z2499 108),Z5866,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3663,Z7153,Z3663,Z3663⟩⟩,⟨⟨(R Z782 u15 15),Z5027,(R Z782 u15 15),(R Z782 u15 15)⟩,⟨(R u65 Z1694 65),(R (R Z5552 u29 29) u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2833,Z6244,Z2833,Z2833⟩,⟨(R (R Z4199 u29 29) u93 93),(R Z7633 u28 28),(R (R Z4199 u29 29) u93 93),(R (R Z4199 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4782,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5290,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u46 Z1942 46),(R Z5661 u102 102),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u126 Z3208 126),Z6636,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4873,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1244 57),Z5397,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u108 (R u106 Z2280 106) 108),(R Z5795 u127 127),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨Z3501,(R (R Z6883 u52 52) u116 116),Z3501,Z3501⟩⟩,⟨⟨(R Z621 u15 15),(R (R Z4966 u29 29) u93 93),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u126 Z1539 126),Z5488,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z5996,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3778,(R Z7254 u28 28),Z3778,Z3778⟩⟩,⟨⟨(R u1 Z819 1),(R Z5043 u117 117),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u106 Z1746 106),(R (R Z5569 u29 29) u93 93),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z6312 u28 28),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,⟨Z4359,(R Z7736 u28 28),Z4359,Z4359⟩⟩⟩,⟨⟨⟨Z152,Z4807,Z152,Z152⟩,⟨Z1079,Z5324,Z1079,Z1079⟩,⟨Z2043,(R Z5698 u117 117),Z2043,Z2043⟩,⟨Z3320,Z6731,Z3320,Z3320⟩⟩,⟨⟨(R u106 Z476 106),Z4891,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1320,(R (R Z5424 u29 29) u93 93),Z1320,Z1320⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z5816 u127 127),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3566,(R Z6982 u28 28),Z3566,Z3566⟩⟩,⟨⟨Z679,Z4984,Z679,Z679⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),(R Z5508 u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨(R Z2637 u52 52),(R Z6064 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3829,(R (R Z7375 u52 52) u116 116),Z3829,Z3829⟩⟩,⟨⟨Z873,(R Z5197 u102 102),Z873,Z873⟩,⟨Z1794,(R (R (R Z5585 u29 29) u93 93) u127 127),Z1794,Z1794⟩,⟨(R u57 Z2945 57),Z6380,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z4449,(R (R (R Z7761 u28 28) u52 52) u116 116),Z4449,Z4449⟩⟩⟩,⟨⟨⟨Z269,(R Z4827 u102 102),Z269,Z269⟩,⟨Z1125,Z5343,Z1125,Z1125⟩,⟨(R u121 (R u106 Z2115 106) 121),(R (R Z5724 u102 102) u127 127),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3372,Z6759,Z3372,Z3372⟩⟩,⟨⟨(R Z518 u15 15),Z4925,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R Z1365 u28 28),(R Z5442 u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2426 u15 15),(R Z5837 u127 127),(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨Z3617,Z7046,Z3617,Z3617⟩⟩,⟨⟨(R u79 (R u71 Z745 71) 79),(R Z5001 u127 127),(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨Z1649,(R (R Z5526 u29 29) u93 93),Z1649,Z1649⟩,⟨(R (R Z2740 u54 54) u61 61),Z6176,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3881,(R (R Z7488 u52 52) u116 116),Z3881,Z3881⟩⟩,⟨⟨(R u84 Z906 84),(R (R Z5222 u29 29) u93 93),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R Z1844 u44 44) u52 52),(R (R Z5607 u102 102) u127 127),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u57 Z3019 57),Z6460,(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨Z4627,(R (R Z7806 u52 52) u116 116),Z4627,Z4627⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4748,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z999 84),(R Z5261 u102 102),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117),(R Z5642 u127 127),(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117),(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R Z6564 u28 28) u52 52) u116 116),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4852 u102 102),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1202,(R Z5370 u102 102),Z1202,Z1202⟩,⟨(R u108 Z2217 108),(R Z5745 u102 102),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3441,Z6848,Z3441,Z3441⟩⟩,⟨⟨(R u108 Z579 108),(R (R Z4952 u29 29) u93 93),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨Z1426,Z5475,Z1426,Z1426⟩,⟨(R u57 Z2512 57),(R (R Z5871 u117 117) u127 127),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3674,(R (R Z7170 u52 52) u116 116),Z3674,Z3674⟩⟩,⟨⟨(R u79 Z787 79),Z5031,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u65 Z1701 65),(R (R Z5556 u29 29) u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2838,Z6260,Z2838,Z2838⟩,⟨(R Z4269 u102 102),(R Z7651 u28 28),(R Z4269 u102 102),(R Z4269 u102 102)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4787,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1027,(R Z5306 u127 127),Z1027,Z1027⟩,⟨(R u7 Z1986 7),Z5675,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6656,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z436,(R Z4879 u117 117),Z436,Z436⟩,⟨(R u121 Z1271 121),Z5403,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 (R u106 Z2284 106) 108),Z5799,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨Z3519,Z6909,Z3519,Z3519⟩⟩,⟨⟨(R u79 Z629 79),(R (R Z4971 u29 29) u93 93),(R u79 Z629 79),(R u79 Z629 79)⟩,⟨(R u126 Z1545 126),(R Z5493 u127 127),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2596,Z6012,Z2596,Z2596⟩,⟨Z3784,Z7266,Z3784,Z3784⟩⟩,⟨⟨(R u65 Z840 65),Z5048,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u106 Z1758 106),(R (R (R Z5573 u29 29) u93 93) u117 117),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2913,Z6328,Z2913,Z2913⟩,⟨(R (R (R Z4379 u29 29) u93 93) u102 102),(R Z7741 u28 28),(R (R (R Z4379 u29 29) u93 93) u102 102),(R (R (R Z4379 u29 29) u93 93) u102 102)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4812 u127 127),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R (R Z5329 u29 29) u93 93) u102 102),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2052,(R Z5702 u117 117),Z2052,Z2052⟩,⟨Z3325,(R Z6738 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z483,Z4895,Z483,Z483⟩,⟨(R Z1336 u122 122),(R (R Z5428 u29 29) u93 93),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z5820,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3572,(R Z6995 u28 28),Z3572,Z3572⟩⟩,⟨⟨Z684,Z4988,Z684,Z684⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5513 u29 29) u93 93),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2655,Z6100,Z2655,Z2655⟩,⟨Z3854,(R (R Z7442 u52 52) u116 116),Z3854,Z3854⟩⟩,⟨⟨(R Z887 u20 20),Z5206,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1815 u67 67),Z5592,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R u121 Z2954 121),Z6404,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R Z4467 u127 127),(R (R (R Z7768 u28 28) u52 52) u116 116),(R Z4467 u127 127),(R Z4467 u127 127)⟩⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z4833,(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R u7 Z1132 7),Z5347,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2123 121),(R (R Z5728 u102 102) u117 117),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3378,Z6767,Z3378,Z3378⟩⟩,⟨⟨(R u79 Z526 79),Z4932,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1373,Z5449,Z1373,Z1373⟩,⟨(R u79 Z2440 79),(R Z5843 u117 117),(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3632,Z7063,Z3632,Z3632⟩⟩,⟨⟨(R u79 (R u71 Z751 71) 79),(R Z5006 u102 102),(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨Z1654,(R (R Z5530 u29 29) u93 93),Z1654,Z1654⟩,⟨(R u126 Z2809 126),Z6192,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨(R Z4005 u102 102),(R (R Z7520 u52 52) u116 116),(R Z4005 u102 102),(R Z4005 u102 102)⟩⟩,⟨⟨Z910,(R (R Z5227 u29 29) u93 93),Z910,Z910⟩,⟨Z1851,(R Z5621 u117 117),Z1851,Z1851⟩,⟨(R u57 Z3029 57),Z6476,(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨Z4683,Z7818,Z4683,Z4683⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4736,(R (R Z7842 u52 52) u116 116),(R u1 Z5 1)⟩,⟨(R Z938 u20 20),(R (R Z5233 u29 29) u93 93),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1867 u116 116),(R Z5628 u117 117),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u57 Z3034 57),Z6500,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4838 u102 102),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1143 7),Z5355,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z5733 u102 102),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z3388,(R (R Z6777 u52 52) u116 116),Z3388,Z3388⟩⟩,⟨⟨Z547,(R (R Z4938 u29 29) u93 93),Z547,Z547⟩,⟨Z1385,(R Z5455 u102 102),Z1385,Z1385⟩,⟨Z2463,(R Z5852 u127 127),Z2463,Z2463⟩,⟨Z3645,(R (R Z7080 u52 52) u116 116),Z3645,Z3645⟩⟩,⟨⟨Z771,(R (R Z5011 u102 102) u127 127),Z771,Z771⟩,⟨Z1659,(R (R (R Z5536 u29 29) u93 93) u102 102),Z1659,Z1659⟩,⟨Z2826,Z6212,Z2826,Z2826⟩,⟨(R Z4077 u102 102),(R (R Z7559 u52 52) u116 116),(R Z4077 u102 102),(R Z4077 u102 102)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4770 u29 29) u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1008 84),Z5279,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u46 Z1926 46),(R Z5648 u117 117),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R (R Z3119 u116 116) u122 122),Z6584,(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4857 u102 102),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1219 84),Z5385,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2241,(R (R Z5751 u102 102) u127 127),Z2241,Z2241⟩,⟨Z3469,(R (R Z6861 u52 52) u116 116),Z3469,Z3469⟩⟩,⟨⟨(R u108 Z587 108),Z4958,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1432,(R Z5480 u127 127),Z1432,Z1432⟩,⟨(R u121 Z2541 121),Z5968,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3750,(R Z7228 u28 28),Z3750,Z3750⟩⟩,⟨⟨Z796,Z5036,Z796,Z796⟩,⟨Z1718,(R (R (R Z5562 u29 29) u93 93) u117 117),Z1718,Z1718⟩,⟨(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),Z6284,(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127)⟩,⟨Z4319,(R (R (R Z7695 u28 28) u52 52) u116 116),Z4319,Z4319⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4796,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R Z1070 u69 69) u87 87) u93 93),Z5315,(R (R (R Z1070 u69 69) u87 87) u93 93),(R (R (R Z1070 u69 69) u87 87) u93 93)⟩,⟨(R u7 Z1995 7),(R Z5683 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3304 126),Z6688,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z452,Z4884,Z452,Z452⟩,⟨Z1296,(R (R Z5414 u117 117) u127 127),Z1296,Z1296⟩,⟨(R u46 Z2299 46),(R Z5806 u127 127),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3545,Z6937,Z3545,Z3545⟩⟩,⟨⟨Z654,(R (R Z4976 u29 29) u93 93),Z654,Z654⟩,⟨Z1560,(R Z5499 u117 117),Z1560,Z1560⟩,⟨(R Z2611 u122 122),Z6036,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3806,(R (R Z7285 u52 52) u116 116),Z3806,Z3806⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5053 u117 117) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1771,(R (R Z5578 u29 29) u93 93),Z1771,Z1771⟩,⟨(R Z2926 u116 116),Z6352,(R Z2926 u116 116),(R Z2926 u116 116)⟩,⟨(R (R Z4399 u29 29) u93 93),(R Z7747 u28 28),(R (R Z4399 u29 29) u93 93),(R (R Z4399 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4820 u29 29) u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1108,(R (R Z5335 u29 29) u93 93),Z1108,Z1108⟩,⟨(R (R (R Z2080 u72 72) u102 102) u103 103),(R Z5717 u102 102),(R (R (R Z2080 u72 72) u102 102) u103 103),(R (R (R Z2080 u72 72) u102 102) u103 103)⟩,⟨Z3339,(R (R Z6746 u52 52) u116 116),Z3339,Z3339⟩⟩,⟨⟨Z493,Z4901,Z493,Z493⟩,⟨Z1341,Z5434,Z1341,Z1341⟩,⟨Z2404,(R Z5827 u127 127),Z2404,Z2404⟩,⟨Z3609,(R (R Z7007 u52 52) u116 116),Z3609,Z3609⟩⟩,⟨⟨(R Z703 u110 110),Z4994,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1635,(R (R Z5518 u29 29) u93 93),Z1635,Z1635⟩,⟨(R Z2660 u116 116),Z6120,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3862,(R Z7450 u28 28),Z3862,Z3862⟩⟩,⟨⟨Z897,(R Z5211 u102 102),Z897,Z897⟩,⟨Z1822,(R Z5599 u102 102),Z1822,Z1822⟩,⟨(R u121 Z2959 121),Z6428,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R Z4531 u102 102),Z7777,(R Z4531 u102 102),(R Z4531 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4740 u102 102),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z943,Z5244,Z943,Z943⟩,⟨Z1879,Z5633,Z1879,Z1879⟩,⟨(R u121 Z3058 121),(R (R Z6528 u52 52) u116 116),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4844,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1149 7),Z5361,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2189,(R (R Z5737 u102 102) u127 127),Z2189,Z2189⟩,⟨Z3422,Z6818,Z3422,Z3422⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4943,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1390,(R Z5459 u102 102),Z1390,Z1390⟩,⟨(R u108 Z2487 108),(R Z5861 u127 127),(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3656,(R Z7134 u28 28),Z3656,Z3656⟩⟩,⟨⟨Z777,Z5024,Z777,Z777⟩,⟨Z1680,(R (R (R Z5540 u29 29) u93 93) u102 102),Z1680,Z1680⟩,⟨Z2830,Z6232,Z2830,Z2830⟩,⟨Z4109,(R (R Z7603 u52 52) u116 116),Z4109,Z4109⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4778,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5284 u127 127),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u46 Z1935 46),(R Z5656 u102 102),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u126 Z3199 126),Z6620,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4870,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1232 u72 72) u87 87),Z5391,(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,⟨(R u108 (R u106 Z2272 106) 108),(R Z5792 u117 117),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨Z3489,(R (R Z6872 u52 52) u116 116),Z3489,Z3489⟩⟩,⟨⟨Z593,(R Z4962 u117 117),Z593,Z593⟩,⟨(R u84 Z1437 84),(R Z5484 u117 117),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R Z2556 u117 117),Z5984,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3763,(R Z7249 u28 28),Z3763,Z3763⟩⟩,⟨⟨Z811,Z5040,Z811,Z811⟩,⟨(R Z1736 u42 42),(R (R Z5566 u29 29) u93 93),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2888,Z6300,Z2888,Z2888⟩,⟨Z4347,(R (R Z7732 u52 52) u116 116),Z4347,Z4347⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4801,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),Z5320,(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117)⟩,⟨Z2036,Z5691,Z2036,Z2036⟩,⟨Z3317,Z6713,Z3317,Z3317⟩⟩,⟨⟨(R Z465 u42 42),(R Z4888 u127 127),(R Z465 u42 42),(R Z465 u42 42)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z5420 u29 29) u93 93) u102 102),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2342 u110 110),(R Z5812 u117 117),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3550,(R (R Z6957 u52 52) u116 116),Z3550,Z3550⟩⟩,⟨⟨(R u46 Z665 46),(R Z4980 u102 102),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R Z1578 u15 15),(R Z5504 u117 117),(R Z1578 u15 15),(R Z1578 u15 15)⟩,⟨Z2632,Z6052,Z2632,Z2632⟩,⟨Z3826,(R (R Z7305 u52 52) u116 116),Z3826,Z3826⟩⟩,⟨⟨Z859,Z5193,Z859,Z859⟩,⟨Z1788,(R (R (R Z5582 u29 29) u93 93) u117 117),Z1788,Z1788⟩,⟨(R Z2930 u116 116),Z6368,(R Z2930 u116 116),(R Z2930 u116 116)⟩,⟨(R (R Z4411 u29 29) u93 93),(R Z7754 u28 28),(R (R Z4411 u29 29) u93 93),(R (R Z4411 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨Z247,(R (R Z4824 u29 29) u93 93),Z247,Z247⟩,⟨Z1121,(R (R (R Z5339 u29 29) u93 93) u127 127),Z1121,Z1121⟩,⟨(R u57 Z2097 57),(R (R Z5721 u102 102) u117 117),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3353,Z6755,Z3353,Z3353⟩⟩,⟨⟨(R Z514 u15 15),Z4922,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1360,Z5438,Z1360,Z1360⟩,⟨Z2418,(R Z5832 u117 117),Z2418,Z2418⟩,⟨Z3614,Z7042,Z3614,Z3614⟩⟩,⟨⟨(R u79 (R u71 Z739 71) 79),(R Z4998 u117 117),(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨Z1642,(R (R Z5523 u29 29) u93 93),Z1642,Z1642⟩,⟨(R Z2664 u116 116),Z6160,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3868,(R (R Z7472 u52 52) u116 116),Z3868,Z3868⟩⟩,⟨⟨(R u84 Z903 84),Z5217,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1840 u44 44),(R Z5603 u102 102),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u121 Z2963 121),Z6448,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨Z4609,(R (R Z7794 u52 52) u116 116),Z4609,Z4609⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4745,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z969 u67 67) u87 87),Z5256,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z1895,Z5638,Z1895,Z1895⟩,⟨Z3071,(R Z6548 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z339 7),(R Z4848 u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1196,(R Z5366 u102 102),Z1196,Z1196⟩,⟨(R Z2212 u44 44),(R (R Z5742 u102 102) u127 127),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3428,(R Z6845 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z574,Z4947,Z574,Z574⟩,⟨Z1421,(R (R Z5463 u102 102) u127 127),Z1421,Z1421⟩,⟨(R Z2504 u110 110),(R Z5867 u127 127),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3665,(R (R Z7156 u52 52) u116 116),Z3665,Z3665⟩⟩,⟨⟨(R Z783 u15 15),(R Z5028 u127 127),(R Z783 u15 15),(R Z783 u15 15)⟩,⟨(R u65 Z1695 65),(R (R Z5553 u29 29) u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2834,Z6248,Z2834,Z2834⟩,⟨Z4217,(R (R Z7641 u52 52) u116 116),Z4217,Z4217⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4783 u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5299 u117 117),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R Z1947 u54 54),(R (R Z5662 u102 102) u127 127),(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),Z6644,(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4874,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1245 57),Z5398,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u108 (R u106 Z2281 106) 108),Z5796,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨Z3503,Z6892,Z3503,Z3503⟩⟩,⟨⟨(R (R Z623 u15 15) u29 29),(R (R Z4967 u29 29) u93 93),(R (R Z623 u15 15) u29 29),(R (R Z623 u15 15) u29 29)⟩,⟨(R u126 Z1541 126),Z5489,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6000,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3780,(R (R (R Z7255 u28 28) u52 52) u116 116),Z3780,Z3780⟩⟩,⟨⟨(R u1 Z823 1),Z5044,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u106 Z1752 106),(R (R Z5570 u29 29) u93 93),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6316,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨(R (R Z4371 u29 29) u93 93),(R Z7738 u28 28),(R (R Z4371 u29 29) u93 93),(R (R Z4371 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨Z159,Z4808,Z159,Z159⟩,⟨Z1082,(R Z5326 u127 127),Z1082,Z1082⟩,⟨Z2044,Z5699,Z2044,Z2044⟩,⟨Z3321,Z6732,Z3321,Z3321⟩⟩,⟨⟨Z478,Z4892,Z478,Z478⟩,⟨Z1322,(R (R Z5425 u29 29) u93 93),Z1322,Z1322⟩,⟨(R u62 (R u46 Z2356 46) 62),Z5817,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3568,(R (R Z6990 u52 52) u116 116),Z3568,Z3568⟩⟩,⟨⟨Z680,Z4985,Z680,Z680⟩,⟨Z1606,(R (R Z5509 u29 29) u93 93),Z1606,Z1606⟩,⟨(R Z2638 u52 52),Z6068,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3830,(R (R Z7390 u52 52) u116 116),Z3830,Z3830⟩⟩,⟨⟨Z881,Z5199,Z881,Z881⟩,⟨Z1805,(R (R (R Z5586 u29 29) u93 93) u127 127),Z1805,Z1805⟩,⟨(R u57 Z2946 57),Z6392,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4453 u117 117),(R Z7762 u28 28),(R Z4453 u117 117),(R Z4453 u117 117)⟩⟩⟩,⟨⟨⟨Z270,Z4829,Z270,Z270⟩,⟨Z1126,Z5344,Z1126,Z1126⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5725 u102 102),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3373,Z6761,Z3373,Z3373⟩⟩,⟨⟨(R Z519 u15 15),(R Z4926 u102 102),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1368,(R Z5443 u102 102),Z1368,Z1368⟩,⟨(R Z2427 u15 15),(R Z5839 u117 117),(R Z2427 u15 15),(R Z2427 u15 15)⟩,⟨Z3619,Z7048,Z3619,Z3619⟩⟩,⟨⟨(R u79 (R u71 Z746 71) 79),(R Z5003 u102 102),(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨Z1651,(R (R Z5527 u29 29) u93 93),Z1651,Z1651⟩,⟨(R (R Z2741 u54 54) u61 61),Z6180,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3882,(R Z7502 u28 28),Z3882,Z3882⟩⟩,⟨⟨Z907,(R (R Z5223 u29 29) u93 93),Z907,Z907⟩,⟨Z1845,Z5617,Z1845,Z1845⟩,⟨(R u57 Z3020 57),Z6464,(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨Z4637,(R (R Z7810 u52 52) u116 116),Z4637,Z4637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4749,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z1001 84),(R Z5263 u102 102),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117),(R Z5643 u117 117),(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117),(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z6568 u28 28),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4853 u102 102),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1203 u20 20),(R (R Z5372 u102 102) u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u108 Z2219 108),(R (R Z5746 u102 102) u127 127),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3443,Z6849,Z3443,Z3443⟩⟩,⟨⟨Z580,Z4953,Z580,Z580⟩,⟨Z1427,Z5476,Z1427,Z1427⟩,⟨(R u57 Z2515 57),(R Z5872 u127 127),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3689,(R Z7178 u28 28),Z3689,Z3689⟩⟩,⟨⟨(R u79 Z788 79),(R Z5032 u117 117),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u65 Z1703 65),(R (R Z5557 u29 29) u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2839,Z6264,Z2839,Z2839⟩,⟨(R Z4271 u102 102),Z7652,(R Z4271 u102 102),(R Z4271 u102 102)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4788 u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1044 u29 29),(R (R Z5309 u117 117) u127 127),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u7 Z1987 7),(R Z5676 u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6664,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z440,Z4880,Z440,Z440⟩,⟨(R u121 Z1276 121),Z5405,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2293 108),Z5800,(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨Z3521,Z6911,Z3521,Z3521⟩⟩,⟨⟨Z632,(R (R Z4972 u29 29) u93 93),Z632,Z632⟩,⟨(R u126 Z1546 126),Z5494,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2605,Z6020,Z2605,Z2605⟩,⟨Z3787,Z7267,Z3787,Z3787⟩⟩,⟨⟨(R u65 Z843 65),Z5049,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1761 u102 102),(R (R Z5574 u29 29) u93 93),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2914,Z6332,Z2914,Z2914⟩,⟨(R (R Z4389 u29 29) u93 93),(R Z7742 u28 28),(R (R Z4389 u29 29) u93 93),(R (R Z4389 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4813 u29 29) u93 93),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5331 u29 29) u93 93),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2073,(R (R Z5704 u117 117) u127 127),Z2073,Z2073⟩,⟨Z3326,Z6741,Z3326,Z3326⟩⟩,⟨⟨(R u106 Z484 106),(R Z4897 u127 127),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R Z1337 u122 122),(R (R Z5429 u29 29) u93 93),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z5821,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3574,(R Z6996 u28 28),Z3574,Z3574⟩⟩,⟨⟨Z689,Z4989,Z689,Z689⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5514 u29 29) u93 93),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2656,Z6104,Z2656,Z2656⟩,⟨Z3858,(R Z7444 u28 28),Z3858,Z3858⟩⟩,⟨⟨(R u84 Z891 84),(R Z5207 u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R Z1816 u67 67) u103 103),Z5593,(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,⟨(R u121 Z2955 121),Z6408,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z4499 u117 117),Z7769,(R Z4499 u117 117),(R Z4499 u117 117)⟩⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R Z4834 u117 117),(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R u7 Z1135 7),(R Z5348 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2125 121),(R Z5729 u102 102),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3382,(R Z6769 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z535,(R Z4933 u117 117),Z535,Z535⟩,⟨Z1375,(R Z5450 u117 117),Z1375,Z1375⟩,⟨(R (R Z2448 u103 103) u127 127),Z5845,(R (R Z2448 u103 103) u127 127),(R (R Z2448 u103 103) u127 127)⟩,⟨Z3633,(R (R Z7066 u52 52) u116 116),Z3633,Z3633⟩⟩,⟨⟨(R u79 Z754 79),(R Z5007 u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1655,(R (R (R Z5531 u29 29) u93 93) u127 127),Z1655,Z1655⟩,⟨(R u126 Z2813 126),(R Z6196 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z4039,(R Z7528 u28 28),Z4039,Z4039⟩⟩,⟨⟨Z915,(R (R Z5228 u29 29) u93 93),Z915,Z915⟩,⟨(R u108 Z1853 108),Z5622,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u57 Z3030 57),Z6484,(R u57 Z3030 57),(R u57 Z3030 57)⟩,⟨(R Z4691 u127 127),(R (R Z7825 u52 52) u116 116),(R Z4691 u127 127),(R Z4691 u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4737 u29 29) u93 93),(R (R Z7846 u52 52) u116 116),(R u1 Z6 1)⟩,⟨(R Z940 u20 20),(R (R (R Z5234 u29 29) u93 93) u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1871,Z5629,Z1871,Z1871⟩,⟨(R u121 Z3046 121),Z6508,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z309 7),Z4841,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1145 7),Z5357,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u106 Z2171 106),(R (R Z5734 u102 102) u117 117),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3412,(R Z6783 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z548,Z4939,Z548,Z548⟩,⟨Z1387,(R Z5456 u102 102),Z1387,Z1387⟩,⟨(R u46 Z2469 46),(R Z5857 u117 117),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3647,(R Z7128 u28 28),Z3647,Z3647⟩⟩,⟨⟨Z774,Z5021,Z774,Z774⟩,⟨(R u1 Z1663 1),(R (R (R Z5537 u29 29) u93 93) u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2827,Z6216,Z2827,Z2827⟩,⟨(R Z4079 u102 102),(R (R Z7566 u52 52) u116 116),(R Z4079 u102 102),(R Z4079 u102 102)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4772,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1010 84),Z5280,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1928,(R (R Z5649 u117 117) u127 127),Z1928,Z1928⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6592,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4858 u102 102) u127 127),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u84 Z1221 84),Z5387,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u108 (R u106 Z2269 106) 108),(R (R Z5752 u102 102) u127 127),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨Z3470,Z6864,Z3470,Z3470⟩⟩,⟨⟨(R u108 Z588 108),Z4959,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1433,Z5481,Z1433,Z1433⟩,⟨(R u121 Z2542 121),Z5972,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3752,(R Z7238 u28 28),Z3752,Z3752⟩⟩,⟨⟨Z800,Z5037,Z800,Z800⟩,⟨Z1724,(R (R Z5563 u29 29) u93 93),Z1724,Z1724⟩,⟨(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R Z6288 u52 52) u116 116),(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R (R Z2876 u87 87) u103 103) u127 127)⟩,⟨Z4335,(R Z7696 u28 28),Z4335,Z4335⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4798 u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R Z5316 u102 102),(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨(R u7 Z1996 7),Z5684,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3305 126),(R (R Z6704 u52 52) u116 116),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z454,(R Z4885 u117 117),Z454,Z454⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5415,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u46 Z2304 46),Z5808,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3546,Z6941,Z3546,Z3546⟩⟩,⟨⟨(R u46 Z656 46),(R (R Z4977 u29 29) u93 93),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1571,Z5500,Z1571,Z1571⟩,⟨(R (R Z2612 u116 116) u122 122),Z6040,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,⟨Z3809,(R (R Z7292 u52 52) u116 116),Z3809,Z3809⟩⟩,⟨⟨(R u65 Z853 65),Z5054,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1773,(R (R Z5579 u29 29) u93 93),Z1773,Z1773⟩,⟨(R Z2927 u116 116),Z6356,(R Z2927 u116 116),(R Z2927 u116 116)⟩,⟨(R (R Z4403 u29 29) u93 93),(R Z7751 u28 28),(R (R Z4403 u29 29) u93 93),(R (R Z4403 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4821 u29 29) u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1114,(R (R (R Z5336 u29 29) u93 93) u117 117),Z1114,Z1114⟩,⟨(R (R Z2081 u72 72) u103 103),(R Z5718 u102 102),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z3341,Z6748,Z3341,Z3341⟩⟩,⟨⟨Z497,(R Z4902 u127 127),Z497,Z497⟩,⟨Z1353,Z5435,Z1353,Z1353⟩,⟨Z2407,(R Z5828 u117 117),Z2407,Z2407⟩,⟨Z3610,Z7017,Z3610,Z3610⟩⟩,⟨⟨(R Z704 u110 110),Z4995,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1637,(R (R Z5519 u29 29) u93 93),Z1637,Z1637⟩,⟨(R Z2661 u116 116),Z6124,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3863,(R (R (R Z7451 u28 28) u52 52) u116 116),Z3863,Z3863⟩⟩,⟨⟨Z899,Z5213,Z899,Z899⟩,⟨Z1825,(R Z5600 u102 102),Z1825,Z1825⟩,⟨(R u121 Z2960 121),Z6432,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R (R Z4539 u102 102) u117 117),(R (R Z7780 u52 52) u116 116),(R (R Z4539 u102 102) u117 117),(R (R Z4539 u102 102) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4742,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z945 84),(R Z5247 u102 102),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1885,(R Z5634 u117 117),Z1885,Z1885⟩,⟨(R u121 Z3059 121),Z6532,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4845 u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1182,(R Z5362 u127 127),Z1182,Z1182⟩,⟨Z2204,(R Z5738 u102 102),Z2204,Z2204⟩,⟨Z3424,(R Z6839 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4944,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1391,(R (R Z5460 u102 102) u117 117),Z1391,Z1391⟩,⟨(R u108 Z2497 108),(R Z5864 u117 117),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3658,(R (R (R Z7135 u28 28) u52 52) u116 116),Z3658,Z3658⟩⟩,⟨⟨(R Z779 u15 15),(R Z5025 u117 117),(R Z779 u15 15),(R Z779 u15 15)⟩,⟨(R u65 Z1689 65),(R (R (R (R Z5541 u29 29) u93 93) u102 102) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2831,Z6236,Z2831,Z2831⟩,⟨Z4111,(R (R Z7625 u52 52) u116 116),Z4111,Z4111⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4779,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5285,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1937,(R (R Z5659 u102 102) u117 117),Z1937,Z1937⟩,⟨(R u126 Z3201 126),Z6628,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4871,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1235,Z5394,Z1235,Z1235⟩,⟨(R u108 Z2273 108),Z5793,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3498,(R (R Z6876 u52 52) u116 116),Z3498,Z3498⟩⟩,⟨⟨Z599,Z4963,Z599,Z599⟩,⟨(R u84 Z1438 84),Z5485,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2560,Z5988,Z2560,Z2560⟩,⟨Z3775,(R Z7250 u28 28),Z3775,Z3775⟩⟩,⟨⟨(R u1 Z814 1),(R Z5041 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u106 Z1740 106),(R (R Z5567 u29 29) u93 93),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6304,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨(R Z4353 u117 117),(R Z7733 u28 28),(R Z4353 u117 117),(R Z4353 u117 117)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4802 u102 102),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1076,Z5321,Z1076,Z1076⟩,⟨Z2041,(R Z5692 u127 127),Z2041,Z2041⟩,⟨Z3318,Z6715,Z3318,Z3318⟩⟩,⟨⟨Z472,Z4889,Z472,Z472⟩,⟨Z1317,(R (R Z5422 u29 29) u93 93),Z1317,Z1317⟩,⟨(R Z2344 u110 110),(R (R Z5813 u117 117) u127 127),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3563,(R Z6972 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R u46 Z667 46),Z4982,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R (R Z1579 u15 15) u29 29),(R (R Z5505 u117 117) u127 127),(R (R Z1579 u15 15) u29 29),(R (R Z1579 u15 15) u29 29)⟩,⟨(R Z2634 u52 52),Z6056,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3827,(R (R Z7351 u52 52) u116 116),Z3827,Z3827⟩⟩,⟨⟨Z864,(R (R Z5194 u29 29) u93 93),Z864,Z864⟩,⟨Z1789,(R (R (R (R Z5583 u29 29) u93 93) u117 117) u127 127),Z1789,Z1789⟩,⟨(R u57 Z2939 57),Z6372,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R (R Z4415 u29 29) u93 93),(R (R (R Z7757 u28 28) u52 52) u116 116),(R (R Z4415 u29 29) u93 93),(R (R Z4415 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨Z267,(R (R (R Z4825 u29 29) u93 93) u127 127),Z267,Z267⟩,⟨Z1123,Z5340,Z1123,Z1123⟩,⟨(R u57 Z2099 57),(R Z5722 u102 102),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3355,Z6757,Z3355,Z3355⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4923 u29 29) u93 93),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R Z1363 u28 28),(R Z5439 u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2423 u15 15),(R (R Z5834 u117 117) u127 127),(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3615,(R Z7043 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R u79 (R u71 Z740 71) 79),Z4999,(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨Z1643,(R (R Z5524 u29 29) u93 93),Z1643,Z1643⟩,⟨Z2665,Z6168,Z2665,Z2665⟩,⟨Z3875,(R (R Z7481 u52 52) u116 116),Z3875,Z3875⟩⟩,⟨⟨(R u84 Z904 84),(R Z5218 u117 117),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R Z1842 u44 44) u52 52),(R (R Z5604 u102 102) u117 117),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R (R u121 Z2964 121) u122 122),Z6452,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,⟨Z4611,Z7798,Z4611,Z4611⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4746,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z997 84),(R Z5259 u102 102),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1897,(R Z5639 u117 117),Z1897,Z1897⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R Z6552 u28 28),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4850 u102 102),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1197,(R Z5367 u102 102),Z1197,Z1197⟩,⟨(R Z2213 u44 44),(R (R Z5743 u102 102) u117 117),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3433,(R (R (R Z6846 u28 28) u52 52) u116 116),Z3433,Z3433⟩⟩,⟨⟨Z575,Z4949,Z575,Z575⟩,⟨(R u84 Z1422 84),Z5473,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2507,(R Z5868 u127 127),Z2507,Z2507⟩,⟨Z3670,(R (R Z7161 u52 52) u116 116),Z3670,Z3670⟩⟩,⟨⟨Z784,Z5029,Z784,Z784⟩,⟨(R u65 Z1698 65),(R (R Z5554 u29 29) u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2836,Z6252,Z2836,Z2836⟩,⟨(R (R Z4259 u29 29) u93 93),(R Z7645 u28 28),(R (R Z4259 u29 29) u93 93),(R (R Z4259 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4784,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1023,Z5301,Z1023,Z1023⟩,⟨(R u7 Z1981 7),Z5672,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3231,(R (R Z6648 u52 52) u116 116),Z3231,Z3231⟩⟩,⟨⟨(R u65 Z430 65),(R Z4875 u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1265 121),Z5400,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u108 (R u106 Z2282 106) 108),Z5797,(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨Z3505,(R (R Z6899 u52 52) u116 116),Z3505,Z3505⟩⟩,⟨⟨(R (R Z625 u15 15) u29 29),(R (R (R Z4968 u29 29) u93 93) u102 102),(R (R Z625 u15 15) u29 29),(R (R Z625 u15 15) u29 29)⟩,⟨(R u126 Z1542 126),(R Z5490 u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6004,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3782,(R Z7256 u28 28),Z3782,Z3782⟩⟩,⟨⟨(R u1 Z825 1),(R Z5046 u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u106 Z1753 106),(R (R (R Z5571 u29 29) u93 93) u127 127),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2907,Z6320,Z2907,Z2907⟩,⟨(R (R Z4375 u29 29) u93 93),(R (R (R Z7739 u28 28) u52 52) u116 116),(R (R Z4375 u29 29) u93 93),(R (R Z4375 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4809 u117 117),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1088,(R (R Z5327 u29 29) u93 93),Z1088,Z1088⟩,⟨Z2047,Z5700,Z2047,Z2047⟩,⟨Z3322,Z6733,Z3322,Z3322⟩⟩,⟨⟨(R u106 Z479 106),(R Z4893 u127 127),(R u106 Z479 106),(R u106 Z479 106)⟩,⟨Z1328,(R (R Z5426 u29 29) u93 93),Z1328,Z1328⟩,⟨(R u62 (R u46 Z2358 46) 62),Z5818,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3569,(R Z6993 u28 28),Z3569,Z3569⟩⟩,⟨⟨Z681,Z4986,Z681,Z681⟩,⟨Z1614,(R (R (R Z5510 u29 29) u93 93) u102 102),Z1614,Z1614⟩,⟨Z2651,Z6080,Z2651,Z2651⟩,⟨Z3833,(R (R Z7397 u52 52) u116 116),Z3833,Z3833⟩⟩,⟨⟨Z882,Z5201,Z882,Z882⟩,⟨(R (R Z1813 u67 67) u103 103),(R Z5587 u102 102),(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨(R u57 Z2947 57),(R (R Z6396 u52 52) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4455 u117 117),(R (R (R Z7766 u28 28) u52 52) u116 116),(R Z4455 u117 117),(R Z4455 u117 117)⟩⟩⟩,⟨⟨⟨Z290,Z4831,Z290,Z290⟩,⟨Z1127,Z5345,Z1127,Z1127⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5726 u102 102),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3375,(R (R Z6762 u52 52) u116 116),Z3375,Z3375⟩⟩,⟨⟨Z522,Z4928,Z522,Z522⟩,⟨Z1370,Z5445,Z1370,Z1370⟩,⟨(R u79 Z2431 79),Z5840,(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3620,(R (R Z7051 u52 52) u116 116),Z3620,Z3620⟩⟩,⟨⟨(R u79 (R u71 Z748 71) 79),(R Z5004 u102 102),(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨Z1652,(R (R (R Z5528 u29 29) u93 93) u117 117),Z1652,Z1652⟩,⟨(R (R Z2743 u54 54) u61 61),Z6184,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3883,(R (R Z7510 u52 52) u116 116),Z3883,Z3883⟩⟩,⟨⟨Z908,(R (R (R Z5224 u29 29) u93 93) u102 102),Z908,Z908⟩,⟨(R u108 Z1846 108),Z5619,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u57 Z3021 57),Z6468,(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R Z4671 u127 127),(R (R Z7815 u52 52) u116 116),(R Z4671 u127 127),(R Z4671 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z4750 u127 127),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u84 Z1002 84),(R (R Z5264 u102 102) u117 117),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R (R Z1922 u69 69) u102 102) u117 117),Z5644,(R (R (R Z1922 u69 69) u102 102) u117 117),(R (R (R Z1922 u69 69) u102 102) u117 117)⟩,⟨(R u108 Z3103 108),Z6572,(R u108 Z3103 108),(R u108 Z3103 108)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4854 u102 102),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1205 u20 20),Z5382,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u108 Z2220 108),(R (R Z5747 u102 102) u117 117),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3445,Z6851,Z3445,Z3445⟩⟩,⟨⟨(R u108 Z581 108),Z4954,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R u84 Z1428 84),(R Z5477 u117 117),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u57 Z2518 57),Z5956,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3691,(R Z7192 u28 28),Z3691,Z3691⟩⟩,⟨⟨(R u79 Z790 79),Z5033,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u65 Z1704 65),(R (R (R Z5558 u29 29) u93 93) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2840,Z6268,Z2840,Z2840⟩,⟨Z4277,(R (R Z7665 u52 52) u116 116),Z4277,Z4277⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4790,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1046,(R Z5312 u127 127),Z1046,Z1046⟩,⟨(R u7 Z1990 7),(R Z5679 u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3301 126),(R (R Z6668 u52 52) u116 116),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z441,Z4881,Z441,Z441⟩,⟨(R u121 Z1277 121),(R Z5407 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2295,Z5802,Z2295,Z2295⟩,⟨Z3524,Z6912,Z3524,Z3524⟩⟩,⟨⟨(R (R Z650 u69 69) u93 93),(R (R Z4973 u29 29) u93 93),(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨(R Z1547 u93 93),(R Z5495 u117 117),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R (R Z2607 u116 116) u122 122),(R (R Z6024 u52 52) u116 116),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3789,(R (R Z7270 u52 52) u116 116),Z3789,Z3789⟩⟩,⟨⟨(R u65 Z845 65),(R Z5050 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1765,(R (R Z5575 u29 29) u93 93),Z1765,Z1765⟩,⟨Z2920,Z6340,Z2920,Z2920⟩,⟨(R (R Z4391 u29 29) u93 93),(R Z7743 u28 28),(R (R Z4391 u29 29) u93 93),(R (R Z4391 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z4814 u29 29) u93 93),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1103,(R (R Z5332 u29 29) u93 93),Z1103,Z1103⟩,⟨(R (R Z2077 u102 102) u103 103),Z5705,(R (R Z2077 u102 102) u103 103),(R (R Z2077 u102 102) u103 103)⟩,⟨Z3333,Z6742,Z3333,Z3333⟩⟩,⟨⟨(R u106 Z485 106),(R Z4898 u117 117),(R u106 Z485 106),(R u106 Z485 106)⟩,⟨(R Z1338 u122 122),(R (R (R Z5430 u29 29) u93 93) u127 127),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u46 (R Z2370 u42 42) 46),(R Z5822 u127 127),(R u46 (R Z2370 u42 42) 46),(R u46 (R Z2370 u42 42) 46)⟩,⟨Z3575,(R (R (R Z6999 u28 28) u52 52) u116 116),Z3575,Z3575⟩⟩,⟨⟨(R Z700 u110 110),(R Z4990 u127 127),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5515 u29 29) u93 93),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2657,Z6108,Z2657,Z2657⟩,⟨Z3859,(R Z7445 u28 28),Z3859,Z3859⟩⟩,⟨⟨(R u84 Z892 84),(R (R Z5208 u29 29) u93 93),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R Z1817 u67 67) u103 103),(R Z5594 u117 117),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R u121 Z2956 121),(R Z6412 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z4521 u102 102),Z7771,(R Z4521 u102 102),(R Z4521 u102 102)⟩⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z4835,(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R u7 Z1137 7),Z5349,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2126 121),(R Z5730 u102 102),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3384,Z6772,Z3384,Z3384⟩⟩,⟨⟨(R u79 Z538 79),Z4934,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1378,Z5451,Z1378,Z1378⟩,⟨Z2454,(R Z5848 u117 117),Z2454,Z2454⟩,⟨Z3635,(R Z7072 u28 28),Z3635,Z3635⟩⟩,⟨⟨Z758,(R (R Z5008 u102 102) u117 117),Z758,Z758⟩,⟨Z1656,(R (R (R Z5533 u29 29) u93 93) u102 102),Z1656,Z1656⟩,⟨(R u126 Z2816 126),Z6200,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z4055,(R (R (R Z7529 u28 28) u52 52) u116 116),Z4055,Z4055⟩⟩,⟨⟨Z917,(R (R Z5229 u29 29) u93 93),Z917,Z917⟩,⟨Z1857,Z5625,Z1857,Z1857⟩,⟨(R u57 Z3031 57),(R (R Z6488 u52 52) u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩,⟨(R Z4711 u117 117),(R (R Z7830 u52 52) u116 116),(R Z4711 u117 117),(R Z4711 u117 117)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4738,(R (R Z7848 u52 52) u116 116),(R u1 Z10 1)⟩,⟨(R Z941 u20 20),Z5235,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1876,(R Z5631 u127 127),Z1876,Z1876⟩,⟨(R u121 Z3047 121),Z6512,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z313 7),Z4842,(R u7 Z313 7),(R u7 Z313 7)⟩,⟨(R u7 Z1146 7),Z5358,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z5735 u102 102),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3413,Z6788,Z3413,Z3413⟩⟩,⟨⟨Z551,Z4940,Z551,Z551⟩,⟨Z1388,(R Z5457 u102 102),Z1388,Z1388⟩,⟨(R u108 Z2485 108),(R Z5858 u117 117),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3649,(R Z7130 u28 28),Z3649,Z3649⟩⟩,⟨⟨Z775,Z5022,Z775,Z775⟩,⟨(R u1 Z1666 1),(R (R (R (R Z5538 u29 29) u93 93) u102 102) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2828,Z6224,Z2828,Z2828⟩,⟨Z4099,(R Z7594 u28 28),Z4099,Z4099⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4773 u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1013 84),(R Z5281 u117 117),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u46 Z1929 46),(R Z5651 u127 127),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u126 Z3195 126),(R (R Z6596 u52 52) u116 116),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4868,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1223,(R Z5389 u127 127),Z1223,Z1223⟩,⟨(R u108 (R u106 Z2270 106) 108),Z5789,(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨Z3471,Z6866,Z3471,Z3471⟩⟩,⟨⟨(R u108 Z590 108),Z4960,(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R u84 Z1434 84),Z5482,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u121 Z2547 121),Z5976,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3754,Z7243,Z3754,Z3754⟩⟩,⟨⟨Z803,(R Z5038 u117 117),Z803,Z803⟩,⟨Z1728,(R (R Z5564 u29 29) u93 93),Z1728,Z1728⟩,⟨(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),Z6292,(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127)⟩,⟨Z4341,(R (R Z7703 u52 52) u116 116),Z4341,Z4341⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4799 u29 29) u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),Z5318,(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117)⟩,⟨(R u7 Z1997 7),Z5685,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3306 126),Z6708,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z461,Z4886,Z461,Z461⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5418 u29 29) u93 93),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2310,(R Z5810 u127 127),Z2310,Z2310⟩,⟨Z3547,(R (R Z6944 u52 52) u116 116),Z3547,Z3547⟩⟩,⟨⟨Z657,(R (R (R Z4978 u29 29) u93 93) u127 127),Z657,Z657⟩,⟨(R (R Z1574 u15 15) u29 29),(R Z5502 u127 127),(R (R Z1574 u15 15) u29 29),(R (R Z1574 u15 15) u29 29)⟩,⟨Z2613,Z6044,Z2613,Z2613⟩,⟨Z3823,Z7298,Z3823,Z3823⟩⟩,⟨⟨(R u65 Z854 65),(R Z5055 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1782,(R (R (R Z5580 u29 29) u93 93) u127 127),Z1782,Z1782⟩,⟨Z2928,Z6360,Z2928,Z2928⟩,⟨(R (R (R Z4405 u29 29) u93 93) u117 117),(R (R (R Z7752 u28 28) u52 52) u116 116),(R (R (R Z4405 u29 29) u93 93) u117 117),(R (R (R Z4405 u29 29) u93 93) u117 117)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4822 u29 29) u93 93) u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1118,(R (R Z5337 u29 29) u93 93),Z1118,Z1118⟩,⟨Z2083,(R Z5719 u102 102),Z2083,Z2083⟩,⟨Z3351,Z6753,Z3351,Z3351⟩⟩,⟨⟨Z503,(R Z4903 u127 127),Z503,Z503⟩,⟨Z1355,Z5436,Z1355,Z1355⟩,⟨Z2413,Z5829,Z2413,Z2413⟩,⟨Z3611,(R (R Z7020 u52 52) u116 116),Z3611,Z3611⟩⟩,⟨⟨(R u79 (R u71 Z733 71) 79),Z4996,(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨Z1638,(R (R (R Z5520 u29 29) u93 93) u127 127),Z1638,Z1638⟩,⟨(R Z2662 u116 116),Z6128,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3864,(R Z7452 u28 28),Z3864,Z3864⟩⟩,⟨⟨(R u84 Z901 84),Z5214,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1831,(R Z5601 u102 102),Z1831,Z1831⟩,⟨(R u121 Z2961 121),Z6440,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R (R Z4551 u102 102) u127 127),Z7788,(R (R Z4551 u102 102) u127 127),(R (R Z4551 u102 102) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4743,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z947 84),Z5249,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1888,Z5636,Z1888,Z1888⟩,⟨(R u121 Z3060 121),(R Z6536 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4846,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1184,(R Z5364 u102 102),Z1184,Z1184⟩,⟨Z2207,(R (R Z5739 u102 102) u117 117),Z2207,Z2207⟩,⟨Z3425,(R Z6841 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4945,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1392,(R Z5461 u102 102),Z1392,Z1392⟩,⟨(R u108 Z2498 108),(R (R Z5865 u117 117) u127 127),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3661,(R (R Z7143 u52 52) u116 116),Z3661,Z3661⟩⟩,⟨⟨(R Z780 u15 15),Z5026,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u65 Z1692 65),(R (R Z5551 u29 29) u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2832,Z6240,Z2832,Z2832⟩,⟨(R (R Z4197 u29 29) u93 93),(R (R Z7632 u52 52) u116 116),(R (R Z4197 u29 29) u93 93),(R (R Z4197 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4780 u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5288 u117 117),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u46 Z1939 46),(R Z5660 u102 102),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u126 Z3203 126),Z6632,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4872 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1239 57),(R Z5396 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 (R u106 Z2279 106) 108),Z5794,(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨Z3500,(R (R Z6881 u52 52) u116 116),Z3500,Z3500⟩⟩,⟨⟨(R (R Z620 u15 15) u29 29),(R Z4965 u127 127),(R (R Z620 u15 15) u29 29),(R (R Z620 u15 15) u29 29)⟩,⟨Z1443,(R Z5487 u127 127),Z1443,Z1443⟩,⟨Z2570,(R Z5992 u28 28),Z2570,Z2570⟩,⟨Z3776,(R Z7252 u28 28),Z3776,Z3776⟩⟩,⟨⟨(R u1 Z817 1),Z5042,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1741,(R (R (R Z5568 u29 29) u93 93) u117 117),Z1741,Z1741⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6308,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨(R Z4355 u117 117),(R Z7734 u28 28),(R Z4355 u117 117),(R Z4355 u117 117)⟩⟩⟩,⟨⟨⟨Z141,Z4806,Z141,Z141⟩,⟨Z1077,Z5322,Z1077,Z1077⟩,⟨Z2042,(R Z5697 u127 127),Z2042,Z2042⟩,⟨Z3319,Z6716,Z3319,Z3319⟩⟩,⟨⟨(R u106 Z473 106),(R Z4890 u117 117),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1319,(R (R Z5423 u29 29) u93 93),Z1319,Z1319⟩,⟨(R Z2346 u110 110),(R Z5815 u127 127),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3564,(R (R Z6980 u52 52) u116 116),Z3564,Z3564⟩⟩,⟨⟨(R u46 Z670 46),Z4983,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R u79 Z1585 79),(R Z5507 u127 127),(R u79 Z1585 79),(R u79 Z1585 79)⟩,⟨(R Z2635 u52 52),Z6060,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3828,(R (R (R Z7360 u28 28) u52 52) u116 116),Z3828,Z3828⟩⟩,⟨⟨Z869,Z5196,Z869,Z869⟩,⟨Z1791,(R (R Z5584 u29 29) u93 93),Z1791,Z1791⟩,⟨(R u57 Z2941 57),Z6376,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z4447,(R Z7760 u28 28),Z4447,Z4447⟩⟩⟩,⟨⟨⟨Z268,Z4826,Z268,Z268⟩,⟨Z1124,(R Z5341 u102 102),Z1124,Z1124⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5723 u102 102),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z3357,Z6758,Z3357,Z3357⟩⟩,⟨⟨(R Z516 u15 15),Z4924,(R Z516 u15 15),(R Z516 u15 15)⟩,⟨(R Z1364 u28 28),Z5440,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2425 u15 15),(R Z5836 u127 127),(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨Z3616,Z7044,Z3616,Z3616⟩⟩,⟨⟨(R u79 (R u71 Z742 71) 79),Z5000,(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨Z1646,(R (R Z5525 u29 29) u93 93),Z1646,Z1646⟩,⟨Z2735,Z6172,Z2735,Z2735⟩,⟨Z3880,(R (R Z7486 u52 52) u116 116),Z3880,Z3880⟩⟩,⟨⟨(R u84 Z905 84),(R Z5221 u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R Z1843 u44 44) u52 52),(R Z5605 u102 102),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨Z3018,(R Z6456 u28 28),Z3018,Z3018⟩,⟨Z4621,(R (R Z7801 u52 52) u116 116),Z4621,Z4621⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4747 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z998 84),(R Z5260 u102 102),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R (R Z1919 u69 69) u102 102) u103 103),Z5640,(R (R (R Z1919 u69 69) u102 102) u103 103),(R (R (R Z1919 u69 69) u102 102) u103 103)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z6560 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4851 u102 102),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1198,(R Z5368 u102 102),Z1198,Z1198⟩,⟨(R Z2214 u44 44),(R Z5744 u102 102),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3437,(R Z6847 u28 28),Z3437,Z3437⟩⟩,⟨⟨Z577,(R Z4951 u127 127),Z577,Z577⟩,⟨(R u84 Z1425 84),Z5474,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u57 Z2509 57),(R Z5869 u117 117),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3672,(R (R Z7165 u52 52) u116 116),Z3672,Z3672⟩⟩,⟨⟨(R u79 Z785 79),Z5030,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u65 Z1700 65),(R (R (R Z5555 u29 29) u93 93) u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2837,(R Z6256 u28 28),Z2837,Z2837⟩,⟨Z4265,(R (R (R Z7650 u28 28) u52 52) u116 116),Z4265,Z4265⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4785 u29 29) u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1024,(R Z5303 u117 117),Z1024,Z1024⟩,⟨(R u7 Z1984 7),Z5673,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6652,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4876,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1270 121),(R Z5402 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 (R u106 Z2283 106) 108),(R Z5798 u117 117),(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨Z3517,(R Z6907 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z626 79),(R (R Z4970 u29 29) u93 93),(R u79 Z626 79),(R u79 Z626 79)⟩,⟨(R u126 Z1544 126),Z5491,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6008,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3783,(R (R Z7263 u52 52) u116 116),Z3783,Z3783⟩⟩,⟨⟨(R u1 Z827 1),(R Z5047 u117 117),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1754,(R (R Z5572 u29 29) u93 93),Z1754,Z1754⟩,⟨Z2908,Z6324,Z2908,Z2908⟩,⟨(R (R (R Z4377 u29 29) u93 93) u102 102),(R Z7740 u28 28),(R (R (R Z4377 u29 29) u93 93) u102 102),(R (R (R Z4377 u29 29) u93 93) u102 102)⟩⟩⟩,⟨⟨⟨Z163,Z4810,Z163,Z163⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5328 u29 29) u93 93),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2049,(R Z5701 u127 127),Z2049,Z2049⟩,⟨Z3324,Z6737,Z3324,Z3324⟩⟩,⟨⟨(R u106 Z482 106),(R Z4894 u117 117),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1331,(R (R (R Z5427 u29 29) u93 93) u117 117),Z1331,Z1331⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z5819 u117 117),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3570,(R Z6994 u28 28),Z3570,Z3570⟩⟩,⟨⟨Z683,(R Z4987 u117 117),Z683,Z683⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5512 u29 29) u93 93),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2652,Z6092,Z2652,Z2652⟩,⟨Z3835,(R (R Z7432 u52 52) u116 116),Z3835,Z3835⟩⟩,⟨⟨Z884,Z5203,Z884,Z884⟩,⟨(R (R Z1814 u67 67) u103 103),Z5589,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6400,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨Z4459,(R Z7767 u28 28),Z4459,Z4459⟩⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z4832,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1128,Z5346,Z1128,Z1128⟩,⟨(R u121 Z2121 121),(R Z5727 u102 102),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3376,Z6764,Z3376,Z3376⟩⟩,⟨⟨(R u79 Z525 79),Z4929,(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1372,Z5446,Z1372,Z1372⟩,⟨(R u79 Z2434 79),(R Z5842 u127 127),(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3629,Z7059,Z3629,Z3629⟩⟩,⟨⟨(R u79 (R u71 Z749 71) 79),(R Z5005 u102 102),(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨Z1653,(R (R Z5529 u29 29) u93 93),Z1653,Z1653⟩,⟨(R (R Z2744 u54 54) u61 61),Z6188,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3886,(R Z7512 u28 28),Z3886,Z3886⟩⟩,⟨⟨Z909,(R (R Z5226 u29 29) u93 93),Z909,Z909⟩,⟨(R u108 Z1849 108),Z5620,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u57 Z3022 57),Z6472,(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R Z4679 u117 117),(R (R Z7817 u52 52) u116 116),(R Z4679 u117 117),(R Z4679 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z4768,Z35,Z35⟩,⟨(R u84 Z1004 84),(R (R Z5267 u102 102) u127 127),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),(R Z5646 u127 127),(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨(R u108 Z3107 108),Z6576,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z387,(R (R Z4855 u102 102) u117 117),Z387,Z387⟩,⟨Z1206,Z5383,Z1206,Z1206⟩,⟨(R u108 Z2223 108),(R (R (R Z5749 u102 102) u117 117) u127 127),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3447,Z6853,Z3447,Z3447⟩⟩,⟨⟨Z583,(R Z4955 u102 102),Z583,Z583⟩,⟨(R u84 Z1429 84),Z5478,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u57 Z2524 57),Z5960,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3716,Z7197,Z3716,Z3716⟩⟩,⟨⟨(R u79 Z791 79),Z5034,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1712,(R (R Z5559 u29 29) u93 93),Z1712,Z1712⟩,⟨Z2850,Z6272,Z2850,Z2850⟩,⟨(R (R Z4313 u29 29) u93 93),(R (R Z7676 u52 52) u116 116),(R (R Z4313 u29 29) u93 93),(R (R Z4313 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4792,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1047 u29 29),(R (R Z5313 u29 29) u93 93),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R u7 Z1992 7),Z5680,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3302 126),Z6672,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z443,(R Z4882 u127 127),Z443,Z443⟩,⟨(R Z1282 u93 93),Z5409,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u46 Z2296 46),(R Z5803 u117 117),(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3528,Z6923,Z3528,Z3528⟩⟩,⟨⟨Z652,(R (R Z4974 u29 29) u93 93),Z652,Z652⟩,⟨Z1553,Z5496,Z1553,Z1553⟩,⟨(R (R Z2608 u116 116) u122 122),Z6028,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,⟨Z3803,(R (R Z7276 u52 52) u116 116),Z3803,Z3803⟩⟩,⟨⟨(R u65 Z847 65),(R Z5051 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1767,(R (R (R Z5576 u29 29) u93 93) u127 127),Z1767,Z1767⟩,⟨Z2924,(R (R Z6344 u52 52) u116 116),Z2924,Z2924⟩,⟨(R (R Z4393 u29 29) u93 93),(R Z7745 u28 28),(R (R Z4393 u29 29) u93 93),(R (R Z4393 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R (R Z4815 u29 29) u93 93) u102 102),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1105,(R (R Z5333 u29 29) u93 93),Z1105,Z1105⟩,⟨(R (R (R Z2078 u72 72) u102 102) u103 103),(R Z5706 u127 127),(R (R (R Z2078 u72 72) u102 102) u103 103),(R (R (R Z2078 u72 72) u102 102) u103 103)⟩,⟨Z3335,Z6743,Z3335,Z3335⟩⟩,⟨⟨(R u106 Z486 106),(R Z4899 u117 117),(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R Z1339 u122 122),Z5431,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2401,(R Z5824 u117 117),Z2401,Z2401⟩,⟨Z3577,(R Z7000 u28 28),Z3577,Z3577⟩⟩,⟨⟨(R Z701 u110 110),(R Z4991 u102 102),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1633,(R (R Z5516 u29 29) u93 93),Z1633,Z1633⟩,⟨Z2658,Z6112,Z2658,Z2658⟩,⟨Z3860,(R Z7446 u28 28),Z3860,Z3860⟩⟩,⟨⟨(R u84 Z894 84),Z5209,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1818,Z5595,Z1818,Z1818⟩,⟨(R u121 Z2957 121),Z6416,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z4525 u102 102),Z7773,(R Z4525 u102 102),(R Z4525 u102 102)⟩⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),Z4836,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R u7 Z1139 7),(R Z5351 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2128 121),(R (R Z5731 u102 102) u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3385,Z6773,Z3385,Z3385⟩⟩,⟨⟨(R Z543 u67 67),(R Z4936 u127 127),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1381,Z5452,Z1381,Z1381⟩,⟨(R u46 Z2456 46),Z5850,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3642,Z7073,Z3642,Z3642⟩⟩,⟨⟨Z769,(R Z5009 u102 102),Z769,Z769⟩,⟨Z1657,(R (R (R Z5534 u29 29) u93 93) u102 102),Z1657,Z1657⟩,⟨(R (R Z2821 u102 102) u117 117),Z6204,(R (R Z2821 u102 102) u117 117),(R (R Z2821 u102 102) u117 117)⟩,⟨Z4069,Z7531,Z4069,Z4069⟩⟩,⟨⟨Z932,(R (R (R Z5231 u29 29) u93 93) u117 117),Z932,Z932⟩,⟨(R u108 Z1859 108),Z5626,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u57 Z3032 57),Z6492,(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨Z4734,(R (R Z7832 u52 52) u116 116),Z4734,Z4734⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32470 ok32470)
