import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s15744 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1080987064327864416) (lf 155653) (lf 155653)) (lf 1107989974220062870) (lf 17249018081) (lf 864774699795087384)) (node (node (lf 1812127763) (lf 13557547082) (lf 1812127763) (lf 1812127763)) (lf 7449862223) (lf 3342667) (lf 1116978477548732444)) (node (lf 106113677893777) (lf 140752589668560) (lf 1116978478555529244) (lf 8855491096656953032756)) (node (lf 3288719403) (lf 110620845065368920025317422) (lf 136348502523976) (lf 963875880085143616))) (node (node (node (lf 1122439) (lf 1117024657439916144) (lf 1122439) (lf 1122439)) (lf 12886466734) (lf 3211535) (lf 8486511163792654336024)) (node (node (lf 84022336846697872777953286) (lf 936857580050448454) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 16175079633) (lf 3457387) (lf 1116987273641525292)) (node (lf 11476983971) (lf 61029808136231) (lf 963869285364187188) (lf 1116992771199664182)) (node (lf 1450033) (lf 132507057660081) (lf 126450683117579) (lf 117654455763016))) (node (node (node (lf 1155085) (lf 693631314334793740) (lf 1155085) (lf 1155085)) (lf 1153027620231053472) (lf 3195179) (lf 9150395794262824747036)) (node (lf 88520954929289) (lf 135254360244374) (lf 3416479) (lf 98962757861428)) (node (lf 12282355879) (lf 8121016393) (lf 1116992772206690358) (lf 105557948629050)) (node (lf 132504104607917) (lf 1859763) (lf 136348502573176) (lf 1080990361923141704))) (node (node (node (lf 1433735) (lf 891795195497594902) (lf 1433735) (lf 1433735)) (lf 5973352521) (lf 3522869) (lf 864776898818342940)) (node (lf 12684861581) (lf 794653) (lf 1035911484024225803) (lf 8486466143189543338036)) (node (lf 783720904639398026) (lf 1071986469458690250) (lf 105562176553024) (lf 126450683117626)) (node (lf 1482805) (lf 16577650871) (lf 810731502521712664) (lf 8855473100950141190230)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1117019159478976612) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 172627285327898) (lf 17248821441) (lf 1035911484024619032)) (node (node (lf 10403111059) (lf 114362497499206) (lf 10403111059) (lf 10403111059)) (lf 16040730831) (lf 3244383) (lf 9150666010240467468316)) (node (lf 864779649611399312) (lf 140752589553824) (lf 810742494416699403) (lf 1116991672091082804)) (node (lf 7449468971) (lf 132507192058063) (lf 1035945571099918422) (lf 1008911876358930496))) (node (node (node (lf 9739988966106397196292) (lf 87970057289736) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 21475369008) (lf 3162391) (lf 1035911484024848408)) (node (lf 118209782145171) (lf 1080987069898670224) (lf 3342703) (lf 1035922479141126188)) (node (lf 55528894275619) (lf 135805189808295) (lf 1053941277911760948) (lf 1008906378800791606)) (node (lf 11216124826914795126800) (lf 1085498367919390896) (lf 136348770959460) (lf 1117010363385823304))) (node (node (node (lf 11611119757) (lf 12751831052) (lf 11611119757) (lf 11611119757)) (lf 47834058006599) (lf 3375405) (lf 9150404801462079504412)) (node (lf 10404098780955983101962) (lf 66526426882121) (lf 3441023) (lf 864790091213045812)) (node (lf 11879637129) (lf 8121098313) (lf 105557411708939) (lf 123151745351738)) (node (lf 16174686353) (lf 8121147479) (lf 702645109585575960) (lf 1117021358502264904))) (node (node (node (lf 1140957193) (lf 12751994912) (lf 1140957193) (lf 1140957193)) (lf 1663051) (lf 3522871) (lf 1035913683047874588)) (node (lf 6375612447) (lf 12913153249393488019486) (lf 774704900767711243) (lf 8486511179185817124916)) (node (lf 1417261) (lf 16175177963) (lf 1035933474257109003) (lf 1117019159478976570)) (node (lf 20669964324) (lf 17181909238) (lf 9150395792063801491480) (lf 9150666042126304673878)))) (node (node (node (node (lf 1335435) (lf 1117024657037197412) (lf 1335435) (lf 1335435)) (lf 12953559197) (lf 3318163) (lf 83571340017688)) (node (node (lf 1482899) (lf 122059750096976) (lf 1482899) (lf 1482899)) (lf 14966972615) (lf 3514795) (lf 819749696892747820)) (node (lf 1008911880453030032) (lf 15772475619) (lf 1116987273641295879) (lf 1116992771199549494)) (node (lf 12819243183) (lf 1080995317913796782) (lf 117656804900950) (lf 1080969471202197568))) (node (node (node (lf 106507) (lf 104462732165128) (lf 106507) (lf 106507)) (lf 106115691421857) (lf 3195163) (lf 9150638986443679940632)) (node (lf 963870386017198214) (lf 52232775721031) (lf 3375481) (lf 9150638997438796218412)) (node (lf 12148056227) (lf 1108012517094375590) (lf 1116991671687872523) (lf 1080963973644058678)) (node (lf 132503030849709) (lf 974947) (lf 1117019160754192486) (lf 1080987063388209224))) (node (node (node (lf 647179) (lf 936825694213242892) (lf 647179) (lf 647179)) (lf 126457663250566) (lf 3522861) (lf 1053928081825677340)) (node (lf 18143888236557) (lf 53332287234073) (lf 810731505138958360) (lf 1008905279020531764)) (node (lf 11141415048) (lf 1630363545429098538) (lf 126450682773515) (lf 8456306746)) (node (lf 3959857203) (lf 8523800631) (lf 702645113209454616) (lf 1008923970986836054))) (node (node (node (lf 9731940489) (lf 11140792358) (lf 9731940489) (lf 9731940489)) (lf 1925323) (lf 3473723) (lf 8486466129995403804700)) (node (lf 1318945) (lf 14967038159) (lf 85765799510027) (lf 1008905281033994292)) (node (lf 1351106279510458380) (lf 16175177901) (lf 105562176995392) (lf 963875879145504832)) (node (lf 1499191) (lf 2105533) (lf 819738701776470040) (lf 1080987063388242016)))) (node (node (node (node (lf 73735) (lf 9150666050922397696102) (lf 73735) (lf 73735)) (lf 864795044384964764) (lf 3178761) (lf 8634040080386325397528)) (node (node (lf 1482909) (lf 1071965575716913222) (lf 1482909) (lf 1482909)) (lf 62128917192777) (lf 3539301) (lf 9150449846254446313516)) (node (lf 11208532131) (lf 195719848542244) (lf 98959939239947) (lf 1008906378532159542)) (node (lf 16040452267) (lf 1974385) (lf 1080987063388209163) (lf 9150639008433912496192))) (node (node (node (lf 1155211) (lf 8191246156226359771144) (lf 1155211) (lf 1155211)) (lf 141300197630113) (lf 3227943) (lf 7084360458003596869660)) (node (lf 48930482233367) (lf 103367511432038939215151174) (lf 3506553) (lf 819754094939258932)) (node (lf 10846928735012479320070) (lf 8121016421) (lf 100064618414134) (lf 9150620988537844842550)) (node (lf 12953460909) (lf 679987) (lf 1117021359777448042) (lf 128649974808648))) (node (node (node (lf 1433745) (lf 122055857782806) (lf 1433745) (lf 1433745)) (lf 44535120453641) (lf 3375413) (lf 864776895194464284)) (node (lf 88521223397517) (lf 1818826) (lf 83567715745799) (lf 1080962874132201524)) (node (lf 58827831877675) (lf 131407546245347) (lf 136347495383051) (lf 1035951066443415610)) (node (lf 12148170899) (lf 16712130775) (lf 9150359763266782461976) (lf 1080981565830103126))) (node (node (node (lf 14026940553) (lf 11409227818) (lf 14026940553) (lf 14026940553)) (lf 1941713) (lf 3408193) (lf 9150593952646429409308)) (node (lf 53330676293661) (lf 6510288929) (lf 85768618082315) (lf 1116991671688265780)) (node (lf 8707709976289488486564) (lf 69826572574827) (lf 9060515912) (lf 1080969471201968192)) (node (lf 855784546461073558) (lf 210015244697710) (lf 1116976278525132824) (lf 9150621011627589025888))))) (node (node (node (node (node (lf 286725) (lf 1117015861346893920) (lf 286725) (lf 286725)) (lf 9076653868811560468630) (lf 17249018049) (lf 963853888912949272)) (node (node (lf 1237139) (lf 13960200272) (lf 1237139) (lf 1237139)) (lf 14027448523) (lf 3359063) (lf 85770363502620)) (node (lf 123708011454621) (lf 123709957996704) (lf 1116978477548142603) (lf 9150639001836842729524)) (node (lf 3288719399) (lf 132507192090855) (lf 136348770959432) (lf 8486466149786613104704))) (node (node (node (lf 1237127) (lf 82472499068936) (lf 1237127) (lf 1237127)) (lf 105565935550638) (lf 3260687) (lf 8634085116382599184408)) (node (lf 84023517438318590189256710) (lf 15101206673) (lf 3539307) (lf 8486466138791496826924)) (node (lf 12013887651) (lf 131407143526599) (lf 963869282075574283) (lf 100064014434358)) (node (lf 35737416622125) (lf 141303419117745) (lf 131948912345095) (lf 1035945568885194824))) (node (node (node (lf 80999653353768227677749252) (lf 720652912099065868) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 1153027620096835744) (lf 3244331) (lf 810733703289798684)) (node (lf 10805780617) (lf 53332287348809) (lf 3359103) (lf 1116991671687921716)) (node (lf 15503646887) (lf 8121098341) (lf 1116992771199516683) (lf 1008911876090232890)) (node (lf 132503030833297) (lf 16510632114) (lf 136347898544139) (lf 1117019159478976584))) (node (node (node (lf 1695879) (lf 999881586957287446) (lf 1695879) (lf 1695879)) (lf 48933703852041) (lf 3359031) (lf 963856087936204828)) (node (lf 846764701413228684) (lf 1826911) (lf 1080947482513244184) (lf 8634040095779488186420)) (node (lf 1053937981860438154) (lf 1071986469458690218) (lf 105557948629003) (lf 131948912345146)) (node (lf 169328347856932) (lf 2039929) (lf 8486313005409049673752) (lf 9150621006130030886998)))) (node (node (node (node (lf 1204359) (lf 126452293746788) (lf 1204359) (lf 1204359)) (lf 1414162721943142426) (lf 1157561459784024256) (lf 1053925882802536472)) (node (node (lf 1253523) (lf 13288276038) (lf 1253523) (lf 1253523)) (lf 13893198023) (lf 3277151) (lf 1116978477951549468)) (node (lf 1008894837687255184) (lf 6913040483) (lf 94561892663307) (lf 100060390441014)) (node (lf 7449468967) (lf 132507192058031) (lf 1053959967663112203) (lf 9150593972437638709312))) (node (node (node (lf 10268844169) (lf 12751798280) (lf 10268844169) (lf 10268844169)) (lf 21475368992) (lf 3227927) (lf 1080947480969642008)) (node (lf 819738705199775878) (lf 5839151171) (lf 3482023) (lf 1080958476085919788)) (node (lf 55528894341157) (lf 1108016365720846534) (lf 1053941278180196404) (lf 9150593966940080570422)) (node (lf 11216124835161333678096) (lf 9445818464107209818288) (lf 8456536075) (lf 117656200593480))) (node (node (node (lf 774704907479523466) (lf 9395961868) (lf 774704907479523466) (lf 774704907479523466)) (lf 56630687899719) (lf 3391789) (lf 819740902544556060)) (node (lf 10537361555) (lf 48934106505241) (lf 3473791) (lf 8633941016587685855284)) (node (lf 96768164659336) (lf 1621357445350457416) (lf 4832313355) (lf 6711476282)) (node (lf 132504104607889) (lf 8121147447) (lf 702645111464624152) (lf 1117024657037197384))) (node (node (node (lf 2214731785) (lf 10738139168) (lf 2214731785) (lf 2214731785)) (lf 1486230763019452426) (lf 3359035) (lf 1080949679992668188)) (node (lf 2080595991) (lf 15101321431) (lf 810733703893778460) (lf 8634085131775761973300)) (node (lf 26941055131685) (lf 1941739) (lf 1080969471201902603) (lf 1117021358502264890)) (node (lf 12685058227) (lf 2040054) (lf 810731504266543128) (lf 1080981566769725526)))) (node (node (node (node (lf 1335443) (lf 131949851967588) (lf 1335443) (lf 1335443)) (lf 12685058221) (lf 3449251) (lf 8265105198911463276568)) (node (node (lf 12147990681) (lf 14898937944) (lf 12147990681) (lf 12147990681)) (lf 16040714439) (lf 3391845) (lf 9150404810258172526636)) (node (lf 2617548835) (lf 15504007331) (lf 1116987273641295883) (lf 864791188845625398)) (node (lf 16040468655) (lf 1080995317913600174) (lf 123152013983755) (lf 1116998268758032448))) (node (node (node (lf 221195) (lf 1071961174046523400) (lf 221195) (lf 221195)) (lf 106115691323553) (lf 3277083) (lf 9150666008041444212760)) (node (lf 963870385950048390) (lf 52232775720983) (lf 3408249) (lf 9150666019036560490540)) (node (lf 12148121765) (lf 1108016365720617126) (lf 98965107228724) (lf 1116992771199893558)) (node (lf 12953460911) (lf 974899) (lf 126452897923174) (lf 1117015860944044104))) (node (node (node (lf 81605370723245044590002182) (lf 87970996813846) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 126458200121478) (lf 3178801) (lf 1080949679992553500)) (node (lf 2214830107) (lf 66526963769369) (lf 819738704125280280) (lf 98962757976116)) (node (lf 11812520072) (lf 1630363545428901930) (lf 128649974464523) (lf 1035945568885194810)) (node (lf 3959873587) (lf 7986798647) (lf 6641602569237720039448) (lf 8486511197877514797142))) (node (node (node (lf 11879456909) (lf 122056931524646) (lf 11879456909) (lf 11879456909)) (lf 1712331) (lf 3522875) (lf 9150548916650155622428)) (node (lf 53330676293663) (lf 123160269340878) (lf 864776899422322716) (lf 1035926877187637300)) (node (lf 1351104630041640972) (lf 1941677) (lf 105561572507659) (lf 1008911876090298432)) (node (lf 1396180759362289702) (lf 1941693) (lf 83567716024344) (lf 1117015860944076896)))) (node (node (node (node (lf 188423) (lf 1117019159881777254) (lf 188423) (lf 188423)) (lf 106115691372719) (lf 3293449) (lf 8855401009271242670104)) (node (node (lf 98966516727954) (lf 114361960693840) (lf 98966516727954) (lf 98966516727954)) (lf 15101206735) (lf 3342697) (lf 963864884029227052)) (node (lf 11476967587) (lf 1892455) (lf 864790088797028363) (lf 100062269603894)) (node (lf 12819226791) (lf 7584210993) (lf 1117015860944044043) (lf 9150666030031676768320))) (node (node (node (lf 1269899) (lf 936823495189987336) (lf 1269899) (lf 1269899)) (lf 869299194305052832) (lf 3260711) (lf 810733699665920028)) (node (lf 48929945346057) (lf 122609976533143) (lf 3539321) (lf 8633895980591412068404)) (node (lf 10847144907794593103878) (lf 6913040457) (lf 963870384875814966) (lf 9150639002936354357302)) (node (lf 11879686289) (lf 1666396739890462770) (lf 1117024657037197323) (lf 131948912345160))) (node (node (node (lf 1695889) (lf 891817189890899990) (lf 1695889) (lf 1695889)) (lf 5973286983) (lf 3391797) (lf 864776897073512476)) (node (lf 10537361549) (lf 1818778) (lf 83571943997464) (lf 1116991671688036404)) (node (lf 58827831894059) (lf 131407411962027) (lf 136348770959418) (lf 1080987063388209210)) (node (lf 12282388643) (lf 16712130743) (lf 810731499703140376) (lf 1117010363385938006))) (node (node (node (lf 11879587985) (lf 1071961176328224810) (lf 11879587985) (lf 11879587985)) (lf 1712269) (lf 3440961) (lf 1008892086894460956)) (node (lf 53330676293657) (lf 12986944728738332016672) (lf 1035913683047514123) (lf 98964503035956)) (node (lf 8707709976289488486540) (lf 69826572574823) (lf 9328951368) (lf 1116998268757803072)) (node (lf 1107989974220161190) (lf 210015244697694) (lf 864774696171208728) (lf 1035951068054077536))))) (node (node (node (node (node (lf 286731) (lf 1053968763756265572) (lf 286731) (lf 286731)) (lf 172627285393450) (lf 17248952545) (lf 1008889885857742872)) (node (node (lf 1269907) (lf 1556568) (lf 1269907) (lf 1269907)) (lf 14027448519) (lf 3408215) (lf 9150620974244193681436)) (node (lf 123708011454617) (lf 140752589668512) (lf 1116978478823964700) (lf 1053941277307781172)) (node (lf 7449485359) (lf 132507192090831) (lf 9060728904) (lf 8855401031261475225664))) (node (node (node (lf 1368199) (lf 675614716802023432) (lf 1368199) (lf 1368199)) (lf 12819284142) (lf 3293455) (lf 9150593950447406153752)) (node (lf 100615582834835) (lf 16174948497) (lf 3285391) (lf 9150548925446248644652)) (node (lf 15235113123) (lf 127008828350631) (lf 98962757812235) (lf 963870382527004726)) (node (lf 35737416605713) (lf 1153054011731837136) (lf 131948912345099) (lf 1053959967663112264))) (node (node (node (lf 10537279629) (lf 855775198061051916) (lf 10537279629) (lf 10537279629)) (lf 1630279) (lf 3260715) (lf 819740898920677404)) (node (lf 87971199107208) (lf 66526963769431) (lf 3383707) (lf 864790089333997620)) (node (lf 127005875298467) (lf 7584129097) (lf 100064618856502) (lf 1116998268757737530)) (node (lf 12953460881) (lf 2023543) (lf 136348771008632) (lf 126452293746760))) (node (node (node (lf 1695919) (lf 12751945754) (lf 1695919) (lf 1695919)) (lf 5436416009) (lf 3408183) (lf 1008892084880998428)) (node (lf 2214846491) (lf 69825498701911) (lf 1116976279532273688) (lf 9150548929844295155764)) (node (lf 1053936882281627786) (lf 1071986469458493610) (lf 963875882433953856) (lf 136347495727162)) (node (lf 20669964338) (lf 206716307161176) (lf 8633886957998994522136) (lf 1035945570495938646)))) (node (node (node (node (lf 1335431) (lf 1080992560946430052) (lf 1335431) (lf 1335431)) (lf 12953559221) (lf 3195139) (lf 1080947480969412632)) (node (node (lf 12147990675) (lf 122059079008326) (lf 12147990675) (lf 12147990675)) (lf 14966972619) (lf 3318163) (lf 9150395803058917769260)) (node (lf 1008911880453062808) (lf 7181475939) (lf 1008900880973791243) (lf 100062269489206)) (node (lf 11879702699) (lf 131407411994831) (lf 1117010364392734806) (lf 1008911878103760960))) (node (node (node (lf 83572548509830) (lf 108860778528776) (lf 83572548509830) (lf 83572548509830)) (lf 175926222913568) (lf 3277079) (lf 1116976278525476888)) (node (lf 963853893275631750) (lf 5839151123) (lf 3424627) (lf 1116987273641754668)) (node (lf 55528894275589) (lf 1108016365720846502) (lf 1080962874132037643) (lf 1008906380545622070)) (node (lf 11879702701) (lf 1153054011731607728) (lf 1080990361923141643) (lf 123152013983816))) (node (node (node (lf 139275) (lf 891817189219811340) (lf 139275) (lf 139275)) (lf 127008023109831) (lf 3440941) (lf 864776894657544220)) (node (lf 85772310036618) (lf 66526426882073) (lf 3539327) (lf 9150449850652492824628)) (node (lf 11812520100) (lf 1925227) (lf 117656804573242) (lf 131948912115770)) (node (lf 8855301943827497320592) (lf 8523800679) (lf 8486204919017992585240) (lf 131949851967560))) (node (node (node (lf 3288473609) (lf 999887084515426336) (lf 3288473609) (lf 3288473609)) (lf 1695947) (lf 3391803) (lf 1116978477548503068)) (node (lf 6375596059) (lf 15101321423) (lf 810733698323546123) (lf 8855446060660679245876)) (node (lf 26941055131661) (lf 15906726061) (lf 1116998269764829248) (lf 1117024657037197370)) (node (lf 12685058213) (lf 2097401) (lf 819738699897421848) (lf 1117010363788755030)))) (node (node (node (node (lf 89070240874630) (lf 136347898544228) (lf 89070240874630) (lf 89070240874630)) (lf 12685058205) (lf 3547567) (lf 963853889852588056)) (node (node (lf 1286297) (lf 108864402554950) (lf 1286297) (lf 1286297)) (lf 16040845519) (lf 3424613) (lf 94562832302124)) (node (lf 2885984291) (lf 15772442787) (lf 1116987274916986924) (lf 9150449851752004452406)) (node (lf 11745452199) (lf 1080995317645164718) (lf 1035951066443415563) (lf 105561572802624))) (node (node (node (lf 352267) (lf 7674737322161552801800) (lf 352267) (lf 352267)) (lf 141300197744817) (lf 3162407) (lf 774704902646890524)) (node (lf 1253401) (lf 48934106488855) (lf 3424633) (lf 1116987274044571692)) (node (lf 98967590576290) (lf 9076870067985174806694) (lf 98964502642699) (lf 100064014663734)) (node (lf 16174686383) (lf 811091) (lf 1080992560946429963) (lf 123153758814280))) (node (node (node (lf 1187979) (lf 12751912982) (lf 1187979) (lf 1187979)) (lf 1035945575865442438) (lf 3211569) (lf 1116978477548388380)) (node (lf 2214830093) (lf 66526426767385) (lf 83571943882776) (lf 1035926877187407924)) (node (lf 11812503688) (lf 1630361895557480490) (lf 131948912001035) (lf 1117010363385823290)) (node (lf 12282405043) (lf 7986667575) (lf 774702703623634968) (lf 9150593984532266614870))) (node (node (node (lf 10805715081) (lf 104464745431078) (lf 10805715081) (lf 10805715081)) (lf 1941707) (lf 3350935) (lf 1008892085149630492)) (node (lf 35736342732825) (lf 6510338081) (lf 864776894657298443) (lf 1053941275965554740)) (node (lf 1351106279510409228) (lf 1957999) (lf 117656804573256) (lf 105559827742784)) (node (lf 1396180759362289686) (lf 17181802684) (lf 963853888912834584) (lf 123153758847072)))) (node (node (node (node (lf 319495) (lf 9150666053121420951658) (lf 319495) (lf 319495)) (lf 105565935550638) (lf 3195149) (lf 9150548914451132366872)) (node (node (lf 1237015) (lf 1071971073275052112) (lf 1237015) (lf 1237015)) (lf 16174948559) (lf 3391851) (lf 94564711465004)) (node (lf 12013838499) (lf 7449927719) (lf 98965106786356) (lf 1035927976699035702)) (node (lf 16040452263) (lf 132507192107217) (lf 1117015862219309152) (lf 1116998269160849472))) (node (node (node (lf 1400971) (lf 999873890375893000) (lf 1400971) (lf 1400971)) (lf 1153027620231151792) (lf 3309863) (lf 810733701544968220)) (node (lf 48930482233353) (lf 122060220711062) (lf 3187075) (lf 9150404814656219037748)) (node (lf 12282290339) (lf 8121098343) (lf 1008906378532012043) (lf 9150666024534118629430)) (node (lf 16174686381) (lf 2023651) (lf 1117024658312331376) (lf 136347495727176))) (node (node (node (lf 1433739) (lf 104463671689238) (lf 1433739) (lf 1433739)) (lf 48933166964745) (lf 3424565) (lf 8486367050803601473564)) (node (lf 12684861595) (lf 14899822746) (lf 83572212432920) (lf 98964502806580)) (node (lf 90068884478223274941366282) (lf 131407411765419) (lf 9060728890) (lf 1117015860944044090)) (node (lf 12282388627) (lf 16577781975) (lf 810731500642664472) (lf 117656200708182))) (node (node (node (lf 14027071633) (lf 11811881008) (lf 14027071633) (lf 14027071633)) (lf 129756332376204) (lf 3522881) (lf 1035913683048103964)) (node (lf 53330676293649) (lf 123710025113761) (lf 1053928081825431563) (lf 8634112153373526245428)) (node (lf 8707709974640019669132) (lf 69826438324327) (lf 126452897726536) (lf 105561572573248)) (node (lf 1107989974220161174) (lf 210015244632158) (lf 864774698050256920) (lf 9150639026026098540640))))) (node (node (node (node (node (lf 286739) (lf 1080990361923141732) (lf 286739) (lf 286739)) (lf 172627285393434) (lf 17248952513) (lf 83569595187224)) (node (node (lf 1466515) (lf 15973466222) (lf 1466515) (lf 1466515)) (lf 14966989007) (lf 3424599) (lf 9150638988642703196188)) (node (lf 123708011454609) (lf 1153045214564843680) (lf 85770362912779) (lf 9150666023434607001652)) (node (lf 3154468903) (lf 132507192090799) (lf 1035945568885194759) (lf 9150548936441364922432))) (node (node (node (lf 1630343) (lf 8191029983444245594120) (lf 1630343) (lf 1630343)) (lf 1581121) (lf 3326223) (lf 1008889887871205400)) (node (lf 118209782161559) (lf 132506252353681) (lf 3309935) (lf 9150593961442522431532)) (node (lf 1351717) (lf 135805726941383) (lf 1035926877187244043) (lf 8486466144289054965814)) (node (lf 62126769446957) (lf 1153054011731837104) (lf 136347495727115) (lf 1080981565829988424))) (node (node (node (lf 11611021453) (lf 93467883945996) (lf 11611021453) (lf 11611021453)) (lf 47833655337027) (lf 3326251) (lf 819740900799725596)) (node (lf 1269787) (lf 53332287348761) (lf 3408255) (lf 8265006135112823734324)) (node (lf 8486322024707295297670) (lf 8121000009) (lf 100064014286859) (lf 117653516124218)) (node (lf 16174817457) (lf 8523817079) (lf 6641530511643681980440) (lf 1080992560946430024))) (node (node (node (lf 927837190414745734) (lf 10335485978) (lf 927837190414745734) (lf 927837190414745734)) (lf 5973286921) (lf 3424567) (lf 85768618442780)) (node (lf 2214846487) (lf 69825364418639) (lf 83571944439832) (lf 1008905279289163828)) (node (lf 1053937981793255562) (lf 1062978719843958954) (lf 105559827677195) (lf 8456536122)) (node (lf 169328347856932) (lf 17181909238) (lf 8855247886883911794712) (lf 9150639020528540401750)))) (node (node (node (node (lf 1204363) (lf 1117021358502264932) (lf 1204363) (lf 1204363)) (lf 12953559213) (lf 3219847) (lf 1116976278525247512)) (node (node (lf 1286291) (lf 13959364688) (lf 1286291) (lf 1286291)) (lf 16040714443) (lf 3490145) (lf 819749695013699628)) (node (lf 1008911880453062800) (lf 7181492323) (lf 1035922479140667403) (lf 1080963973643714614)) (node (lf 11879702695) (lf 1080995317913796814) (lf 1117010363385823243) (lf 1035933474257403968))) (node (node (node (lf 1138699) (lf 9127526408) (lf 1138699) (lf 1138699)) (lf 106115691421873) (lf 3293463) (lf 9150620972045170425880)) (node (lf 7896026202252887867526) (lf 1761367) (lf 3252619) (lf 9150620983040286703660)) (node (lf 11611185315) (lf 1071983720075411622) (lf 1116991672695062580) (lf 1035927976699265078)) (node (lf 106114751783085) (lf 1153054011597390000) (lf 1117019159478976523) (lf 1035951066443415624))) (node (node (node (lf 385035) (lf 1071961174314958860) (lf 385035) (lf 385035)) (lf 117661570228358) (lf 3457325) (lf 85766739279900)) (node (lf 1286173) (lf 66526963769417) (lf 702645113813434392) (lf 963869282075738164)) (node (lf 96768164659336) (lf 1630363545429098570) (lf 6711361547) (lf 136347495497786)) (node (lf 3691421747) (lf 8523800663) (lf 9150287705672744402968) (lf 136347898544200))) (node (node (node (lf 3288604689) (lf 12752044070) (lf 3288604689) (lf 3288604689)) (lf 15772278987) (lf 3440955) (lf 85770363273244)) (node (lf 6375596055) (lf 123710025162959) (lf 85770967138332) (lf 9150593965840568942644)) (node (lf 1351106279510458404) (lf 1974509) (lf 1116998270033264704) (lf 136347898544186)) (node (lf 103366241173668) (lf 2105581) (lf 7896026202248525037592) (lf 1035951066443448416)))) (node (node (node (node (lf 872488965) (lf 9150639029324633423974) (lf 872488965) (lf 872488965)) (lf 12684992669) (lf 3383707) (lf 8486466127796380549144)) (node (node (lf 1482905) (lf 999907981678854214) (lf 1482905) (lf 1482905)) (lf 1712209) (lf 3457381) (lf 1116987273641410604)) (node (lf 2886000675) (lf 128658297348258) (lf 94566456066059) (lf 963870381587365942)) (node (lf 12819226795) (lf 1076488969238724782) (lf 1053965465221333003) (lf 9150620994035402981440))) (node (node (node (lf 614411) (lf 891787498916200456) (lf 614411) (lf 614411)) (lf 106115557105825) (lf 3211559) (lf 9150359765465805717532)) (node (lf 18143619768329) (lf 52232641372183) (lf 3449251) (lf 819754093060210740)) (node (lf 1368103) (lf 7584145509) (lf 100059450884107) (lf 8855473083357955145782)) (node (lf 132504104607919) (lf 811059) (lf 1117021358502264843) (lf 126450683117640))) (node (node (node (lf 1187975) (lf 10067050518) (lf 1187975) (lf 1187975)) (lf 5436416071) (lf 3309873) (lf 85770363158556)) (node (lf 10805813403) (lf 14966939803) (lf 864774700399067160) (lf 1053941275965325364)) (node (lf 1400875) (lf 13355938164155175485482) (lf 136348502523962) (lf 123152013983802)) (node (lf 12148170915) (lf 16712130791) (lf 7895981166252251250712) (lf 1035945568885309526))) (node (node (node (lf 11879456905) (lf 111062083518506) (lf 11879456905) (lf 11879456905)) (lf 1663117) (lf 3375425) (lf 8486511165991677591580)) (node (lf 53328528777241) (lf 53332690018337) (lf 963856091224653852) (lf 1080962874132430900)) (node (lf 103915728511117) (lf 62129856929895) (lf 123154362794056) (lf 1035933474257174592)) (node (lf 105015642742935) (lf 1720444884563640414) (lf 83569595072536) (lf 8855473106447699329120)))) (node (node (node (node (lf 581639) (lf 1117021358905032810) (lf 581639) (lf 581639)) (lf 12886466742) (lf 3162383) (lf 1008889886126374936)) (node (node (lf 47832447000599) (lf 122058542137432) (lf 47832447000599) (lf 47832447000599)) (lf 132506252353743) (lf 3441003) (lf 1035922479140896812)) (node (lf 15235063971) (lf 6912794663) (lf 98960878764043) (lf 1080963973643829302)) (node (lf 16040583343) (lf 141303419363537) (lf 123153758814219) (lf 1008923970718318664))) (node (node (node (lf 1663115) (lf 7453178237092054122508) (lf 1663115) (lf 1663115)) (lf 1153027620231151776) (lf 3326247) (lf 8633886960198017777692)) (node (lf 10805780631) (lf 135254830145686) (lf 3219847) (lf 98960878813236)) (node (lf 15503515811) (lf 7584145481) (lf 1080963973643681803) (lf 1080963974583681078)) (node (lf 106114751766673) (lf 2023603) (lf 131949851967499) (lf 8456536136))) (node (node (node (lf 1695883) (lf 999903580947988502) (lf 1695883) (lf 1695883)) (lf 4899528713) (lf 3473717) (lf 9150449837458353291292)) (node (lf 12684894365) (lf 1654938) (lf 963853892201398296) (lf 963869283015376948)) (node (lf 129204227498147) (lf 129207851638955) (lf 8456192011) (lf 123153758814266)) (node (lf 819754100241744018) (lf 16577781943) (lf 8264952076524132401176) (lf 8634112172065223917654))) (node (node (node (lf 14027202705) (lf 13289111622) (lf 14027202705) (lf 14027202705)) (lf 1695823) (lf 3547567) (lf 1080949679992897564)) (node (lf 106113677893785) (lf 141302345375905) (lf 1080949679992307723) (lf 9150620987438333214772)) (node (lf 8707709976289488437388) (lf 69826438324271) (lf 126450682888203) (lf 8265105220901695832128)) (node (lf 1107986125593821334) (lf 17249018097) (lf 9150449835259330035736) (lf 9150666047623862812768))))))
set_option maxRecDepth 524288 in
private def p15744 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x210c428807d02210fb61ff83f4876f25ac2d785a1076e149c04c84fb07da1004170859487db25ac1f685ae876f00c401a812b02e61134473847f03ce0edc18c497988c2078a4bbc0f1060925d6138894092e7101c0e383a692e310141fa496f839e07d24b6c27105bd25ae2bf83470b4125a604280cc92c325844b3c46f12cb239c493496385c60b6a1a9c37906a5258601980350411257e081823e92bb09c416c495b87c2029c15f495987e60fc41d24957880e071c1214955832e08824a9c40707e9253e0f283b307c9070e01980350426253a0d8c1b10385254647d822a82e3069c0b8445188a205ca4a7c5510a4e082e0e8820a929b00dc01a8354929706e411e4949896a0f921aac30d06a908960cb8224928f0c441b0494585e20b624a1c0890199043e46688e5021d250617582d8927f021406b80cc887705ac08a843a927b01240714327862a0052191c323064e0f0a18bc36b120d08e618b83c2846f08e411b83f4846b08bc11a83f4927707540f7493986d60d9a1d1c8f704510e861d183a107e90c2e18583188323064448d493786de0fd2483c39507260c441b34385870a019a46bc475087d02ce04180b291a3060c18e839b0701067e0cf88d091470c44198477f83a20812260c1e3097f116c23c8228897b016411044b791c604ea046c08d095704c400a44a986ce0c5409a44a791b204d203ac075005910ee0c0843b019112961b583f48943067c033449586da05ea085c07d0215124623e822a881f118c22c420187fe0fb20fcc1f9077e080200ec0ed081d000e00e80028833060c20c40ef81d603ba0aec8d7057d039e3bf88a28003039c0004029830e00a2064c03502b9028e01980c8808700c4021401b8036028a135c03704d50eee25b83ba890f12dc2434467896e119a23fc4b70929112e260844a800f12f4003447d88fe11f2239c47f08e5118623f846088a311fc228448f8922123a24dc4ab0941125e255849688eb11d4254448d88ea126a245c48d094d1036252848a801312fc206800887cf0f5c1f348bf804e22fa0a3c025028d059e01e816682c300f40b04163807a058a090c03d0241059601e81648163008c05840b3804602ca016c021005902be01180ae815b008c05640cd80760332129c02704a5093e013824e914b0f5c483442d804a229205fc023017e10b249ac0830157008c055493382e6117c227c4ab089d238620488e0923f100445cc3d907cd0956204820f116d09060138254847709041f8823a890311d42404423807a22e219ac291066904ee00e813a80a7108c029491b80fe0a1c033443d8366019a21ac1b500cd106600c8418884f00e401f827c883f01ec03341c38386019a0fbc1f70449106e15083ae883306ac21a891a82730a94033406b884e014a003c41f00a5000e48f813a800302dc035818300320004246843d0272001c00184188003006420d842f000124c608d817a925f064c1d2422d91f608b2496c191044103be0778915040e24ae263846d898211b2494c105061123ee25a847a88d723ec23544b5896e12d2212c42500a5249e0e881e4920308a4480846a921f243c0f14925879e0b941fd492383a2078a262c1d3040d130e26284c3122912be144806688830744491442182ba014c2108440887312bc21c492383c623c41034469898a11aa21dc441087606a220ec4bf083910de23481a8882f105c26183fa805300d400e81170052057421b84bf0881115e081824288230074014404b8072012a050c411035100a608b813a800300a400080a0887712fc22a4433807e0a0c033442b895e10aa208c41108ad103e00d840e886312942194421897e1082207c08100a610842078431019110b604180aa885310b4252843a883302840148429097a106248ec03d123924860818306893b130424e491f887a014c2088424923b065c0b1491b822e04e2234c05308a612f420f4415882a11a2478c8f108d501161088044923323fc486c90d0985245e05381fe922b0f1c1fd48eb91d611aa489c1d112230f940f2890f8966116e260845a921b105c25883e491eb23d4110490b87b6242620183e8920f0ffc1f34905878e0f92481c8d90029240620b847691ff0f441fd48fd81f608aa47dc41708ee08aa47cc22b03ea23de23b8463898a118a47ac06505e5117607c822a88271174115841308f523ce26188f1898a1162477c1cf03c912b604f81f4877712b41dd48ed854a0eaa475c4c509610a9e153830891d3104c23381f48907131424148e7896e11720dbc1cb036e019a022c101008a038a41dc3d103e520de41a883b04ae20da472c40107d920d6130825b1069238e0d48435886a12f422948e1841e0fd246fc05b02150946013825107ba093a46ec02100ea030c01648db80be018c00a48d9823a047c1e148d787ba0af446ac02705160942469c0270516093a468c29500cd233e1de82be919b100c1f648cb87ae0faa464c057021d231e15f82bd07ba231614288c3804e0942460c02100f200b245fc285049d22f61e582d307c922ee10b83f4917306640b1412182420582249c4c1092522de1b983f4916b0fe4459c4b11163131426148af87920b341f248ad88020fa2455c3cb07c922a61d981e2914f074c10248a5824206540a3477f8efe0b1416487728eff1dc4167877e91471e1c3c582c30ef5) (q (ReplayFast.packedGroup 6 0x76400a4a5d83b62972526c02500c2293252ec1dd002922d61e388b4911f0f1c4474a5b81960b7a52cc3fb1256082252bc08f0029295605381f89233246410443fd840a24ac1fe4a5388ce1322528c1dd03f5293e4e98922949b008c11081f891c30db44704a4b87ba0cb2524c0ab0581291e3b88713013e17ea3f5c3c707921faa39fc3c707961cfa1f4c40107d12916357812b0dfd290e016814a94831c1c1a286da869f0c341a74a3f805a054a51ec33b103107be25581ee94771acc0958706947326641fc42a387ae22b214dc2a30536019a51bc2e3082d28d6095893294670d1c36249ab87ba26aa4fdca0b0029130e1e384c292f3101c4fd4949924a2524264493392f2168248bc0fb10d920060e7893282df06840b747fb87c2245a206c22b11f622ba029c053081a0ba23fbc7f70ff62002518c8ff11e6276a499c12b126527064e08a2f861a0d42516c1cf0a4f23f429381e49457016c17948b5916a0f92514c37913a9289e1e687a28ff70ddc3fd49339266078a512c1371447073c1e581f2918f02fc4634a21851a0bca4bec039007e015402f897c943f0ee426d4a1d85a60b3c2ee4a1b8e020d2436b4a198da20d243764a1785a60b141678602942b0154088887a8c27184c16682d50f3d184e30282c90c25284e0d3822894230f1c488499b93360fe2507c331065a0a4c12747c78f8e0d0c1a487b88f8f20341a387c68983069c2604a0d85c21a1a505c3df06260f0a504c1cf1221281e16487d0940b239c0f34a038f160b8432f4a0187ba0f0a4ffc3470f6926264c485a093fb1bbc1708640939b08ac4cc88fe925f22ac2ca84b105ea2732260c12b098122a647388a8872f24bc1cb43f785ca0fda4ebc2a113ad27ee0e3823c931326240f4492f925e0eba4fcc3df03fd243e095890f115527de1ff83e893eb071c4d349f385420c1a4f8c2a1074910d60e4843493df04ac4ed49ed839e049c0f1428385060a3c1d54397851e0e5a4f5c4910999243e0e7890e93d3249c0f281cf0e19279e07c80f50c3d27961a183470db111fe23f85a08cd70d0c1a3866a93c727843d682d50c3d278616782d30c0d277e1a183450f9127762378949878e252249fc93f060916061dc85808ac30ee42b049db839e079a4ecc40107e908b611683e493af101418049d587a20fe24e9c8f10efd274647983f8937b049c4de432b87ae0caa4e7c8e703d11fde1bc837d0fed273645888fe9397101418349c9853a0a3c4d349c781660312261c4c307c90d5e187837d06ad27164d088aa93870d4c1bc89c18936132c1fc49bf81f216524dec1a102fd26ee1a087ee8a3b0ee428e49b98cda0d0c33549b7837208ea4dac1bb02fd246649583f88b5f0f4448c441980da10620cac3390b5d04860ca8120936700c401a84fd09d2114427c49b18a9e082e0198035041514b614a819900cd05ce095817288a3253409584510945147e28f836f0a5a0d1429249af87820cc241bc345067e0d24404426584ca20da3e1c337068a0d0c3e149ad8f7a16b43db49ab878626a61898014934f101c1d5490d842e0e4620289a2823304640a3438f871e01941c8488f921a0fda444c159114d1f061bd87c0905b0f241f2426584ca097412c888e84c7098c44443b9877220b2001c117000510460c38410934b055c453482d804e0084416825b105d268e1b883f489ab244c26a49a18966228622d88ee84cb099413388a0933f0ef416048398a0203e42b6449385c21402199c3dd10710cbe19983bd065d0ee6013826704be222a15cc3b907660ae21d6c27106c1044e08983ac890b124c24248738826249a260c1cf098120f6031802700460b041794839804e008c1604827804e008c010883d104e0ad441c42bd933e008c01382bd004a224c446885910e60ad41f583d7063e16224cfc063004e008c17983d90581208e41780b91045267647f899b8452266623e84cc801b00341b9813491f3049c0d0814e875b060c00141f781d623e20c5c113031604ea0cdc19b03ed016602d8059072d0ea61d483ef075925161368944932f10141508308932b0f841e1499387c20afa17ec2fd127e0b6a4c8c3ef04de09f24c7c21706e601240bd498d87ae24224bcc97909310b76171803f00760b724c5c105048526161b789849313125c22f44ad842200e401d84ac930f12cc22d8922930b00fc01c82a104f912b608180e287ab0f542564983893611c2068c0d110c926061e5898091d323a4264497f92fe07d24c0c1f507ca25fe20a84ba92fb0aa413e497b8796074c0f2896b881e07d24b2c3cb03a623e243dc0390076038a1ddc3bb0991138610784e090a300fc01d82de90930f6448440d19092034443443b587620ed415c4843824604941e147c1879a0fe22d7c34706861f022d6c33d06820ce43dd44c3898612c223ac02308e9168618683188b2b25444554475804e0af2223c475088d15fe02c8222832f00f40cb80668ad30dac1b1455188f208aa1f4c3db07d1149e473847a8a1f05641bc887a89f7090c0c8830889c306e4121444d86f20fe2201c3ff126d0ede1b483f4838725ac2d783b70a1e0dcc201840107ea070c109846f0aa225942934403876e143c1b9859508060fd410b82e109f5100e2ca83b70a1e15fc4b585af0062100c1ff85690b5a0a6417084fb0092025427080fb05a2) (ReplayFast.packedGroup 6 0x5240fc435186a2260c102492183aa27ea48bc20f13450ede20283b6906f14cc086886a832b065441b8917068e0d044034917906e245c40843ad86d60eb248bc837147924261b7897091e7276c1c3c8f313a90706203837103820eba1c2c3870709241e0de83710835237e46f82f290531024108895e8007061c0014043808620a247cc06f086d23a60fa82b311fd235e0e9809f059a25fa41ec271127111d623a883c8f8708444a94195935a06543e187ca895f0e3c1ca828f06cd111e13784ae835306040d4432980fe111a192c32506520f0a257c36b128d111e0c984ae8293052411d41a982d606a20c4c1890192111c1c04003806a000a014c16b005104ee46b813a90a7259c54941c983920ebc03c815482f30dc40de8178823304640aa482990d620a405d8852919322ac39a48a384320fd2273c38309cd224e36889270e9122361e78a2690eb03ec439486f82562982436c8ab11d6229a431c01110c5125601c803d0929218e0de813490b30fc450a4839837a0e9a413c159114e24ac4ea4823826a055233bc14302a5197622c815908d2229a313c90706c902de43480b710a9180610b887a8b9b0efc4d745c1841e252a198c14306620f040fd45b3930a241a2c8c8d5118a09f21f6c37107d9033606682de85db09b417682d882f3084c09981788b1b28e411544d589aa08aa2c2c103060915e62f4812b0c5905060da814102a5107e20f83a48ae325a416f441f852a107a2b6c3e1014e0b022b2c3111241021604282da8aaf0e0c4a3431f90fe0c7c4374241850a09022a6c901114d15160a1814c8a830e4c45183948087208c05e80b710ad005e00b80428a77020400d45398422038a246c84302c106ae0c081aa87d70f6c1f5443f8cee173407d865c869710041844089811202b2145c28b0481062e18e818b087e12341a545338a661e3430080f70cc114ce299867b01ea189a299c0fb01f21742297ca5d0ff514861c4832c89ef0f641f544f3858a2522275c2d30b290eee1dd83fa89cf0c4419644e5841a24ea26bc3d112dd08de1e888e911fd058e11b8108824b058c0b0812506c1135654c847889270f244894063824e0542005c00b0b2211d42bb80230042018c16282c70b82139c484809511920312031c00b0b22018c179856d004e008c42c400b8aee018c1798493057a135c005852f058a130a005c827057a0b6c2bb8023001613542808545012a035c43184e5016e21b226ac2e10aed002e41383cf058a0b6c0058a970046218c005809b01ae21b405b84d489af0af42bb85210b1a0b8427b854d0a82134e0e88a108927224c2bb44758aee15e4299847507c60af41ed83d90aca14ec2498095151a0b1c5168520892715e446480230042002c062809a88eb15e42bb84d308ea0b8427944758aee14cc24982c5152a134c2bb853309260b3c1f0847505c6161429c8025004223fc4ce84cd034211f40a784eb024e28c2269c5770a66124c16985790a82134c04a84d68a8315dc16982c5012a137a269c5770a66124c16983e108ea0b8c2a084d30aae1472269c09509a5155e01280210ae1150604a84e6892714cc2bc85770a5e124c17b88390a8a17042c683e10a82155c2c4c8ff0abb23cc49344938aee124c2bc85650a6617042a2855d0b1a0b8c1f089cd0a8115162bb82c7012a1392299c5790a6615142c48063055e0bcc15e85770aca015c1708501012a139408889168b1315e429985650a8a0af42978025004216341f085410b8215c64ce88f9146115162bc853300c2009c01282e30a8a15741ed83d707b2088c2c48895063e21d22aec4750b1915162998577055e15742a2456d804e008c44582b710ad15762bb82e5004e00941eb85b30aba222a2b2c5770ada0af41ec8a908a6715e429982e3111a15c423a85648ae315e444685330ae215da548c5650ae30b942b8488d8aee14cc17a83c512a20f92275c45d09d5157618f88708a67130c1e283e50966116c29989270ab915e62bb888d0af22a4416282cf0ae92a4654883b90b092a4654884c311192a662368a92952f02540664a95877215d2549c1d1040d2a462bb857911270ee44494a8f818e1312546c4e705ca137a446c8cd1119224e2ba82e50b0922362bc858d0aee018c013802305e6151442cc88d10b20ad444945458b820b942c6453b8a760b942a245798af20f642c0457987ba0ee42be83b9067215e2545c407126d15de1dc85769513074c0f94a8786e2101c0e083a694d7210c0b3492186d229aa0fbc20d12ad06fe204892081cb03940fb401d806600720d7c1bf035e019a542c213116d2a0e10983f4950301f42574a7f842e22da20fc193083d267e054899e94fb02a416088c3057d29ee1f883ae94f302a40ff40a5814a07fa53bc1d10825283e1ef8143141d0ef60ac877e83fb0f041de81fc94eb0b8c1824a7387be0cc24c8c29d132129c64e8892294df0bac16d47ed84961fb2536c157018e0822535c38306c529a60b5877e94cb04845324a67807e0052143c28705e529961978a4b11a502ae04480aa83b307643464a63815a07fa209c41303c520f641e84749443288416f48c38522230a4b7c9db081e25ba000c857105e21f4438800110d525fe1e3897f120929860ac8a4e94bf0f7c52e83c2942f1d7417287548c27285c30941d98d86056438141d783ae))) (q (ReplayFast.packedGroup 6 0x8c010804300c208cc442400b812e002a05dc409020a08fa005c2b70176002a18fc31f05aa0b2426f431f89b60b342ba42f1804a00840a942bd8812084422b42b780c2008c010810501890ad615b885e83d30684084c21700920dcc0bf40bb812e11d2049c0bb1055018e20286c680c3158410e806101e2009401080970a3a08ac23c845b00c607a2030c5610126018410e80f10b02015c50f810900460ee401380990a3a0bc4166857507c20b0210ec0230042031401180210086287a030c2bd00c208741dc8575021f008c0878855056a221215ec3b900c2009c012822306660c7c2be4093949a024a087c02710fd024e03080570046008411188e509ee15dc15e8093151a044405b409389ee1b5c02b80210126043a36bc8e509ee002a363c371150519ee15b885c8cc30b3448246578f660d143ff448d86c20d9c0cc848c8cab1db41a2874e8ca71f1c40789df103919460188037107d0ade32882b705662252328c897056a227a326c1b102f5192e319876d0f3621243834643922a204a064c117030e0322320c8cf149514b601e852c8c7322ac45989d4858f087c441407f80fe0aa2157c2af0c261ecc163860e8a0b28f451c4073880a0a841d7827d00e60e22280c6130c3a1ea416887d485630ac4159885a877f0efc1e0832c8713012c13e41398c7204e410b86810d120d143364139842e140428283f107e606f41d383af07120e2c09c4639842e1a1410b866d042e0cec34045d191ee08aa2c4c2e10bbd154647788f1098911ae23584c4885f15b4461895a867b297400a83151329060e1f8830106120b8c2a840e588da119c0b681f281430f2c0e9897b03ca116422d846308d211e451184c5045608a40c180e5010202e4037801b02da10bc19e80a08aa303c44e64533873608a2293c21f110913be097801485f303c453a42f1845611e423d845b096a253a0d8c3f10d9606c4107821704260bc429982f909de19ec321865710ea1742277c52705c221cc3af42f1841e084c10b88bb0362245c27782f105f31984170878c85e3084c10b82f10cf6190c32b864b124e07441e5845b12220be42a842f184260bc4293c2e10de10bc6170875f0e5a249c22c845b08d211e426280d3045506c649f82db1176083c10b82130362280c178852705c2195450886408a4f0b8c377875d0cf2162439584ef10921892277c3f10de90bc616f8213042e22ec16d82e311f60fc413b82f105c219040e885890a4e192437a85ce85e31bbc33c887301a6035442041b185e206c4107821709de0b8432644ef85e206c4107821709de0b3c170865889df0bc40d8820f042e084c26982e10c710bc61078213036224fc3a182db05c61bac36341b1927e0b6c17182df04260fc41f981b105e21b5c266847d045228640d08273075d0bc60d8821704260b8431d82cf092106c649f82db05e20b8c16f821710a2271c17089ad09de09c4328864f059e223c1ba83790362194a4e3c93f05b60b8c3758749068e1d5a49fc21712d1245e34582e1100523ee3ae82e10ca923564f28a4083630fc41f981b091770fc445c484981ea21ca0d8c1b1074d1c164ee8a928c7b1b9c31e80f90d911c0e4a889048e0303c443946f58dea15b42b8852911a91bd642886cb08ea18fa375c55d12291b8e09384408daf245437846cb94de0bac49f46bb818e258a214c66b0cfd05b6262820502da10a4208463f811600522f2c0fb0c7d0fde1e783f68b0b10242c24557880e245a08fc11f026914ee1b485568a53076c50544b986de272208cc11902a505b6075853a802f05b400b448f88020c0214bc08f1351043e08789c6845b14a437582970d961bd43818a970e0a08b417286e3091e12e42ca86bb12b6179431fc22b11f627ea25cc5290dd61bd438182cf0dad08b614b86f50e061c141e384b90e0214a437586cb05c208b431f80950bc9123e29486eb052e1b2c07d85e501f2123a37ec37111751bd637a86d709721c0419d88a50df90bee23381f2852f0bec3718705079e14a437582e5052d0bee17d88491435070610881c50202090a03eca8700fa070254bc2e30e0a0f1c14b44b98dae0d1437a43ed842e0fb214bc2970972179254ac0f9139912e629486eb05c2123e04a863e852f2a5414b82fb880e14a437582e1126e084431f4297952a14a437587050d9603ec11682fb0e0508b607d82d3045a0a5a17dc70513ee273435d429781f60b4c482888f09720dd424783a9052e0bea54ac6f50e020d1436b4a9183a60f524ccc3cf045226641fd44fb8812084427d88288a5314a44728a1b94361c0a524c27305b108b60d0822c8a5314a44eb49f3833a054a206c0f5081914ae20289f28a530dbc20285290a560a8420f8308947b28f440c837d103928f61bc837b102d28e640d882106ee207a05bc0b7105512861ee82c080fb0a24107897912ae01f42504a2f86ce0d840cc8394883f107c1d74421806a10824a1c2eb14de25044a1815c918f0c044638304944f0b040418a4891ef23dc0f94491920a130c25d82f50921284617c887293f70b4c48249ad878e26b41fd84c3099a0be424849af88b6249a4d6c2e305ea0b6c06384d492ff261c482496f868a0d0c3e7483987fe20e20b1c2710ae101ee03d816292cf009c0eb495f86f228ba060c0c103f1252e3a480fb0e81252609e87fa8293) (q (ReplayFast.packedGroup 6 0xb340b68610821f101c365810f02db04144cb410f8f56184404f80b110ad03be082823a81cb0bac15f40b9803a1b1c06a809d0172131c3918407122a0b8c17e40b988b61c2c203885b0f8d027600e80d505d210e418080b90c7e19641e58417013a039407a80f90c0a03bc17183fb098e116c04b889281df039407c81d30796043c262846f08e611b423384cd0b5e23a43cf40e583a60f2c11589cd12ca03bc2e8847906720acc2f2816c813b074c1e58665013a179427982f707f608dc19c84c701ca132220bc6670f5a03e42a840b9920a02e420b430185d20f2c202848903a612d44eb82e307f608dc26386cb08b6291c04b88ef0d890bf618282fd060102760e983cb139a16344b285d106720b8c1ba809d056604dc33486410cc512d6301855089131d0430186b7139910e63a8866f087211de17087b488731df4301822b08d611e423d84eb08b612d43d588af0c22025c47786dc85d31c8c32287130d2a0ba4301822a85d311dc45886b7122903be0e983cb045627342c689650ba211e419c8281056603bc23682e9114e122421c84108c0703c44cb416d88da05b2275c0c714dd105e3a0864f137e1d2200ec01d01aa02861088a8a803b1a3c05084eb082e00743b980950bf627ec05cc4df0961007600e8095013202e430285dd0dd60bdc43940b98bca1b444bd80b910e50076067801c8a57179404a8606882f1a3c27581d301aa02841e58405012a14ac2fd88d70ee202643628417118d14ae20281d30d7e14ac04c86fd0c06231c1718237139a1bac05c85dc8c07160436b85d50c0604ac26b82b314611b5e0e988d70d3604ac10346bf8c0e235c3d080990dae1b4a275c0d50d1e02843a086bf0e9202542f9894b09d51afe3a083cb080a02542f9852b059a1d1c04c86bf118e073c20bc1e505c6105c22c40a18f7e1df43a881d3012a184438c82cd01321b744bd80a1017204ac209471983a60f2c48880990db916be0e983cb08ca131c54481f506720fe409b809d10be1eba103c4d70172104a00ec1d3115616bc31c8703130212cc25d828108da11f445382070452060400e46b785c6275a295c595098603c4295468f81aa1c8c38d87130d1e1c642f280950bd91a3e391870b080a025404c86b7121a1a3c36bc8c705c61baa295c2e30a55035606a87cf0e421d3c36b866d05c21ecc3c684090e861b2c30787a90b5b027c0e985ad07a91e36390877b09be11640e9855101ea183c0f280970db51b5e06a874f0e42074c3e780990db6137c22c81e489bf22c423484df11fd16b623285ad046d137e17184de8aa3273435d846a821f031c16d40d581aa087442e810f0dae154446a4743881204144b4830904e60b7a36bc0d50da6043c42e821d0aa3154435d86ea8b5b0b8c23684df951e0b6a00ec06f0039035610e810f10a2065442e80d5041a025c26f83430c1a235c3d383dd0122289c4b3802289bf035404b810f043a21743dd860711ae1e842d684df0f1916b62d788b505c60de44ae87b881ab043c10e885d0b5a06540e983cb01321b5c4dc834301aa000c3a185d1139a16344b2813705c60dd404e82b30c821e9a3a1c0f5012e183236bc099012e1d0c4a186d68b0b05644af44df88121b2a256c4091315000e0e983c70c7222ac2ca84b3096212ec2d780e908da118c23e8281114e07cc114806f0005040e08184ad09be161242fc3750c81043e087871a90bb1efc4b787cc82cb210c0b241cb839623b242dc20d126d21061068908907f0b843024839859a1d1a347c6b70d1e1c2c41c812b130d20e639085ed115e1c5a3e3c9270d6d0b4e33685c905a619923c6c7bd0ebf27843d64085810a026a3a1c7bd0e5b1dd433387a1081a181a37ac0f512a11bc617087b28daf199c17087ac8cb3196417087728d8f191434ac2e10e3118fe32782e10e910d560ac8354837706b40dd80668b031b6c2ee82cd0d9d15f63de8607059a1e822bbc3430c1a0b4c3d845758e161a5448786be8ac3210c0f7447f88fe11ba28ec51d0db507be10b81ee80ef05440a680770059087610e874e8327064c4f9452f852e0cb2296c29b0611147609586a0887b071421e450185c219b2005c00b0a590cf6005833c89f7002c48144ef801613ba271c00b0c7d0a5e005829689bf002c27d441f8016107a03ec00b00f910d6005843489b7002c4d444cf801626aa255c00b0a5d11d60058920870b002c1c24433801610ca194c00b0651115e0058a5e887b002c21e41af801606ba1e1c00b15010ee60058a668667002c52b41d78016075a14dc00b05350c9e0058a5c863f002c25541978016065a046c00b0119067e005819e8323002c0c842f18016246a0dbc00b036d019e0058066802b002c00a42b7931a1eda157c15906a108d611481570342263a02bc20d037204cc02b421d8e960d0c3a641ef86e601240be410f8e3e0d0c39040d58ef20d0c3bd406186e220e202bc15511ba090a013c3c3004b002c1934023801607ba010c2af0a0100361b683f48017018446680610046002c081821c801716041788061038e002c00684e30692136a006c2f100c2008c0128021004e08d404c800d02a1009e2bb858105a62212011c05700c20bc40e3802700460b041ee819480af1604005831f0016018402b82f10372012c15b84cf09be0184425810f0466035443542b785e2) (ReplayFast.packedGroup 6 0x17942e540b9814a00ac405802b00fa1e3c3f785e50c5213cc3eb895b0f6e0b8c16784c2814b00ac19c834700fa1ddc3d787c5014a179430440a580560d1c19c87af068e0ce401584f3085e1e8a03ec0e5080e0ba407280b900fa071c20382bb10a2086c14482a500cd01f603e80e5038e25e411d80a50422042a03ec0b901ca101c42880970182086c03e81c7057621441ce828900ce01e40e48153027a04d2060c0b901ca071c11d82b30282067406042bb86de0eba159c851014a0f0c11d40b981720392103c3411015080e18a8362824b04941b240a5880e029411e411f86d20e0c1d240a587e629ea046c1b102f901ee18984e280570f7c0728851028600ac0e3820700fa129c0a6402b81ca01ec046811f040610a4015824d014a179416942038406047c072807b011a0b4c1e38905096222c4159837507f10ace14980e4849b17741a385e08407039403d808d023e00ac0fd8202811b00ac0464203943a10a20fdc0e503ef2144202836f0542106c4eb419792ee08aa08fc1e101ca01ec015814307be21441598a4b077e0cbc0fd824d0576080c21a83a903ee09ec1b782a5023e065c32642b380f621441938a01099e0c8c4cf4293880a0dbc4f8428f880a0aca0fdc14314960f7c42882bf0152136a0fbc3a91182053a015c1430ff62954015828f077d029651986c8811b050c1ef81fa80f70394052808d080a103420b836f056601ec4cb40a582860f7c42881c700fa151433b802b066201d40fb81348057071c33b814307be214405282930056136c10d852100cd02360a183df059a105c309808d079207ee0ea81fa811b0b4c046883687930f2427984298da20d1c37343c98d9e0d1c36f42d38dba0d1c37d42cd859a0f2416984f30f020d1c3b842d38f120d1c3b942cd85a610a416684390fa20d1c3cf443988720d1c170840d0cc510e62f28614859b13cc21c83470c0a0b343a444398c26124c3ab4429885227fc3fa4429881a10a41a382e10cdd10a61708682881b214414b8a0e87931df41a3879485a7039416982928663004c0ed8a6283f707ec25e892d147d0a4e0a183df10a207ec19883bf05260e2c0338435005619da169c14307be029442884db065a0a3e1c58220843b050c1ef8a51015a07e2072c489051e0394206894281cb0b4c14783e101ca0d1c1f188510286081c42e821d11aa12ac2bb897f024e01da169c2d307c603941a183470f620b844dc42d381ca0d0c1a387b10ef203941a383e310ba0d0c04a85e50c190a3e24480e506860d1c3d3828f02860f7c07283e310a210a410388d4851f03941a183470f4e03941a187eb068e0f8c147860d09d60872147c43905a60f24067814307be029428e828e887303942148343068e1e9a214c3c901ca0d0c1a383e3082e21743bc860d0dea198220bc14307be214405284db141d0f260728343068e1e9c0728343079210a407283e3011a23540728343068e0f8c306821d059b0b3424943c9812a19ac07242d3891203941a1834707c61ec442e87a705a60b8421442d382860f7c42882d306ea14ba072c3e3032a11d41e483e1082e21443dd840d0cfe039431582d510260f1c21c879101ea1c0a072c3e1014e039223ac3c9082e11d4067894288eb12241a48667081b214414b84568793122420684d30fb211d431582cd07be0f24428843982861d8c48982070ded103626984750c561e4421c867f081a1f6223bc09100290a3e06688d3065e0a3c2a0447589a61f643dd82c910a211d437b84771059134e26984888a3b086c0d980ee89cb041c0e2823a89a70d243d083c909a60f7c1a483e310a2050c272821d0afa244c10386d289d70b3448944e589a610e43a1841689a710e425f834908721cb225fc14307be029429483b9019911d61ef814308ea02960ee80a4896b12fc4914477896222c423b443988721f643dd82c9105a12c4458808d0dee11de40987630c861aec3824439882e040c1a4809507c621742be84390ee9105e18f84770132105a0a2c14514e5023610a8851011a24ea23bc477096a0b3c3dd44b588ee1bdc40984d30ec511de20b809908ee0d241f1875f043a217426986d28957050c42884aa89130f8c0ca4477812a105a21cc905097611f429988b4882f105c33f83490ccd105e170831e840f075410381ff810607fa18fc7ad06921fc2169c2e5058a223a103c31f09c907a609381ee82db049c0f440d581aa0074390810f02da19b437884070e9e074c3e783d10f7a1d0c2ab86cb0c1e1a843d4809f10821b6c4b589ee82db0354050810f803a043c3d98501003a043c3d987cf0ef61d3c39087bd01321b6c2a882f5133a28c40d0812702121472087c01d0f9e043c336878d0e9d043e087801d0db6035420287cf0ef61d3c39081d30f7a149c04a860f0dfa1474103410f803a1f3c3a780990f1a19b205cc36f12e502761c18972803b007406a809d080e02e408782d302da18fc26f845905c2216c449416d81aa007404e80b9021e05b4203841709be1d0c365845911de21042c0441b883e265a20bc4070e861b2c41c85f285a7035400e809d0172043c0b688510cce193c17e82d3012e18ec03e863513de0c0626f845885fb101c174c1c705670dbc20d416d920a12c426f874b0c7e155c4208574821f02e406a809d003a19bc23b810f080e05b436587aa82db)))) (q (q (ReplayFast.packedGroup 6 0xc7e236877e862b214422b430387720b62174c2f3050e0a541d542cd8282026a11cc8d904710afe0ab886c84cb03e42354259828627e405484ce826303941d740978c6e0b8435340238132008a048c24b0c1d01de3f687ce804704c4048809700ee008a0c9c193101d085619d87f8821f043c3444213802a020c15f40cd87be050c2734077819a0ee409e8076840709c406641ed852a28ba0f5c19d0989072607d80f50cf10676063896c81ef03dc0cc80fb0cf106662ff80f70cbd051e4a28271145d0466171895c821f0b843ff405b862215a4090832c80970fdc2e74023812e016c100802303da016c1f883f300960724016404b841a008c08781ed0232016c109821507e20fcc0e4804b0b22099413985708233008c0f6809100ee04fc1cb40b7862a046202dc131016e23940cc820d043e0f240cc80b70046084c1f9820d012e067403b814700b610b41014199816e0834151810f004602dc151820d033206761f8809711ba0d620ccc21f03d6025c058809304c5064e3b281590d5902de01181ed033a0964011820d043e084c10a8097012204340588199071e0c7c05b830304a615c41398193077e0b343fb82c305d2186a18fc02d145625a416d419980ee10b40cc419d84b2008c1f888b9032906661f98377063e06740cc425980460fc41f38259041a087c04b802111090966106802307e20f9c0f5c1eb0662096208cc025023200f418f425980ae07ac1098a0101220c4c26d88db00ba09621acc8c1061109661c98258844701941114259807a087c2dc85150ab6171428785bc8327226444e8259106504661c7802506b60d6402e837e80b7064c1ca805b02310bee1e883f905f61322208c7c50f9e0ce43df440d8b42194a0a3c155028e05420b0c36b127205841b040938126221207bc0f701ea1e2a1fbc62501f217fa1e1c2e10d09098e1e1826287cb100454243c9871e015c282888687870d241a3862a84bb09741dfc89b1062096444a43a98b9e0b8431243a58aca0c4429d838314c90e5e428801486ff0c7c46d839485df288416d429b85c21a020dfc2ef053606fa1bbc36b12fa00920cfc19f134d0cc61888a0086471d8c409862b0e62235c3ec42638c660d1431640218042184c1314199895e0d8a0b0c19902c10c7e1b18365007e0092181c83f0b91098e13182d105861872131c62505961f5212ec83504ba098a174c6170bae17bc2fa830f06ee01f2169c61d0faa03dc33942cd8c32182c1618622855f28343fe413190a204c423b41d785aa0b2430a41cb928229bc175894304e6075a0c7c4db08ad063608481ef031a29aa0bec03d007205f20a3c18f028d01a61b781ca802f01a400b42a58066194214ec3cf11d106b61b980471369059e0bf817d035a059a106c20d004721440488022847f0de41fb41d781ae0c0a011c1d7004505e6204892882b7083c0dc84ac8267073c387409381262152039c92313b61c3202bc07300ae1222039c02b00e6007203ec1d3055d01ce039805702660d041a3802b0e5e056c16781f700f904ce0158179026606f4216814c83f70bac463407381fa015c1a383410de6015c1a0834900e60d1c403407380ae01cc0fd80c106820d1c015872f07960b4c1f284b308b60d041a3802b0e5e06f44f6810883f701cc04a8341068e015c31482d506820d1c02b802b02b61cba039c0730182015c1a083470cfa0b8403e407380ae0d1c1a0867d05c201cc03e415b86820d1c02b86a9100a08fc3b0405780ae03f6015801d87c6007202bc34706920b3407e81fb02b603f41668349068e00ac40680570f221cc42d185a502d20a94409405780561cc439f840900ae282437b415b859a0d1c1a480fd02b607ee16482d50fb218ac04a894282b70b341a3829c81fb0b341a48347063600ac4068731063e0b3c0fd816905d21e443b188ab097611f42588463079621b42ca8a890452056c20880fd11c50ba61668349068e204c1a4834700561cc4174862b117a12c426f876285d30d241a381b9059e00ac39883cb012e1bdc1f281cf096612c422d846313da053409b81f283f70b341a3831f059e0d24015873107960f94259846d03f50b360fb82e9059a0b4c015852685d307dc19882cd068e025c1bf834700560ba41cb832313ce16521cbc65b0cea24bc341433183ee0b34198437f85aa0b3c30f433180560d1c1748331059e1b9c3fa81cf03ca116426f8756866300ac1a382e9138a1b2431e859486470b843c442e98c8e0b8439442d3859e0b541a380950c3d0b360e3840710a20dbc1d383af07160392162c3c707f1010606380410a710a9631c82a509850a4e1ba8292854b0dfc15242b3880a0e9a152c8ab097611f431c82810b2a08a407488f8853b00ac1f1801d0692194c39886ab0ec608fe45588eb111107ee1a4834700560f8c32987310d5622243b141cd89b60cb202dc05b039906460dc82bc82a708fc1828191061105061f08a7c821710fc07a80f90c410396152829d00cd0306202890681730d0431440a5920a12ec23e84b308da25fc5348228805707ec0154073880a0a4c1b782a1072e01ca03ec347137500ae05280b906821eb405c8341014a1efc03e80b906820294295807d0056029417080c0805700ac05c8341014a039416287a081cb124403e402b805610ba03ec0b90682029403e87748183) (q (ReplayFast.packedGroup 6 0x8ac11480f1034224f408480c70dc502d620386fc815b1da405a80ad11c21fe41e180b50aae02b44708146815b20240828817015a1ce440d850507a20fe4263846d093a0d3c1348a8f05bd04162ab80b5820a1a1405a811b12ea1da401186ff020a02b439c87e3024a1d0c317412591de11642318a908237008c37f86af015a1ce440b87690cba23ba082c101020a1abc08d845908d20f243578817077a1da208dc809015a27bc39c41058142051c05086af015a1ce440b87691036141441340ad815a16c41d540ad80461bfc34280ad0c5e1d0c05ac2e10ff102b634281e10b6202d417080ad0ff1040601186fe8033006433d40ef804608b2062c6ed066e1b9a05dc5e10bc60cdc2f340118046004442880ad800e06fc1df40118022086c0ad8105015a00fc05d81c7018a0dac09240c580be00fc01e83168177017c01f803d082216cc09240ad80220414204821b0a59004620484e50b82031400880bb020a03bc1f981b310a210f40568125086608f2056c329052a0c1a008c023000e0044007803f015a07f40b040c58202029c08281490189040641483be81fb040407e87ca8223274c493410d813e0f5411b846705c611ec0cb410187d6040408684f701d504363a688cd043e1f3438f81d3110a0a7422c88ee82170f440f98a5311fd041e4f589248203008c36c40eb8202020e3d080eb0f461eac4468747020e0ce43d483370f4e0ffc085812b14c229c425a87a506ea0684041410b81d61e8c19b87a70d3603ac3d187ab0e8e0ce43d489f700c21c5c1ba855d13a9041e07587a30ee2233419c87a881d7232c075410180461b3a075c0eb02161e9a075c101070603ac08381bd020e0a3c3cf82e107da198a083c7ab0f4204041ba869b00461b3c095810711e61c5a083c02b11961ea2080c1070f521e84136810d0f4e0334080410d820e042e3d483430f41041e08087a107ae0c4401186cf131a0cac196877111a6050c4a3853b0e2e0db43d384c10d35040646580eb80ae1ea206cc0df04310246230892681130b944cc40878f5a03ec3ba4085805609b2041c369074d0166095805880eb04ac185405980461af2010c59d0fe6008c3778083002a016433c8085024e13bc08d80210d4e1cac0e78a350cae08542b287fc80b3020c01186ef0fe6025403a872b039e008c37780590d4e28d432b8215074a1ff202cc59d00b102162ce8083002a008c067809b010a126423080870e560c9c4a44087804623bc37740858b3a020c00a80230dde1fcc04286a70256195c10a85a107ba04fc3fe838303990216041859d002a1fcc32b8215037a04fc0a6408380461bbc3f98087010a049c09580830d4d02164c487fd06620852041c08b036206b401687f30cae06f40aa407580461bbc3f9859d07c20c9c03a80130106050410982c10662050c14887fd1312049c09586a7036206ec0d68a4280eb008c37787f30b3a026c03a86a700b3016432b40758256008202cc1bd09de0422010c59d067a26243fe401985620ad2000c019000e00041ef8393071201d2000c019000e0164010819503e202240fc8221097a06d401681110001016600c83db07260f6c199805880eb022418188f503f1016604d832703fd0066015801913ee001c0a1813d0042094c445833300420434435819905a60724048810a8033050c1f58194802f15e42ec4007802e001c0e2802c800f00640038059081213841ef8393026a1512036c2950669005e00c80070812016400b8677045e054a00cc017000e242c02c8409043600642088195054e067a02cc007002e041c1198a3f11ba005c0038409046608c409e88b71045005e0038409002e08ec0d9830905e20c1200bc21d11ba001c48580170033071c0ca40178812170400b81f9029602b40098134802f04f441140079216008402c8211010a001c1cb8194800f086c1088407038e255c0e08067000e01d4417400784fe21f42038399044e001c43c8a7f080e040448e400780da006406781f1006a10640c081ab10e21154229819b083a001c42b801701d6212c06c8866810b08744bc819480b3242c01083f7032a101c0e3888504360214270841105d2257402c408591be021208bc117030e1082121c3e1070908f61468306833f019c14f819f139506fe15e81b3037e10f20bac4cd124904061088243047a040410d82828083117c22c844f08d205d40208a92870b077453c428386d2019c1c28283024910461f783f304850efe01183bf07ef0e2404d43ab81420ccc2948194828f0dac0a383ab00150f26204821109490efe08182cc828f0dac0a383ab92da032c05b408981120bba1cbc3df072600541c4c1dd01060e5a072c271091901661b780e5071201644fa438986de039403384b90711002e4ae83ad107a28ac005407780ee206a10ac2150f6505de1b5895d04e205da1cbc14313f109be1378124872b00f401c817a8727004c0ed813d14c50d86300808f066613bc0af81ee84fb04d408d84a883db032c4b6417783da0d820a3c36b028d046608c88fe808f2614150840506d609c4252827d008e05dc1c283aa84db0d1c00e4069854226141b78069134e0e2413681b68267074409942bf857e159214ec8b108c60a721c7c1b104310dfe1b4809c86b7071c2a2420787c610441a3820680d3101c03443598046129a085c2270215) (ReplayFast.packedGroup 6 0xd42ac820b08e2113c0b98513005e00340f6802500150176170859a807f0dac4d9403d80ca09ba01dc1c7080e0aea016c21b00cd004e01e803f00ba017c313400d83620254006802d001e00ec10f882b110a004c13380008027087c442882b012602f405f8012807706c4006808f10a200544a28187009206bc013402d91ba00b403880e2807302541ec808f119a02640d881450802216405b84fb0ac1003601d808f01b600341ec8145002a13ec1f7808c801b0264047803b001e003401c83dd09b628040ef811d031900e601c8194801b0034047803b004a026c0af80f68137025400780ab011e00ec012836d06ce0bac0ae400d811e00ec012836d012a003c055800d06ce0b5c0ae400d8362003401c840b01ae003c11289b6807306f4047837101b600ec0d88015004f24c40bf4013843e21a2007c00f002600e401383e10471003e01c809b001e096204dc1b1116e0dcc01c809b099e109c1ca83a112fa0bfc43d8140813700e4217856d064a1fea009c013014e0dcc04d401386e6004c04dc1b102fa00e41f082c1132609644614013836205f41f080a9002a210c0f7802300250236421808c8027004c04d403983b607740c180390029060e0e581db004e07540ee81b106e600540b3897d10c60e52013c0270782076c0ee80f6829703ec20940f786da0ee41b3803d002902de00a8a150135009e1f0899501ee009c1b681bd016d009e0d88495004d03de0478012809703dc0254145836222da009c01300460e24166413d84c60002009c013001e138a08bc0230dc1042603e82cf140e01f2080c2170019006e2fb85f9068e000603e801b0002018610080fc8037021430740018002183c1a1807c800300044c68609066e01f2000c07d00020cdc3044001863617ec01180bb0002184403e84c10baa04041e881cf00c213642f9839b11e6006c1fe802902150406030860b06da0f4409e899b045218241ba847906220d8c23689a50be500062fd80010baa069c01180bb0be617542fd80f9896a04ac03e40018bda17ec01184dd0be603e40d883e9000103e6030860b06da02ec4ec860505c221cc2e480f106c1018607c807d020201844c685570c120cdc07e40618c2203e403083cd11961822030c0f9004602ec308806101fa045c2f681090b920b841f486048213008c05d861100fa17ec03080fd06f204044cd81a10211045e0868a2880c3184401180bb020203e44fb80610bda0dd44ea810d9142131a080c07d004602ec2ea812b14c217ca07cc34d00ae183a07ac313028903b60aa870681930e3422340c58c961a2205bc311016d028e3bd81a70d41021e3d987cf0cda1dec07c810680fb1d2c06280c90f7e01f43ba81e1010e03b44fb871b07a203d405183ff06de100c15081008147021c4fb871b01461eb2080c95902960eba07ac08707fe086449b40ed810e0ffc3df807d0eea0dc4076866705c21eb41fa82a107d2060c38d40ed80fa034c3ba407d810e155c03e80c98f7a00ac06a407d8d3a032438d807d01da1ee203ec7bf00fa0ada076c1010f7d03264fb8087810e1ef4064802b0e35021e064871b010e242c3ba40c9810e1dd406482e3041a1b4c16d874b018e214a064c1f1010e1dd410686d30f7e23fc263845b13d1028e01186d3012a28b4303408781461d2c06a80c901da089c04c80950da6181c043887281db1d2c06a80c90e36074c3df8401123e03ac04a810d0c0d032633380c90f6e0f5c17088ad0f59031601186d28147028c01180c4814700ac05140c98f7e03f43e084cd0046024436940c58f5a1b4c3df80fd0af61d2c0e882e10cce034c34e81a7026a02243dc80eb03da0cf2051c3e90f7902060cc80c480372754263846d098a03b445384c908ce266c544858d03ea01bc0648081022e110c22282e7085610c405180f50035066621482010ddd03160cc80c50dd1066621488cb0ddd065e3ab81970eba0d1c3a441978eae232c3ac8201066e1d6a058c0b110a9061e13a82de81071b6c3e78083124e0f3c4e840cd8eaa17e404f871080b3016434940bb817617742f383450bc102ee05d85c7019a162205dc197030e08b42f080bb0805065e12685e8830f0fb41d285e10bba0cec2f140cd86de134420282a10bc203342f4848f083e0d2a066c05706860ce42f380cd0bc505b601186da82b7008c10c4159879a266a02cc0590e650556015826d0ded02ee2f5834d01760df42f188a500ae17a20a9ca49091d02ee1a680570bd202ec2ef81530bd502ee15181f70175054e1f882e10b8e29fc2e985db0237056408d40cd819a09b42f0414b83420dd44cd4149881e248a03ec30f06fa01f20a3c35d0845030e06181418046026a080c27106d604041ba895d06ca0b8c0ab88ff1256229a09ec3d306f6266a09ac15906f208141a8847307621334226412594b60052084c3790212263c093815712be2704454849e82370c344e083b306a104061e883f9098e11b40f540ad815a1da2069c92708b2116c2348479046a1dfa056c101015a1e5c0f0811b034204d44918a4f08b6055c23c81250ff2034c4c786af034e0a3c40c413583c204d409e8a45101104f60b6811a826b0784069411b815a1e5c08d8228824b02b43cb845d11fa1a1404a862e81a702b43cb86ff0d0a249c439845908d2034c5494105820a046e4d78478820b))) (q (ReplayFast.packedGroup 6 0x4200805100c60f141ed871d11de116422d88b108f20fec17c822a80c70004456804c80c3013400082a300a21f1202ec04d00a21b54151800180020fac02640538046001a000c001009f232c026400180a21f1438e87af00fa013c3bb800105c219a400680eb124a131c22d88ef00a50006028869f05c219a401186d5012a073c095814b0001014e01186d480a301f4026833700c1013e466804d80fa0134136802b009b05b43a780510cda0134027877b01fa034c35080a301f1014602680fd0e9e1f3c027877b012213343e080ad109200442c1807b062a0352027c7cf041a1b6c3a7804d01fa013c350807d01aa04ac19b89cf015a127c1ef85850f920c441b580e4809f1d3c02680fd009e1f2410687cf06f203540078082809f013c47087b2809f14043a7820d0db6013c350804d01fa160c03e80d50f9e04ac19b8923015a117c24d85850a521f240f68014809f08342c1800d012a001c06a404d82da0134350807d02561d3c5308441033a1f22026c1bd009a03ac028828f009d014601186db0e9e0dc410b810512a61dea027c557010d013600780d4808f1d9409586c2807f017c1794005800a1f5a01cc16300ad00160028039005602b201cc3eb000b1f9439380470f06008c37080050fa609b405684010ea6024426688ff05c61c04182403793aa23fc14081cf08fa118420a82290456276c41d806f01d200da002c72704da02b401186e1000a043408c87df14521f8417083ed0ce1001608b87d70d4604ac023878300721f943eb803f00461b84351812b13ee1c9c023878313de116c23c8459116228c411582f50009011e466803f8fae021405640058b0e1f9447f822b13aa0a04114806f01d2061400240398fc2069c25a8752800b00140294037800a044a004c005001100d6002806a806700142124031800a10da017c0710efd00961b78130803b073c51a401b8746288a00bc0230061004600885ff027a02841d480110bfe005c17e8632802f0e6409e400b84e207b41bb81770016133c09281231079004600d8023017600442ec801708822984063896d0c61004601180bb01a604f40de85cf05c20a3c3124005802200ac012855f00ba00d400e8547114e11bc47380110a9a00bc1e5846515120134002804f0b560ce41a189ef096d009601b8039006600d400e8011078e24641ba802f098e24542598479004a2414114822b03420e6c17b853f0a7a0da41594039806600d400e8011078e24640178465004a0d340028051009e2a2401c854c806f0044136854e804b015c008401d804a00dc008826d002216941a4801c804b00dc008802504da01f402b834106d202740e1402f804611b40178085002100de01580108063003c003402f93621492012c0110056159c1368011802200bc01282010ad6158c1a28566805f00c401b802f007e0b842864031805e00940188035007e011c0b8844911620b8446581c30f82167a023c025007e011c1008598808f0b84017403f91ca0092017c02f008e00bc00884f5006e13a40128031006a00fc1ff84ff02e211242348064807f00bc00881e1006e00fc451403780c600dc2af4063805e00dc2838037004a0b842cf896107ca14d202ec0230a69011e01184ec806f00dc0178162806f00940238037040216d201bc04700ba00dc033808d05c2018a046c033006a08242aa4063806600d4104851900c6065a033c037008e0174105855505c203040cb403780ba00dc01a8471093625341ab81c3004a0f5c17088ad0b25017601784fd00ca11c424d894d09f1011e0178037006a011c17084fd00ce0192023c05d008d01960178033006a0824278405d806e00d41a9849b0996128c239802500660824514819707d214da023c025006600d42a985970412247c239858b099a0f3c1fd82e302a500960178037006a140c01285bb05c2166c4a185c30b1e0f3c02389c30b6d011e017850305c2166c2e189430b1e0f3c019803512ba15641718a58804b00bc281805d0b4e0094008802f076e008c0238218805f00bc2ac802f00462584298402f802201940178037006a21dc4aa8880805f0234017821f05ae024a017c02f0046029c04d850b12c21422053c54912c2146a04dc09b011a0b8c053847913ee02a45098554815300cc01a8a59079a232c0e140a7806600c401a844b08da05c410489f70aa9026e017808d05ae15cc28b855f013600cc0188035041211c4227817113ee16fa04dc21f012700cc432408d85b6023406d8031006a211a046c2db005e00c4090814712aa02340b283d907ae0a2c0e180db109e2114190884c811b00bc1af8147075900e6468831d027500be1f68049042e00bc1b9803905de032c00a80270342026404680930aaa153c1a2854a81272584040851b0112148a046c55f12c214d2038c47302e901962008a7f0022008c038851f00ca2762038c06513b225842a5807106de1552038c401067e0f9c0e140658802036407080dd061209cc1524011919a0042012c5b7129a128c239807080230044012806511c216da032c02300ca14c2008c513002216dc01185310b4e00c401a84508023144c0128031006a169c01180110a6220042a14071804615641058530804b2334012406793060d4a012c0230a6200942db80658ab2082c238849b129a169a012c5a7004614c402e85030062) (q (ReplayFast.packedGroup 6 0xb610f825c802f03fc001803700022144011810500e200b40278017012e04ac4e7833b093e02b40a183df094e012c003835b0486043410185850015012e07e804b14ed005e038802d00460414428801701fa012c439404f800603fc038802d000212fc02740718046041401b83d100b900b6016808680c30b84060402d85c200b2022c0f7072100de03982e100c100960248217001a0dc4012803700fa065c06e80450175013e19d80ac808b249426484cd08fa08a44de89ce806f0124006821701a6019404080db0112041c49281a101e2131c236804e804b02d40068085017a035c06c801b03a2249401784c902ae07a4502400b8016194a007c001068a000a005c025016e01c400580bf004608b404884cd001e0a8420287010611003e01b8045015203bc49280ab001e0292005c025016e01c400580378ca6024c053803681df03bc05440a7812600941b7815b12e1024e04980a7000601140008071004608b4095892308b2137c047833b0156005429480ac81df011401280b7152a0b8c16d8071018e0992005c0d301dd000e001800a808f000c023410f8006285a008c003002101660018058819b000c066404b8006012a086c003021d02b600180ac80ef000c03b402180060082085c00303b104260018a3a820b000c4fe40ff800623ea04bc003012d03f60018a0281f7000c32b40c58006031207cc0030ca903de001813881d7000c28840e980061672072c0030b79038e001856e81c3000c3f440dd80061d5206dc0030dc90366001874481af000c3c540d580061e6a060c0030d1102fe0018686817b000c36640bb80061b0a05cc0030d7902de00187988157000c39d40a980061ff2053c0030b71029600187e68147000c38a40a180061aca04ec0030d4d026e00186988127000c358408d80061ad2043c0030e550216001879c8107000c410407d80061dba039c003100501c6001876a80db000c34b406b80061db2034c0030e21019e001855a80cb000c384406380061cf2030c0030d15015e00186a480a3000c34640458006207a020c0030ce500b60018648804b000c3b5802d0006009400687e70aae207440f85b9012a004400083330b5a0cfc39d8529015900b600182af04aa009600186b10ed6008c116800b0256248c22f8497081a000c005802d006e1024000833b015a16e403482ed071606dc012403780060aba016c003005a028440e402d8006002c19b80ad000616e401680ff006e1cec0a180530486063a016c003004608b4358800b02561dac2dc80370e760f7c0a189230882010406381a105b6011411d829700da00b201bc003004608b4358800b02561dac40f8301124500ae19d80008027085c1b583b700260cca005c8150eca002c01b87da80171d9400587f314de031c429802a80170a6c01186f900161e4c3b280d300461be40288193022101460288023001625d402b896c80a320543ed8765006f0f3c01186f900a20fec01b84c680a3008c37c86bb10a5002e01180510016018a028c22700c1002e106819100a21d9437c81d1102a1fcc40885a903ca1164006800b11621f6c11f880e80a3033c203805080c71d9405088110df2074435685a9102a002c09a880e80c31e4c0c8879304220184484881080c3008c356840904221be4252880f0eca074409a881480bb214c49380c708b228dc16d40578fe61e4c37c80c70eca135407d80950c59014609c89a2807324045494037935e1d92015c0230df1006e01587850f02006c000833b114a0012015c0310f01006e3c38003805609b40288003000200e410f809500c217f2001c01b00a200e4011800300ae000401b8095043e017405d806185aa221202ec05d074a02e202ec2d5138900de1f18001069205544d088ab05aa025409e401b80a2008c00180010e6a1a4435c80570e1a029416a82cf059217c43948725012a0e3c1db8036800700e4000800d0036018c25888b100061cd439289250e52243401bc3490e61006e0068001012a075a001c00106820d2410b800d00a2008c02b805d00360e440848063000612c425d86c1116200da02ec00106921d9c3ee820710260b2415f405184da0174028806113c6018c259845b124e27143864063920a2322030c40903f609b4000805d06920bf4191405d812a00e2028c26d041a000402883490ded0146106826d0002015c1bf83410de5013e0718a6d02f50136168800080670cfc0004031868a0002014c45908b622c423c853307f1006e02b83e301da1d8c099801b0d560db4014401b8e620f8c0768791078e00c44cd804d003500c61f1879101da1d8c39881330062168c1e38057069a068c0d28033009a0b1453884c702d60c7a026c13700ae0f8c3c880ed0ec61cc40188807062202941ba8a4b009a1f6422c82c9031601ca019c2fb0ba2042c140838101d2122c0194031878e015c1a6804f03420694028805d0876052451140298e62168c3c88057005200c4027c15904520c740274031878e0684028818100ba0bec2e8810b050201bc074803080bb04dc18e814d024e29c2028c77f149e11bc0938467144a0532014c3c7069a201c188805102220d340ab836306ea29c401482fa80a30f1c4cd84b50a9a267414081150311013e23d84671445013607687d90e6204cc14e400180460134466804f00a21ddc030805d009a) (ReplayFast.packedGroup 6 0x15000600140048001000e090443f808b110900260028091000e094c04b888a8007000c10f400180020fac00182c6800f232c0004003919a000600380090002002c0018023003200b2005c0090019000e00580010012000c002802300ca036c085802d079e0a4c4e040018012003c00880230002001403280db01760204085892505ca012c26384c908da121c15c820480230024009800f8132005a004c00f00120044009c95d00760a5401e40118012003c00980490202102c4c8803a8013006c009800f002207840058009004a0072004c003061a07840008005001203740368047032e043c02589330632121415c400983a20c34002886f01d6015c04e803312660f3c00f8107005e0eec094812d00de0ab41558031001211540d4401b8022000c03e801b0016034c437808c8037003c0298036801f006c010800f006e009c027803e804f0234001886f0015003e010801b002200140138057003e0684147800f0141009e00180050256298425a84411246002c0d380c708b222c401b802b009e0382010c1f701f2000a00dc0030036243407c401b81a6004606780130022006c022801d801e00a200dc003002603640e8809b0256078c22f849700ea00d2008c01301b2074404280050036000400180d701ce0b94008809b0256078c22f8459092e120c1da83188023004c06c89af098e004c06780050042034c042892501ad000601c8007003a00041228013000a26bc04a80d308ca0044071801b152201c40518027015900e60208039000a037403880ac8083001c009821f012a001406680b08073001c0338245004f03d4199401d800e00740008003004e04ac03e80950082001406e8071015a019c01c84568083001403480cd09ad00e60018027000204ac00e800501ba01c403080ac803b007400081d10006009c095803f007224cc005403f800600c40414039800a00741d28076803b000400180270256248c22d847908b222c400280390882284c53080c7001600ac00e80e08073009c00080030256004c002801b00e200d605681d1002624cc018800b074a0352015c3cf12c60fea013c001000a01b402b808d079e017200fc9990d7600e2000c0010046005c02840018046000c0008065000a036c05d802d00e202b4027800b0526046a000c0650176004c05e800501b6000c00f8081020e0224492806f01e6068c2638071014a000401a849d015a1204029826b005500660278036802700640118027007e010401b800300a6002c007806b0142018c0848012804f0104003820f06e625f402483330372009a01fc041007e0394026403f80820014021800500aa017c16e80e9007e0aa4043889080a7032401d404d800a010e003809500a501061b787c3000d00ee00282f312b900ce04e82e500ad00ae1aa800a8043006c0698040801b008c00b400589ee001400a80030062018c006802301720164021800d09ee00761d28036800b008c00684f7006e0f740018031002a0014005805b074a0dd404183870055001600e84f7001a000c01880a1004601440fb8005004200ec04d8a2d000e0254008401d804613dc0018031002a001400e80ed03ee00ec0108033012a004410f804d1109003627b800d000d00ce27b80068057000c08480ed13b6018a00ac3eb000e214404780150a5200da014c06b0046035406980ec8033040c003401388fe2222002c273000600c400c802301da000c002885104f2004c050810900522304015803300c30c44021c989001500ce22b8063039e24cc0b0800a8057000c189813f01f2008c00181d1124624cc22f800b089e24e413e815702de053a014c02301da214403d845700c6073c51a81e70016116449c846902ae229c0354013802602540034013800a2304009813f025e0542009c02904f609e400c8023000603b403581d10026002c499812702ce085c003401391c2004c0624029805600641398029000a0aa403c807f000603ec01883dd10a20b7c019813f11b2053a019c01501960182015c02900320aa41398a2b05b100a6002828505120cbc0a182850032000c00280290022230449a84a10062018c03980e0805300141428289065e214409f84e28033001c4288005003204fc199401990a2006414288bf04a2003404a88c106b210d40a74019800a0cbc1cf839d07ea00142e68851052e02545398a01011e037c00888c1015e010a002c03704022334049803303e200a4462809f09ee0a1c0598019000a00ac3ec409f8afe088c1544033805208041f58731005600a41f582010e6d00a6018802900660fac3974029806200cc01186f3119a202c3c783d1005223ba049c8e5006d01ce039809f10c2024c4124001848e0002052c2490001025e12b80008127097c000409184c20002045c25b0001021e14c800080e70b2c000407184960002025c2c3000100f61b5803c802f003c0768169002e001a016c00f01d9005e028890d0049001e0018023002e001c1b7897105fa0a3c0de8218800f21440168011009600c403580e1010616b40318023000e0312016c001009600dc00b885105da15c42718529049e022c13b827302f225a4016821f0186034400b808b10a2138c01b85290ae209cc0bc804b05da093c000802d0186265c00183450181013e20282a1023d012e4a18016806f0004056833b0005)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15744 : (runProg 6 (evenMask 217) (s15744,get4 s15744 0) p15744).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  intro h28 h30 h31 h46 h52 h64 h79 h84 h92 h93 h102 h106 h108 h109 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u45 := (R u109 Z2295 109)
  have u110 := (R u46 Z2348 46)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have u98 := (R (R (R (R u106 (R Z2183 u105 105) 106) u108 108) u110 110) u122 122)
  have u74 := (R (R (R (R u106 (R Z2185 u105 105) 106) u108 108) u110 110) u122 122)
  have u66 := (R u98 (R u74 (R u65 Z70 65) 74) 98)
  have u10 := (R u74 Z440 74)
  have u34 := (R u98 Z1712 98)
  have u97 := (R u106 (R u102 (R u98 Z1743 98) 102) 106)
  have u100 := (R u106 (R u102 (R u98 Z1749 98) 102) 106)
  have u114 := (R u106 (R u102 (R u98 Z1755 98) 102) 106)
  have good : Claims4 f s15744 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5851 u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1392 u92 92),(R u126 Z3302 126),(R Z4837 u127 127)⟩,⟨⟨(R u1 Z398 1),(R (R (R Z7735 u28 28) u31 31) u92 92),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u7 Z1997 7),Z3670,(R Z5045 u114 114)⟩,⟨Z798,(R (R Z2501 u108 108) u110 110),Z4114,Z5412⟩,⟨(R u7 Z1132 7),Z2848,(R Z4506 u100 100),(R Z5619 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5872 u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R (R Z1603 u79 79) u93 93) u127 127),Z3384,Z4884⟩,⟨⟨Z514,(R Z7823 u108 108),Z514,Z514⟩,(R u102 Z2070 102),Z3806,(R Z5256 u100 100)⟩,⟨(R u65 Z849 65),Z2632,Z4278,(R Z5452 u100 100)⟩,⟨Z1182,Z2920,(R Z4675 u114 114),(R (R Z5674 u100 100) u114 114)⟩⟩,⟨⟨⟨Z247,(R Z6928 u108 108),Z247,Z247⟩,(R Z1657 u92 92),Z3519,Z4950⟩,⟨Z577,(R (R Z2239 u105 105) u108 108),Z3875,(R (R Z5334 u93 93) u114 114)⟩,⟨(R u84 Z948 84),(R u52 Z2674 52),Z4362,(R (R Z5509 u93 93) u100 100)⟩,⟨Z1223,(R u121 Z2962 121),(R Z4730 u127 127),(R Z5699 u100 100)⟩⟩,⟨⟨⟨(R u71 Z328 71),(R Z7274 u108 108),(R u71 Z328 71),(R u71 Z328 71)⟩,(R u52 Z1835 52),Z3570,(R Z4990 u127 127)⟩,⟨(R u74 Z695 74),(R u62 (R u46 Z2364 46) 62),Z4031,Z5385⟩,⟨(R Z1070 u93 93),(R Z2766 u125 125),(R Z4422 u100 100),(R (R Z5572 u93 93) u114 114)⟩,⟨Z1288,(R u121 Z3060 121),(R Z4793 u114 114),Z5808⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5855 u114 114),(R u1 Z18 1),(R u1 Z18 1)⟩,(R (R (R Z1471 u30 30) u31 31) u61 61),(R u126 Z3306 126),(R Z4844 u100 100)⟩,⟨⟨(R u65 Z424 65),(R (R Z7749 u28 28) u92 92),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u71 Z2013 71),Z3753,Z5054⟩,⟨(R Z805 u79 79),(R (R Z2506 u108 108) u110 110),Z4191,(R Z5417 u127 127)⟩,⟨(R u7 Z1145 7),Z2857,Z4602,(R Z5632 u114 114)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z6783 u28 28) u92 92),(R Z162 u20 20),(R Z162 u20 20)⟩,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),Z3422,(R Z4889 u114 114)⟩,⟨Z535,(R Z2081 u100 100),Z3825,(R Z5298 u114 114)⟩,⟨Z873,Z2659,Z4298,(R Z5488 u114 114)⟩,⟨(R Z1205 u20 20),(R Z2927 u116 116),(R Z4688 u114 114),(R Z5678 u100 100)⟩⟩,⟨⟨⟨(R u102 Z293 102),(R (R (R Z6992 u28 28) u31 31) u92 92),(R u102 Z293 102),(R u102 Z293 102)⟩,Z1770,Z3527,Z4964⟩,⟨(R Z621 u45 45),Z2250,Z3883,(R Z5346 u114 114)⟩,⟨(R u84 Z1002 84),(R u52 Z2683 52),(R Z4371 u93 93),(R (R Z5525 u93 93) u100 100)⟩,⟨(R u84 Z1227 84),(R u57 Z3021 57),(R Z4739 u100 100),(R Z5703 u100 100)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R (R Z7444 u28 28) u31 31) u92 92),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1871,Z3579,(R Z4997 u100 100)⟩,⟨(R u7 Z714 7),(R Z2423 u45 45),Z4055,Z5398⟩,⟨Z1076,(R u126 Z2800 126),Z4451,(R Z5579 u93 93)⟩,⟨(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),(R (R (R Z3120 u92 92) u108 108) u122 122),Z4797,Z5814⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5860 u114 114),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u126 Z1542 126),Z3326,(R (R Z4848 u100 100) u127 127)⟩,⟨⟨(R u106 (R u74 Z476 74) 106),(R (R Z7760 u28 28) u92 92),(R u106 (R u74 Z476 74) 106),(R u106 (R u74 Z476 74) 106)⟩,(R u71 Z2021 71),Z3763,(R Z5216 u114 114)⟩,⟨(R Z809 u79 79),(R u121 Z2544 121),Z4245,(R Z5429 u93 93)⟩,⟨(R u71 Z1163 71),(R Z2873 u127 127),(R Z4618 u127 127),(R Z5640 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z6852 u31 31) u108 108),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1635,Z3443,Z4899⟩,⟨(R Z544 u79 79),Z2194,Z3858,Z5308⟩,⟨(R u84 Z892 84),(R Z2663 u116 116),Z4307,(R Z5496 u114 114)⟩,⟨Z1212,(R u57 Z2939 57),Z4704,(R Z5690 u100 100)⟩⟩,⟨⟨⟨(R u7 Z310 7),(R Z7027 u108 108),(R u7 Z310 7),(R u7 Z310 7)⟩,(R (R Z1814 u97 97) u100 100),Z3534,(R Z4975 u93 93)⟩,⟨Z654,Z2260,Z3988,(R Z5356 u100 100)⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R Z2741 u54 54) u61 61),(R Z4403 u93 93),(R (R (R Z5531 u93 93) u100 100) u127 127)⟩,⟨(R u57 Z1242 57),(R u57 Z3031 57),(R Z4750 u127 127),(R Z5796 u114 114)⟩⟩,⟨⟨⟨(R u71 Z361 71),(R (R (R Z7593 u28 28) u92 92) u108 108),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u109 (R u102 Z1905 102) 109),Z3594,Z5024⟩,⟨Z758,(R u109 Z2438 109),(R Z4067 u93 93),(R Z5402 u127 127)⟩,⟨(R (R Z1100 u30 30) u54 54),(R u126 Z2813 126),(R Z4466 u127 127),(R Z5589 u100 100)⟩,⟨Z1341,(R u126 Z3203 126),(R Z4807 u114 114),(R Z5840 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5866,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1547 u93 93),Z3351,Z4872⟩,⟨⟨(R u106 (R u74 Z485 74) 106),(R Z7781 u31 31),(R u106 (R u74 Z485 74) 106),(R u106 (R u74 Z485 74) 106)⟩,Z2047,Z3783,Z5245⟩,⟨(R u65 Z840 65),(R (R (R Z2585 u34 34) u54 54) u58 58),(R Z4259 u93 93),(R Z5447 u100 100)⟩,⟨(R u71 Z1171 71),Z2878,Z4663,Z5648⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z6866,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,Z1652,Z3501,Z4939⟩,⟨Z553,Z2210,Z3863,(R Z5321 u114 114)⟩,⟨(R Z938 u20 20),(R u52 Z2668 52),(R Z4322 u100 100),Z5501⟩,⟨(R u84 Z1219 84),(R u57 Z2947 57),Z4716,(R (R Z5694 u100 100) u114 114)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z7254 u28 28) u92 92),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1825,Z3563,(R Z4979 u100 100)⟩,⟨Z680,(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),(R Z4001 u100 100),(R Z5360 u100 100)⟩,⟨Z1032,Z2746,(R Z4415 u93 93),(R Z5567 u93 93)⟩,⟨(R u121 Z1271 121),(R u121 Z3047 121),Z4782,(R Z5804 u114 114)⟩⟩,⟨⟨⟨(R u71 Z367 71),(R (R (R Z7648 u28 28) u92 92) u108 108),(R u71 Z367 71),(R u71 Z367 71)⟩,(R u102 (R u98 Z1962 98) 102),Z3615,Z5040⟩,⟨Z774,(R u46 Z2467 46),(R Z4099 u114 114),(R Z5406 u114 114)⟩,⟨Z1124,Z2827,(R (R Z4490 u100 100) u114 114),(R Z5595 u100 100)⟩,⟨(R Z1388 u92 92),(R (R (R Z3233 u31 31) u61 61) u64 64),(R Z4824 u93 93),Z5845⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5852 u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,Z1393,(R u126 Z3303 126),(R Z4840 u100 100)⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R (R (R Z7736 u28 28) u31 31) u92 92),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,(R u71 Z2007 71),Z3716,(R (R Z5046 u114 114) u127 127)⟩,⟨Z800,(R (R Z2502 u108 108) u110 110),Z4115,Z5413⟩,⟨(R u7 Z1135 7),Z2852,(R Z4508 u100 100),Z5620⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z6754 u28 28) u92 92),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R Z1604 u79 79) u127 127),Z3386,Z4885⟩,⟨Z515,(R u102 Z2071 102),Z3809,Z5280⟩,⟨(R u65 Z854 65),Z2651,Z4279,(R (R Z5453 u100 100) u127 127)⟩,⟨Z1184,Z2924,(R Z4681 u114 114),(R Z5675 u100 100)⟩⟩,⟨⟨⟨Z268,(R Z6942 u108 108),Z268,Z268⟩,(R Z1658 u92 92),Z3521,(R Z4951 u127 127)⟩,⟨(R u74 Z583 74),Z2247,Z3880,(R Z5338 u93 93)⟩,⟨(R u84 Z952 84),(R u52 Z2677 52),Z4363,(R Z5514 u93 93)⟩,⟨Z1224,(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),(R Z4731 u127 127),(R Z5700 u100 100)⟩⟩,⟨⟨⟨(R u71 Z329 71),(R Z7287 u108 108),(R u71 Z329 71),(R u71 Z329 71)⟩,Z1836,Z3572,(R Z4993 u100 100)⟩,⟨(R Z702 u110 110),Z2401,Z4038,Z5386⟩,⟨(R Z1073 u93 93),(R Z2767 u125 125),(R Z4423 u100 100),(R (R Z5574 u93 93) u114 114)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z3071,Z4794,Z5809⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5856 u114 114) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1472 u30 30) u61 61),(R Z3315 u127 127),(R Z4845 u100 100)⟩,⟨⟨(R u106 (R u74 Z470 74) 106),(R (R (R Z7750 u28 28) u92 92) u108 108),(R u106 (R u74 Z470 74) 106),(R u106 (R u74 Z470 74) 106)⟩,(R u71 Z2016 71),Z3754,(R Z5056 u127 127)⟩,⟨(R Z806 u79 79),(R u57 Z2509 57),(R Z4199 u93 93),(R (R Z5419 u93 93) u100 100)⟩,⟨(R u7 Z1148 7),Z2858,Z4607,Z5636⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R (R Z6839 u28 28) u31 31) u92 92),(R u84 Z184 84),(R u84 Z184 84)⟩,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),Z3425,(R Z4891 u114 114)⟩,⟨(R Z540 u79 79),(R u57 Z2097 57),Z3830,(R Z5300 u114 114)⟩,⟨Z882,(R Z2660 u116 116),Z4300,Z5492⟩,⟨(R Z1207 u20 20),Z2928,(R (R Z4691 u114 114) u127 127),(R (R Z5679 u100 100) u127 127)⟩⟩,⟨⟨⟨(R Z294 u66 66),(R (R (R Z6997 u28 28) u92 92) u108 108),(R Z294 u66 66),(R Z294 u66 66)⟩,Z1773,Z3528,(R Z4965 u127 127)⟩,⟨(R u109 Z632 109),Z2251,Z3884,Z5348⟩,⟨(R (R u84 Z1017 84) u92 92),(R u52 (R Z2689 u20 20) 52),(R (R Z4375 u93 93) u100 100),(R (R (R Z5526 u93 93) u100 100) u114 114)⟩,⟨Z1228,(R u57 Z3022 57),(R Z4745 u114 114),(R Z5705 u100 100)⟩⟩,⟨⟨⟨(R u7 Z339 7),(R (R (R Z7449 u28 28) u92 92) u108 108),(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R Z1893 u38 38) u45 45),Z3589,(R Z4999 u100 100)⟩,⟨(R u7 Z716 7),(R u109 Z2428 109),Z4058,Z5399⟩,⟨Z1077,(R u126 (R u102 Z2806 102) 126),Z4459,(R Z5582 u93 93)⟩,⟨(R u74 Z1320 74),(R (R (R (R Z3121 u92 92) u108 108) u116 116) u122 122),(R Z4798 u127 127),(R Z5815 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5861 u114 114) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u126 Z1544 126),Z3333,Z4869⟩,⟨⟨(R u74 Z478 74),(R (R (R Z7763 u28 28) u92 92) u108 108),(R u74 Z478 74),(R u74 Z478 74)⟩,(R u71 Z2022 71),Z3776,Z5220⟩,⟨(R u1 Z814 1),(R u121 Z2548 121),Z4247,(R Z5431 u100 100)⟩,⟨(R u71 Z1165 71),(R Z2875 u127 127),(R Z4651 u114 114),(R Z5641 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z6855 u31 31),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1640,Z3446,Z4901⟩,⟨(R Z545 u79 79),Z2196,Z3859,Z5310⟩,⟨(R u84 Z901 84),(R Z2664 u116 116),(R Z4310 u127 127),(R Z5497 u114 114)⟩,⟨(R u84 Z1213 84),(R u57 Z2941 57),(R Z4706 u127 127),(R Z5691 u100 100)⟩⟩,⟨⟨⟨(R u7 Z317 7),(R (R Z7192 u28 28) u92 92),(R u7 Z317 7),(R u7 Z317 7)⟩,(R (R Z1815 u97 97) u100 100),Z3545,(R Z4976 u93 93)⟩,⟨(R u46 Z656 46),Z2261,Z3990,(R (R Z5357 u100 100) u114 114)⟩,⟨(R (R (R u84 Z1021 84) u92 92) u116 116),(R (R Z2743 u54 54) u61 61),(R Z4407 u93 93),(R Z5554 u93 93)⟩,⟨(R u57 Z1248 57),(R u57 Z3033 57),Z4768,Z5797⟩⟩,⟨⟨⟨(R u71 Z363 71),(R (R Z7594 u28 28) u92 92),(R u71 Z363 71),(R u71 Z363 71)⟩,(R u102 (R u98 Z1951 98) 102),Z3596,Z5027⟩,⟨Z768,(R (R Z2452 u79 79) u127 127),Z4070,(R Z5403 u114 114)⟩,⟨(R (R Z1101 u30 30) u54 54),(R u126 (R u102 Z2818 102) 126),(R Z4467 u127 127),(R Z5591 u100 100)⟩,⟨(R (R Z1363 u28 28) u31 31),(R u126 Z3208 126),(R (R Z4814 u93 93) u100 100),(R Z5841 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5868 u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1584,Z3357,Z4873⟩,⟨⟨(R u74 (R Z487 u66 66) 74),(R (R Z7787 u31 31) u108 108),(R u74 (R Z487 u66 66) 74),(R u74 (R Z487 u66 66) 74)⟩,(R u102 Z2058 102),Z3800,(R Z5249 u100 100)⟩,⟨(R u65 Z843 65),Z2613,Z4263,(R (R Z5448 u100 100) u114 114)⟩,⟨(R u71 Z1172 71),(R u52 Z2885 52),Z4667,Z5650⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z6874 u108 108),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R Z1653 u92 92),Z3503,(R Z4940 u100 100)⟩,⟨Z555,Z2233,Z3864,Z5323⟩,⟨(R Z940 u20 20),(R u52 Z2669 52),Z4334,Z5504⟩,⟨(R u84 Z1220 84),(R (R (R u57 Z2948 57) u58 58) u61 61),Z4723,(R (R Z5695 u100 100) u114 114)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z7258 u31 31),(R u71 Z322 71),(R u71 Z322 71)⟩,(R u52 Z1826 52),Z3564,(R Z4985 u114 114)⟩,⟨(R u74 Z683 74),(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),(R Z4002 u100 100),(R Z5361 u100 100)⟩,⟨Z1038,Z2758,(R Z4416 u93 93),(R Z5569 u93 93)⟩,⟨(R u121 Z1276 121),(R u121 Z3048 121),(R Z4785 u93 93),(R Z5805 u114 114)⟩⟩,⟨⟨⟨(R u71 Z368 71),(R Z7659 u31 31),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u102 (R u98 Z1963 98) 102),Z3616,(R Z5041 u127 127)⟩,⟨Z777,(R Z2479 u64 64),Z4103,(R (R Z5407 u114 114) u127 127)⟩,⟨Z1126,Z2830,(R (R Z4492 u100 100) u114 114),(R Z5596 u100 100)⟩,⟨(R Z1389 u92 92),(R (R (R Z3234 u31 31) u61 61) u64 64),(R Z4826 u100 100),(R Z5846 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z5853 u114 114),(R u1 Z13 1),(R u1 Z13 1)⟩,(R (R (R Z1469 u30 30) u31 31) u61 61),(R u126 Z3304 126),(R Z4842 u100 100)⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R (R (R (R Z7737 u28 28) u31 31) u92 92) u108 108),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,(R u71 Z2010 71),Z3718,Z5049⟩,⟨Z803,(R (R Z2503 u108 108) u110 110),Z4116,(R Z5414 u127 127)⟩,⟨(R u7 Z1139 7),Z2854,(R (R Z4510 u100 100) u127 127),Z5622⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z6760 u108 108),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R (R Z1605 u79 79) u93 93) u127 127),Z3388,Z4887⟩,⟨Z522,(R u102 Z2072 102),Z3823,Z5283⟩,⟨(R u65 Z856 65),Z2655,(R Z4291 u114 114),(R Z5475 u114 114)⟩,⟨Z1196,(R Z2925 u116 116),(R Z4683 u114 114),(R Z5676 u100 100)⟩⟩,⟨⟨⟨(R u102 Z288 102),(R Z6962 u31 31),(R u102 Z288 102),(R u102 Z288 102)⟩,Z1765,Z3522,(R Z4954 u100 100)⟩,⟨(R (R Z597 u92 92) u108 108),Z2248,Z3881,(R Z5340 u100 100)⟩,⟨Z958,(R u52 Z2678 52),(R Z4366 u127 127),(R Z5519 u93 93)⟩,⟨(R u84 Z1225 84),Z3018,(R Z4732 u127 127),(R (R Z5701 u100 100) u127 127)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R (R (R Z7353 u28 28) u31 31) u92 92),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u52 Z1837 52),Z3574,(R Z4995 u100 100)⟩,⟨(R u7 Z707 7),Z2407,Z4042,Z5388⟩,⟨(R Z1074 u93 93),(R Z2769 u125 125),Z4434,(R (R Z5575 u93 93) u114 114)⟩,⟨(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),(R (R (R Z3094 u28 28) u58 58) u64 64),Z4795,(R Z5810 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5857 u114 114),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u126 Z1539 126),Z3319,(R Z4846 u100 100)⟩,⟨⟨(R u74 Z472 74),(R (R Z7751 u28 28) u92 92),(R u74 Z472 74),(R u74 Z472 74)⟩,(R u71 Z2018 71),Z3756,Z5206⟩,⟨(R Z807 u79 79),(R u57 Z2512 57),Z4227,(R (R Z5425 u93 93) u114 114)⟩,⟨(R u71 Z1158 71),Z2863,Z4614,(R Z5637 u127 127)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),(R (R Z6841 u28 28) u92 92),(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),Z3427,(R Z4892 u114 114)⟩,⟨(R Z541 u79 79),(R u57 Z2099 57),Z3837,(R Z5301 u114 114)⟩,⟨Z884,(R Z2661 u116 116),Z4303,(R Z5493 u127 127)⟩,⟨(R u84 Z1209 84),(R Z2929 u116 116),Z4699,(R (R Z5687 u100 100) u114 114)⟩⟩,⟨⟨⟨(R u7 Z302 7),(R Z7002 u31 31),(R u7 Z302 7),(R u7 Z302 7)⟩,Z1808,Z3530,(R Z4966 u93 93)⟩,⟨(R (R Z646 u79 79) u93 93),Z2252,Z3886,Z5350⟩,⟨(R (R (R u84 Z1018 84) u92 92) u116 116),Z2719,(R Z4386 u93 93),(R (R Z5529 u93 93) u100 100)⟩,⟨Z1232,(R u57 Z3029 57),Z4746,(R (R Z5706 u100 100) u127 127)⟩⟩,⟨⟨⟨(R u7 Z340 7),(R Z7483 u108 108),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u109 (R u102 Z1899 102) 109),Z3591,(R Z5000 u100 100)⟩,⟨(R u7 Z720 7),(R u109 Z2429 109),Z4059,Z5400⟩,⟨Z1079,(R u126 Z2807 126),Z4462,(R Z5584 u93 93)⟩,⟨(R u74 Z1331 74),(R (R (R (R Z3123 u92 92) u108 108) u116 116) u122 122),(R Z4801 u100 100),(R Z5816 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R (R Z5862 u114 114) u127 127),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u126 Z1545 126),Z3339,(R Z4870 u114 114)⟩,⟨⟨(R u106 (R u74 Z479 74) 106),(R (R Z7778 u31 31) u108 108),(R u106 (R u74 Z479 74) 106),(R u106 (R u74 Z479 74) 106)⟩,(R u71 Z2023 71),Z3778,(R (R Z5223 u93 93) u100 100)⟩,⟨(R u1 Z817 1),(R u121 Z2551 121),Z4248,Z5441⟩,⟨(R u71 Z1167 71),(R Z2876 u127 127),Z4655,(R (R Z5642 u114 114) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z6864,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1641,Z3498,(R Z4925 u100 100)⟩,⟨Z546,Z2198,Z3860,(R Z5312 u127 127)⟩,⟨(R (R Z915 u66 66) u114 114),Z2665,(R Z4311 u127 127),(R (R Z5498 u114 114) u127 127)⟩,⟨(R u84 Z1215 84),(R u57 Z2945 57),Z4711,(R (R Z5692 u100 100) u127 127)⟩⟩,⟨⟨⟨(R u71 Z318 71),(R (R (R Z7248 u28 28) u31 31) u92 92),(R u71 Z318 71),(R u71 Z318 71)⟩,(R Z1817 u97 97),Z3546,(R Z4977 u93 93)⟩,⟨(R u46 Z667 46),Z2262,(R Z3994 u93 93),(R Z5358 u100 100)⟩,⟨(R (R (R u84 Z1022 84) u92 92) u116 116),(R (R Z2744 u54 54) u61 61),(R Z4411 u93 93),(R Z5557 u93 93)⟩,⟨(R u121 Z1265 121),(R u57 Z3034 57),(R Z4772 u100 100),Z5800⟩⟩,⟨⟨⟨(R u71 Z365 71),(R (R Z7601 u31 31) u108 108),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u102 (R u98 Z1956 98) 102),Z3613,(R Z5036 u114 114)⟩,⟨Z770,(R u46 Z2458 46),Z4071,(R Z5404 u114 114)⟩,⟨(R (R Z1102 u30 30) u54 54),Z2825,(R Z4478 u100 100),(R (R Z5592 u100 100) u114 114)⟩,⟨(R (R Z1364 u28 28) u31 31),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R Z4817 u93 93),(R (R Z5842 u114 114) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5869,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z1600 u79 79) u93 93),Z3373,Z4874⟩,⟨⟨Z493,(R Z7790 u31 31),Z493,Z493⟩,(R u102 Z2059 102),Z3803,(R (R Z5252 u100 100) u114 114)⟩,⟨(R u65 Z845 65),(R u52 Z2620 52),(R Z4266 u100 100),(R Z5449 u100 100)⟩,⟨(R u71 Z1174 71),Z2907,Z4668,(R Z5652 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z6878 u108 108),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R Z1654 u92 92),Z3505,(R Z4946 u114 114)⟩,⟨Z564,(R (R Z2237 u105 105) u108 108),Z3866,Z5325⟩,⟨(R u84 Z945 84),(R u52 Z2671 52),Z4343,Z5506⟩,⟨(R u84 Z1221 84),(R u121 Z2955 121),Z4724,(R (R Z5696 u100 100) u114 114)⟩⟩,⟨⟨⟨(R u71 Z325 71),(R (R Z7261 u31 31) u108 108),(R u71 Z325 71),(R u71 Z325 71)⟩,Z1827,Z3566,Z4986⟩,⟨(R u74 Z684 74),(R (R (R u109 Z2345 109) u110 110) u125 125),(R Z4004 u100 100),(R (R Z5362 u100 100) u127 127)⟩,⟨Z1046,Z2761,(R (R Z4418 u93 93) u127 127),(R Z5570 u93 93)⟩,⟨(R u121 Z1277 121),(R u121 Z3058 121),(R Z4787 u100 100),(R (R Z5806 u114 114) u127 127)⟩⟩,⟨⟨⟨(R u71 Z369 71),(R (R (R Z7693 u28 28) u92 92) u108 108),(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R u102 Z1974 102) u110 110),Z3619,(R Z5042 u114 114)⟩,⟨Z778,Z2489,Z4107,Z5408⟩,⟨Z1127,Z2836,(R Z4494 u100 100),(R (R Z5597 u100 100) u127 127)⟩,⟨(R Z1390 u92 92),(R (R (R Z3235 u31 31) u61 61) u64 64),(R Z4832 u114 114),Z5848⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z5854 u114 114),(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R (R Z1470 u30 30) u31 31) u61 61),(R u126 Z3305 126),(R (R Z4843 u100 100) u114 114)⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R (R (R Z7740 u28 28) u31 31) u92 92),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,(R u71 Z2012 71),Z3719,Z5052⟩,⟨Z804,(R Z2504 u110 110),(R Z4119 u127 127),Z5415⟩,⟨(R u7 Z1141 7),Z2855,Z4601,Z5623⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z6761,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1606,Z3390,(R Z4888 u127 127)⟩,⟨Z529,Z2076,Z3824,Z5296⟩,⟨Z864,Z2656,Z4295,Z5476⟩,⟨Z1197,(R Z2926 u116 116),(R Z4687 u114 114),(R Z5677 u100 100)⟩⟩,⟨⟨⟨(R u102 Z289 102),(R (R Z6972 u28 28) u92 92),(R u102 Z289 102),(R u102 Z289 102)⟩,Z1767,Z3525,(R Z4960 u114 114)⟩,⟨Z599,Z2249,Z3882,Z5345⟩,⟨Z969,(R u52 Z2680 52),(R Z4367 u127 127),(R (R Z5523 u93 93) u100 100)⟩,⟨(R u84 Z1226 84),(R u57 Z3019 57),Z4735,(R Z5702 u100 100)⟩⟩,⟨⟨⟨(R (R u71 Z333 71) u79 79),(R (R (R Z7358 u28 28) u92 92) u108 108),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,(R u52 Z1838 52),Z3575,(R (R Z4996 u100 100) u114 114)⟩,⟨(R u7 Z710 7),Z2418,(R Z4046 u127 127),(R Z5397 u114 114)⟩,⟨(R Z1075 u93 93),(R Z2770 u125 125),(R Z4447 u114 114),(R (R (R Z5576 u93 93) u114 114) u127 127)⟩,⟨(R (R (R Z1312 u10 10) u28 28) u58 58),(R (R (R Z3118 u108 108) u116 116) u122 122),Z4796,Z5812⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5858 u114 114),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u126 Z1541 126),Z3320,(R Z4847 u100 100)⟩,⟨⟨(R u106 (R u74 Z473 74) 106),(R (R (R Z7759 u28 28) u92 92) u108 108),(R u106 (R u74 Z473 74) 106),(R u106 (R u74 Z473 74) 106)⟩,(R u71 Z2019 71),Z3762,(R Z5210 u100 100)⟩,⟨(R Z808 u79 79),(R u57 Z2518 57),Z4235,(R Z5428 u93 93)⟩,⟨(R u71 Z1161 71),(R Z2872 u127 127),Z4615,(R Z5638 u114 114)⟩⟩,⟨⟨⟨Z194,(R (R (R Z6844 u28 28) u92 92) u108 108),Z194,Z194⟩,Z1634,Z3428,Z4896⟩,⟨Z543,Z2189,Z3854,Z5305⟩,⟨(R u84 Z891 84),(R Z2662 u116 116),Z4306,(R Z5494 u114 114)⟩,⟨Z1210,(R Z2930 u116 116),Z4703,(R Z5688 u100 100)⟩⟩,⟨⟨⟨(R u7 Z309 7),(R Z7008 u31 31),(R u7 Z309 7),(R u7 Z309 7)⟩,(R (R Z1813 u97 97) u100 100),Z3531,(R (R Z4967 u93 93) u100 100)⟩,⟨Z652,Z2259,Z3974,(R Z5354 u100 100)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z2740 u54 54) u61 61),(R (R Z4399 u93 93) u114 114),(R (R Z5530 u93 93) u100 100)⟩,⟨(R u57 Z1239 57),(R u57 Z3030 57),Z4749,(R (R Z5707 u100 100) u127 127)⟩⟩,⟨⟨⟨(R u7 Z342 7),(R (R (R Z7588 u28 28) u31 31) u92 92),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u102 Z1900 102),Z3593,(R (R Z5001 u100 100) u127 127)⟩,⟨(R u7 Z723 7),Z2432,(R Z4066 u93 93),Z5401⟩,⟨(R (R Z1098 u30 30) u54 54),(R u126 (R u102 Z2812 102) 126),Z4464,(R (R Z5586 u93 93) u127 127)⟩,⟨(R (R Z1336 u92 92) u122 122),(R u126 Z3201 126),Z4804,(R Z5838 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5864,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u126 Z1546 126),Z3341,Z4871⟩,⟨⟨(R u106 (R u74 Z482 74) 106),(R Z7779 u31 31),(R u106 (R u74 Z482 74) 106),(R u106 (R u74 Z482 74) 106)⟩,Z2030,Z3780,(R Z5233 u93 93)⟩,⟨(R u1 Z823 1),(R (R Z2556 u97 97) u114 114),(R Z4251 u127 127),(R Z5445 u100 100)⟩,⟨(R u71 Z1169 71),(R Z2877 u127 127),Z4659,Z5645⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z6865 u108 108),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1646,Z3500,Z4935⟩,⟨Z551,Z2207,Z3861,(R Z5315 u100 100)⟩,⟨Z917,(R u52 Z2667 52),(R Z4315 u93 93),Z5500⟩,⟨Z1217,(R u57 Z2946 57),Z4715,(R (R Z5693 u100 100) u114 114)⟩⟩,⟨⟨⟨(R u71 Z319 71),(R (R (R Z7253 u28 28) u92 92) u108 108),(R u71 Z319 71),(R u71 Z319 71)⟩,(R u52 Z1824 52),Z3550,(R (R Z4978 u93 93) u127 127)⟩,⟨(R u74 Z679 74),(R u109 Z2336 109),Z3998,(R Z5359 u100 100)⟩,⟨Z1023,(R Z2745 u61 61),(R Z4414 u93 93),(R (R Z5566 u93 93) u114 114)⟩,⟨(R u121 Z1270 121),(R u121 Z3046 121),Z4775,(R Z5802 u114 114)⟩⟩,⟨⟨⟨(R u71 Z366 71),(R (R Z7646 u28 28) u92 92),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u102 (R u98 Z1957 98) 102),Z3614,Z5037⟩,⟨Z771,Z2461,Z4086,(R Z5405 u114 114)⟩,⟨Z1116,Z2826,(R Z4486 u100 100),(R Z5593 u100 100)⟩,⟨Z1384,(R (R Z3232 u61 61) u64 64),(R (R Z4820 u93 93) u114 114),Z5844⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5871 u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R (R Z1602 u79 79) u93 93) u127 127),Z3382,(R Z4883 u114 114)⟩,⟨⟨Z503,(R (R Z7791 u31 31) u108 108),Z503,Z503⟩,Z2064,Z3805,(R Z5253 u100 100)⟩,⟨(R u65 Z847 65),(R u52 Z2623 52),(R Z4267 u100 100),(R Z5451 u100 100)⟩,⟨(R u71 Z1175 71),Z2912,(R Z4671 u127 127),(R Z5673 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z6926,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R Z1655 u92 92),Z3506,Z4948⟩,⟨(R u74 Z573 74),(R (R Z2238 u105 105) u108 108),Z3868,(R (R Z5328 u93 93) u100 100)⟩,⟨(R u84 Z947 84),(R u52 Z2672 52),Z4359,(R Z5507 u127 127)⟩,⟨Z1222,(R u121 Z2957 121),(R Z4727 u127 127),(R (R (R Z5697 u100 100) u114 114) u127 127)⟩⟩,⟨⟨⟨(R u71 Z326 71),(R Z7262 u31 31),(R u71 Z326 71),(R u71 Z326 71)⟩,(R u52 Z1828 52),Z3568,Z4989⟩,⟨(R u74 Z690 74),(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),Z4014,(R Z5384 u114 114)⟩,⟨Z1056,Z2764,(R (R Z4419 u93 93) u127 127),(R (R Z5571 u93 93) u127 127)⟩,⟨(R Z1282 u93 93),(R u121 Z3059 121),Z4792,Z5807⟩⟩,⟨⟨⟨(R u71 Z370 71),(R (R (R Z7734 u28 28) u31 31) u92 92),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1977,Z3620,(R Z5044 u114 114)⟩,⟨Z796,Z2500,Z4111,Z5410⟩,⟨Z1128,Z2840,(R Z4495 u100 100),Z5618⟩,⟨(R Z1391 u92 92),(R u126 Z3301 126),Z4836,Z5850⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15744 ok15744)
