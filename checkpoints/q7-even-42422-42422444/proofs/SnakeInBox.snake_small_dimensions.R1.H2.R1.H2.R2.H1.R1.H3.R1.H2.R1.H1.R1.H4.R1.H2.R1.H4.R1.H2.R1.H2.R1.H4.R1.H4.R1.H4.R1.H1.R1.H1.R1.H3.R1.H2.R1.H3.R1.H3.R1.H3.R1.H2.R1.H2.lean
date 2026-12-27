import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s29168 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178833) (lf 57349) (lf 57349)) (node (lf 1318945) (lf 7379508360984463310872) (lf 1318945) (lf 1318945)) (node (lf 864796144030826654) (lf 8486511190180933402696) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1585320401457250336) (lf 891817189890899990) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 13490004101) (lf 810731505138958360) (lf 13490004101) (lf 13490004101)) (node (lf 56628540203047) (lf 8043600165833586163756) (lf 56628540203047) (lf 56628540203047)) (node (lf 1630279) (lf 16442900502) (lf 1630279) (lf 1630279)) (node (lf 66527500738633) (lf 8191120070829955956772) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 14026940557) (lf 1026919680415924276) (lf 14026940557) (lf 14026940557)) (node (lf 3154468903) (lf 8486367063997741006900) (lf 3154468903) (lf 3154468903)) (node (lf 13557596300) (lf 675614717875765256) (lf 13557596300) (lf 13557596300)) (node (lf 16712130743) (lf 13289062470) (lf 16712130743) (lf 16712130743))) (node (node (lf 18143619768341) (lf 1035937874518523976) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015777091751) (lf 7896107285733515526202) (lf 105015777091751) (lf 105015777091751)) (node (lf 186922681532436) (lf 855775198061051916) (lf 186922681532436) (lf 186922681532436)) (lf 3211543))) (node (node (node (lf 1204359) (lf 3490139) (lf 1204359) (lf 1204359)) (node (lf 12953329809) (lf 7896044216647034552344) (lf 12953329809) (lf 12953329809)) (node (lf 106115557171361) (lf 9150621005030519259220) (lf 106115557171361) (lf 106115557171361)) (node (lf 15504023779) (lf 7453205266386399789082) (lf 15504023779) (lf 15504023779))) (node (node (lf 1206973497100812292) (lf 1026904284635267079) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 12416589989) (lf 8043645201829859950636) (lf 12416589989) (lf 12416589989)) (node (lf 127008023060679) (lf 1103492970386636836) (lf 127008023060679) (lf 127008023060679)) (node (lf 1958095) (lf 8781559996377811468324) (lf 1958095) (lf 1958095))) (node (node (lf 14161191059) (lf 1026920779927552054) (lf 14161191059) (lf 14161191059)) (node (lf 11215908654132681342992) (lf 9150548929844295155764) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 13893198023) (lf 93467615510536) (lf 13893198023) (lf 13893198023)) (node (lf 2007229) (lf 936856487383924804) (lf 2007229) (lf 2007229))) (node (node (lf 828750302635278472) (lf 981902375571374166) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 101717107974297) (lf 8412724206189379584058) (lf 101717107974297) (lf 101717107974297)) (node (lf 999917328870719638) (lf 909831587729326092) (lf 999917328870719638) (lf 999917328870719638)) (lf 3211559))) (node (node (node (lf 4630618117) (lf 3309929) (lf 4630618117) (lf 4630618117)) (node (lf 15235063971) (lf 9150485864056349065240) (lf 15235063971) (lf 15235063971)) (node (lf 13356277955) (lf 8486529217773582450784) (lf 13356277955) (lf 13356277955)) (node (lf 57731139018789) (lf 8781559990880253329434) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 647199) (lf 900814492802809900) (lf 647199) (lf 647199)) (node (lf 102815948431523) (lf 8486457131592242069548) (lf 102815948431523) (lf 102815948431523)) (node (lf 44535120437257) (lf 134703731900490) (lf 44535120437257) (lf 44535120437257)) (node (lf 974899) (lf 8781650069469870669862) (lf 974899) (lf 974899))) (node (node (lf 10268876933) (lf 1008908580441292858) (lf 10268876933) (lf 10268876933)) (node (lf 3959873587) (lf 8043645207327418089526) (lf 3959873587) (lf 3959873587)) (node (lf 15101206729) (lf 891787499989942280) (lf 15101206729) (lf 15101206729)) (node (lf 3227907) (lf 114362363281476) (lf 3227907) (lf 3227907))) (node (node (lf 10805797005) (lf 1026943869671735392) (lf 10805797005) (lf 10805797005)) (node (lf 172627285393450) (lf 8412670166292385923136) (lf 172627285393450) (lf 172627285393450)) (node (lf 122060489244874) (lf 7453178241490100633620) (lf 122060489244874) (lf 122060489244874)) (lf 3506485))) (node (node (node (lf 73735) (lf 3506553) (lf 73735) (lf 73735)) (node (lf 15369281699) (lf 9150593950447406153752) (lf 15369281699) (lf 15369281699)) (node (lf 13490495683) (lf 1103503963624030216) (lf 13490495683) (lf 13490495683)) (node (lf 61029808365607) (lf 108862389141536) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 7600842271574581133446) (lf 837768490630152203) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3288702989) (lf 9150620983040286703660) (lf 3288702989) (lf 3288702989)) (node (lf 114362699776136) (lf 1103512763877933126) (lf 114362699776136) (lf 114362699776136)) (node (lf 2007269) (lf 999900284157935664) (lf 2007269) (lf 2007269))) (node (node (lf 84023517546404981246148614) (lf 1035933474257109003) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 169328347856932) (lf 8265123229802647207990) (lf 169328347856932) (lf 169328347856932)) (node (lf 6107586627) (lf 5903651734897633214476) (lf 6107586627) (lf 6107586627)) (node (lf 3293449) (lf 13959495760) (lf 3293449) (lf 3293449))) (node (node (lf 2214846487) (lf 1117019160754192486) (lf 2214846487) (lf 2214846487)) (node (lf 12953559213) (lf 9150620994035402981440) (lf 12953559213) (lf 12953559213)) (node (lf 105784551419033653416149022) (lf 9932963860) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3506497)))) (node (node (node (node (lf 548869) (lf 3342673) (lf 548869) (lf 548869)) (node (lf 53330676293657) (lf 8264952076524132401176) (lf 53330676293657) (lf 53330676293657)) (node (lf 21475368992) (lf 8043744303011894837332) (lf 21475368992) (lf 21475368992)) (node (lf 123710025113761) (lf 7305793441184017317910) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 7379382255801213173892) (lf 837753102903230488) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11745419427) (lf 9150404810258172526636) (lf 11745419427) (lf 11745419427)) (node (lf 56630687899719) (lf 1103475377529241626) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040681643) (lf 8191147092427720228900) (lf 16040681643) (lf 16040681643))) (node (node (lf 11879587985) (lf 1116991671687872523) (lf 11879587985) (lf 11879587985)) (node (lf 11879702695) (lf 8265042163909842763828) (lf 11879702695) (lf 11879702695)) (node (lf 5436465223) (lf 828750301493461000) (lf 5436465223) (lf 5436465223)) (node (lf 1117028512710705334) (lf 13557497930) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 88520954929301) (lf 963886877550231636) (lf 88520954929301) (lf 88520954929301)) (node (lf 105015642841239) (lf 9150485882748046737466) (lf 105015642841239) (lf 105015642841239)) (node (lf 134154714382484) (lf 7305676342096147333132) (lf 134154714382484) (lf 134154714382484)) (lf 3326231))) (node (node (node (lf 1335435) (lf 3318163) (lf 1335435) (lf 1335435)) (node (lf 123708011454617) (lf 8486340027006813945880) (lf 123708011454617) (lf 123708011454617)) (node (lf 141300197695649) (lf 9150566962934502342742) (lf 141300197695649) (lf 141300197695649)) (node (lf 1892579) (lf 855775199000576026) (lf 1892579) (lf 1892579))) (node (node (lf 11611021453) (lf 1116976279532273688) (lf 11611021453) (lf 11611021453)) (node (lf 828759099600830600) (lf 9150449846254446313516) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 8486430125394151096454) (lf 1103512761596231716) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040911023) (lf 891813892429758502) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161240211) (lf 1116992771199516683) (lf 14161240211) (lf 14161240211)) (node (lf 1450159) (lf 8412724202890844700724) (lf 1450159) (lf 1450159)) (node (lf 16040714439) (lf 909828288926007304) (lf 16040714439) (lf 16040714439)) (node (lf 25636552798) (lf 108864402686022) (lf 25636552798) (lf 25636552798))) (node (node (lf 10404368998033136959498) (lf 1035945568885194763) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12416639129) (lf 9150611983537613340730) (lf 12416639129) (lf 12416639129)) (node (lf 9076798001593970114710) (lf 108861046964236) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3162411))) (node (node (node (lf 78582687194285503361908741) (lf 3482023) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 15235113123) (lf 8486457120597125791768) (lf 15235113123) (lf 15235113123)) (node (lf 13624729795) (lf 1103458883646619656) (lf 13624729795) (lf 13624729795)) (node (lf 134155788370116) (lf 7305658338692754096160) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 1302673) (lf 981879282806915079) (lf 1302673) (lf 1302673)) (node (lf 12550791339) (lf 8412679162496524402732) (lf 12550791339) (lf 12550791339)) (node (lf 12101424440460528091144) (lf 16443179112) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 2023669) (lf 104465954062378) (lf 2023669) (lf 2023669))) (node (node (lf 12147925125) (lf 1035930175722176523) (lf 12147925125) (lf 12147925125)) (node (lf 12282405043) (lf 7896107283534492270646) (lf 12282405043) (lf 12282405043)) (node (lf 15101206673) (lf 8191264170624869285896) (lf 15101206673) (lf 15101206673)) (node (lf 3318163) (lf 111063962566726) (lf 3318163) (lf 3318163))) (node (node (lf 12684845197) (lf 1117015861950873696) (lf 12684845197) (lf 12684845197)) (node (lf 103916399583387) (lf 8412679173491640680512) (lf 103916399583387) (lf 103916399583387)) (node (lf 1826911) (lf 720657311219318804) (lf 1826911) (lf 1826911)) (lf 3424567))) (node (node (node (lf 1122439) (lf 3416479) (lf 1122439) (lf 1122439)) (node (lf 11611185285) (lf 6715425585324827770924) (lf 11611185285) (lf 11611185285)) (node (lf 15369543875) (lf 134702523580428) (lf 15369543875) (lf 15369543875)) (node (lf 108203214782563847118798918) (lf 8191264183819008819232) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 3288473613) (lf 954862086109429812) (lf 3288473613) (lf 3288473613)) (node (lf 103915460059301) (lf 8264961099116549947444) (lf 103915460059301) (lf 103915460059301)) (node (lf 1486237360290619402) (lf 2007144) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 991351) (lf 891809490222497840) (lf 991351) (lf 991351))) (node (node (lf 100615985504407) (lf 1116998270033264704) (lf 100615985504407) (lf 100615985504407)) (node (lf 103916265447589) (lf 8486529194683838267446) (lf 103916265447589) (lf 103916265447589)) (node (lf 14295916691) (lf 7305604284502109274124) (lf 14295916691) (lf 14295916691)) (lf 3244301)) (node (node (lf 6375596055) (lf 7084324427007554584600) (lf 6375596055) (lf 6375596055)) (node (lf 1548461) (lf 8412670170690432434248) (lf 1548461) (lf 1548461)) (node (lf 123710025162911) (lf 87970996813846) (lf 123710025162911) (lf 123710025162911)) (lf 3227973)))) (node (node (node (node (lf 286739) (lf 3490133) (lf 286739) (lf 286739)) (node (lf 10625756967207516225552) (lf 6863008534118911098904) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 106115691421873) (lf 9150548947436481200212) (lf 106115691421873) (lf 106115691421873)) (node (lf 123709957996704) (lf 8781541974282720559126) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 352267) (lf 900803493189845003) (lf 352267) (lf 352267)) (node (lf 127005875298467) (lf 7896044227642150830124) (lf 127005875298467) (lf 127005875298467)) (node (lf 56630687948871) (lf 1103473178908606496) (lf 56630687948871) (lf 56630687948871)) (node (lf 15973564586) (lf 909831589339938852) (lf 15973564586) (lf 15973564586))) (node (node (lf 1543675923) (lf 864791193341919286) (lf 1543675923) (lf 1543675923)) (node (lf 12819226795) (lf 8265096207105371308084) (lf 12819226795) (lf 12819226795)) (node (lf 6375989323) (lf 90169080578056) (lf 6375989323) (lf 6375989323)) (node (lf 25233924214) (lf 13960151120) (lf 25233924214) (lf 25233924214))) (node (node (lf 101715631349911) (lf 1008922871206674443) (lf 101715631349911) (lf 101715631349911)) (node (lf 7010591510958326464662) (lf 9150539925943575281722) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52232641372183) (lf 765688909446594572) (lf 52232641372183) (lf 52232641372183)) (lf 3277083))) (node (node (node (lf 1597603) (lf 3440993) (lf 1597603) (lf 1597603)) (node (lf 2885984291) (lf 8412580072309605793816) (lf 2885984291) (lf 2885984291)) (node (lf 9445602264933595480224) (lf 8486529212276024311894) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1876069) (lf 12349292570) (lf 1876069) (lf 1876069))) (node (node (lf 139275) (lf 810742500255236140) (lf 139275) (lf 139275)) (node (lf 101166882275464) (lf 8265042159511796252716) (lf 101166882275464) (lf 101166882275464)) (node (lf 1646665) (lf 16443031590) (lf 1646665) (lf 1646665)) (node (lf 17248690353) (lf 909831589474156582) (lf 17248690353) (lf 17248690353))) (node (node (lf 46732801122323) (lf 900822189115768890) (lf 46732801122323) (lf 46732801122323)) (node (lf 12953460909) (lf 9150611980239078457396) (lf 12953460909) (lf 12953460909)) (node (lf 1513254010252492816) (lf 891817188951375880) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 17249018049) (lf 1071967774740168778) (lf 17249018049) (lf 17249018049))) (node (node (lf 12550627475) (lf 1026940568519524359) (lf 12550627475) (lf 12550627475)) (node (lf 12416622745) (lf 8043681241621995257920) (lf 12416622745) (lf 12416622745)) (node (lf 50033349713947) (lf 909804097522712588) (lf 50033349713947) (lf 50033349713947)) (lf 3309867))) (node (node (node (lf 13221568645) (lf 3506547) (lf 13221568645) (lf 13221568645)) (node (lf 55528894275619) (lf 8412679151501408124952) (lf 55528894275619) (lf 55528894275619)) (node (lf 1613893) (lf 1103472077786349576) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 104465953980448) (lf 1892455) (lf 1892455))) (node (node (lf 1433739) (lf 1026915279751708679) (lf 1433739) (lf 1433739)) (node (lf 26941055131685) (lf 8412697176895033917484) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912455614661) (lf 16443228264) (lf 114912455614661) (lf 114912455614661)) (node (lf 2023651) (lf 909831589742592042) (lf 2023651) (lf 2023651))) (node (node (lf 1237015) (lf 954868683447631936) (lf 1237015) (lf 1237015)) (node (lf 12550856883) (lf 8486403093894271664182) (lf 12550856883) (lf 12550856883)) (node (lf 15101206673) (lf 9127657480) (lf 15101206673) (lf 15101206673)) (node (lf 3457285) (lf 13288407110) (lf 3457285) (lf 3457285))) (node (node (lf 12684796045) (lf 1035953267681312868) (lf 12684796045) (lf 12684796045)) (node (lf 855787295844155546) (lf 8412697187890150195264) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 53332690001999) (lf 909831588266197012) (lf 53332690001999) (lf 53332690001999)) (lf 3391803))) (node (node (node (lf 1122313) (lf 3441023) (lf 1122313) (lf 1122313)) (node (lf 15369281669) (lf 7896017206044386557996) (lf 15369281669) (lf 15369281669)) (node (lf 13490495621) (lf 16442818572) (lf 13490495621) (lf 13490495621)) (node (lf 1108016365720846534) (lf 10738270240) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 5435957257) (lf 963869285632622644) (lf 5435957257) (lf 5435957257)) (node (lf 792728653582860428) (lf 8264979113515059462196) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14698537163) (lf 76974940848136) (lf 14698537163) (lf 14698537163)) (node (lf 974951) (lf 108864403341382) (lf 974951) (lf 974951))) (node (node (lf 118209782145171) (lf 963880277192015883) (lf 118209782145171) (lf 118209782145171)) (node (lf 9002857884217955877012) (lf 7822284280641524072506) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14698569923) (lf 7453205258689818394636) (lf 14698569923) (lf 14698569923)) (lf 3244303)) (node (node (lf 14966595743) (lf 8043555118842196099096) (lf 14966595743) (lf 14966595743)) (node (lf 106115691372719) (lf 8265105225299742343240) (lf 106115691372719) (lf 106115691372719)) (node (lf 1008928926708973726) (lf 855775198732140566) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3227975)))) (node (node (node (node (lf 1204357) (lf 3490135) (lf 1204357) (lf 1204357)) (node (lf 123708011454623) (lf 8486322012608304431128) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115691323553) (lf 8486511196778003169364) (lf 106115691323553) (lf 106115691323553)) (node (lf 1859683) (lf 8781559988681230073878) (lf 1859683) (lf 1859683))) (node (node (lf 1400971) (lf 963853892469833752) (lf 1400971) (lf 1400971)) (node (lf 11208532105) (lf 9150422824656682041388) (lf 11208532105) (lf 11208532105)) (node (lf 118210990497987) (lf 134700912672800) (lf 118210990497987) (lf 118210990497987)) (node (lf 7449927759) (lf 7674755351953225105444) (lf 7449927759) (lf 7449927759))) (node (node (lf 5570224147) (lf 963870385144250422) (lf 5570224147) (lf 5570224147)) (node (lf 16040583343) (lf 8043744285419708792884) (lf 16040583343) (lf 16040583343)) (node (lf 14027448523) (lf 747672311913824264) (lf 14027448523) (lf 14027448523)) (node (lf 1153058410315284664) (lf 15973417070) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 101715631349897) (lf 1035944469373550603) (lf 101715631349897) (lf 101715631349897)) (node (lf 9076653869361651826838) (lf 9150548933142830039098) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12618104422856248573974) (lf 104465953816588) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3277089))) (node (node (node (lf 2483101701) (lf 3391845) (lf 2483101701) (lf 2483101701)) (node (lf 6644129827) (lf 8043681219631762702360) (lf 6644129827) (lf 6644129827)) (node (lf 5033730115) (lf 9150593986731289870426) (lf 5033730115) (lf 5033730115)) (node (lf 6778806341) (lf 7674755346455666966554) (lf 6778806341) (lf 6778806341))) (node (node (lf 647185) (lf 864785690750451723) (lf 647185) (lf 647185)) (node (lf 10994520700901422022666) (lf 7896161321232462676012) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 57729796874311) (lf 16443113520) (lf 57729796874311) (lf 57729796874311)) (node (lf 140753461969072) (lf 8191246172719034187814) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 10182981044251920580612) (lf 963872580610506763) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1450129) (lf 8412553067204515938358) (lf 1450129) (lf 1450129)) (node (lf 14027448521) (lf 7453367386077380771848) (lf 14027448521) (lf 14027448521)) (node (lf 3162371) (lf 15973466222) (lf 3162371) (lf 3162371))) (node (node (lf 120409073901723) (lf 1117012562409111563) (lf 120409073901723) (lf 120409073901723)) (node (lf 16711622809) (lf 9150485886046581620800) (lf 16711622809) (lf 16711622809)) (node (lf 1558295504352788506) (lf 828744804740546580) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3375413))) (node (node (node (lf 11074183301) (lf 3408249) (lf 11074183301) (lf 11074183301)) (node (lf 10773348923200854310916) (lf 8486484142194890063896) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 55531042021381) (lf 1103490769484300296) (lf 55531042021381) (lf 55531042021381)) (node (lf 61029942616103) (lf 909831589071503392) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1695879) (lf 1035922481624170540) (lf 1695879) (lf 1695879)) (node (lf 3020251173) (lf 8486511174787770613804) (lf 3020251173) (lf 3020251173)) (node (lf 936859236700815496) (lf 134703328591940) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1859763) (lf 909820590197129258) (lf 1859763) (lf 1859763))) (node (node (lf 47832446984211) (lf 1008911876090232843) (lf 47832446984211) (lf 47832446984211)) (node (lf 12550824083) (lf 8486457137089800208438) (lf 12550824083) (lf 12550824083)) (node (lf 5704933443) (lf 5682263784414951669772) (lf 5704933443) (lf 5704933443)) (node (lf 3178761) (lf 1071965570348154950) (lf 3178761) (lf 3178761))) (node (node (lf 103364428988556) (lf 1117018059967332363) (lf 103364428988556) (lf 103364428988556)) (node (lf 12685107381) (lf 8486511185782886891584) (lf 12685107381) (lf 12685107381)) (node (lf 6376087639) (lf 7674755343157132083220) (lf 6376087639) (lf 6376087639)) (lf 3350935))) (node (node (node (lf 9740205138888510980100) (lf 126452897726475) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8412526040113556504708) (lf 9150395803058917769260) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15369674949) (lf 1103469879702585366) (lf 15369674949) (lf 15369674949)) (node (lf 1108016365720617126) (lf 747687705076613156) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 82209907429036952849055752) (lf 1008905279020367883) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1433647) (lf 7896071253637961613364) (lf 1433647) (lf 1433647)) (node (lf 13624713357) (lf 666607518621007880) (lf 13624713357) (lf 13624713357)) (node (lf 7986798647) (lf 122058542874718) (lf 7986798647) (lf 7986798647))) (node (node (lf 7896026202252887867526) (lf 1026930672914726919) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 65424633159703) (lf 8412580091001303466042) (lf 65424633159703) (lf 65424633159703)) (node (lf 46734814781461) (lf 7453223273088327909388) (lf 46734814781461) (lf 46734814781461)) (lf 3490065)) (node (node (lf 12819095703) (lf 9150359763266782461976) (lf 12819095703) (lf 12819095703)) (node (lf 7084410014100092207262) (lf 8265123239698251857992) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1843297) (lf 7453250300183650320406) (lf 1843297) (lf 1843297)) (lf 3490121))))) (node (node (node (node (node (lf 90117) (lf 3211601) (lf 90117) (lf 90117)) (node (lf 35736342749209) (lf 7822230218754297856024) (lf 35736342749209) (lf 35736342749209)) (node (lf 860289795624386718) (lf 9150593976835685220424) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1585320401457250336) (lf 909831588400414742) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 10268844169) (lf 819738704125280280) (lf 10268844169) (lf 10268844169)) (node (lf 10846928735012479320070) (lf 8264961094718503436332) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 47833655337027) (lf 1103503964563554326) (lf 47833655337027) (lf 47833655337027)) (node (lf 1621361843598295112) (lf 765702103586127908) (lf 1621361843598295112) (lf 1621361843598295112))) (node (node (lf 10805715081) (lf 1035926877187244043) (lf 10805715081) (lf 10805715081)) (node (lf 7449468971) (lf 9150449850652492824628) (lf 7449468971) (lf 7449468971)) (node (lf 13960249484) (lf 855768600722751496) (lf 13960249484) (lf 13960249484)) (node (lf 16577781975) (lf 999907981276201030) (lf 16577781975) (lf 16577781975))) (node (node (lf 13745439023113) (lf 1035937874786959432) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015777091735) (lf 8043681238323460374586) (lf 105015777091735) (lf 105015777091735)) (node (lf 134154714497220) (lf 7305658327697637818380) (lf 134154714497220) (lf 134154714497220)) (lf 3227927))) (node (node (node (lf 1335431) (lf 3539291) (lf 1335431) (lf 1335431)) (node (lf 15100813457) (lf 8043618169236979400728) (lf 15100813457) (lf 15100813457)) (node (lf 106115557105825) (lf 8265123247394833252438) (lf 106115557105825) (lf 106115557105825)) (node (lf 1876195) (lf 6272631660065350516762) (lf 1876195) (lf 1876195))) (node (node (lf 9731940485) (lf 1026904286984699928) (lf 9731940485) (lf 9731940485)) (node (lf 11879620745) (lf 8265006130714777223212) (lf 11879620745) (lf 11879620745)) (node (lf 127008023044291) (lf 16443015204) (lf 127008023044291) (lf 127008023044291)) (node (lf 1958063) (lf 11006705700) (lf 1958063) (lf 1958063))) (node (node (lf 10403111059) (lf 1035927976698888203) (lf 10403111059) (lf 10403111059)) (node (lf 1369129474381430828) (lf 8265123228703135580212) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 14966972619) (lf 96766150443016) (lf 14966972619) (lf 14966972619)) (node (lf 17181868220) (lf 909835989131280454) (lf 17181868220) (lf 17181868220))) (node (node (lf 828750302635262088) (lf 1008923973335646294) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12953526455) (lf 8486511182484352008250) (lf 12953526455) (lf 12953526455)) (node (lf 1108007568553951382) (lf 7305793435686459179020) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3227943))) (node (node (node (lf 2483200005) (lf 3244399) (lf 2483200005) (lf 2483200005)) (node (lf 11476983971) (lf 8043735262827291246616) (lf 11476983971) (lf 11476983971)) (node (lf 13624713411) (lf 9150612004428334268512) (lf 13624713411) (lf 13624713411)) (node (lf 6778560549) (lf 10335617050) (lf 6778560549) (lf 6778560549))) (node (node (lf 81605370723245044590002182) (lf 954857684640038923) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11611234467) (lf 9150539918246993887276) (lf 11611234467) (lf 11611234467)) (node (lf 57729259970569) (lf 134704134553680) (lf 57729259970569) (lf 57729259970569)) (node (lf 811059) (lf 855780697632538666) (lf 811059) (lf 811059))) (node (node (lf 12147957909) (lf 1026922976333217799) (lf 12147957909) (lf 12147957909)) (node (lf 3691405347) (lf 8412580088802280210486) (lf 3691405347) (lf 3691405347)) (node (lf 1712329) (lf 8781541966586139164680) (lf 1712329) (lf 1712329)) (node (lf 3252619) (lf 13154189380) (lf 3252619) (lf 3252619))) (node (node (lf 12684894363) (lf 1035951066443415559) (lf 12684894363) (lf 12684894363)) (node (lf 172627285393434) (lf 8486457142587358347328) (lf 172627285393434) (lf 172627285393434)) (node (lf 122060489244826) (lf 828750302298767380) (lf 122060489244826) (lf 122060489244826)) (lf 3522869))) (node (node (node (lf 188423) (lf 3539321) (lf 188423) (lf 188423)) (node (lf 99517413499043) (lf 8486529178191163850776) (lf 99517413499043) (lf 99517413499043)) (node (lf 117111478853827) (lf 134699302060040) (lf 117111478853827) (lf 117111478853827)) (node (lf 56631493189671) (lf 891800694129475616) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1187857) (lf 864790088797028363) (lf 1187857) (lf 1187857)) (node (lf 3020201997) (lf 7084369478396991160372) (lf 3020201997) (lf 3020201997)) (node (lf 1663051) (lf 134703731245130) (lf 1663051) (lf 1663051)) (node (lf 2007253) (lf 891817191635730480) (lf 2007253) (lf 2007253))) (node (node (lf 84023517546408279781031942) (lf 1035933476740448320) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 169328347856916) (lf 8412697182392592056374) (lf 169328347856916) (lf 169328347856916)) (node (lf 14430150867) (lf 6051225687487578062860) (lf 14430150867) (lf 14430150867)) (node (lf 3326217) (lf 14899019870) (lf 3326217) (lf 3326217))) (node (node (lf 6375612447) (lf 6641602569237720039448) (lf 6375612447) (lf 6375612447)) (node (lf 1581245) (lf 7896161336625625464904) (lf 1581245) (lf 1581245)) (node (lf 123710025195735) (lf 7453178242589612261398) (lf 123710025195735) (lf 123710025195735)) (lf 3522881)))) (node (node (node (node (lf 286727) (lf 3375445) (lf 286727) (lf 286727)) (node (lf 53330676293649) (lf 8412526029114077249560) (lf 53330676293649) (lf 53330676293649)) (node (lf 175926222913568) (lf 8265105231896812109908) (lf 175926222913568) (lf 175926222913568)) (node (lf 141302345490593) (lf 107762206408726) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 1138699) (lf 864774700667502616) (lf 1138699) (lf 1138699)) (node (lf 12282290339) (lf 7084387488397454164012) (lf 12282290339) (lf 12282290339)) (node (lf 47834057990211) (lf 1103492969715548186) (lf 47834057990211) (lf 47834057990211)) (node (lf 15235375275) (lf 792723701350400036) (lf 15235375275) (lf 15235375275))) (node (node (lf 14027071633) (lf 1116991672963498036) (lf 14027071633) (lf 14027071633)) (node (lf 12819243183) (lf 8412616116499787612212) (lf 12819243183) (lf 12819243183)) (node (lf 6376005711) (lf 7453205256490795139080) (lf 6376005711) (lf 6376005711)) (node (lf 2039929) (lf 999910180299456586) (lf 2039929) (lf 2039929))) (node (node (lf 84122774184073) (lf 981901273039798283) (lf 84122774184073) (lf 84122774184073)) (node (lf 100617327796375) (lf 8043735281518988918842) (lf 100617327796375) (lf 100617327796375)) (node (lf 1761367) (lf 7453250294686092181516) (lf 1761367) (lf 1761367)) (lf 3162395))) (node (node (node (lf 1597579) (lf 3342687) (lf 1597579) (lf 1597579)) (node (lf 123708011454609) (lf 9150422813661565763608) (lf 123708011454609) (lf 123708011454609)) (node (lf 141300197630113) (lf 8412724221582542372950) (lf 141300197630113) (lf 141300197630113)) (node (lf 15504007331) (lf 7453250302382673575962) (lf 15504007331) (lf 15504007331))) (node (node (lf 11610988677) (lf 1116976278524854283) (lf 11610988677) (lf 11610988677)) (node (lf 101166882275492) (lf 7822320301741961707564) (lf 101166882275492) (lf 101166882275492)) (node (lf 8486466154191170060422) (lf 1103490771497566246) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 17248936145) (lf 12349390886) (lf 17248936145) (lf 17248936145))) (node (node (lf 7748434236364146507923) (lf 1116992772475125814) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953460909) (lf 8486511179185817124916) (lf 12953460909) (lf 12953460909)) (node (lf 16040845519) (lf 12349145096) (lf 16040845519) (lf 16040845519)) (node (lf 25636487262) (lf 936859785918808138) (lf 25636487262) (lf 25636487262))) (node (node (lf 10671579283) (lf 1117010364392734806) (lf 10671579283) (lf 10671579283)) (node (lf 16711622839) (lf 9150620990736868098106) (lf 16711622839) (lf 16711622839)) (node (lf 1794139) (lf 891789699013197836) (lf 1794139) (lf 1794139)) (lf 3195179))) (node (node (node (lf 9463472261) (lf 3359091) (lf 9463472261) (lf 9463472261)) (node (lf 8338730055520019054755) (lf 9150539907251877609496) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161600707) (lf 1103464381204840456) (lf 14161600707) (lf 14161600707)) (node (lf 134155788370084) (lf 91270202834976) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 1433745) (lf 981879282806915083) (lf 1433745) (lf 1433745)) (node (lf 12550758563) (lf 8486466138791496826924) (lf 12550758563) (lf 12550758563)) (node (lf 12101532526851584983048) (lf 134703463514182) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 2007267) (lf 909828291207708714) (lf 2007267) (lf 2007267))) (node (node (lf 14295408773) (lf 1116994970222805003) (lf 14295408773) (lf 14295408773)) (node (lf 12550840499) (lf 8043681236124437119030) (lf 12550840499) (lf 12550840499)) (node (lf 1712273) (lf 8781559980984648679432) (lf 1712273) (lf 1712273)) (node (lf 3326211) (lf 909835983359918150) (lf 3326211) (lf 3326211))) (node (node (lf 10805747853) (lf 1117015860944044043) (lf 10805747853) (lf 10805747853)) (node (lf 105015911211163) (lf 8486466149786613104704) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332690034775) (lf 7453250299084138692628) (lf 53332690034775) (lf 53332690034775)) (lf 3473719))) (node (node (node (lf 1237127) (lf 3359103) (lf 1237127) (lf 1237127)) (node (lf 15369347237) (lf 6862999537914772619308) (lf 15369347237) (lf 15369347237)) (node (lf 125908377182403) (lf 1103489670241091596) (lf 125908377182403) (lf 125908377182403)) (node (lf 108203214782563847118798886) (lf 909815092638990368) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 5435957261) (lf 954862082686615563) (lf 5435957261) (lf 5435957261)) (node (lf 103915460059277) (lf 8412535051706494795828) (lf 103915460059277) (lf 103915460059277)) (node (lf 1695947) (lf 134705073422430) (lf 1695947) (lf 1695947)) (node (lf 8121147495) (lf 111062486171696) (lf 8121147495) (lf 8121147495))) (node (node (lf 118208171548823) (lf 954873081225707592) (lf 118208171548823) (lf 118208171548823)) (node (lf 101716973625493) (lf 9150611981338590085174) (lf 101716973625493) (lf 101716973625493)) (node (lf 14698602707) (lf 7453178237092054122508) (lf 14698602707) (lf 14698602707)) (lf 3293453)) (node (node (lf 10805829787) (lf 7379472332187444281368) (lf 10805829787) (lf 10805829787)) (node (lf 106115691405495) (lf 8486457146985404858440) (lf 106115691405495) (lf 106115691405495)) (node (lf 122610245099727) (lf 720658410730946582) (lf 122610245099727) (lf 122610245099727)) (lf 3342661)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539285) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10805829785) (lf 7379517368183718068248) (lf 10805829785) (lf 10805829785)) (node (lf 106115691389105) (lf 8265123246295321624660) (lf 106115691389105) (lf 106115691389105)) (node (lf 140752589668512) (lf 111060741341206) (lf 140752589668512) (lf 140752589668512))) (node (node (lf 614411) (lf 900803497686532120) (lf 614411) (lf 614411)) (node (lf 8486322024707295297670) (lf 8043618180232095678508) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 98530627489893313900199942) (lf 1103492970118201376) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15168258218) (lf 999903581887512612) (lf 15168258218) (lf 15168258218))) (node (node (lf 1812111379) (lf 900819990092513334) (lf 1812111379) (lf 1812111379)) (node (lf 16040452267) (lf 8412670159695316156468) (lf 16040452267) (lf 16040452267)) (node (lf 7449731147) (lf 855775197792616456) (lf 7449731147) (lf 7449731147)) (node (lf 25233924200) (lf 114361558171728) (lf 25233924200) (lf 25233924200))) (node (node (lf 88520954912905) (lf 1026937269984591879) (lf 88520954912905) (lf 88520954912905)) (node (lf 9076653869361651925158) (lf 8265105217603160948794) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12618104422856248672326) (lf 855780695619272716) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3293467))) (node (node (node (lf 7158066364012550996100) (lf 3490145) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2886000675) (lf 8486367048604578218008) (lf 2886000675) (lf 2886000675)) (node (lf 9445602263833815416992) (lf 9150611998930776129622) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 7047258211) (lf 999900282681540634) (lf 7047258211) (lf 7047258211))) (node (node (lf 139271) (lf 819749699509993516) (lf 139271) (lf 139271)) (node (lf 101166882259080) (lf 8412616112101741101100) (lf 101166882259080) (lf 101166882259080)) (node (lf 44535120453701) (lf 1103503965637296166) (lf 44535120453701) (lf 44535120453701)) (node (lf 17181819088) (lf 12752044070) (lf 17181819088) (lf 17181819088))) (node (node (lf 46732801155093) (lf 900822184887795723) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879686289) (lf 9150620987438333214772) (lf 11879686289) (lf 11879686289)) (node (lf 1513262256791076880) (lf 909831587460890632) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 2105569) (lf 13960200272) (lf 2105569) (lf 2105569))) (node (node (lf 14698111123) (lf 1026940568519524363) (lf 14698111123) (lf 14698111123)) (node (lf 16711622837) (lf 8265042170506912530496) (lf 16711622837) (lf 16711622837)) (node (lf 1558297154224275530) (lf 9396092940) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3178801))) (node (node (node (lf 10000375941) (lf 3539315) (lf 10000375941) (lf 10000375941)) (node (lf 29140078338053) (lf 8486466127796380549144) (lf 29140078338053) (lf 29140078338053)) (node (lf 46734143692867) (lf 1103473177297993736) (lf 46734143692867) (lf 46734143692867)) (node (lf 61029942616163) (lf 891813892027105312) (lf 61029942616163) (lf 61029942616163))) (node (node (lf 1695883) (lf 1026915282369413164) (lf 1695883) (lf 1695883)) (node (lf 26941055131661) (lf 8486484153190006341676) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912455614601) (lf 1103490773510832196) (lf 114912455614601) (lf 114912455614601)) (node (lf 2023635) (lf 7453376411968333201450) (lf 2023635) (lf 2023635))) (node (node (lf 30238247673875) (lf 963875882433953856) (lf 30238247673875) (lf 30238247673875)) (node (lf 12282388643) (lf 9150485880549023481910) (lf 12282388643) (lf 12282388643)) (node (lf 1728595) (lf 130851011411976) (lf 1728595) (lf 1728595)) (node (lf 3514795) (lf 130855172161606) (lf 3514795) (lf 3514795))) (node (node (lf 87971266199692) (lf 1035953265466703883) (lf 87971266199692) (lf 87971266199692)) (node (lf 846779546229620890) (lf 8486484164185122619456) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 6510338135) (lf 12751896596) (lf 6510338135) (lf 6510338135)) (lf 3440955))) (node (node (node (lf 40133852274697) (lf 3506559) (lf 40133852274697) (lf 40133852274697)) (node (lf 99517413499013) (lf 8043591158634331406380) (lf 99517413499013) (lf 99517413499013)) (node (lf 125908377215173) (lf 134699570495500) (lf 125908377215173) (lf 125908377215173)) (node (lf 1108016365720846502) (lf 1071944679627227168) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 3288604689) (lf 981883680853491723) (lf 3288604689) (lf 3288604689)) (node (lf 846773498580123788) (lf 8412553066105004310580) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14698504387) (lf 828743704423596040) (lf 14698504387) (lf 14698504387)) (node (lf 974935) (lf 111063426596938) (lf 974935) (lf 974935))) (node (node (lf 118209782210711) (lf 963880280748900424) (lf 118209782210711) (lf 118209782210711)) (node (lf 9002857885867424645268) (lf 7896071256936496496698) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14698569875) (lf 87970325725196) (lf 14698569875) (lf 14698569875)) (lf 3260687)) (node (node (lf 10671579287) (lf 8264916047727113371672) (lf 10671579287) (lf 10671579287)) (node (lf 106115691372703) (lf 8412679177889687191624) (lf 106115691372703) (lf 106115691372703)) (node (lf 1008928926708908190) (lf 7305658333195195957270) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3293511)))) (node (node (node (node (lf 1335429) (lf 3359067) (lf 1335429) (lf 1335429)) (node (lf 10805780625) (lf 9150404799263056248856) (lf 10805780625) (lf 10805780625)) (node (lf 141300197744817) (lf 9150593983432754987092) (lf 141300197744817) (lf 141300197744817)) (node (lf 6913040483) (lf 114359276273686) (lf 6913040483) (lf 6913040483))) (node (node (lf 1663115) (lf 981868287690473479) (lf 1663115) (lf 1663115)) (node (lf 12416589991) (lf 7379562415175108132908) (lf 12416589991) (lf 12416589991)) (node (lf 127007083520195) (lf 1103512761327796256) (lf 127007083520195) (lf 127007083520195)) (node (lf 7449927727) (lf 111061680865316) (lf 7449927727) (lf 7449927727))) (node (node (lf 10134659219) (lf 981884783385329718) (lf 10134659219) (lf 10134659219)) (node (lf 1450033) (lf 8265105214304626065460) (lf 1450033) (lf 1450033)) (node (lf 14027448519) (lf 8781397851398063046664) (lf 14027448519) (lf 14027448519)) (node (lf 140754200461496) (lf 122058139566174) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 6789122479188201341064) (lf 1117009264881107028) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 9076653868811560468630) (lf 8265123232001670463546) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804653068487) (lf 909828289194442764) (lf 135804653068487) (lf 135804653068487)) (lf 3195173))) (node (node (node (lf 4630585349) (lf 3359079) (lf 4630585349) (lf 4630585349)) (node (lf 11208532131) (lf 8265042148516679974936) (lf 11208532131) (lf 11208532131)) (node (lf 5033746499) (lf 8486529214475047567450) (lf 5033746499) (lf 5033746499)) (node (lf 6778806309) (lf 111061009776666) (lf 6778806309) (lf 6778806309))) (node (node (lf 253963) (lf 864785695783780396) (lf 253963) (lf 253963)) (node (lf 10994520702000933650442) (lf 8043735273822407524396) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 44535120453641) (lf 16443228344) (lf 44535120453641) (lf 44535120453641)) (node (lf 17181573296) (lf 111061815083046) (lf 17181573296) (lf 17181573296))) (node (node (lf 10268876947) (lf 963872584167505978) (lf 10268876947) (lf 10268876947)) (node (lf 1466419) (lf 9150422830154240180278) (lf 1466419) (lf 1466419)) (node (lf 1712335) (lf 107761266884616) (lf 1712335) (lf 1712335)) (node (lf 3187075) (lf 7453376426261984362564) (lf 3187075) (lf 3187075))) (node (node (lf 120409073868947) (lf 1117012563684425818) (lf 120409073868947) (lf 120409073868947)) (node (lf 9150449853405433594008) (lf 7896161332227578953792) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 12765570287405265141786) (lf 82473304375316) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3391797))) (node (node (node (lf 13221666949) (lf 3424633) (lf 13221666949) (lf 13221666949)) (node (lf 10773348927598900822020) (lf 9150566928849641881624) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 11953940565910847266882) (lf 1103492968507588616) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 65427989127239) (lf 12751994912) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 1433759) (lf 1116987273641295883) (lf 1433759) (lf 1433759)) (node (lf 3020251149) (lf 9150593961442522431532) (lf 3020251149) (lf 3020251149)) (node (lf 936859236700815496) (lf 1103496271203270726) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1728691) (lf 11409358890) (lf 1728691) (lf 1728691))) (node (node (lf 47832447049751) (lf 1026926274868150279) (lf 47832447049751) (lf 47832447049751)) (node (lf 6863008549520194945170) (lf 8265105215404137693238) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 6107619411) (lf 81373255860236) (lf 6107619411) (lf 6107619411)) (node (lf 3211529) (lf 936859780147445834) (lf 3211529) (lf 3211529))) (node (node (lf 103364831641740) (lf 1117018061242564708) (lf 103364831641740) (lf 103364831641740)) (node (lf 12685107373) (lf 9150593972437638709312) (lf 12685107373) (lf 12685107373)) (node (lf 6376087631) (lf 111060607123476) (lf 6376087631) (lf 6376087631)) (lf 3375425))) (node (node (node (lf 9740205143286557491204) (lf 810731499300257799) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1368103) (lf 7084369473998944649260) (lf 1368103) (lf 1368103)) (node (lf 14295801989) (lf 1103472078725873686) (lf 14295801989) (lf 14295801989)) (node (lf 66527500755045) (lf 855777398694952996) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 9731940489) (lf 1008905281906409524) (lf 9731940489) (lf 9731940489)) (node (lf 3288719403) (lf 8043645206227906461748) (lf 3288719403) (lf 3288719403)) (node (lf 14027366541) (lf 828744803935240200) (lf 14027366541) (lf 14027366541)) (node (lf 7986667575) (lf 12752191592) (lf 7986667575) (lf 7986667575))) (node (node (lf 7896026205551489900678) (lf 1026930675263766600) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1396180759362289702) (lf 8486367067296275890234) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 186922681647172) (lf 90169349013516) (lf 186922681647172) (lf 186922681647172)) (lf 3195157)) (node (node (lf 14966579351) (lf 6715425574329711493144) (lf 14966579351) (lf 14966579351)) (node (lf 864796144299327662) (lf 8412697192288196706376) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 53332689952801) (lf 104465953898518) (lf 53332689952801) (lf 53332689952801)) (lf 3162443))))) (node (node (node (node (node (lf 155653) (lf 3244369) (lf 155653) (lf 155653)) (node (lf 53330676293663) (lf 7896017195049270280216) (lf 53330676293663) (lf 53330676293663)) (node (lf 1581121) (lf 9150611991234194735176) (lf 1581121) (lf 1581121)) (node (lf 193520556703776) (lf 999903580947988502) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 13490069641) (lf 819738704393715736) (lf 13490069641) (lf 13490069641)) (node (lf 10847144907794593103878) (lf 8412535047308448284716) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 47834058006599) (lf 134700241584150) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040878283) (lf 855780697229885476) (lf 16040878283) (lf 16040878283))) (node (node (lf 11879456905) (lf 1035926879670681652) (lf 11879456905) (lf 11879456905)) (node (lf 7449468967) (lf 7896107282434980642868) (lf 7449468967) (lf 7449468967)) (node (lf 1695823) (lf 7453178234893030866952) (lf 1695823) (lf 1695823)) (node (lf 16577781943) (lf 108864000032838) (lf 16577781943) (lf 16577781943))) (node (node (lf 18143619768329) (lf 1117002667811340360) (lf 18143619768329) (lf 18143619768329)) (node (lf 135802505339063) (lf 8265042167208377647162) (lf 135802505339063) (lf 135802505339063)) (node (lf 134154714497172) (lf 747674510937079820) (lf 134154714497172) (lf 134154714497172)) (lf 3277079))) (node (node (node (lf 1597575) (lf 3211615) (lf 1597575) (lf 1597575)) (node (lf 15101075617) (lf 8264979098121896673304) (lf 15101075617) (lf 15101075617)) (node (lf 106115288670369) (lf 8412697199984778100822) (lf 106115288670369) (lf 106115288670369)) (node (lf 15369789635) (lf 6493992588950267789338) (lf 15369789635) (lf 15369789635))) (node (node (lf 11611021453) (lf 1035911486239457304) (lf 11611021453) (lf 11611021453)) (node (lf 12416491657) (lf 8412580083304722071596) (lf 12416491657) (lf 12416491657)) (node (lf 127008023109831) (lf 1103503965503078436) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040911055) (lf 855777398829170726) (lf 16040911055) (lf 16040911055))) (node (node (lf 12013723795) (lf 1035927979182309430) (lf 12013723795) (lf 12013723795)) (node (lf 1369121227842879504) (lf 8412697181293080428596) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 16040714443) (lf 104465953783816) (lf 16040714443) (lf 16040714443)) (node (lf 210014640652382) (lf 936857586895552582) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1269787) (lf 1026938371845161046) (lf 1269787) (lf 1269787)) (node (lf 106115288719513) (lf 9150593969139103825978) (lf 106115288719513) (lf 106115288719513)) (node (lf 1108003719927611542) (lf 7453367388276404027404) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3260711))) (node (node (node (lf 4630683653) (lf 3285391) (lf 4630683653) (lf 4630683653)) (node (lf 12013854883) (lf 8265096191712208519192) (lf 12013854883) (lf 12013854883)) (node (lf 14161584323) (lf 9150621011627589025888) (lf 14161584323) (lf 14161584323)) (node (lf 13134550210374361710628) (lf 7453223284083444187168) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 1187979) (lf 954857688331354156) (lf 1187979) (lf 1187979)) (node (lf 12550774955) (lf 8043744281021662281772) (lf 12550774955) (lf 12550774955)) (node (lf 57729796874249) (lf 2007224) (lf 57729796874249) (lf 57729796874249)) (node (lf 679987) (lf 96768432144426) (lf 679987) (lf 679987))) (node (node (lf 14295441557) (lf 1026922976333217803) (lf 14295441557) (lf 14295441557)) (node (lf 3959840803) (lf 8486367065097252634678) (lf 3959840803) (lf 3959840803)) (node (lf 14027399313) (lf 7674755336560062316552) (lf 14027399313) (lf 14027399313)) (node (lf 3260675) (lf 999906876395864132) (lf 3260675) (lf 3260675))) (node (node (lf 10403094669) (lf 1035951068658057312) (lf 10403094669) (lf 10403094669)) (node (lf 172627285327898) (lf 9150539929242110165056) (lf 172627285327898) (lf 172627285327898)) (node (lf 122060489179290) (lf 7453205263087864905748) (lf 122060489179290) (lf 122060489179290)) (lf 3359031))) (node (node (node (lf 319495) (lf 3187075) (lf 319495) (lf 319495)) (node (lf 125905692565667) (lf 9150611964845915668504) (lf 125905692565667) (lf 125905692565667)) (node (lf 125907571876035) (lf 1103512759717183496) (lf 125907571876035) (lf 125907571876035)) (node (lf 61029808136231) (lf 7674755349754201849888) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1140957193) (lf 864790093830291508) (lf 1140957193) (lf 1140957193)) (node (lf 97318390292645) (lf 7379517383576880857140) (lf 97318390292645) (lf 97318390292645)) (node (lf 12175256455500754599946) (lf 16443375696) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2007221) (lf 12752126000) (lf 2007221) (lf 2007221))) (node (node (lf 100615582834835) (lf 1116998269764829248) (lf 100615582834835) (lf 100615582834835)) (node (lf 1387137825643986964) (lf 8412724203990356328502) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14698586323) (lf 6125012663782550487052) (lf 14698586323) (lf 14698586323)) (node (lf 3178765) (lf 15972810856) (lf 3178765) (lf 3178765))) (node (node (lf 2080595991) (lf 6715389545532692463640) (lf 2080595991) (lf 2080595991)) (node (lf 12685058221) (lf 8043735289215570313288) (lf 12685058221) (lf 12685058221)) (node (lf 123710025195727) (lf 828750302432985110) (lf 123710025195727) (lf 123710025195727)) (lf 3547567)))) (node (node (node (node (lf 286731) (lf 3391829) (lf 286731) (lf 286731)) (node (lf 10625612834976808763408) (lf 8486313005409049673752) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 175926222913568) (lf 8412679184486756958292) (lf 175926222913568) (lf 175926222913568)) (node (lf 141302345375905) (lf 108861718052886) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 106507) (lf 900803493189844999) (lf 106507) (lf 106507)) (node (lf 12282355879) (lf 7379535393577343860780) (lf 12282355879) (lf 12282355879)) (node (lf 56630151012419) (lf 1103503964831989786) (lf 56630151012419) (lf 56630151012419)) (node (lf 15973761226) (lf 891813892295540772) (lf 15973761226) (lf 15973761226))) (node (node (lf 14027202705) (lf 837769590141796363) (lf 14027202705) (lf 14027202705)) (node (lf 16040468655) (lf 8486403092794760036404) (lf 16040468655) (lf 16040468655)) (node (lf 7449747535) (lf 87970057289736) (lf 7449747535) (lf 7449747535)) (node (lf 206716307161192) (lf 111063023288394) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 101715094462613) (lf 1008922871206674439) (lf 101715094462613) (lf 101715094462613)) (node (lf 135802505322647) (lf 8265096210403906191418) (lf 135802505322647) (lf 135802505322647)) (node (lf 52232641470487) (lf 93467883945996) (lf 52232641470487) (lf 52232641470487)) (lf 3195163))) (node (node (node (lf 1335443) (lf 3375457) (lf 1335443) (lf 1335443)) (node (lf 8265006124671624741008) (lf 7379562404179991855128) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 9445602264933595545776) (lf 8486511197877514797142) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1859779) (lf 93468823470106) (lf 1859779) (lf 1859779))) (node (node (lf 1155205) (lf 1116976279800709144) (lf 1155205) (lf 1155205)) (node (lf 96768164659336) (lf 7896107278036934131756) (lf 96768164659336) (lf 96768164659336)) (node (lf 8486466157489772093574) (lf 1103492970520854566) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 17248936113) (lf 999900283486847014) (lf 17248936113) (lf 17248936113))) (node (node (lf 1220629) (lf 864793387331960843) (lf 1220629) (lf 1220629)) (node (lf 1450157) (lf 9150593965840568942644) (lf 1450157) (lf 1450157)) (node (lf 1712209) (lf 101164197412872) (lf 1712209) (lf 1712209)) (node (lf 2105593) (lf 13557547082) (lf 2105593) (lf 2105593))) (node (node (lf 12550660251) (lf 1117010363385823243) (lf 12550660251) (lf 12550660251)) (node (lf 12953526453) (lf 7822320312737077985344) (lf 12953526453) (lf 12953526453)) (node (lf 52232909905947) (lf 7674755338759085572108) (lf 52232909905947) (lf 52232909905947)) (lf 3244331))) (node (node (node (lf 10000343173) (lf 3391859) (lf 10000343173) (lf 10000343173)) (node (lf 1351717) (lf 8043744270026546003992) (lf 1351717) (lf 1351717)) (node (lf 15235342531) (lf 1103466580228128776) (lf 15235342531) (lf 15235342531)) (node (lf 1099004218327990436) (lf 747685506053357600) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1695889) (lf 981879286095626284) (lf 1695889) (lf 1695889)) (node (lf 6862972516324592599178) (lf 9150548925446248644652) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12101532530700077023240) (lf 134703731949642) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 2007251) (lf 12349423658) (lf 2007251) (lf 2007251))) (node (node (lf 14295670933) (lf 1116994971498381370) (lf 14295670933) (lf 14295670933)) (node (lf 12148170915) (lf 8265042165009354391606) (lf 12148170915) (lf 12148170915)) (node (lf 15101206729) (lf 114358336749576) (lf 15101206729) (lf 15101206729)) (node (lf 3350935) (lf 114362497499206) (lf 3350935) (lf 3350935))) (node (node (lf 12684894357) (lf 1117015862219309152) (lf 12684894357) (lf 12684894357)) (node (lf 855787295844221098) (lf 9150548936441364922432) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 53332690034767) (lf 909828289731313684) (lf 53332690034767) (lf 53332690034767)) (lf 3522871))) (node (node (node (lf 1368199) (lf 3383707) (lf 1368199) (lf 1368199)) (node (lf 12148056197) (lf 7084360466799689891884) (lf 12148056197) (lf 12148056197)) (node (lf 14295834821) (lf 1103490769752735756) (lf 14295834821) (lf 14295834821)) (node (lf 108203214755541699262988326) (lf 8781559994178788212768) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 2214731785) (lf 963869285364187188) (lf 2214731785) (lf 2214731785)) (node (lf 103915728511117) (lf 7379535397975390371892) (lf 103915728511117) (lf 103915728511117)) (node (lf 1663171) (lf 855760904141242376) (lf 1663171) (lf 1663171)) (node (lf 8121147479) (lf 114361021104176) (lf 8121147479) (lf 8121147479))) (node (node (lf 118209782161559) (lf 963880277192015879) (lf 118209782161559) (lf 118209782161559)) (node (lf 9002857885867424759972) (lf 9150620988537844842550) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430134467) (lf 693631315408535564) (lf 14430134467) (lf 14430134467)) (lf 3162383)) (node (node (lf 10805829783) (lf 7822194189957278826520) (lf 10805829783) (lf 10805829783)) (node (lf 106115691405487) (lf 9150539933640156676168) (lf 106115691405487) (lf 106115691405487)) (node (lf 122610245099679) (lf 7453223278585886048278) (lf 122610245099679) (lf 122610245099679)) (lf 3162439)))) (node (node (node (node (lf 1106053) (lf 3359063) (lf 1106053) (lf 1106053)) (node (lf 12953329823) (lf 8043600154838469885976) (lf 12953329823) (lf 12953329823)) (node (lf 106115691389089) (lf 8412697198885266473044) (lf 106115691389089) (lf 106115691389089)) (node (lf 1153045214564843680) (lf 8191264178321450680342) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 1155211) (lf 954846692946640920) (lf 1155211) (lf 1155211)) (node (lf 11879637157) (lf 8264979109117012951084) (lf 11879637157) (lf 11879637157)) (node (lf 98531217785703672605851654) (lf 16442982432) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 827437) (lf 108862657576996) (lf 827437) (lf 827437))) (node (node (lf 5570207763) (lf 954863185621057590) (lf 5570207763) (lf 5570207763)) (node (lf 12819226791) (lf 8486457135990288580660) (lf 12819226791) (lf 12819226791)) (node (lf 6375989319) (lf 7305658325498614562824) (lf 6375989319) (lf 6375989319)) (node (lf 140754200477940) (lf 14899675230) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 101715631349909) (lf 1026937269984591883) (lf 101715631349909) (lf 101715631349909)) (node (lf 9076653869361651925142) (lf 8412679170193105797178) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12618104422856248672278) (lf 96766418878476) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3178785))) (node (node (node (lf 872488965) (lf 3514795) (lf 872488965) (lf 872488965)) (node (lf 3422871587) (lf 9150449835259330035736) (lf 3422871587) (lf 3422871587)) (node (lf 1597507) (lf 8412724223781565628506) (lf 1597507) (lf 1597507)) (node (lf 57731139264581) (lf 909831588668850202) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 253969) (lf 837764092583575563) (lf 253969) (lf 253969)) (node (lf 1400875) (lf 8486403088396713525292) (lf 1400875) (lf 1400875)) (node (lf 57729259987013) (lf 1103512761730449446) (lf 57729259987013) (lf 57729259987013)) (node (lf 17181819056) (lf 104464745562150) (lf 17181819056) (lf 17181819056))) (node (node (lf 46732801122309) (lf 954865381221548043) (lf 46732801122309) (lf 46732801122309)) (node (lf 12953460881) (lf 7379535399074901999670) (lf 12953460881) (lf 12953460881)) (node (lf 12396644407632502259728) (lf 936853185225162760) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2105537) (lf 14899724382) (lf 2105537) (lf 2105537))) (node (node (lf 14698373275) (lf 1026940571136852058) (lf 14698373275) (lf 14698373275)) (node (lf 12953526425) (lf 8412616123096857378880) (lf 12953526425) (lf 12953526425)) (node (lf 1558297154224275482) (lf 130851279847436) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3211569))) (node (node (node (lf 11074117765) (lf 3252619) (lf 11074117765) (lf 11074117765)) (node (lf 55528894341157) (lf 8265123213309972791320) (lf 55528894341157) (lf 55528894341157)) (node (lf 55531042021443) (lf 134702523547656) (lf 55531042021443) (lf 55531042021443)) (node (lf 57731273482311) (lf 909828290536620064) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 1302663) (lf 1035922479140667399) (lf 1302663) (lf 1302663)) (node (lf 3288703019) (lf 9150566939844758159404) (lf 3288703019) (lf 3288703019)) (node (lf 114912455598217) (lf 1103496271069052996) (lf 114912455598217) (lf 114912455598217)) (node (lf 2023603) (lf 7674755355251759988778) (lf 2023603) (lf 2023603))) (node (node (lf 30238650343447) (lf 963875882702389312) (lf 30238650343447) (lf 30238650343447)) (node (lf 12282388627) (lf 8265096208204882935862) (lf 12282388627) (lf 12282388627)) (node (lf 5839167571) (lf 999873891047030792) (lf 5839167571) (lf 5839167571)) (node (lf 3547567) (lf 999907975907491910) (lf 3547567) (lf 3547567))) (node (node (lf 103364831690900) (lf 1035953267949748324) (lf 103364831690900) (lf 103364831690900)) (node (lf 855786745484361882) (lf 9150566950839874437184) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6510338127) (lf 7453367392674450538516) (lf 6510338127) (lf 6510338127)) (lf 3506491))) (node (node (node (lf 9739988966106397196292) (lf 3539327) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 125905692565637) (lf 8264952087519248678956) (lf 125905692565637) (lf 125905692565637)) (node (lf 117111478853765) (lf 1103464382010146836) (lf 117111478853765) (lf 117111478853765)) (node (lf 1071983720075411622) (lf 828753601907441700) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 5436088337) (lf 981883684142137396) (lf 5436088337) (lf 5436088337)) (node (lf 846771849111306380) (lf 7379562419573154644020) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14027415749) (lf 7453151213295266594824) (lf 14027415749) (lf 14027415749)) (node (lf 974903) (lf 114361961480272) (lf 974903) (lf 974903))) (node (node (lf 6715326495144419672198) (lf 981894678989979720) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1499191) (lf 8043645209526441345082) (lf 1499191) (lf 1499191)) (node (lf 8043744303020015894674) (lf 6272631652368769122316) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3293455)) (node (node (lf 12819095707) (lf 8412490000317058220056) (lf 12819095707) (lf 12819095707)) (node (lf 105015911309487) (lf 8486466154184659615816) (lf 105015911309487) (lf 105015911309487)) (node (lf 1008928926440472734) (lf 91269531746326) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3424585)))) (node (node (node (node (lf 1597573) (lf 3391835) (lf 1597573) (lf 1597573)) (node (lf 12953329817) (lf 7379535382582227583000) (lf 12953329817) (lf 12953329817)) (node (lf 141300197744801) (lf 8486529211176512684116) (lf 141300197744801) (lf 141300197744801)) (node (lf 6778806307) (lf 122055857782806) (lf 6778806307) (lf 6778806307))) (node (node (lf 1155085) (lf 981868290710913048) (lf 1155085) (lf 1155085)) (node (lf 11879637129) (lf 7822284272944942678060) (lf 11879637129) (lf 11879637129)) (node (lf 118211393167559) (lf 1103473179177041956) (lf 118211393167559) (lf 118211393167559)) (node (lf 1648378493358686254) (lf 8191264186018032074788) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 10403094675) (lf 981884783653765174) (lf 10403094675) (lf 10403094675)) (node (lf 35737416622125) (lf 8412679166894570913844) (lf 35737416622125) (lf 35737416622125)) (node (lf 14966989007) (lf 855777396815904776) (lf 14966989007) (lf 14966989007)) (node (lf 2105589) (lf 891820491110137924) (lf 2105589) (lf 2105589))) (node (node (lf 720660063086346376) (lf 1117009263874179083) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 106115288719541) (lf 8412697184591615311930) (lf 106115288719541) (lf 106115288719541)) (node (lf 122609976533143) (lf 12349177868) (lf 122609976533143) (lf 122609976533143)) (lf 3227941))) (node (node (node (lf 1409392645) (lf 3424615) (lf 1409392645) (lf 1409392645)) (node (lf 11476967587) (lf 8412616101106624823320) (lf 11476967587) (lf 11476967587)) (node (lf 5570617411) (lf 9150612001129799385178) (lf 5570617411) (lf 5570617411)) (node (lf 7047258181) (lf 8191264180520473935898) (lf 7047258181) (lf 7047258181))) (node (node (lf 385035) (lf 900814488306286599) (lf 385035) (lf 385035)) (node (lf 102816082665643) (lf 8265096202707324796972) (lf 102816082665643) (lf 102816082665643)) (node (lf 57729259986953) (lf 134703329247300) (lf 57729259986953) (lf 57729259986953)) (node (lf 974947) (lf 11140923430) (lf 974947) (lf 974947))) (node (node (lf 12147925139) (lf 981886979388424203) (lf 12147925139) (lf 12147925139)) (node (lf 3691421747) (lf 7379562420672666271798) (lf 3691421747) (lf 3691421747)) (node (lf 123709085573321) (lf 7453376393276635529224) (lf 123709085573321) (lf 123709085573321)) (node (lf 3195139) (lf 108864805060676) (lf 3195139) (lf 3195139))) (node (node (lf 8043618172539877081226) (lf 1026943867054456839) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1531963) (lf 8043735284817523802176) (lf 1531963) (lf 1531963)) (node (lf 122610245066907) (lf 675621314945531924) (lf 122610245066907) (lf 122610245066907)) (lf 3424565))) (node (node (node (lf 13221798021) (lf 3449251) (lf 13221798021) (lf 13221798021)) (node (lf 11611185315) (lf 8412724187497681911832) (lf 11611185315) (lf 11611185315)) (node (lf 11953940559313576148996) (lf 1103496267042521096) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 57731273252903) (lf 7453367399271520305184) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1695903) (lf 1116987274916986924) (lf 1695903) (lf 1695903)) (node (lf 26941055082509) (lf 8486529189186280128556) (lf 26941055082509) (lf 26941055082509)) (node (lf 110514207752328) (lf 16443293766) (lf 110514207752328) (lf 110514207752328)) (node (lf 1108019663920054450) (lf 909828291610361904) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 84022336846697872777953286) (lf 1026926274868150283) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1482805) (lf 8412679167994082541622) (lf 1482805) (lf 1482805)) (node (lf 5839151171) (lf 7305586270103599759372) (lf 5839151171) (lf 5839151171)) (node (lf 3227913) (lf 8781587038866296668234) (lf 3227913) (lf 3227913))) (node (node (lf 1302559) (lf 1117019160485757030) (lf 1302559) (lf 1302559)) (node (lf 1548475) (lf 8486529200181396406336) (lf 1548475) (lf 1548475)) (node (lf 6376054863) (lf 909808495569223700) (lf 6376054863) (lf 6376054863)) (lf 3408193))) (node (node (node (lf 9740205143287027277830) (lf 810731504870522904) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 30239724199971) (lf 7379517379178834346028) (lf 30239724199971) (lf 30239724199971)) (node (lf 15369543813) (lf 1103473178237517846) (lf 15369543813) (lf 15369543813)) (node (lf 57731273498697) (lf 7453250307880231714852) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 10805715085) (lf 1026919677798285319) (lf 10805715085) (lf 10805715085)) (node (lf 3288719399) (lf 8265006135112823734324) (lf 3288719399) (lf 3288719399)) (node (lf 13960298692) (lf 7453160220494521352200) (lf 13960298692) (lf 13960298692)) (node (lf 16712130791) (lf 891820490707484740) (lf 16712130791) (lf 16712130791))) (node (node (lf 7896026205551422750854) (lf 1026930675532202056) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1396180759362289686) (lf 9150449853951027707962) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 186922681647124) (lf 8191093036038052151308) (lf 186922681647124) (lf 186922681647124)) (lf 3227925)) (node (node (lf 14966841503) (lf 6862999526919656341528) (lf 14966841503) (lf 14966841503)) (node (lf 864796144299327646) (lf 9150566955237920948296) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 193520556818512) (lf 909828289865531414) (lf 193520556818512) (lf 193520556818512)) (lf 3195211))))) (node (node (node (node (node (lf 286725) (lf 3260753) (lf 286725) (lf 286725)) (node (lf 35736342700049) (lf 8043591147639215128600) (lf 35736342700049) (lf 35736342700049)) (node (lf 21475369008) (lf 9150620998433449492552) (lf 21475369008) (lf 21475369008)) (node (lf 141302345490641) (lf 104463671820310) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 13490135177) (lf 837753102634795032) (lf 13490135177) (lf 13490135177)) (node (lf 88859811120685952352403462) (lf 8486322023603420708908) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 56630151028807) (lf 1103512760656707606) (lf 56630151028807) (lf 56630151028807)) (node (lf 16040878251) (lf 96768029491236) (lf 16040878251) (lf 16040878251))) (node (node (lf 14026940553) (lf 1116991672695062580) (lf 14026940553) (lf 14026940553)) (node (lf 11879702699) (lf 8043681235024925491252) (lf 11879702699) (lf 11879702699)) (node (lf 5436465227) (lf 84671522357256) (lf 5436465227) (lf 5436465227)) (node (lf 16577650871) (lf 936859785516154954) (lf 16577650871) (lf 16577650871))) (node (node (lf 18143619751945) (lf 1117002668079775816) (lf 18143619751945) (lf 18143619751945)) (node (lf 135802102669463) (lf 8412616119798322495546) (lf 135802102669463) (lf 135802102669463)) (node (lf 1098995421161226388) (lf 855777397084340236) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3293463))) (node (node (node (lf 1204363) (lf 3277151) (lf 1204363) (lf 1204363)) (node (lf 106113677861009) (lf 8412553050711841521688) (lf 106113677861009) (lf 106113677861009)) (node (lf 141300197695665) (lf 8486484176279750525014) (lf 141300197695665) (lf 141300197695665)) (node (lf 15369789603) (lf 7453223280784909303834) (lf 15369789603) (lf 15369789603))) (node (node (lf 1187981) (lf 1035911484024225803) (lf 1187981) (lf 1187981)) (node (lf 12416589961) (lf 8486367059599694495788) (lf 12416589961) (lf 12416589961)) (node (lf 7896134315035445444742) (lf 134701181108260) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040911055) (lf 104465954029606) (lf 16040911055) (lf 16040911055))) (node (node (lf 14161207443) (lf 1116992772206690358) (lf 14161207443) (lf 14161207443)) (node (lf 11879702701) (lf 9150566944242804670516) (lf 11879702701) (lf 11879702701)) (node (lf 14966972615) (lf 891813890416492552) (lf 14966972615) (lf 14966972615)) (node (lf 25636552814) (lf 13289111622) (lf 25636552814) (lf 25636552814))) (node (node (lf 10404224882845061103626) (lf 1035945571099918422) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 136902151184567) (lf 8486529196882861523002) (lf 136902151184567) (lf 136902151184567)) (node (lf 1108007568553853078) (lf 7453376395475658784780) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3309863))) (node (node (node (lf 4630814725) (lf 3309935) (lf 4630814725) (lf 4630814725)) (node (lf 12013887651) (lf 8412670144302153367576) (lf 12013887651) (lf 12013887651)) (node (lf 15235326147) (lf 9150621013826612281444) (lf 15235326147) (lf 15235326147)) (node (lf 125909316706469) (lf 828753601639006240) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1187975) (lf 963864884028997639) (lf 1187975) (lf 1187975)) (node (lf 11745452195) (lf 8265105209906579554348) (lf 11745452195) (lf 11745452195)) (node (lf 12101532530700077023300) (lf 134705074077790) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 1666396739890462770) (lf 792726999885283370) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 117110136316053) (lf 1026922978950807610) (lf 117110136316053) (lf 117110136316053)) (node (lf 3959840787) (lf 7822320307239519846454) (lf 3959840787) (lf 3959840787)) (node (lf 1843409) (lf 111059801817096) (lf 1843409) (lf 1843409)) (node (lf 3293443) (lf 7674755370644922777670) (lf 3293443) (lf 3293443))) (node (node (lf 12684845205) (lf 1035951066443415563) (lf 12684845205) (lf 12684845205)) (node (lf 1414162721943142426) (lf 8043744292016778559552) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 120410617757850) (lf 87970862596116) (lf 120410617757850) (lf 120410617757850)) (lf 3408183))) (node (node (node (lf 581639) (lf 3219847) (lf 581639) (lf 581639)) (node (lf 12148121765) (lf 9150620972045170425880) (lf 12148121765) (lf 12148121765)) (node (lf 14295802051) (lf 1103466580496564236) (lf 14295802051) (lf 14295802051)) (node (lf 65427854647335) (lf 111061412429856) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 2214731789) (lf 900818890580885556) (lf 2214731789) (lf 2214731789)) (node (lf 103915728511147) (lf 7822239241346715402292) (lf 103915728511147) (lf 103915728511147)) (node (lf 1486230763019452426) (lf 134704133898320) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 2023543) (lf 108863462883376) (lf 2023543) (lf 2023543))) (node (node (lf 118207768879251) (lf 1116998268757737483) (lf 118207768879251) (lf 118207768879251)) (node (lf 169328347742228) (lf 8486511180285328752694) (lf 169328347742228) (lf 169328347742228)) (node (lf 14295916739) (lf 6272586616372495335436) (lf 14295916739) (lf 14295916739)) (node (lf 3195149) (lf 1071978764487688286) (lf 3195149) (lf 3195149))) (node (node (lf 6375596059) (lf 6862963498122637312024) (lf 6375596059) (lf 6375596059)) (node (lf 1548469) (lf 8265096218100487585864) (lf 1548469) (lf 1548469)) (node (lf 123710025195679) (lf 7453205264187376533526) (lf 123710025195679) (lf 123710025195679)) (lf 3195205)))) (node (node (node (node (lf 548875) (lf 3424597) (lf 548875) (lf 548875)) (node (lf 10625756950164884619280) (lf 9150395792063801491480) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 106115691421881) (lf 8486466160781729382484) (lf 106115691421881) (lf 106115691421881)) (node (lf 140752589668560) (lf 891795196571336726) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 221195) (lf 900803497418096664) (lf 221195) (lf 221195)) (node (lf 15503646887) (lf 7822257251347178405932) (lf 15503646887) (lf 15503646887)) (node (lf 56630687883331) (lf 1103472079396962336) (lf 56630687883331) (lf 56630687883331)) (node (lf 15973761194) (lf 909828290805055524) (lf 15973761194) (lf 15973761194))) (node (node (lf 7674638256168252833928) (lf 837769595577647158) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11745452199) (lf 9150485879449511854132) (lf 11745452199) (lf 11745452199)) (node (lf 5302214727) (lf 720650714149552136) (lf 5302214727) (lf 5302214727)) (node (lf 206716307161192) (lf 1071967774337515594) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 88520954929289) (lf 1008922873824018516) (lf 88520954929289) (lf 88520954929289)) (node (lf 135801968320663) (lf 8412670162993851039802) (lf 135801968320663) (lf 135801968320663)) (node (lf 47834326425623) (lf 8191120057635816423436) (lf 47834326425623) (lf 47834326425623)) (lf 3244315))) (node (node (node (lf 1597587) (lf 3408225) (lf 1597587) (lf 1597587)) (node (lf 2617548835) (lf 8043645190834743672856) (lf 2617548835) (lf 2617548835)) (node (lf 9445602264933595545760) (lf 9150593984532266614870) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1859747) (lf 909828290133966874) (lf 1859747) (lf 1859747))) (node (node (lf 1417357) (lf 810742494416699403) (lf 1417357) (lf 1417357)) (node (lf 101166211170440) (lf 8043681230626878980140) (lf 101166211170440) (lf 101166211170440)) (node (lf 8486466157489704943750) (lf 1103496269055787046) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040730801) (lf 891817190964641830) (lf 16040730801) (lf 16040730801))) (node (node (lf 29138736029715) (lf 864793392365174842) (lf 29138736029715) (lf 29138736029715)) (node (lf 106114751766673) (lf 8486529193584326639668) (lf 106114751766673) (lf 106114751766673)) (node (lf 1513262256791076936) (lf 882809989696618504) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 17249018081) (lf 999910180702109770) (lf 17249018081) (lf 17249018081))) (node (node (lf 14698143899) (lf 1008926169741606919) (lf 14698143899) (lf 14698143899)) (node (lf 106115288703129) (lf 7896107289032050409536) (lf 106115288703129) (lf 106115288703129)) (node (lf 52232909840411) (lf 111060070252556) (lf 52232909840411) (lf 52232909840411)) (lf 3260715))) (node (node (node (lf 11074084997) (lf 3424627) (lf 11074084997) (lf 11074084997)) (node (lf 29140078338083) (lf 8265105198911463276568) (lf 29140078338083) (lf 29140078338083)) (node (lf 8338874188302428700867) (lf 1103469878763061256) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 134155788124324) (lf 7453250305681208459296) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 1302667) (lf 1008900880973791239) (lf 1302667) (lf 1302667)) (node (lf 1417261) (lf 8265123224305089069100) (lf 1417261) (lf 1417261)) (node (lf 12101532530700077006856) (lf 2007230) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 2007219) (lf 999900283755282474) (lf 2007219) (lf 2007219))) (node (node (lf 7822230218758660702340) (lf 900825487650652224) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12148170899) (lf 8412616117599299239990) (lf 12148170899) (lf 12148170899)) (node (lf 14027399313) (lf 122054918258696) (lf 14027399313) (lf 14027399313)) (node (lf 3449251) (lf 122059079008326) (lf 3449251) (lf 3449251))) (node (node (lf 12684894349) (lf 1035953265466703879) (lf 12684894349) (lf 12684894349)) (node (lf 855787295844221082) (lf 8265123235300205346880) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 6510338139) (lf 12349243412) (lf 6510338139) (lf 6510338139)) (lf 3359035))) (node (node (node (lf 1630343) (lf 3408255) (lf 1630343) (lf 1630343)) (node (lf 15369412773) (lf 7379508371979579588652) (lf 15369412773) (lf 15369412773)) (node (lf 15369576645) (lf 1103496267310956556) (lf 15369576645) (lf 15369576645)) (node (lf 131407143297191) (lf 122056528871456) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 3288473609) (lf 963869282075574283) (lf 3288473609) (lf 3288473609)) (node (lf 846773498580123812) (lf 8043618184630142189620) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1794251) (lf 7453115184498247565320) (lf 1794251) (lf 1794251)) (node (lf 8121147447) (lf 11812012080) (lf 8121147447) (lf 8121147447))) (node (node (lf 118208171532435) (lf 963880280480464968) (lf 118208171532435) (lf 118208171532435)) (node (lf 9002857885867424759956) (lf 7379562422871689527354) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430134419) (lf 8781343810401557757964) (lf 14430134419) (lf 14430134419)) (lf 3211535)) (node (node (lf 12819112095) (lf 7895981166252251250712) (lf 12819112095) (lf 12819112095)) (node (lf 106115691405471) (lf 8043744296414825070664) (lf 106115691405471) (lf 106115691405471)) (node (lf 1008928926708973774) (lf 828753600967917590) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3211591)))) (node (node (node (node (lf 1138821) (lf 3424599) (lf 1138821) (lf 1138821)) (node (lf 15100813471) (lf 8412535036313332006936) (lf 15100813471) (lf 15100813471)) (node (lf 141300197744825) (lf 8412724220483030745172) (lf 141300197744825) (lf 141300197744825)) (node (lf 140752589553824) (lf 909809595080851478) (lf 140752589553824) (lf 140752589553824))) (node (node (lf 1269899) (lf 963853892201398296) (lf 1269899) (lf 1269899)) (node (lf 12416508069) (lf 8486340038001930223660) (lf 12416508069) (lf 12416508069)) (node (lf 98531217821735768159698950) (lf 1103503965234642976) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1957999) (lf 891802893152731172) (lf 1957999) (lf 1957999))) (node (node (lf 1812127763) (lf 963870384875814966) (lf 1812127763) (lf 1812127763)) (node (lf 16040452263) (lf 9150539922645040398388) (lf 16040452263) (lf 16040452263)) (node (lf 7449862223) (lf 91268592222216) (lf 7449862223) (lf 7449862223)) (node (lf 1153058410315284664) (lf 1507432) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 101715094446217) (lf 1035944471588290644) (lf 101715094446217) (lf 101715094446217)) (node (lf 9076626847213796245654) (lf 8486466146488078221370) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12618104419007622332438) (lf 792710507210866700) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3244321))) (node (node (node (lf 1409359877) (lf 3539297) (lf 1409359877) (lf 1409359877)) (node (lf 3422904355) (lf 7896107267041817853976) (lf 3422904355) (lf 3422904355)) (node (lf 4765294659) (lf 8486511200076538052698) (lf 4765294659) (lf 4765294659)) (node (lf 57731139264549) (lf 7453376403172240179226) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 385041) (lf 837764098019508268) (lf 385041) (lf 385041)) (node (lf 10994466657705893576714) (lf 9150485875051465343020) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 40136939708425) (lf 16443064362) (lf 40136939708425) (lf 40136939708425)) (node (lf 15973613744) (lf 108862791794726) (lf 15973613744) (lf 15973613744))) (node (node (lf 10182836929063844724740) (lf 963872583899070522) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1581233) (lf 8264979114614571089974) (lf 1581233) (lf 1581233)) (node (lf 1513262256791027728) (lf 12751798280) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 17248821441) (lf 1556584) (lf 17248821441) (lf 17248821441))) (node (node (lf 120407194820755) (lf 1035947767908483083) (lf 120407194820755) (lf 120407194820755)) (node (lf 16711688377) (lf 8486403099391829803072) (lf 16711688377) (lf 16711688377)) (node (lf 1558297154224209946) (lf 1071933684510949388) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3244337))) (node (node (node (lf 13221601413) (lf 3375481) (lf 13221601413) (lf 13221601413)) (node (lf 55528894275589) (lf 8412697165899917639704) (lf 55528894275589) (lf 55528894275589)) (node (lf 55531042054213) (lf 1103489669972656136) (lf 55531042054213) (lf 55531042054213)) (node (lf 61029942616135) (lf 12349341728) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1433735) (lf 1035922479140667403) (lf 1433735) (lf 1433735)) (node (lf 24741897609229) (lf 8412724198492798189612) (lf 24741897609229) (lf 24741897609229)) (node (lf 114362699792580) (lf 16443277380) (lf 114362699792580) (lf 114362699792580)) (node (lf 1859795) (lf 111062083518506) (lf 1859795) (lf 1859795))) (node (node (lf 47832447000599) (lf 981890277923356683) (lf 47832447000599) (lf 47832447000599)) (node (lf 12550824099) (lf 8412670160794827784246) (lf 12550824099) (lf 12550824099)) (node (lf 6107603027) (lf 1071931485487693832) (lf 6107603027) (lf 6107603027)) (node (lf 3383707) (lf 8781650087062056714310) (lf 3383707) (lf 3383707))) (node (node (lf 103364831690892) (lf 1117018059967332359) (lf 103364831690892) (lf 103364831690892)) (node (lf 12953559227) (lf 8412724209487914467392) (lf 12953559227) (lf 12953559227)) (node (lf 6510338079) (lf 108861583835156) (lf 6510338079) (lf 6510338079)) (lf 3522875))) (node (node (node (lf 79791760533807327459983364) (lf 83571943604235) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 125906229436549) (lf 8486313016404165951532) (lf 125906229436549) (lf 125906229436549)) (node (lf 125907571875973) (lf 16442884116) (lf 125907571875973) (lf 125907571875973)) (node (lf 1108012517094375590) (lf 855775199671664676) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 5436219409) (lf 1008905279020367879) (lf 5436219409) (lf 5436219409)) (node (lf 846773498580074636) (lf 7822284277342989189172) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14027415693) (lf 81372987424776) (lf 14027415693) (lf 14027415693)) (node (lf 7986798679) (lf 1556664) (lf 7986798679) (lf 7986798679))) (node (node (lf 7895918115861830975622) (lf 1008916276754251848) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 30239992635415) (lf 8265006138411358617658) (lf 30239992635415) (lf 30239992635415)) (node (lf 1744981) (lf 855774098549407756) (lf 1744981) (lf 1744981)) (lf 3326223)) (node (node (lf 14966579355) (lf 8486276976612030644248) (lf 14966579355) (lf 14966579355)) (node (lf 105015911309471) (lf 9150548940839411433544) (lf 105015911309471) (lf 105015911309471)) (node (lf 1004422578034032798) (lf 747680008495218710) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3457353)))) (node (node (node (node (lf 1138823) (lf 3440987) (lf 1138823) (lf 1138823)) (node (lf 15100813465) (lf 7822257240352062128152) (lf 15100813465) (lf 15100813465)) (node (lf 106115557171377) (lf 9150611997831264501844) (lf 106115557171377) (lf 106115557171377)) (node (lf 6913024067) (lf 10067181590) (lf 6913024067) (lf 6913024067))) (node (node (lf 9887652990688889487364) (lf 981868290979348504) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12416508041) (lf 7896071249239915102252) (lf 12416508041) (lf 12416508041)) (node (lf 127007486189767) (lf 1103490771363348516) (lf 127007486189767) (lf 127007486189767)) (node (lf 1958119) (lf 909817291662245924) (lf 1958119) (lf 1958119))) (node (node (lf 12013707411) (lf 1026920777309929483) (lf 12013707411) (lf 12013707411)) (node (lf 35737416605713) (lf 8486466143189543338036) (lf 35737416605713) (lf 35737416605713)) (node (lf 16040730831) (lf 7453250292487068925960) (lf 16040730831) (lf 16040730831)) (node (lf 2105533) (lf 909834889619652676) (lf 2105533) (lf 2105533))) (node (node (lf 828746454143238280) (lf 1117009265149542484) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12416639157) (lf 9150566947541339553850) (lf 12416639157) (lf 12416639157)) (node (lf 1108007568553951430) (lf 999900281742016524) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3162407))) (node (node (node (lf 2483134469) (lf 3457383) (lf 2483134469) (lf 2483134469)) (node (lf 12013838499) (lf 8486403077401597247512) (lf 12013838499) (lf 12013838499)) (node (lf 6644392003) (lf 9150621008329054142554) (lf 6644392003) (lf 6644392003)) (node (lf 7047258149) (lf 909811794104107034) (lf 7047258149) (lf 7047258149))) (node (node (lf 647179) (lf 900814492534374444) (lf 647179) (lf 647179)) (node (lf 11745468587) (lf 8412670155297269645356) (lf 11745468587) (lf 11745468587)) (node (lf 57729796874309) (lf 134703463465030) (lf 57729796874309) (lf 57729796874309)) (node (lf 974931) (lf 999890383721447462) (lf 974931) (lf 974931))) (node (node (lf 14295408787) (lf 981886982677020730) (lf 14295408787) (lf 14295408787)) (node (lf 3959857203) (lf 7822284278442500816950) (lf 3959857203) (lf 3959857203)) (node (lf 14027448521) (lf 108860778528776) (lf 14027448521) (lf 14027448521)) (node (lf 3219847) (lf 8781541999571487998020) (lf 3219847) (lf 3219847))) (node (node (lf 10805797013) (lf 1026943867054456843) (lf 10805797013) (lf 10805797013)) (node (lf 32439015923739) (lf 8265096213702441074752) (lf 32439015923739) (lf 32439015923739)) (node (lf 122610245001371) (lf 6272586620770541846548) (lf 122610245001371) (lf 122610245001371)) (lf 3473717))) (node (node (node (lf 1105927) (lf 3473785) (lf 1105927) (lf 1105927)) (node (lf 12148056227) (lf 8486511163792654336024) (lf 12148056227) (lf 12148056227)) (node (lf 11953940565910645915652) (lf 16442785800) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 61029808365639) (lf 7453376406470775062560) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1695919) (lf 819754097556504628) (lf 1695919) (lf 1695919)) (node (lf 3288703013) (lf 9150611975841031946284) (lf 3288703013) (lf 3288703013)) (node (lf 114362699792520) (lf 134703462809670) (lf 114362699792520) (lf 114362699792520)) (node (lf 2040053) (lf 12349472816) (lf 2040053) (lf 2040053))) (node (node (lf 84023517438318590189256710) (lf 1026926277485690944) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 29140480991253) (lf 8486466144289054965814) (lf 29140480991253) (lf 29140480991253)) (node (lf 5839151123) (lf 7453160222693544607756) (lf 5839151123) (lf 5839151123)) (node (lf 3260681) (lf 13556842570) (lf 3260681) (lf 3260681))) (node (node (lf 2214846491) (lf 1117019159478976523) (lf 2214846491) (lf 2214846491)) (node (lf 12953559221) (lf 9150611986836148224064) (lf 12953559221) (lf 12953559221)) (node (lf 6376054815) (lf 122055723565076) (lf 6376054815) (lf 6376054815)) (lf 3440961))) (node (node (node (lf 10268778629) (lf 810731499300257803) (lf 10268778629) (lf 10268778629)) (node (lf 56628540137507) (lf 7896026213243641315372) (lf 56628540137507) (lf 56628540137507)) (node (lf 8412670170696942895236) (lf 1103496267982045206) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66527500755017) (lf 93469494558756) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 11879456909) (lf 1026919677798285323) (lf 11879456909) (lf 11879456909)) (node (lf 7449485359) (lf 8412580087702768582708) (lf 7449485359) (lf 7449485359)) (node (lf 13960298636) (lf 82472499068936) (lf 13960298636) (lf 13960298636)) (node (lf 16712130775) (lf 909834889216999492) (lf 16712130775) (lf 16712130775))) (node (node (lf 1253401) (lf 1035937872303685639) (lf 1253401) (lf 1253401)) (node (lf 11437512780695877238806) (lf 7822320309438543102010) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1531270608053633044) (lf 738667311682322444) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3162391)) (node (node (lf 8191210140627843104918) (lf 7084360455804573614104) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 864796144299262110) (lf 8412724213885960978504) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 193520556818464) (lf 12349259798) (lf 193520556818464) (lf 193520556818464)) (lf 3260747))))))
set_option maxRecDepth 524288 in
private def p29168 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x200429950c983963702863c06f095d423e2f985f50ad6171a3c8d08f0f2143162e98ac4a1871184860c54309f91e2e432878aa17f04440c0815ca17b025c0fb90b6a17707b4070477382ca04aa26ac05109a90a16032828481871dcc06150b98226069a086c10d0a36038285bc10d216b147407047ed8fda1d62859c32901c140ae180902a8fdf1fbc3fec8670ff942c604c830701c11db603080c30eda21943ac8079000e21a2826c33301c11fc6070809503ad1dc6061904d02bd0026061876d0ee2219442a87590fe201dc0048492a15f151c35d50ad8eba1eb2855c061030a057a816c76d018521a68168284909b21a442686c6a1531e5c106505980c24162853c441094d429607690a380c201f282cc03900e91e9e0c280ed05fa1e9a81bc5fb0a691e9e030905910521e9c1418011000e40da82cc0610ec21e1c82c50a18f061e3a81fc013018640fc39e47b190521ec23f4c8550fd1427e11e82f2a13b046c83b476f8ede030a84dc30d0d654266839820c87030e04218509780c2039404f80770eba1da284ac55b0b9616d2849c1e9202a0f0c848c86f0fa321a43e8508f908a1eba846c7b110521daa845c85b0fbd1d263a48808a053155c81447538ea620427d8cfb10bfd4226374870e9fc321bc40ec86910391f3e7f087ce90b7217442d47758eea030a843c819106a21ca406c86910193e9e0c083628f530cfc1b143218f523e9c1904ff1880e3fc43e75085a0260d82841c6f30ba61ca2840c33f06c141fe0fa8402a0fb0cdc216507b86820f0a83cc51f01c141de03581f9070605d2837c33f20dd1e9603287730f4a030c34c82868f570adc061903f0f5541d643287a88f4721543d150738f2e1d7642a875ca0d30194834507180c6030c8268162a0df0d847e983c2908721b43e747438f461d0c421869ca0db0d84829d0130e1d1d9e8298766a0d71eac829d0530649064e0268192a0d300dc03a506781e61eca435c8670ecd1d5e3ab886b0e51417617f87b28f430244032823320ba0adc3d0904b90ce1eaa3cfc06520b91dde07482dd06491d36025804d03b11d26061874d0eed1cee3cf87a70e761d243ac87f3209541963b880c2a097412c03c506390aa1fc2830c79f20b9417e3d388290fe541761198284a0b710ec2c884968f67030c3b6873b0f660c9282cc075000a057282bc09f064241563b3905390ce1ed2828c09b209f1464070478390aa1e0a826c78310aa1dc2825c00909291dfe432877e8e7f018c39f4f7d80c600e4076818500ea030c7be8758a09321143c8504786ea0fea819d0330f3d41160f2815ca0870c541cb504190ca1e7a3c6c8670f191fb643287eca07f219c3b7503d88320ffa3ffc791108a1ffa3cac795041d40ee10680c31efa1e5239fc11701861db43b787710e761cfc3a187950f1a1e0c10781a90b96057a81cc11b02e91e163c288450f4940de0ae8075206b1dfc819c8650eb11dee433877aa0630cdc219502f8e921e9a816c7a701861d243ba502b84660a0a7bec8650ed906f604b81bc8be317c435943fd8dd23df21fdc3fd01b60fea3e6c6e308da160a3aac7550f993f4e7e987ce9f770f8c7dd50298afa409e40887110ea71d4c43050259fca403e807886aa0470cdc810c7350d75407e36285b4a03b05b41cb501b814e140a80cc6eb0cfe1c3280bc811067e1d4c3e08362a02b1ba43944fc79f8e1f3a809c8590f7721a43dd501190b21c42803c6e5200d1d3e42d874f0fbe101a40ac815201f1d5c42b8710a01b0c6c203500b87ce1c8a804c6f70912164a803c34906dd401639690038e023f12800c12d06c53ffe3a988330bfd0e9e38086df0e620e9c38c47178dbe1cb438b4ffd8e0e3fee36f872d0e293fe636283629fef1ba43884ff5847e00ca7f9c6e3025a16127f8c7570fb53fbe2ff855510623fb6407857c9fd720cc3a98fe98fc210227f3c5570b693f9637a87289fc708242044fe18eae1f6c2044fdf8fb61f1643687c49fbb1b7c1dc87189fb705140ea4fd98ab616d27ebc6e30ac605142c247bd8f7a10243a787de9fab21ac7e9c86d0f713f4619e83629f9f021c26f4fcd82ae0df27e5c7310dbe0edc38c484f909e1b1a407c85d101d3f26405881b90da206a7e3c86d10ad3f1636f87149f871d3c3e4837c9f8321b440a4fbf90ba1ef27dec0a70446075a7ddc221014e075a7dcc1570b293ede3658f809f6b13bc27e4fb38bfa3ec642d885d1061192637086489f5f1bd41bd4fad8aaa15ea174c23d05d20b327d5cd4d097234fa38dc72f0e353ea6192879f1f4f21943d94fa587b60f4a7d1c3e10e453e8603784a90e06129a0c9c0690206064c0444f9f908a1e127cec3d906960db27cdc0d301b200ca11fc23f04821b722d0c7030b4201bc29084a89f3301bc29084a69f2f1bfc2f74f958d661aec1868f938a5603827c8c1210ae93e3e398871a9f1b173c3004f8b8dbe1c6a2d3c5a70da616827c4c60d0e45181e30387229f0f1b94137864e9f0b168c2d087030be3146c03784d1088212a22f7c5f101ba17ba26ac069020e13540444f8387d21c8a7c0c3e30e45090e12182cc907321a441c4f7f824204a40ea4f7d8e1e3dee3938f7990ae3dde436886a9eeb1bb43884f738dde1c427b8c5670ad200ca7b7c34107813db6121830f05253dae2e58f698ab616ca263c489098d) (ReplayFast.packedGroup 6 0x8fc13c44378a52107622084a8864313ec6ec40b981de0bec1688320808f1b9436f83ba80833aec02080b9008d0c8e16980e92159011e0bf832301ee03a46778dad09aa36946cd823305f60a942578d79056e011c3d6879d04b219046d843238466433486a8cee817301040bf8ebb05f60c8c68580fb0096022425890cb017203dc73284d509a639747358e5f086e197442a879e8647010475d83231a8e03dc07e8f2d02fe012c044876b0a8610723b5c2ab01ee1e84168876a8f4303f40bf81ef082a08b4025808900d203dc04a87a10a823d6c32e86591e8e434c7ae43238646351a3dac38320bd14ce3fd853286473cb475d8323054a3c2220ec2a51e0d0c8e15582331d3e42b2020cebb1e5a010407483231ae233bc20e82a51b35107607480f71b5a08cc17d84af056e1eb43d1828306ea366c0f780e3082a0664116905b0a9a064a191c0411cce03dc0718ebb1e5a07bc1918c5b1a8a073c391841d0f6a34a420e81ef1f6d1ed611681cf1f110c8e07b80e31d763cb419182d10ed60a9482282a5009602242a18f068ed7073c6508e990e461aac34843239e5a07bc75d823305f61e8415b87ad20961e8c3da828306ea1dac1528323080a3c3432c90771e1d1dae3b581991e111dae02581ef01c602241558415045a182e2a0906080833aec119860b008243546b840418466019417d8091219a33bc16987a1056e19443d687b10f061e8c3b5828306ea3df40c48cfd03ca045c0af87750b1612442828d3d218e10d42208747008234e27beccef1efa33d2866d0cd054a08cc6cd90d585a642b2869c3190a520382866c233212712bc856505b83de07641ee90cd0d213df601e809e8c173aec796860b0396342c0e88f7d04660bec1689093056e10143d687a30d260a0c36c837520b543460cb8e548c173aec30590cb1a15433e2a186baa1971d247bece45054a39523a4c23305f60b447be460b9d763cb43a48d2919ea044c0f78415039e182c7dbc1911f6e33f2305cc5b01fa07bc119806505f602441168f890e4635143058d4903ce142c061906520921e8c0d38283208f0ef482347499e5a3aec8658e9f0e92411610e818f03de37f47dbc78506ea41dc34847499e5a3aec0e78e9f00ca1d22750c46f1f6e19223a4c0fd0096022425881ef05f602446608723083a08b42fc8f890c163c1c785853703ce142c3a44785a0561e148224e9f809603f40e782d103de08cc17d8415054a06646508e9f045a02247c485f909623a6429b880510061e8c82582830f3e0aec1ba8659077a3a84866c31907f1432e75d90bf846642b617d8f7ca15720643a850978eba01d2429c44108fd0c861188039056e42b403a400785a60bec0488853000e0c82846c03f0462027c84682b6a127024416882310641111e3f18408888b111c22286dca06b01d481a9044a0ef0c64200506b8c161c8a82fd077024a416e1e983faa0af0dec81bc7c50f7140b617d82d104623df683582b690db1cb47c548698f3a1eb2433c8330bf921963ad886b05c2027a42ec86b013d1d9e3b3809e87330e8c116439187221b541cc4855a0be125239fc1e70e7d0c8617d832090a7023482b485180ca21a23d2c3050f49213e0f290928e77019c39d484b83c23df22d0c5a10b4521262859036908f144482d4845811a425a420c1e1217d0436037810c907f078485547a783c21e9a3d0c3010f4101e6030807880eb018403a407b80c201ea03bc06100ed069e04781a68507019414142b981220ae215bc091056d06a604781a8892b019c24a409f811a027a273c09309cd124e0338492892f019c24b428780ca0a1a0b1c06302c5057e031815e82c3018c0b0415d80c60572272c09309c913a604984e88143023405042bb81220aea38ac6df0e2920f642e884e906b217441e481790ba205a3fac85d0fe91f2642e87c88e8321543a0479d90aa1e723bec8550ef91fee432902c8e73219439c47e590ca1fea3f1c7e50fc51f5e3f287d68f871f943e140f9906a03e2419c8351065208641a8820903320d440c4811906a20423fcc8350ff1012642480489077212441f47f790921fda3a5c86d0e9520ae436883a8fb31f6441548098fb220223f5c7d90fd520a64148846904f20a442047e7908a209a3ccc8450f311cf6433873c8f37219c3f3477990ce1e6a363c8530d8d1d4642886c68e97212c36340f98ef203e2024c7510091004e3a580128e8f1d1c00947458e8a004a3a0c74100251cf639e80128e731ce4009503981da018481c502b80ca40aa822c11700c6411285cc1df21711c6e36f871a85d302641744f8f8dbe3e3a325c6e10c950dc63728370852701b414942cd81320b32121c099048516163718584895301bc254417580d605d20bdc06b02f505f6035817c811301a4044417980d605e20bbc06b02ed193e370864e8c9b1b8432645898dc616222c1c6e30b05161e371858686df1b941b743738dca0dca1b6c6e506d91c6636f8718895701bc25544ad80de12b2253c06f094d42760c6909ca1331bf47fd4f9d8dca3e727ccc4491f313db60368f6c86430c8415b5039a13201d20c4c1ed00d6062481c50b9811e42e2853c62d006541a60779068a0c31ccc35d4f1f88521c8a38ac6ff0e2912be16982d11af101f6032807d095e1d64328886520c101f603a807d007612c48538f1e8a67)) (q (ReplayFast.packedGroup 6 0x41643ac87fb194233d40fe8e3c807700ec0ef81dd06160c0411980c1064235c401a80750eb2410483a902b05760dd41de840286430304190803b03ba0c2c18084190921030601d906101fe02540f381df0182077418583010a7a39a403585d110ca3bfc2938e6d1cca397c33284bb0e761e7a190c03b03ba0c2c180841319421d6482c848c807700ec1198301083a0adc19082db1b35124665087591a710c861198301083a0aec1de830b0826316c28282a104660c0420e82b70922024403286c70eb21d7c3fd8ca10f3207f47228ded06423a72248c301012200e416b8d5f1ae2045c24846c7a0b201d401a8d788a0b316c209830b060207bc65083f905421d641ba90590f0a37b201dd061060200ec3ac823320ea0aec1de875f0f32410481583750a0a395481d820c8ba301ac0fc80e08a0b00ec3ac904120560dd4180823320ea0aec1de841307f50c8610781170ba100ee82c80752146001401d8037091a0c2c18082330ed60ef419081d10a0a106c35883ff07f607e41ba8f070f0a131470b45058a0a338c3914505898a1d9a190cddd1baa1314190448d85423a6a03ec07d1c69107e20f872280fb3aec020807d01fe368418083231d220a84779448b83f605d203ec18f1d760104245815100fa123484983010466024403281cb1ba2044c01b80750eb21d6c82090750e721dec815879f0576187c37c83bf02721564363875506f901f60c7807d091b3684243c03500ea1d6c43580a0883b0c0404880650f5a412c3ae87a30ede01d4851879f0a0a00ec01a84b1090e19446d2841d1b4d01f60208ebb031e122c779807d1cb2054418d848d1a8a0c0411990590eb2410483a902b0f3e0aec37c83bf06fa16767ef8406891b40e415080391d2101f604a806b060208cc048806503da072c6e88113006e01d43ac90410ff61ce43cf8505086a12340708f23061a01f4798859d0a2e3cba245ce03216e3bcc08b848b1a8b0a84748448b860208cc0488065007241643ac877f20821fec39c815f0f3e141421a858b091619448638f22831f3aec0208d4b031e341267ac5170a1639043578e38831f0c04119818f019204140848d0b03be351467e8d29213a316c67a83bd02261daa6a2c1df06160c0411981170ed60ef41ff84131a51063e1808233031e35146a4ccfd1a52104c84e8c5b19ea0ef415d87af209242e468581910f6b0f743da4d459a52104c08b81e506160c041198091219a342c3b583bd1bb20fe40fe8d491a8a1cfa0c7ce8f031d1d0e3118648831f063c3a18e1498b707e4185841307060fe23a1c18f219601a40fc830b012a0384282830118b6077c0f38e6910ca149c7368e5f0cca1d0c3cf4c5b80d207e4185809501c21414180809100ca419462d87a308223864815837503aa046c86881749c2b432c15380950a7a01a41858301046602440328f0f1bce386470a90650eea030c3d187b10f3240ac15d820d06ea0ef481dc40507f538560fe8e149e1f0a9c04a853d00d20c2c18080911caa38640fe8f0b0e7e145c285905b1e1d3866180809100ca03842828c5b080a40ea70ace150a2e142c70c905b8d5e3c1a29ec1df03ca379a0c7d0bf031e432a29ac3ff08020f7482d418f83de10640c7822d0bf201a41858301012a012c71d80e1011212c429e8ca1100214d262dc3010466024403290650eea1e8c3d88c5a8a6b0c2c04a80e10a0a14d478350bfa17e43360f7841906160c0411981e5022e1dac1de83f906ea1e12682cd05054e38ba747c30106460a8c1538e8ea17f0a9c6fe4d4b9a6642fc0204d458a16145c6a286af1a95432e1538d9aa17f0a9c77950bb80d642ea85bc1e51c05424e0ef8e58a11b1ac4391506183de106418581cf07fe100482dc35107a53e4e1f780e09dff0c2c0fe90b69dd707f4432486984620adc43482589dbb18a43494df98ac61f3205cc6a101c1010605c8edd017201047654de3888a11fa432c3191f251e863118692808302e40208e2e8ecf3bfc27d8f0680833aec6f18040817302e4775432385ae423205cc0b91e5a3aec19187670f42362c4328187030a372c84e8df890cb00d4079886500e9215619f83c089230614119806500ea1d643bf90410ff61ce441f879f0a0a10d42c5849110a91d9e079905b1b161d9c68f505ba0b6351a82fc37507f1416e11980f3054a424a191cebb0172416c7158d6b04660c8a82dc0411dad1d9e17e82a51cfa0b7401f8766817302e477550458a36129a7dbc3611eb71eec3ee84068e8b057c7cf8744817302e476b4e9f8eb241a271dc4150322073c3da40b99d7602e46f1c2d51d3d02e605c8f5a9b83061470947498ebe1e6410740b982fe3aec11982fb0e9201046828e21017206540c88dc11bc600dc83481111c753df636f87229ebb1c7c35d4f5b9d7608cc17d87491e5a01046828e21082a072c0e78dc10f6a00dc6f18183022202e48348e3b8eb21d6c83a877b057641bc09b47499dd63b5c71d80710e913d1e09e825f00653a7e07990be8f2b1fec3ca47499d761d2402045d18ba2173474cc15f214206a26ecc37507061e1467e47499a8e0a943a48e9a9b5b1a4c311862f04f11d2607987489a7b11048634d3980ea00d46cd4ca18466410483a8c5b85060aec1ba83bd07f1215632890c71b4d010675d80410f4303bc16a90be8ed7069c3c882ba895f) (ReplayFast.packedGroup 6 0x1d7a4e3c3e9138d274e34a89d29c270da44e3c3c713be26a636f872d0e45248e126875e92073f14368864a86d31c7c1e389df0d2a274c3118fc51f16192432586ff0e02114412683691352248c7d6890310260cf43e18360936f173c2ff48658aca161239dc21f1bb50f1e1e3873990b23fda1e3c7d110ca274c34a88d70e7220741e389c7136e1f4439c808f0122384c39d49c7811e024c21a8d39133237344e34e1986960f4a2ddc5d90b75385e2aa880d0af538562b2858690cb21946ecc4510e8521960498ff710b2207404783c710ca266421a89b710ae3ddc406857b0aa63762709c0af036a07626ecc6e90c4613bc2e08dd90d19219643284790b0d380e38385a89bfb1c1c1ca4ded8e6a0cdc35a4de78ac6161a6eec1090c1e07c47ca4ddb8e66153430b4dd98d2e17243924dd5867a0df26e2c5630b09362e1ef87229293172480a449188f219321e3c12d078e271c24889b71b16240c6e2894910f321e46e8c7d31f7e1ea26e2c3dd1b8a26646e6c6e30bcd3716374808f012610d42ab881f1f7e216c40783670e1e15fc126863f08a2193c4e94dc18a8e185a6d7c70702da0e526c5c491136e04b40a68d49133135ce1628fa489230f1c4e3812d0922154c3668565133215f4405884310f2252467ec3dd0bcf1ccc3914491878e271c0968da50dd21724248886f0e511796311868c892317942f387bb0fa221e44a481b5092121e604780910789124643c808b07ba12441e783d306223ef4070449186760d2c67e43c79ae626640968d05025a12446b989991b1635244db85fd0b923fdc42c87d1101a15f436283c69b4b13bc2e043c7811e02441e34d8b9a9226dc2a9856b0afa26a440685d31b1535ce2488d730aca21944db881d0b9e362e41785fc9af31c1c0b685a29ae7124409686e9029a240c388885910c21eec41987a90bfa25242e485cf136e33060da85c2914f188c2398648892333044cc808d092226dc45385c90bf615942e181c5037e35ca4b0c6270065229e66089990a5a1ba4388885710c23ddc41987250bfe1a5c0a286b3114e1cd4104896089231ba404780930b9e12442db4d718e3e1aca69cc5cf0b6d219604780930aa615944324cc18a5a04b46a489b7198220bc406858108a23ed2660cd391981357e04384e09a971ba48134d49811e024c21a85571a8b3fb440f4d398bf634a637487111a3f1ba43ab8856998304b404780910bfe17242e785d3136e26a42b58ff710b21f44406857d0d8a0f1e1e38cc10b851e6e39a903088bb11743cd88029a171cd43914d05905e20c4406885b0afa1afc3884cfd86c6240a67ac14b0b0d33be31386250065338e29685fc999b15f42bd812d08a2076c28182010a5a1812660c1b5129132862b285c08e73023c04883db07ca1ce2649c3272099316e1ed872290cb16e44db47f38dda1fc638887eda11610223dac223042e03823d6c5470c1d1e160a683708ed705142c24767858a1a3a3afc6230c951d7616283cc8e770f144a447399292240c363c33f078d14f6195842c8a270f743914505a12a124640f848d90b61c42225c14d0b0910d62ab85b888570c441e5907e884701943f99063205e41940068284883b024c28987fa88373eec1f187f088271fb403c441183e2042c85a43238c521a32190c7ed00ed02de2f580418ad6170201dced70076010419080ed01ca399c78480b7039636ba05bc4111b5e38ec796407d839e1c8a020c041064200ec03e80b71e59063e31790a6816f02dc84e8f08816f3704733407d9bb6061c7334041808200ec75d832100fa063c7798301039602da03ec07d064607b4209830b083214d2209cef300fb05fc2128f2d00fa10466ed81831c250c8e6fe81831b9902de15080b68643351c02082a71e1102de6d083231d2102d6226844b0db901f63da8c5a80f70f9c1b6403b80823aec01d80b7016a01f468f80ed01e203947278ed51b16072c03d8e7d05423b2a03dcdcb006e02541178ed1061607bc0868ed31db212f432e807b01c740cc142407d808201f405ac03b016e3aec02080e301da03c407280b51c4238e46b590c9012a00dc71a830b083207bc0868ca11c6e1d6403d84bd1c7d02d601d80e301ca36bc05a803b01c603c407680410396324c73281d1211902d601d80e31d76010419080f101da02c405a80b720c237147328e55006e044c1858233082639ac3b583bd18b6379c3c2837507f20374208875900f6130c27d8e5c882308cc032877f20821ce40af879f086a162c2478651218e397a190c03b01c603b472c803b01c60c8402043898856108c391432181e23cac66681cf21190aee28d84a881c70104682803b1d7601046a582bb01c60c8467780e71a1634a484e90cd19f9062e2b1858281c70aec6a3805301c60a9c0e8841103f2046c0c58177054605d4044838906da37e40a74411816e02d41538411046637f408b8785208e1daa208c4110836330439142bb846602dc15d832119de039c68590cd1a910c86153818f1b36039c72a42bb9a8e038c0c782a7012a0c2c15d85d11caa03d429d8f06857702d405b8dfd0466045c3c2876b06ea0ef40ea841107f5063e20c81ef061614d201dc03b1dad03061a4836c80fb0a9c765403b9d7601040c7807d007638bc185830108260a84713905901821d640ee8ca081830c2c180809100ca))) (q (q (ReplayFast.packedGroup 6 0x39840ca8d0b9d7e342c116448781da130c037806b1c1a3cf47a6818509f6121c6d450f18e6a43c2899cdc3227212f406c91211ec233a40368ebd1ec6035489986651eca3cdc35587230bea36e4383911ca26744cc4ee4de18cf2375e25e8de089cb1eec1b344978876143c06c80d50ca217d42f9858b0b56139424b467980de375a33ac6790da219d289cc06f226944de0e68722a26b3c0425e8f16a2673ecc38951318e2644be3a98fac9b7706146dd512d8dd21c92894c4ef0d19448689484c5224244ae0378f50a2534484893c06900de34fa892c7351f01448e0578502a1f308bc87c5121897612e488fc0691aa11fbe7d8871289cb1fbc272511d81ae03542078400a2371eec1b050d5a1aa1c4a88cc1810bfd33ce06a80c702fe08b467951178402066a882c3dd220933ce035806919e544560998580a2270ee44364fb7867a3eda760c06f00d2354c3328d3e9b87370c7604db981b20354037806b0bea36e42f9511180da01ac0348d171bea0614725510f80de01ac2b185a49d833b041db8ec101ae03541d584011e693d9e0348d4e9eaf08247374ec19e2a370e06c80d500de01ac2fa85f30dfe36e62b585a499e736e46e18cf300d601a40c08cfa9b8701ac6dc80691a1136e66e18185030e36e26e1cdc30306379275fc0d5018e0f8c1164eb99eae3afc75c86571d813d5e7b38f550cb23d5a7b3c65d0cca3d9a886c72910cf219c439473181ae0354036806b07221c041cb873106a20ffa885cfe52213101c883c7e310e939961f48e64a20b06d40ea51038f760d8a880c24d06360ab287fc977111e08244a750ab8dee42ac80450fd8aaa40242fe8fc1105943ee0998e5c88470bf421150f985fa2142142c22f060a0a12025c04b01f602227cdcf9b095143de29484a88b7b16f40de416383ca045c0b150f583ca045c0c08e98a1e71fb43894e6787ae399a114c06b00d208a40ce50f187ae1c8a877c56321db1c1c36e50eb8e6e3e8a84ac6bf0d8242521d0c3a11cd943a60f78ed0a1cf13bc28050e58c421922871c4eb09fd43860198f71027e161286fc5cf0b6543761f480af05e5436e05384fe88ef119423b80329dbb026c04c8edca1b3106c85fc09501320cac13382f081c7038c03c441b883642fc45b50d78136026436886928837106c71f90d191ba026c04c87a113831a544ed48b18136025c2e2441b9162106c4e050b5845210ca825c09b01321e8404a802b002e43423a8c751102215ea4e0d0b51c661a544e04e33813602643d0441b883622c2459c3e32199106e20d82010136025445988330c0a14b427f441b81a60344067801f012e106a466c5cf1c65231634b8726916721847b9904a916322cc45888c50dde0f8c4668095012e1c4442c880d0afa04b40ec48b19166025404b83e303b204b40a68f731162435642c87bb0f51434e09990ca919b026c04b85530aae171c46650d18a0213fc2a0847ea19b1b8c68550cb86c643263e188630e21341668285fea16b0f8c04a8097216942fe04d80990d2a1e844a34d9385ae0b446c94e8590b21eec8404d779aee0b4c74250b7813602542a384fea16b08940eb50a78aae15f2850c09b012e41fa7e6c6fb1f9942763718722a12f155c09990958afa38961b18e238f86204a6b1c0950132025c6b18e2305a63892849c09501320bca83fc5650b8d416e1f2905aa0631cb4818507587c241c604a809920c30cac179505b84ce0bd282cc6ef20b13f0e7e18870a0b30df4388875510c5362e3728d8aa097026c04c8695209541362e785b48323009c067817503223bdc01380cf02ea034c068801f012e0fe410e841aa0971e844904191812a025c0c8818d03a5411e04a809703ad40ee4318f72a067025404b81d8a0631bfc38c502b907a21c2720c3e11c811cc639887189fdb1eec1718366848f091c12486dc8a23024c28887fa9f7b1bc43934fbb82123e3e0f780e09efb0424771c1f101c13b5e29484ac8f470c1c172823d0599123e7308f271dce123c0f78ed6891f109420a8ee2850f045c0f280630ede4194838873d0f46123c143404f809e0222798c7330d693cbe34a8ae08b3715b42cd844d0db93bfe0358efe9e5715ac6604f238ac6112a787cf6d05593c263f68f7286430c842494f079fc216d277fc06f0b4d38467078e110cb237ca705c4c11c153bce02c814e9db31cbc39141a783ca045c0d34ed786160fe276ad0970ed13b4e072803501413b4604c831101c13b2e39e875a90bb01d442e875a8ee3018c3b84ebb83ca069c850815e9d3b01740194e9b8dfe3a463978fc4865f0cbc1f080a905e53a3e29384ac91af148446b4e6d86920f9c1b74e6b83ea0f2c18883f8906317f44178831101a216c2c0857d096a1afc3864e699f7e1f7a733c3eb06a20f32732c0af03b5397e7bb87249cbb15542be4e458aaa391272cc5d31cab420c727c5ff106621ca722d0830afa203c4384e41865610ca71fc3b71f1d38f60a1836e9c77099c1b64e39828e0ebc1b74e378dd240a2713c56b0b85384e31189df88de19224e3c5830dae19224ccc5650f990f1e188840086d30f1c4ef872d06d1235e22484a886d30da446b83e91c4d0da64e38e2706d226642c186d31c25389e1e38f7d13bd384e1e38fc513bd274e05782f6938f274c4e388d693a7274c709899893a711e44e94e2184d6) (ReplayFast.packedGroup 6 0x1abc6a98ec105420a14688416180d2035c06a81611a6e0dd4200428780d20b9c06a8023050e03642148cf10a5a080421f85f51a9d10fe012803d02220b9c2c8843f1346254c3c0886b014203a4206860510661f82214c06909f6263a143c0690c123bfc6a78591043e225a011c06918be123c1738025025a0354063817f030234340118d3b09663534075822d0c1a18242c48eff1a9e16444c48133201623b2011c069004a0604686817f18be123c06a80c7004608b475f8f1e839b1b4c36d839a8047009424780690302343462f802301d710a4210872280470b9c034802502fe060468681cd1a9a008c0348c5f0bcd008e284806d00d2345c06b80d50046073c0e183e907ba33c468382cd011a00f40758d21060208cc143905f1a6d07360348c5f09ea351c28886091f123bfc6a7859103860734683451181aa031c685427d8ffa139a0aec03d011a04440f08f5301ce1da43b287830e821fec13e815c891f01a489c8d2a887f07a42c8815e85cf449c037913505ce449c037843f1dce0094893848f00de1442247c48f00de36a40c1806f00da3adc834875b10d63b4a247c06f00d6383221fc43f091d1d26150864a891f01bc4e8831b040242342a38ebf07ba0ea4037848e8a233d644e8443f80de337220ec4c319a50b9e173806f1cc10b9e17387a687931bb440a859285d30784076874885cf0b9c0f09127004a01ac037818701da00dc70784c31c1201d427d875b1aba21ac7a942e7a24e009417382e9079204b40ed43c980de13ec27b8cdd030e03b401b806f00be1c8c84686ab1e7e0c141e484c31e7644fc03a43c9860a061c076806f00be3d2c774841d1d3d0ba6037806d1d6d0b9e88f9127004a061c076803700de0b9c26182e91b550b9e88f9127004a061c076803700de01b41738d8305d33b547a942e7a23e449c012818701da00dc03780750eb21d6c3c5886b1ea60b9c6d184f5087d0b9e03782e7077a0f2485c8d6885cf035c036806900460b3417482e7055910fe0c380ed006e01bc035805f00ea1d643ad877f208221ac7a98d5d1b4e3624088883f10820c0488e879f06ee14442ae843f2155447e893806f1eb313ec8904f3f9e7e130c7ac511d812208cc39e4f5381ce02827a4c70707353a5677f89aa9bc31b5c2c347f98e1a1fe426547d980de01b438186768e9306143a48074813f0b7404f44278bc21f643c4441f884e107a141c22f0505211e3a98712884701bc03586d70da216a2207c8130f860d9a0e6c5c50b5e2682012c7a7039a103c0128422800b03bc17e87fb0ee21d640028074884701b4035805f108e12f48958eef1d7a387c27a84fb01de0bf40f48f5f084636ca423c06f00da01ac02f8ee71c1a3adc89080ef03d20bf427a84fb1e9236a4211c511006a1d9405041cd804a103c037806d00d601a402f8d231a7e33fc68b851503d2354425a865d1a7613d427d8d4719e2211c0748422804b01a40128cf71bc2009620780250f4e01bc88e91350b923bfc037806d00d60a840e686af0cea3a5425e8ebd1c3e3d942c88665134d3a56037806d00d6448427a8e951cc2383475b8f531e92145c1829132a23b01bc03486af1a7e01b403786750b923bfc035806919fe345c7608591134d009601287a6a193121c33c4025804a1c748464025896201bc3918025223e44ac66e47a78cf2121c8a3467980de01a47d58d50890f12ec25e8f60881f19e424390c9081e12ec25e87a71ec212c425b9137097a1ccc0378723039a44d4036806b05423a8c7388ebd1c3e00e4076818500ea1d6482086af1eca19941424851846621423d3c679090e43242079149039a12f4037806d00d644d47388ebd1c3e3bbc3d38375223a3cda8a4c4b1096e179c89bc02519ad103e33c84870e66103c0378cdd226d103e24390c922921ccc06a806f00da01ac3048f011c1a3adc7308cdd01da06147a8872322963b9c3d383751e4e103c83b86b4a29701bc1508e95007201bc0368eb700ea1d6482086af1ea61964142514980de3d3a8a3c06f13a143262438679219201a462f8733226d44f668f9088a26f44dc30b511f80d2317a864c547090d009601280150dc61b8423f4e5f836a0d441e749c5910e125e86487a8890f447c24384970ccf12ec25e866722762712333c06d0cce3af224bc497090e370c4e480691cbe271433f8d509cbf036406a913d0bea3d9a333cdc31392199c33289978e1a397c42b4497a23e01a48a38497131f34ec25a8d50892f121c6e189c9131e01a48a38d4f223e01bc22884971f56265a24bc06909ea351c03680691a2e354424b865d1389451e2438dc31392447c25b84bd131e265e4cb8712a25712f425b8f42a2433cf42618f50a23f121c6e189c900de3d44895867f1389375e42c87bb1fa127467a684c51ea1265e42c880d0b0119e633c8dd700d233da418c06900d608040ce44878bf2121c03780691a7e121c8908dc300da01a46a68d4f1a2e447c25a865d1a7613d46a3849713ba20c44e88479132d447e243911ea28b188432549d18cfe1a044e851438dae1b442d251418dca402a3fcc7f910c144fe20e8758a267024c4254487a242121c899913b225544f6381910ea27712dc7a18f611ec613d424b8f5ea26712f4895c0d901aa01bc7a785f50e0636e2243cde12272448406a80c700de44cc895848719ba)) (q (ReplayFast.packedGroup 6 0x3f411651d98dd2432a800c5530d8a4002884d1090e4d3e6e31386211f35475e2ec912ca3ab19dc3398529094d474e8848fc8a3a311cc8725001a002161a8e7c1a50b7139062ab8e40a39b1f7420651cb85be458a8e4c5631da9471e40b881ea027404c1b351c5828a16228e1c1a50b75470623c8648a257173c89551bf8bb2173c61751bd815a11ec28151bb867a432a8dcc6e321e146de5518aa11ed62a7a8dacfd717e53ffe1048ffe938f11e44e351b386a227428d8c5d9185546be36c83cc9f633ec438851ad906a19a2130c62704c2192a8d5c5650b0546a638186dca34f0d441fa83cca34b03cc87c51a380b2161a3a7c74f0e1d468634b831b0d71467e1a883d4a2e30c6c8b8513fa27e1c328cec1330af945b6392916d0bf9466e22b857aa3330cb4305519780ba11fa8cac33d109a40428c9c543224546460998f3aa31f0cb486e46718d921b2c338518d9c4a16028c5c5d30e4920ae4158856a3130cf437c874aa30f0ce435d49618c9e192c23e8960a30b2f0434a8a9ca1371a5c8b34eb7a1361aea40cc833103220443798eb6a307458c8c0c2df080d3ade2aa85d31d6d45fe126864aa2fb354c72e517b8dfe3fea8bcc3dd135145de12a9149a2923dca842c33d210a1c428acc3dd036a45628bace2521f545ce19b848e8c2b151c30a517184021032859c339216545be2a186b2a2db14b48b5c6970d653fe63758ff8a2d31a5c35c516786361ada8b2c25522c70cf41b0476987ba1da28b0c72d0d65457e8a2867522bb0a5435b515b849a45128acc5c30d9a1c8a8aac33d22a9455e28b87b2a12b0c6c1774f3ba12a3cea8a6c32d229945561268360a2a7146429286b89ff319ec387457f9ff215fa8a8c32d0d753fbe2e98feea29f1c0c3384447888e21d28a6c26b05dd452e37486f1188d452619e9084a28f3dc42c1513f90b220747b5513b8f520d8c19e8b389b130f846c44ebd9d7a1c4289cc09b1ee2160c2c28443027e00ca809d0130e2544de2ec85b2a26b037420051338d7e1ca2895c5d31849449e23d8cf4a2431f4c88fc6e90919447623c8582a1df008c4c250c98046253a834c1f507fd1b1e0d286c6a0bf02bc1f48ccd0e25411636285b8a08308042044ed98dbe3b62812c56d0065403e10081d6a01704cc8144fd3865a0bda7e4c6f50e4d3eee10980e09f5704b40d281d8999b2164430880d106633327c4c5471ecb1ccc3594ebf8a8e1ccc75f4f599fa621523d6c7330f593d4e8448fc710a93d2e36b86d10b3d3d1e7ea87269e7f11bc8724f3b8e2221643dd8d0b901a342a78fcf6b1f923972774d0850e253b5637f859e9da70fdc1ca4ec18dfa19c2604c5cf0ba6302275fc32d0d713af627288589d77155c86f4eb78af6164c25985fc9d3f00cc1ac85bd8ade1b72243c4870b7938f62ab8e3d0869390686f8e3d9f9215ea71cc7e3080d383e2ec8c2c9c13173c89e4dd78b9e442a6d4cf771fc9369e40d882c9b47036c1164d938d8e3f4c8404d8986560bda6bbc1510b2935a602e85029abb375c7b94d5390261f0c7e84d4f83d603826a3c331091d348633f8c409a2f19742df48e78046239a688c26b0c95103e207858092d7008c4b54d0b9ff215f2683c6f5204933c61368f46813f364c6bb400781d2001a01fc03f013d274637190ee9393087c30949a386163eea4cbc1171d7516ee2ad85ba909303d44244845806a2112210c1f70841263e1f38e3c807b00f47a9485d8e6a3902420c3df1c7120560fe90768ffb018c420412983ee04a2187c1430741090e18782428f4f015413c479f8eca25123c3c2a70d6d1dfe0da85c48ed306d42e186db07a51d9604780910d8d19e6295832186260382004c0090006003c19046678db60e5a306c52b03fa17ca243c4871f5516f66a88487890e2742214c035085104a609485bc8c1315942e145bf8dd2265a288c4412089123e39a86b8887f100c20083d707a510a6072885c8843148c2df85f285d318b4276868c85cf0fa42f3428783f2100211dc23b05250a1616282ee804701ac1738023050a12f470f428580d601a467f42298d9a1b242d441618aae15ea075c0eb10c10576807872481431a7c33a402583c203cc3b8402385ce4324173815d004a008c05084bd1ce217e401b82e8814305741738023004a060c3048eff0142225c2c8816081430094096815d0452182477f820105ce008c25e848f02c2164405090f312a5058617384bd1ec502862c880a082bb0094011818305ce123c0ae81610b92164477f80a1112d0586173815d02c2008c01281830976123c096806b00d2370c454819d0402180c41b87e3050a43246e184b1096e44dc25e84bb00da1c8c75e913b0d5627743328f64850b0804210840912c905864e481611b850576173815d02c2199c01141618b92164477f89a282bb1e9c1738023004a060c25e84bb00da017c3898861106644ac75e84f509f63d7c6d9850f0876057430240eb90661812050c3b91355008e012811105ce01a401180a11a1a07840758509090a143c6a6815f1a8e1e0427a886b1a7601147a984f719e103ae0118069004a0284686806d1a2e0b9c02f86791aa212d469d84f509f6351c678843b02b9028617390c900d2317c24780eb004a0b9c011806d00d2345c088848f085233c401e82870b1605843c0878710d640bc05080e91a46) (ReplayFast.packedGroup 6 0x16f41e380dd03fa3e842d34d4b8dc243c4311864908fa11a48f5847908a2098498490ef1a964b62984c46908fa0f7497691db006604ec0d883d303b2075405384f921d21a842f251eb87ba025c04c80cf01a214d48f54167a3b600cc09d81b10ade059a235c62508d61922983c3e3044a1e6a912c4870112012c912439187220a5432593058db21b441ca53038516092a980c5c90c254bfe383816d0b494bf60fe83fea5f717042e380b703ee038297cc7050ced4bde47390ef0046452448952a79fee057442c8a4d254e3024900c7bb2401043e041810e9fdf25ac01190ff12ee3fbc4b74da38196368a97ac1eb03794bce0ed81d7023a3bca61cc05b029d30a68df8c2918714bc629d90e2a5df10ac20081ef03ad4bb601981b123c1059e0b3812aa5d70d4480e520d8e0e48323b9c13b0ee504a60a2821f0c26074c09485848843235c21085a69d8b0f9c0ed81d7027a3b127a3cf4721014ba6351868e8387070c30945e38bc6389a973c14510c94b9615a92e3834a0f12970c2d1080d4b7e25485f30b514b7634f868e8d831b0439452db85a22152762c09700653b0e31191450d3e4af43478e7b84864b5271ec09701320f4a6c3cbc51c7a2f5204fc09f1d86361c16e8e7a9b77026c6dd4e878be6108473fc1fd079d365638f86b49af735ec7628d9505ae3a1a6bdcd7b05a20b746c64d7b9af60b4c73f50eda55243b296cc96b004605844ba52d787ce04f40d981d8a5ab19d49378f98a4ef06cc93b50ed8ad643b2183c307061a1a3a969c623228a1a7c3d1868ea5a30c1c166529b888e4a6a0f9c1f302ed4b3e02e8648a59b0d2c1b74de983e6048c0ba4dc799ee223a6ddc443006533de6868dc71b7633da0afc11102bd34366868cff030e37a2686c18103063432965c397072607e40bb52c98f7a0d82949c7291fca4a4a963c143033d4b168f885c68a4f149c25452c3835607540f6812aa5831bd46ea52bf83fa17cc06f83fea57b188c2f28693047a4ab295dc34921d94ae66dc8032a56f458c81b8dd4a56b06bc2e152b38d3e17920ffc1ad07ee084c0b481fea52b05747fb92a71d0a4a52958c70525521b72957cba50ba62e622dec7070b790db632586d906d94ab634986a305994aae32586d90c4a189c1b8834f827a00ca1a6c34d069e00ca954c353255149ee03680d724f54aa61aa80329ef71ba47bd52a796322c220aec6e902b900160328004a5231afc2bd4c298ba630a2604cc0925214a962f785f5254706bc10981d4a54306ac09d821303a54a7e383856f06aa1b7294ec55b0bb240222dfc5c90b7d3d2630685f30bde07ec7a4529b8e563ef461f85cf18894076383901ca53302bc27f529782860dca94acb830bb22e02949c6f116d94a4660585d9182529365268a550bb2293a004c06700114a3e38486dca51b06bc2e3528b82e6380a944c3c121221caa943c7c910e1047e08f81210db94a1606680dd04593eee10d8fbaa50707bc1ff52819eb2420293fc22d03a549f67429088a4f701ac06a83ff072149e605281d6a4ef15cc2e15275858a45361f4914c9f270fb47c952738a4e137a938cf771f9149be381867289171694245859ea4db06d42e3526b8196032420042a9849a0aa2934c28b072d499e22084aaa4cb0ac402782aaa49b1bcc92652638a9a137a7dcc5d91f7149862e48fe486170c2c200525f8aae15545e34fb98ab63ee292ec3dd1db1496e00b814f206549664388fc8a4af178c79552558de6421c3925253a20e1c9a928c4471f913a4637e8e909e0f1bcc2ec855b1e0e1c92927c69515a9430623690c0a49b3ddc2ec8728a497176468f52498de6055c7f29087a10e1652923c80d22d949161d1907ca487150c811507d8e6a41f288fd083223e21c2920c25f04da00ca91fc33d0dea20f291ec3b50f3547ee38391faa46b173c91a904ca47709b41b8505d81ee41728cac6ef232948e619c854f0d6d471e2ad91c70b691f9e06187e70bc148de379855b0bb23c1c39452359fc23f92919c0ad03b548c619e813306c548be0d281d49c9f393c394522d87721c5a862c5cf218948ae7f28fd522c529362e785d3149948a60a080ad03b1489e22b8160a44b040c0ed52239fc639a67348362a44311b48e251c7a38e165283fc1b520fd487e0da91e4a43b172c2ff521b8b46169429385f29c4b04cc7125219834a38f290bc1d503ae014c0a75215867a425a909c0cd0be93dee7bd87108a0b1bb42824f5189123d42908c20913e115b60938178889f15b424c844ea41f0ec44c7516d905e21bc8b6520d8ada1b72905c5cf1a5109de0a4827706e145b637985d322d9482602b81d8a40f11440b0520588ee19221e3c3d3078e0f3a901c6f117e945d60999174863b0c7c18e80c2a40304cc1b351ff8a5a17242fe51fd8266429a1b2c2d706c947ee1d4901c894312848a751f9876a068a8fbc2090819409e377902702c13ece7d98710a09b155c82651f584e2193a8f9c27b1f0b0cf4377837a831306247c251f18a4617d28f7c023111d47b6034806b034147ae04b801f23c147a67b08e710bf63d8a8f3d1db0799369e1048f088b6f17f46d385b69633174c2e78b18a3cb0f7407e83cf23c707bc0ea51e1879e0f4404c91daa3bf025c04c83d0a3bb0314067822d208d396e72d8f330bf63cd28edc35706b200ca07ec1d503b2)))) (q (q (q (ReplayFast.packedGroup 6 0x38746ef8183115206741008e5487331b6c1e741bf825a25dc0df83990ba6370c2e98d291c8a266a1ccc021002a06fc0a78977025a0aa4476898907323cec91692ee8733370c79d89aa837f06fc4d08dc3073234a44d54399837e268469480d901aa17d47b38dc3018e01ac78a8145115238740ab8185124e0e6473749a78de63ec20dfc0d901aa17d42b285c3134e3a547b389c500d638743b581bf1eae21f24e2c565138a3c9a7abc1851cdd3c9e6e187cd21dd27167b386f30aca170c3b5806b1c3a04b466081bf1cde06144e24e959b86159409688ed135624dc679c33f23b1269e4bb856500461f3498449a59faa1ea2154ccf325ee0aa44d380d90b1603542fa8dc312ee269436980c7261e266c3b588a9045a3d5a679d2f7055226944d38dc3120e01b403489ab0e0e249c88591012455269e97b82a901ae0354037806d0b924c4474a87010dfa1bfc20089a71e4e3acc32e8f36934b25dc4b28dc30dfe20c2154d2f7055234a42e4897712373bfc418c5d312a50aa669485c912ee1b9c36886d326421c4442c87bb101a20c49918ebd0552172c9949163262a09344c4816108a2190c32689a4855320c4694897726420aa467993230dce1c4443187e300d601a448d833d219604b4820819c9d7b172477f4cf38b9e2272154cd2910624c8c373897726421c4443187e30e164bdc036806902fe0824206831b077633cc09682a91d794c8e38389a090631b9c990871110b21f4469485c90da601bc03585c3034a20c498985a7126d20c697b8d2926421b4c2e485c3034a4cac1ba870b01ae035441883bb19820fe499148319a524c8437386d30b92170c0d2932526560cf4865812d10614cae4bb85c90dce1c4442c87d10ba61b4c9948707262624da994c06f00d6169c48b4937998224da993c24d05594c9637387f0a6434c84694532380de01ac6fd85911de14c862e4897700de01ac2e985a711d94c7e088855f0b29345e68b8eaaa63b0f741e7531b89c61a3298cc7d126254c5e08c81110af94c5601187cd12dd4c4e19f83c2a623174c4bb50738aaa164a68bc6651a2d01de8398076a61f15540378069261e21bc439880d106620642bd85fd130a114426cc52d09b14c3e3738728a61b069483d49a192ee174c2e789a0a617174c44b53098ba625ba97bc6c922494bbe2e989aaa5b31cd419886baa59b3bfc95fc5c91a514ae62e78d1e92ef008c4bb92b780de01a4756c54309bd3aa6037806d1d5216447564d0f8306060468752b380da01ac36c86d1072d4a9e19f874aa54303bc076840aa53701ac0348145033d3b2e7658078a52f1bd495b529586820dea947c73506621ad23aec3db0eb949ee38f86ad05ed41e60c09078a44b02bc28051cd87ce4a5a13bc3e704ed0a1639690ce81d30f6c142403f81d200fa4e4c72f1391461e1ec92cc8e7f023c39f507983c2057a7f6c2e11fda4732712d0fb067e38927f7c3e91db13e8602680889c770f9471d4f9b8c92098423b4f9187ca1c8a734c10b20f11fb63f6870e861b0c347be4dcf9cd210226e3c08702da067a3c7cdcf1a56060c6ff436d8b9e3f92093c05700b6074a027c6e1009e0f9c137836d0c960eb41d8839f0dae1b6436886250bce09dc1b8812d027a05347cd848b23ba3fbc955404f9c42013c3998547111e1aec359831b0d2e049c86490ef0dd24422093c04f0a8e42dc39986bb06721ccc3078617042e3e52027ce3104c21e3c447804f08f211ac3278649049a1b5c36c86d10b0e04fc087803300d6035406b83ff024e4bda087c09501361402027c10f111e38c4027802100d201ac06380d5029e08b40118dc6809f013c3a14ec3812e026c2e345bd91ae0aec27e404f8c46013a210c1710b4a149c2d1404f84c238c4447810f08d249ec02783918ae60e360d9838789de171a0c9c171072d049e1ca82970735013e210864b04c21e3c0878ec3257a13d42758d4b059a1a3c34b804e81fb4aa42de404f89ea0984718888f08d249ec37080fd009e049c09286dd251e0e1c1c68ef6809f098444784691c6249ec27a80fd11ae13e43258027230e4aa40278f9103b2074c38f86bb0542268c1c8404f89ea138c126802708a204ac0c980c9009e121c94a8bfd17da390460141938bde13d412680e107fe0ce435d8f350e3e064c7d05187877605be1fd8ef681fb009c2b79225023605bc07e80e10e3e461a912c8d70b4a168438392bf1b0f0eec77b442184c238c43c7888f021e11a493d811d024606ac0d2864b049a009c2288ec3257a138c27c84f509d6235c2108d4b059a038434783390d2e1aec38f922503b60804953929b1b0d49ee0198c39012e025406280cf24fd453e04b809b019e423c45844a5894a1a948a74fa1a52a30a2718c47d23e9043e3c7888f04c2188c324864b08fa093495e84f909ea13ac6a5810f25ee0ea493d410f813636ec95080e11f760ce40874d4b86521a8c35b488f8dc244923c7c2610dc243c4311864908fa11a48f5878f09de1dfc93686d30ae64ae20c9c4f909ea4bcc0c984868f1f188c324846908fa11e437090f11a961e3c473896b21de008c44781331c6e25d23c7d1eb0c4619241ee83bd04c21b8497691db006606c41e991e50592046c08f8fa10bde1e3c38292b309f24bba3c7c4ab0e120dd41c28dff1c623c0478a81a70b221e3c3c181629f43) (ReplayFast.packedGroup 6 0x49fa0bac0d1013e3b740148293007601c4157826f04ce05d2442c09f1dba278438bc3b30e2d027e04f85f7865a08c61f49092813f38cc01d809f02eb270446e409f813e0ee438b409f846203440678095004e005c04b8963208e074c38f83dd025a053c80183f9214217dc8e4888b110a033c01381751112243c49d809f127d2216067802702ea237c440889f110a22643d485d91b521ee246fc8f111be247448c843b0bb2061470248f1922223d404f88f092231bd43d4843b0f7206143e28dd4911723944458911125e0cfc3d4903721421bd42fb837d2392055c4aa49638462033c062822d0e5e435c7e2443b867e373a118c0d1019e026404b83a71f96418436a843e81cb196432e9253030a380201ac061013602540458099012e3a947148d811d6237c47578e770462039401a8117097a10ec765492586a238f232dc65d1a8519561f49046877f1eec8b1403b9c6600ea073d0490351027e0ab85d91c0900ee06880c5002e00a401d80e7077e19540448edd13c20a4c492865b012a026475382a5013d196e06880cf12c60fe483a865a92c7025400b8099005238644b1827907b60bca4b1ce1905564d4c20a83d7208d24961df8edd13c203440148293019e0a8c19b832d054e3a9c1fc8e1926863a3432e8e748cb70344067865a8cab0efc4ed86551dba278232dc41b07f1027e178809f11b9195633e8087130d0efe86b8ffa81cf401401d89db013602643db86910d26278434b86d90cfa1bc44c38087115a039c1df8969216e273410492528a1f3fb446e43bf812a005c04c8029066e41d446e82791af5039e1cf8e3b124900ee01d8edd01ce40144f040e781ce00ec69f865b0cae19542879005077e41d4492c69511b90efe4a680d1019e026c04c809707fe34746998d031f7a0efc4378f95109a1b5c2d883871375143e80289da81cf00ec06880cf0132025c8cf8e670a6900ee76e8d3f1a2619749c689250dea03440148293019e026c04a808b0132025c34b8f9500761b64287843f20c2258c9298ced1a0634740ef80e706022142689c0d100520a4c0678099012e3e5436c843f1a254e3604d80990d2117de06980cf0be63a6c2fb5061812a02649c5841b07c241829c5c099012e0f5c1e84e198132025c1ec8e188e2f435c38b53898e3e45429c3c8d7057613fa1adc031005e0d6a8e6c2672399378623c8de109214e1601981bb23c1189e31382650921494e929840899ef33dc204537d98c64df4673538386321a3a9c0d07508354dfe38e86baa6fb12ec66f511b9072446c3618644846b08bc11a8360a6f71bbc8299162a6f319143618360a6ef0cb48675375858a0bca9b9c2250c254dc61628e66a2d345a4392536f8c364622974c6cb25d14dae38e86b4a6cf151c9b553618dde1fb2208d36726c21b24366841101c14db63658f958132026c349459f8e3a1acc75b93610d921b347ca80e10a52167a9b5c21f0c2d214e37086e310a54da606e871d0a3a3e529b3c6c90d9a07c40f685a2a6cb283c12a8a64a3f308748fc4dc78752371a9b1c6a30d694d8636486cd00d601bc2d2535f86520a341584ddd8d3e1aca6edc71d1bb50c3618686b29bb715343058ddd1bb54d76533813316654d6e382839aa6b318a434750959ede101c15a9094a6af138c19153558dc63e0a160c2c11f4903f607e8032861b14ac186477f89de1dfa9a9c2ab055a021c1dd53518a56148c1914e7f83ee39fa97fc56325fd4b762e7912ca10f1bcc84387289af3158c6bc47b78c524b72192c7b7064903061cf80c0a69f151c27e534d8d3e0c8a9a5c72103a93a9e778865d1d4d4d2628d84aca68f3fc47b753458f92205c1be85978d8a165a9a1c9db11ba095448553419a5606146ff533f848e0b32268c4d10a21359e048808f1acd041608286baa67b28242e98a048a431cbc30b41f3824607ca026c04d029d11262908449218d455e17d9156a677145c28685fca673018c032837ea66f0f8419582eea66b19ec336533389aa1aea998c7830e8215740af418d831a4cbe08d8178a20704cc881532d82da06823a9c7531ee94cae31f9148a653493442b8f74a64f08741f1923ca64b141c298532380ba09e2990c157037d3d962a68f64a6330f641b8531584de1d7a815d02b0e514c4636d86d50b4520960a688648bc317840d4878d10494c3e32484f525594bde3148672a5df454c350868ca10b0f7c1379084a3b313cc2e051ad87ae0f4421881eb1cd144be8d68870873b0e748035085873a0302827c3e106621cd4218503d80ba36ea7e1c71f028a3f5c9524f67a25e3fda7abc6650cb23c12793c6f51f863f9274ac3dd079e1b3c28944118822146c2cf4e6f83d6025c085904e9cab07bc81e44938a1e10ec2494ddf8226077c0d44249859a09243464dd38c461a3a67bd3190fb927161f1909c92a71bbc99390848c9b193445149378c521d9a0dfc6f31f86420a06cc0d901aa17d44bb81bf126e01ac034819f0f1e4c2c78a493792ee27147fb88571eee420c4e28ff710b2203437481bf01b203542fa88ed1a522684432898912a6225c09984970afa154c49b49539fee218c3f1806b00d20674100821d0812254a4e2c1bf01b203542fa806b00d2271447689ab1b86268443289890772225c67b80d5018e225c1168133082a374a4e2c97700d601a42e98dc31ece)) (q (ReplayFast.packedGroup 6 0x291431b9081241e2c424ddcc0b0fa21eec36a86d312ea2e344cf8a4513762c443d49313025a06942e185c70a464a924ddc6d5241d267e1a0815720b1260e7fb88631ef61f8c40dc69722ce101a1b2c70513062d941b2881b2112216440e880d13761c145aa81af133e481c5b0499f8e0a1c0c5ad8b550aaa06bc4cf9224939b24dc4e0c6971ef526ee382881b211221643e8870316b61edc15a82c5166e0f1489e81a50b9217643048b60934319242288f6690372684382870316b61b4c4c18b650d022d342a1846d0b0e448c7ba812d029a2164574881b09c92686382870316b62d542aa8ff710b220740d7934d133f2d84271913693071bf479f804e835f1c0c36983871b4a06bc4c14975998225d49364983a6a217d24bace7f23e1105e1628692870b0e1420b840092d313bc349496388ce161a4aac69307a6138c8e1443187ba42721efc26b22890e2e18c8f8e85bb03cc1c542d787c610c2169c2d31d8e0b5c74542d385ba0b4c741439d87be0e724a7c34b2631253622084a687170bfc8324245848a0e2c149494786060ada49fc01d011124ee3b18809109124be29490c682fb07e40be478990121e22428c1092175139e283843909cd11162228e9c83f707ec0bb4079807203c403c40e381222142006c8290d39000e001800d01c524ae6e89312923b0fa405281da820f0ce435d81070565246648c8d3b09763d0248cc4b3096e3532040c47101021382482cff910562412488c23b0565243e9a08e50920b186c99a49018bda4ad2445c3db111523d69548dfc91e303cc816427da64a09f4401476d860a1db246fc38905e9236646c86590cba338246cccb50cae32aa429c05710a523369be84b9098a3162460c44308fd226634f92f691173e940fa83cc90372ba4541825516c9204e1968655849a03a201dc72d00763f122fbc5571a8a16ca2f9c5f3113203822d8c1071f410d9634a8a82807700ec2a38364887f0c1c9b143658dfe1b4c28e8364883f0a843af403b80761cb435986a11d6e1aec7e290d71efa1bfc369852106cb3e5c2fa81f7070d0b6e58487a91709070e3799202834f491c2bd403b80461cb401d86bb034e0c6c36f8fc51f161c0420f89132216253a01dc5470075069e3968fc50b9200ec74d81a7004625bc2ec8974834f1b4c01d872d1352070c2e1403b8076370c2e4897700de01ac01193090b9e16a42b589748077370c2e486d30dfe36944d0401f9c66007a01ac5632351007e01a801f0cf600ec04c86950f6e2362072c14d06c900ee04c82db0a86039200fc5f7007600d421f801f0e16026c04a8017013200a413c87b70d22069c34b80870b620ea415986af09fd16c64af80d1005224841498fc926a621d418d8e38887f00ec00f8017013200a483a83b5066e09e4159808705b71edc0d3403b803e0b6c0a1803a85b7386421f88d3003e0ec406880cf012a026418783f91d920b6c6cc436587ce40ca118c1432065069e01a81a712fa19fc4ea41d3802e00a413c83890461007e00b8365012a00a400f802b1d8a074c01a80991c661edc480867b1209143e7b98fc71edd00ee1ef839d007510fe04a809920b5074e21f841b087e0d9401a8095012e074c32a9047025a0f742878cf3128d143e340869501364304460443f86ba0d9404a8027002e025c0a781d2883711e4087441588e6062a1eac7170db23e521b2c0cf018a42dc11683e306ca009c866925a8713005c01483d486cb08e406780c5045a0ae61f386e50bcd08e639a8d8a834f00d4340867b1305027e2238fe4806b42dc4458035113226ea01ac88b006a22b485b89cd019e031404a8097013e069c4b4822d0412074c6b0812d0572242c32a850e834f0f8c838888b07c6027c2d590b7139a034c0678097208e069c9c584150be623320d3c88b11ba42dc4e68035115a027c0d3890b07c6411c04d80170132253419f8239133e1b8c1b28dad0712358a1b2c88b216e273404f81a71c664d0a11cc095004e005c04c80970aee04cc853814f1ab2204c6df87c306c9069e1f18e1908360e74096814d133e429c405881b2099027e4458035216e069c11c82b9217e027c20d42b987ce477211cc88b216e00d40d3894d139a22b404a809712160cfc11c81d3208e04b41f1922312d108e644580cf018a00d485b822d07c6069c2d589cd01a6025400b80291c6617cc2e782b9212608e49a182791af90ae6068801700523954195934304f23a4a11cce3307c6101400b80990052424c9a182791d02001c74441a78b56273406980cf003e026c04a802b002e026404b83bd1c320f7448589251c7a47848ee904712560cec20c84150be6173c7f28f271dc23c2c6cf8ecf10e2069c16985b1247e1e4c11c87b105710f5619682788323026c04a84fe806b42dc01a80d3019e026c04b908f01a60344067802b0132025c44f8f950db21b4431490c70b4605b40c8843f07a9227e36b8f949133034c8a7488b806a034c015909922f6431a442c71f23b91c5e1eb8e3c82eb0cb435a40e5865a4e24849409f91ba42144e04035813e00d41cf83491c7640148684035813e00ec01a871712d100ee70c90d8806b3b7406880290526027c70c81910076033c20283f9110a1c5c49586f902ea0ec4456888b01ca00d2445c09f076200ec03880cf018a025404b826f06d6276c33e898724c6) (ReplayFast.packedGroup 6 0x33c70c83fea0bb3dc42c340fda41a03f282dc55b177939ce36e8e638ae615c40194e4d9ce6398c3328e4ca0ab153426b504d882e14943b346558636195215bc23306020ada823c62f05861a3a821c3db26e919e604c8678a06f176458d50259f6a40768ff8da4a02f0f5c1e64f799ee63de47e44ec38ad6168a44fc89f1d85400e1fd91db078d01d636b868c806f00dc076818700e93fd604882fb20c93f7e1628dd29cdb0e7c7364fd58db6159c2b492410c6d3f2e161862f2605124688e86d709213ee60d28cf69f4b156c2e590aa9f4318bc1254f9b8de2173c3944d439a861022711ce23214d3e4615a83c48f9f1f3c83d4d798ac6160c97f8f911af13e5e043932c9bfb05b41d48dfc8eef1a7c8b7403f807e41543bb4f918882149a4e8d2a9006618bc4e84f8f81e61eaa423c681108e466a2e6c3411ee63c2482c885910c606040f1811120f21f443f187831ede41ec203879701220bec87a80f3004a17341074f7da26616d27a6c31907fd3d2615a93589e7b01bc26f90c89dc703449548ee29e17097413480329dc71c1c82188f49dc308049804deba02e429a360c6c10785241637589049b9337246878dea9da744849894d61868235847f2443b840210ea767c2a9221d26964d290149d9709348374ec98ab617642c9438b82160e2a763c2091d053b16379918a806b1b8c01a4079898a01e2609c6cb18253ade39b937298471cd46114eb187624732746c02b1d19359e0468d669d4f0f9c9554e878a463a1a752c3dd25d93a7680a92929d3314ac7a44e938a1a4172746c01723d53a2e37292ba9d131cb48b74bef97de174c5fc4427884e057a288cf990a2213fa190c68d0d2614a4190491192220ac21c7c0591fe90c261848f7c816b0e3c05a4919832e16c2333c6d30ccd1e1648c87851e79183e397860e98271b4436c8c129d0710248458ff69d0317f42d9852d09c613f2666c555199939de3e686d31ff516563e4837a866b0f8c19a8221086506fe0ab81be826f173c88640458aaa1bb43888fb110b2215c430880d1f8220cc72e8fad0b2a4c7c2fe804503c2060409b80f50efa42a273ac54f1a7b138469e84de9aef154c6bb884e837f0d040df4e6787d226a272ac52d22190a46148824a9ca30d047e64e3d8de6101c88387289c77155c85385b51c7304b49174e29a5e60bda1c5c51f07153816399860e8c2b1ccc30a4dd188f243923c2c7851e9914f61f087350a79373e6be8f6d079936fe23f805709fd36a60f1913c9b3f4bec278890101c1366631189df009d0c3618686ba8f5702443d541898c1e06243094d97821208b2245c5a50236122a6c5c6ff24590dfe0ab837e9b0309ec7d74d7f8596092a6bec315052535ee2e486089a873f7c1bd4a7f87d60d446d74227844e350a462c56b1b491af653f90051599186630c86bd118a1a3a6b1c9690dae0e1a6b0cf2710de21d43dd87d10fc61ea420490f5078535667428ff69a8b063c3494d43866a10ca69fc6d906aa0d4c90241758e5a05d2699c46f0c9d129e05a84a692c300b4018896108fd347602d8de2820b04140444d1380ae378a681d2910e210ebe1d7918699e72e141048b6e99db075c02981d48927016402a81d88827104c2494cb585164072090c1212049308e1f0909c982702d42554c0b80620b3418982e898130b141ed82f4939b05244e64b9b84d23f4a23bcf9b04c233bc23b91f496b7458c7ea8fc8949f05a41a88ed2926f1a7c49b40b98d4602e2526c2b5078129161f481d493ab0f9413380c0939b09cc4a749bb8136148c77142d385a6365c6bf82d11b2126862a0850292eb309c2e98c36909f1b4c36d83948f0b24642608d3e81c70c0407146e7a682395a36ac5632239112e3728f9086cb0d443c841af88da16220acc6d30daa1c0c0ac81af06ca112c99487910d2a30d4369911c88970d9436986d50e0606bc3c8844b26522b3a225c9cd035d0d96369870302b2112c1b281590dce46ec3698ff2835f056438186e70daa1b4c0d78b930f0a3fdc42c87bb2102112e2258b1a8f0b093431b8b1b0b0a04b424b463787ce1e120d7c3650dce18dc4278a251eea215c7e08fb9035e2e6a427c1590da61daa31bc15906ca1c0c369899f0c6e1dac5268fe510de1eec2c2812d029a1ea450446378da625d41b2415986ca1c0c36a86d3109e1e440ac89751719056642786d30c6e1b54381836502b21e444dd86d1134126ee5d089759fee34a442c85c90fa24c342e1484f8c6e056442793291869213e7fb88571eee18dc1b2884f12ab176480a484f90b21eec3af824d04de458c591479187ba25d231bc1590e0630ac3af824d06ca09bc8a48b1a82b31b9c80883650e061b9c3e886950c6e25541a0884f0aaa3fdc82c8d291ef6213442b815b02b2176430e87c506f60c147b7907b056e1e440d4484f86ca25541a087030d2a18dc3e886d3158e26ec61189d502fe41ec0d285c3109e1724793484f909e045c74c49d58e060d941a08a4f20b234a47bd815502a6145c2f0907a937720344dd49558e060d9434a8637101a06bc4aa8ac7184626ee0b0845108ae464c5f84955835e3fdc4aa924b159d2556406881d139a15545cd85d902c216cc22884e3244918de40e87bb18162af41f489bb182630242ad8637171a0fa436886d5058a255231bc6e70daa0d044cf902b227a))) (q (q (ReplayFast.packedGroup 6 0x1bc03484df0a5a017c4188077114a277410480eb1fed028601190991302002406c406b81ae0354050872d1f8a1c0420086ff00ee0014011806f00da01ac06c800923de244c4b781571be2380432e8e068143028401189850012031a0cdc33d22e9031e06a8077018e08b44bb883100de01b4454820907f103667fd83b305510286375901101b201dc01187bb101a028410791ef12f619243278f870dae0934473858306ce04cc4b540a181b21144375807700de01a405091ef1146137c00484730a5a25dc44a8fad1f663af444b40a18dd601dc41880d5018e01bc050841f001225dc11682090336444220fc02312f611e44b543f99c96066e730865d1ce1028622888310e22066c39985470f5a185c2e482010141066e03b80d5018e01ac034822d1a1a160206cc0d907f2066c20f4423a5c23dba20fc005073e3fe442b8f770046083c7e4891281b33fe4430883310b220e430d867b01b211443228695049a4adc01188bf08170cb401040d98046083c34a88bf224601dc011852d0a8e25dc87f80d91d7a180a107c06f00d213720cdc0051ff2083c42b8f7700de01a41fc839f09ba008c489819b02ae25bc9308efe87f319ec30d8ff910b220e422886450d2a0934011806f00d20fe426f8005073e218c3f188590fa2008c4188913117e0f94196909501d224c21fcc543117e13ec1f28fd2841f01dc03780691d5a47ba0cdc06f00da01ac4b28df480ef00141d480768143215c4318f770fc6103418d916880ef001401192b700ee0ee44c24077800a4adc03b92b70046244c03680690142254a0a7c24d2291028600292b70046244c20f802312f6028434a88bf065a1bbc418870f10b21f449bd824d004603a44988f6f0e9e23c49b040a1804601bc03680690cf6260433a869716b6093412a82ad065a22fa03bc3b111cd017e037806d014100861f489d2802b0aa4037806b01b236e42d3400980de01a49314005921e01bc0109055002a0024487800508da2252010c015000a002444a80211b8a0534767402181aa0024063822d12ee005400288950e6222a444b80d91eea0d7442c814f0fa2220c0a683e703aa461c0d2907b110d00260048005253600844c48f7510c61f8c418806b00d241040d0402180424a6c4bb8005121e01bc036806b00d2169c8f688410b920804096814311d20aa42d28667122a3f443e0883309be14b43004009800a1cc494d899a800b1cc40028077120e005486488a8800b0054418800500124b3444b8f7510c61f8c42b8f770fe621dc036806b00be4afc80a8f7b041e177c2ee92a10f2a0c142c84009800a00844bb400580ee00540028009040247b40a7c06b00da4acc333887d1d16447c44b40098bf203540638009045a395a004c00500ee20c40a7830f0fe623b2002c831001200140a789170fe1053e037806b0b4e21042e4812d1a090016004814f0bf220c400a80d5018e01bc036806b00d221dc11688831bca394c7238d090dde3dcc7d888630a2a07a43f18005081500260a7883100ee0054100820b040a47b443e88831ee6216442b880d1eee1f14004812d230e221c2e68d2880130054441890f0962035c06a806f00d215f436284011fca3f242ea8faf1a4a0c140048ef0829f01dc00a80d701aa01ac0348f750aaa2164406857d025a053c100819b10fa461c1fc8ef6829f3dd442c880d1f5a11444308833121e01bc03484d90c0901de00a890f0e6220c40358069029e04b403b819f06ba0aa445480d9257e01bc0358dc30b52108c44185530ad61bbc19e91491ee622741268859204e213422886390c9901de09a812d00ed16467548dee841f01bc035806919f6164469340778bf212c4037806b108222a403b88971dfe450c2e487d9114a01bc0368d171e0101de03580691eea37fc69588630fc610240f080ed00ee083a0a7cf3b029d008603580690041053e4188731121e0054258806b00d222a40d0819f0402072c6958d9d1fda2112010c21f034100560358069004200540bf89ab0f1e15dc0a7478f921e1cc479e899b1fd21e3c4934fe980da01ac33387cc8f1f035c06a878e9e7b01ac034906b0dcd1e3e1ba84011ded053e0a7878e935701ac03489ab0dcd370e037806d00d6199c70149ab8dca05fc39880d5018e08b41f3906b1b8640c44d54dc38e62370c835899b1e7a04b410088311fd2204472e506b84023a0c4185031a0d63bfa79ec06b00d21e3a6e1c06b00d205343c7490f921e1cc487788310402008c6e18f091225370e959802300de01b420487df10b64be438886eb1301243e035806903421b9c8f747318e62035c06a80c700d601a4200871b206225dc6e18f3d261608b44874f3d9e7a43260358069258d3cf638d903101b125963328e0c923744a436b8da4906343244bb883112ca246c79e483192ee45ec4188dc2923714b43748fb30b92246a864d0c90a9a3cf60348f3ca1b3088493c50d78db6398c868c2cb07a5433602d9208a17f0b146b983d10db20d440fe90770ecd245e37686ef122d089e1da8226908301a4035819e828f051c42086db0b090c4e346869306264cfa855c695151942a61a0833f15d1428634b8b5aa1171cb448150378e3a1aca6a7c3e905dd2c8e04b8d4e96332c6481b8b22a10b1cd435a5071987a173c6214d6b811a024c6b55061988630cc7228c1e87ff) (ReplayFast.packedGroup 6 0x2bc2518bfd09de4b5c94c86ab0d62411c174802104e600ca251d2350b9e0694807809e85b70b6c02083fb180a1a5455b84a319760b9a251c3bb0897087c0a942db80823014399869508962ada16bc69f1bd9054e3998dc08083054c459815305ae128c2a893271a0e17247fb88571eee0b6c6838ff710ae1bbc1a090590b923ddc39a873f0eae01044cf836d17ca28e434a80eb155e112c583499f97ce28ec5fc818120511d5e7bd86971a0e17247fb88611066215c7bb86ef0e6a1cfc020875717f22f9c51d900b22822c223abc36d0d2a1814557852d1a8d1cfe37782390e7e420c51b8b0501d62f8a39fca3b133e2fc216dcbff05b60db40208bfa8aa3054c16b84a3264e2e147fb88571eee34a488f836d0b922e0c0208b8089470b5c2a881528083389c2b584a3008115465a68d29223e17242e78b491696389c2b58041264e128a16bc15327021cd41128eb70c2e154419b82d70fe637b216dca3d133e2fca0c4c33705ad054e4d281530eae062416d8bb31fee341c42b85cf1a562ec22f0cbef0b9e17645f842db86823dcc741873f20b2216410081811d8e1eec3e882db07860f9c0a6922e8b4346d451e4189934a1d5c1a081530dde1ccc09485a1145a267c5d785631e4637140c58af5025a17840c44757934a054c5b78757170a447c5c08fd7143a33cc78447578b422dba2f0c3630b921d5c3dc45a19a52172478482010c29054e4d286ef0b422cf40a98bb31a0e1c4488f85c90b9e21645d78bb10fa24c34713415382a62d1c5f3415386821bbc7b98d071ef23a0c82c873f10b2145c0f181811d8e267c0a987d1205217841e14b479d8e1cfa59ec5a107f62694377873305722cf45d68af501d64d9c5164b3d967a05fc39fc3411ee6341c7bc8e8320b2216443185170fa21f8c7b783c3080e0bec39f4b3d8572361a576c5c91ac116864d28b8716fe2dbc59e8b851a52447c2e485cf17022e0c2b58e270082128c8558eb115da3c2479d8201025a3992251cde90b4e168425188d6967b1ccc15c8aed23224d9c50e4ae5815e075a4d2cb4f166a2cf45a389a5169a3b1c88f8a131fae2d224d2cb35168e1b8c39980e515ca0b9c68485631b8a04b42c181890b9226925a3c6e91a8a1ccc15c8ae526ce2d1c0758a129a8b2d34694920b223e17245a588c5169134fe0ab83411a7e3f32695cf77108634ac7f24d3f8f8e3c9c3e88d2b8b9234ac83d47cf813e1f3c2e48d2b834a18224e9cf4910a91cfe079873e81cb03940a689d285af1cdc11282d68d531cdc85a40e386821ba47bc8f731e12216442b88631a0e078c3e887c50fc6145c7b7837b080e03cc07146a78d4e1aa40704d278d2a2ad2692c69513d5274e4e985849a132b9453e8b351a1209547424d178d2a2ab2686c55b26dd34265a98f75169134163ec858480ef0f942c380770ad2159c1398263006501b603681d899f7458c7e8824d025a33c6732917100410bd61f482f499df05347364c9383ea478a094c129028a087c2c484fb0c2d1d4e3a990fa800b001486b4b23800a417233cc0050cf127760028b2281fb001407e49d1800a27421c7c005071d274e0028fd48613001418449bb800a3c2a4d5c0051dc5268e002900286430014190499b800a367a1c5c00507150c36002830c931300148594985800a35124c0c0051a7d25ee00289ba92c300144b04121800a048205cc005017125de0029050888b0014222496f800a40f247ac00511e925ae00292b092cb00149c24953800a33ba2f9c0050be524c60028e9e924f00149b44917800a451a48ac00523cd244e0028dda921f00147344477800a11da483c005235923b60028ea482cf00140b348e9800a3eea473c0051d4d22fe0028dba9153001487648a5800a3e4a451c00521c10d36002834c913b00149544897800a490244ac00523b5221e002913891070014874487d800a42c243bc0051da1211600289a29083001464947b5800a1ed2418c00519e11fce0028eea8fe3001485e40e1800a0382019c00500651f660028f708f1f063c3b34731a00a2d22333c005015e399489192251cde0762319c6330c7a1d42326c407056a0c6c86e46378c360cfc37c9189107a1ee43ed87d322c61806203840911e20f022e6d005169d16a634a8a6e8b231a5455b4581a1562e1a2bec4e3269914560b084511d01137e1f480af244a076427191ce85eb02bc17a44d9841214b40a7441f87b642fa051c005070e06ec6d284ef079635143488eeb0a96028c27f43f9858a46bc20b43ad800a0f740da907f09e647821a7c52b211d0d0e0028e6323b200ca199c6dd031f00140c742a9800a097c920862d1ce5083e1ee83e91519053e7f5860480db4bd40ed406988ce160a011c00502920d3a00ac005015e008419383331cca0764591853b09d64a62004c11b02ed00160028e3f000a0cdc011806900120052034c00500da01a41d682b08047083c877806d00d20ab400280230746244c1d6814f11cd083e0368069056103ae099849681b30d0c426407780ee0dc206bc1851c9903562e78e3a818f15543a840a187ba397a03bc6db0b0d01be19e86f51f9221bc43892510f761f247d3837c80d7099c31b405f8412180a002c06b000a0284035802300be0024877898100da01bc03b405f80d6008c037806d00be43bc4c08077938219d202fc97700d6)) (q (ReplayFast.packedGroup 6 0x426a1e4c0050606305c0758c2b0aaa18f43758ba1061e2ca47ba833f1ef6215c329874a8607001431e80eb06060f24246c6eb16de12344389082879334245188bc117921d4c57f8e6d025a3912181c303000a03ac31e83c90bee1a1e88f8c0c8bef0ea431e86eb0cfe001418786870dd63cec388812d10c61f8c122912b1a510f261d486eb0cfe34245da8bc10bee2f22181c0050c7a03ac18183c90eae0c3c5894757875218f4375867f000a0c3c343cb0b163a17de04385d30aaa421c7228e4f025a054488b43c992922e3c5ca85d30aaa0f24460430381d60014154cd09133d03ae31e867f000a007c07582a917fe2c5452e83030d0e2ca2181d191182d0aa615485f701d618f437580051a12007c1818687141608247d885c90b9e3cac592468786a21b941cf8f9d230e09b412f88310c5a03f2181c3510e22218c3f183031fc6291a181d1911e7604b490f92b914ad0aa62fb80eb06a21c1c31e86eb0cfe0014684801f176a2f041818aff0dca0e7c7ce83d904da097c90580fd17a20aa41a88707003e00bc0dd817112ca26ac1e9839707ee153c343915c860728c4805871117a20c0c42b45f781d618f433f8005162a34a42c8c5c90b9e1d5a075c58b0c7a1bac33f80051a1216445d089bd137e2f5c5ff8c17109e29740758e831a523dec5948203040e1a6c34c87e71cda04b471b45918c7a00142c8801f0bee25fc7638a0b073e0d24736807b0292097c41881210c5a3a2a4bfc949171e464451349499fee218c3f188590fa23564741840710aa082c81645f78e0e1bac684801f14622de45e080eb15fe1b941cf834913aa39b403d812d029204f412f8831024225245e885cf0bee138c316831292930d2437287070551164631e867f000a34244278b870b220c3c58545919da6482c69481a50b222fea427c3a9010e4d7c427463d800a0a3c31e8ba71882447c6948c310b92173c7958c3a8c7b00141478d0917ba31047638a630c7a0c3c597463d9da6482c88f8d29034a30ec61885918b92389a146c5631b8a449c09f818e800b19ec1478005051a1a543198ad8800b0a34002867b051e164476386950c6627da2c8c63d0cf634241478591178637e488f8bca8b230a3c33d80051a1228cc33d8d09051e46444bf43039e563ddc4a4428d800a19ec684828f051a2f6452f86e913860da47418d291ef61c4410182070a2e218c3f18591080d0a36002863d06063004147867b19de30dc1468df91695300633d8d09051e2dec146897e8607001433d828f060630047638a48980319ec1478c01186e27547638d12986f3b1c5064c018cf646441468a2886071ba433d8d09051e28cc5bd8bc301d625fa002c28f0c7a0c0c58a8c010cf630b41ee801f265230dc0da836524520012600c63d06062c5433d828f223e1a543198aca962b0d441d4808726be007c383816d1b8e4bac6d78a4f0516153c6af805b0242028c90d4633865a0b1486e43039a1218f41d4808726be213c147867b06d218cc58a8ff710b2218c3e887e318022e8c4e18c2d1d0634a46ac8855080e3dec0f185dd04aa0c0c8334c018cf60a345a5d11f172d2c563748d090c7a0ea4043935f109e19ec147830f16562c7c84185d310de21c4406881716962c540a2876b03464a0c6bb4beb8d2a2b62319c6e91a1218f41d4808726be213c33d828f0c662f2a4bfc69516022754553463396f6021c1d4830f160218cc5e186e3028a47143b5819f034611d436986db0ad202d49418392909f021c1d4801f0e0e05b49969283109e169424e88e88c7b0a3c33d86811a122edc600863d1d8e28fa31ec28f0d0219ec4bf8c011a122edc1b4911f17ea35e45f5863d1d0634a47bd80f305fe1a5410285d50f650f2632b83c89a8b0f5c1f592449a271a544fb4d099bda342419b87350d76007c1d183370e6a0e2c1f184329a130e8c683c3e320f9340e8d88c34920315ac480442f842a10ba124c2490d2133d6064921299e70fcc1f8854f8a7e153c0704c0788a23eb25f8c3f507ee03822fac5f503ee171a5f7c4fd1a2613fa5f1c5471b7e4d3a5d9c733003e151c5d8c7ad061a054a5c1c6e90b9e3eca5bfc31b0d6917a62f485ed1d312dbe7638a50894f146c253485b94ba03ac5d0428f851e1c1444c463d880e1f743ef880d10b618f4681428d8c7e3562122d041220902d600f828d051609140198463016a13725a6c44909b501162e98044969718f47d64b478db6227459ec47519e918ce19f85550c652bd624e8fce947717643768f771f8244b432b8ec894730ac418d8407220e405251bcf5b210125ae314896a939b04fc01949a5827e2c8a4cfd11f179123062e9815c8f9f151c01092992246017446047579e562fea39fc1a5246d1aa61da86a88c6f1a5c1fe459185fe1a543d9455185fe419a28ec34b139a35cc0d8878e89471a5c1268b5a85b701ac0208b89180a08e458785910662437401082b5049a4a0203bc22502a501ae02082db18062ee45c48b53180a01ac587807717da1a5455b935509462ff42b287cf09de369410492990a3a3f0c52044a386da173c437809f221648ac3e8820b205a3dba03bc695156e0fa405784a317fa13bc9a68c070c6e154c2aa8aed1b4901ae02082db18062ee46028b53130e15445f6814d0d2a2adc03b847b08ce0d34035455187ce261c34a8ab72282) (q (ReplayFast.packedGroup 6 0x3284293859b1d1d126e2a18916852f02149a6869f052e19d44a782890936110c26e46758542150c35b44dd8cea0a7c26e4297810a1a7c9a6862925aa0a5c4a782e90511053e104814e9bb71a545544dcf8d321eca680c1b3031d0f1e2e4869712350a261a583d91c32021411c836b029204f4011818f1afe0b2c1448cf883f337a41e381f9079d19ce314868f048619ca67cc3cd08020f340fa83d287cb0f9417b43239f320c8a525ca6508ae292a42ec85d1a0233e26cfced726921aca698c0b91b3d24be46b8d4d0062376a042c3e701091136224892f00621134698410580a2135408240859bca38641a6808505d1263e0da857109e6171a356c0df226902163568de5069638641a6869f0d46021405c81ad07a61a248614085810a0ce448846ad9bca0d2c4c78f9d04be38641a686e50d3e373c28984ed0d561ab427f80a724c93806226868c9bff196432b8eae846308c48ee4df5869a37c63168c0b98160dba6f7c01f1e2d379611c816e8b2b1bd4393859510e1378e34f8f649bb718b46984dc994ca370e34a89f89b7f0fec77d4dbd9f2a02e46e04d4d895243dc46b80df049134ee3db8629269a1a7c73d4d359df63bc425c8ef49a634ab43464d2f9f2a03f21b7c4ed0d2509ce087818e84c74b142e140b789e202da03dc07b04c609cc1b74d239a46343a201c1fd0805348e6df847e90bb37240c381851b791306691885d096e13047924d239e4234bc25d8f1c806b18a401a4d1b805e11fa67fce1b1c1633fa68acd231dda12ec7734d0f9a76343c25f84c11aa1343e6a684c31ec134066878d0090bb34c42598d3486070c0c42e45e18bde178232dc65b1a2a195c68d45e18bc23c526e0c68f0d22026c0c74d3b9e863d042628d3a80b7016c23f4303a0ea0c0a32dc6590cb536fe22084869b770a5c8ea4db99866176461e482b90561c3a6bcc1451af1189e6f084790c4e09d459144dfa14e058409684de91bf026404a88df05e536be0a981cb124d35de4768d770065056e0ad837c9b3f262435c4ba7a4be2e9a6c3c0cd1ce935e610f8e6492a7052c09f89529aef06c464989a29ad7448c45f92989aab04cc86a417b94621a544f4412582f205ec09292c29a670eec78b451d9c321472020c70b008100561f480149a430f8486c4d1d8de63b2205ec0290179000e0588002924f151c28143f987b60fe2312c0cd124d0d9631283649a27023c6b549638ace258a684c11926611db632c876c9a0f141c13e4907a716241a4cdc6fb268925862b5899a817b006c4b04003817a000a208c10b0821249e0698926922b477c48a4d03a2b64522679c6e319df1ccc62d4c378362225a600cf451eaa12dc6aa4bb18a8e42dc5d84bd98dca347491d8de287ff03441ff459782ae165c7e64ba7a0b62eea26fc45109bd2bd629c8af496df06d41e341a182f24cbc2b4858482fb06845b7817c8d530f8419586a896df068c08d81a0969711cc3274b1583ea41da48bc46d0a05118e4518463122d28ee8958d02947306b44bac2c901c1239e840916316710dce1f4831781562e6a0dcc1b9062e171436d8e7e862f06e42e342779cfe169a137c27704de239a158c9750b9e383a11dc33705660ac411d831721090d3603d826d04be0dba03dc3e700f60dcc0a4834c86e3008c1b8436f87ce008c1a6836e9387012c15649bf87d242524d3c69716fd26065a18b651d8e285a4bfc6e90e4d25963dc87c51f5d252627a86b691831ccc857485b9ee6218c3f18f790a2e3c24203884f83c6419a418c6ef067a434a3b5cfd1258206047844757833e2a120fdc11b03f51d4e1a4807a8c7b02a427f405980aa01640ed456f91d2076a210c56f0841123639b8f80832709841388032800b00140c9848c8c2f1b84311929e8b330cdc8108cf31a0d064e00f898108de3cfc4ef8d330a861b4423b84fd09c2135c152829903261122246c00508eb1c2c02744218e0e10821e4c1f51e990d96234864886074a3c96c838b0a790aa62a5853b01c1067e7fb88630fc621643e88d5925b6101a094c733028a087c09485890c2e0f7427d81da81d72f7433f8bb4800b2ecc00240b58d023482002cd09003e001431e867f01d60aa45eb8bff19de2ca405a8a5d033e30ac7ba885910ae218c3e88a3b0fc630d42b2836517423564741840710aa081c816419f8ac61d4a05acd09000a0aa45eb80eb0c7a19fc5ff86e3051e0ea47eb8087028a47143b592e7033e11d42b48c35016a46c451c42a981d618f4002801f06060f24154828d09190aa61e480eb000a007c154828d851a46ca24bc32d01d10f2618180eb000a0f2424b8b6f0eae33bc2cc47578ba63dd44a488611ffe289a24bc3c901d618f433f8005003e162c2b184970ea737140c59127027e118c4e845999d8e282a24bcec70b410f2618180eb0c7a1bac0028d0916f20f245e4849719de2bfa24bc5d314621bac19f8ff71182216442b8657134e1eec7e08fa70b310f266e2812d029a125c57f430381d63f5c1d4800525ce17bc8958f1481d718f4002801f01d60c0c60b8c2b07923dd442b8f77147630d43a990150b921dfa3a9c6eb10b634a459485c9073e0d24736807b24ee052412f8342879300140758303185618f433f8bff1a122f5c375801f0752021c9af83c91eea4ca442b8863186a3ddc3f180a107ee1c9c2fbc4070a9e) (ReplayFast.packedGroup 6 0x20c0ac817f0c622f640b38d230181020e0ac817f0e1618c46a58ce91e2e3d8473880f5093e020c15382a5032e1e1c7ae8eef1d460754819869f017240b438481ad254606ac76d8df10aea4cfa24fc537090e348c68780ad0a21113600f86810cf601041ee8c3917b2063c60586970d3e3de45a8416797b2043c0b386291a761a7c686416797b2342427e901b09da235c2248c390cea22540b382cb04e60c4467c44499a1218c41fd84c1008105660bf80031a1212c40438d5f1f9e056403580c10cf61a5431f8a87229229da060cd511ec203c48518763101214c42838f5f0d2a13e40604159896214dc00f81590e3e0f746b88777089905662308081089218a434f934d093e44a435b84f9131217bc0eb81ad03ea19cc72d81588893352c69e8d87089203746c445379aa23d8407890a30ec6202429b853123d2141c2f784ef1ebd362605c84010cea09225a6cb4d09f935a60568d68981b412c0019123253213ac60682171b11303605783e91cca30340eb4d898f6a21046c2c2bf21b935fe13c823d1b5935de27f868d0d26029c33c4d6383620f4a093c12708fd0e3636b838d031d2696276803284d3097413489a513750d3e1ee8ac70dae0d3a69bcbd91a1b30e46054d098006199a1a1d2770685113e27684610c5a113a683c56b0b7d15162a2901a91832704947466791821a0400f86310cce341a487c0af1b120f8c48792f29a0f2304340867b24860b5c55a8b5122ee2c32650c069114530e60d8813b03a930de275851f09f9303608e8c38921f088410a80af0656362486e82bf01c213ac91292990a72243c174919698170ba434782cb00651a9e35389d497b305049194ac789de49b21fcd0c507f1275634780f78d1a0b2407b434f89de44a43bf81b503720d3a4c0d0e70379258608d921692a7277498e494f8f5238e498946758cea23b21d6c1b5075a052c8668e14865f0b1419749078d2a2a3a460c6371bd9225e39a83e1080521a61fe83c7878e44f2400c4510c891f966c286651b551db679486651d691d4e27586908d733f241e38fe485db0b1467c41b7a16e151c39984ef08063ed427f805701520bb417586b91ac626140db80b88ceb0b2c48a46678e6a0cc496c928f219e14ec2a586a3008222941628906880713bc39186cd0d9617042e3912903ee1a8c05c82a90c79086683a83e10a8e179c6a386cf0d9608643518667209e100c30a43f995b22a0c5638d0d159d0f6696e83d921bd028e277841707f21b5c0514667858a1d74826832f114918ae2b285bfa252369434b85be84571a7c9474219843208aa274c35709d1166e42b88631eee1f8c39389a7080d165e7e38ff88adf403407445678f8e1eec31f91628a7b09fc856431181b60c441d8452788ae44c2285c3a91f2d08c61f3823089d318bc6bf4421805e1082257c3e90ccd0a46315829086df18b41b740698ace01a2250c6fb0b2d11c60019352886f018c6844429a06615ba213c003095d0ffe21c8d06868722c41a143e58dc643aa093c01711d2049a0b2c3dd06a206c409d81651efe04aa1ecc69726350ece1458d7e873f0f8c1d2821d08650d3636b89530b0d0a5e1d1853c85230d4c148425f8596228a115c22b017105261808868827b07a421340f789d60382060cd51085236ca042c2a90d6d000e04283d900060e7c803834b1c321b94289834d05d213b435086ab09fe07140538296810b000c1cf89d5010a0f9c11c800313aa0e7c1878e6d0182052409e825f01ed02160428752820b04141564397a4e634f21c9c0c5011105c68418ac8810b05c414a88c1010903de07b828884db1abc346417184da097c1a482390dca1c1c6978397072618b40b883ff112d0ec605c868e852f2fc41e74289831e302c019426fa0d24bf42e14267806613cc4c240f7819e0ffc7ca8177260903962d98f69016b155c606408587ce08e41188df480074c5415c8003065a099c05783e480d71a7c31484a0800708e404283b30762039405a83fb000609bc0358ddb01ee0a2434a8ada81ef150c25885ab09de3ccc796850709d21f94400853101e203dc69b82a71dc90a267978dc3041210243ed8f771f36493a13bc4ef21b62582137cc4714ca2dac5ef8c430df2082404f92530b92173c34b891b187901ae04280e504720fec1d980b500060ec4035826f04ee19f47974277988e29945b58bdf18862ea437c8209068203ae92986591a8502d605a823901d6150c374871110c61f8c13b84070636270435b42778dd21c4442b8f770d2a2a8c53d8d291ef60db42e4869712362a82075c0b5010a039411c83b300d61a0413740b5810a08e437483b1130202d42a1871110ae3ddc4c18bd71a523dec1b685c90d2e246c5e840b5810a039411c83fb00060ec41d9806b04de02d433f80eb1d8e298a137c23901ca07e2001c2390762450444286510f6e4d3434f86291a76090c27584ef2472128425885430bde352c3c380e103ba3ccc69b8f371d663ce479a850b01e2000c3b641f987f63cda072c34b1c3209bc072834b07b208e429386a303f233e4165868907b2386411c854309fa11c423082891aed07e611c83d906961a8c67c8689010a0ecc1d886e5052e07e470c85130d5613f427f8bd9086e029c38482770171149e37283d90bce0d2c70c8085076208e41748289129e30dc8f244dd91ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e043a98a4d17ee40140ba8b490d2e2d6c7e4824d10de21d43e889bf8fc626fa526c67b21e63d4c34a83fd227a1d3c07981e322ad1d4e0548b81067e0e4c0e18bf5175e1d4c5fb867b0e1e49f434a8859049a2ab43e88973949a4cda3a9c695155a199e1db830281530e4c0e18bf512e6199c5fb867b0d2a2ab41628497065a0934821906d26f60cec5a4875d111602a405c875317e1199e3338baf200a1cb45a48ac7155a2b6612a8b5b134e3eda563c49714ef128c0ba46678cce2fdc36f90f08ccf0d74333869526e22ab24eac00316090e4e34f934d1f320e4c8af84f521c90e4e191862917e60a3c16d87671a2d0c8e31483231d81005e00b83928f47174c71e445d8f461ad221cd325087211724c0c2fd05051e9e5ff8209176901360ed81d7023a01322fdc005008114fe1478040892700642a18d691c261dfa166cf771f3508f629f85fa8033275411e800314ee0b343d180db0d4636546cc877f26461e9c00c8981092529de16483dd13aa026453b82a9009e06b4249877e94ef35a46cc877e93ab1cb48bc823d059a1e8c9b1477f847a000c13c46079ae61b6420b41b987ba13bc563877f03721b3436b86071aed25d62e985551d8a49544378873101a20cc88c8e5c92a73e649a4926709f9245e2a0891687b3216442b881d1eee0f624a7c0191a3524fe25684ab019a24fa2ccc3a70746166245fd05306cd227e9b289f890fb00b400c827887d70f8c92283a3066e1cd46628f830e6a0fac1244851800a0ff2180c23306021eaa239c3e91c510d36239834d0c91202639a8ea0900f153c2fd45998b32013a3e6c2a909fd1e66311930e8f0f1bc4727477782ce27423b1c6ed0dd630b238fcc1324ce1922384c5c924ee2c62381caff0412282a358c2792646468a353c5cf17f511f6154850288d311a423e889c8cf322fc27f467389c626122fdc0b90d65178643a908288c7448c94c845109c63902217c6db06a6118a124c42f07c610cc216822107e209222dec351065a410c3ae8d73058a02941fb83b10b6318b40d8818f137602ac604424981c202e48a9824888c72cf4231425d86a609722d2c14b219a161a2bac4eb09f910be1f183f3085d08fe1a9828b047e091c7d0453b80d2228c23d814b0b1114de1a8875c8a23155437b87508a1b095456c44e19f321444280425d84ba3f2a07bc3b1017203da0fbcda5225225a41c38cf503ee19e2131c56504c513066bd8728894b13ac124449982da1c1c6e3813b028200cc09084990b49127e1a98cb487670d441d94461a11a13fa226cd6b0d560ba2224c2c306850fe609d842886131b3c2f3402b802e00ac23f810e85671b6c07e4083805a0d4c14592ca8083020c0578d090c620cb482183fb0566150c02086811e6d0ace04181cf865a437494c81958d121ada041c0830a96150c684870b0c62000c0ca801f0d0219ec02083dd1a4e18a43db869f269a073c35382cb05d213dc1dd81ad03ae07640f785b111da3a5424986b105650656684830900061c2c6998083032a1aac6748512832b34240418e8d0a8e073c1a7871310ae152c29d854305d212a422483f9032a0d3c1ee86d91d0e3d2a224c3dd0d1a1a4416488e918722f640c743f9824e084c4ea43099a1207e2158c3dd237a059c33a421189da118427e41cf8c521edc34f934d024e0b2427588e8824f0f7469b408381062ecc09341ab82a6056610b822302b1049e3858d090106049c00183bb199233f46df41278896020e0018d090e1618c404191bd02ce049c340867b1a96070402092211bf226641dd81ab0d3e19cc36987cc835717bc1fd82b11df1049e684808302ce46f4001870b024e0eec6a581c1039d059e23384ed09f9049e0938083237a000c38581451fae258c389885703561c240b381958bde06547b141c187ba3a3444a825f19f106ae76e87b704be34ea0b3c34f02cd065658c869507f1059e371889f09de159494683131a02098a093c0831a1237e44cc90c10e26138c42c881d0d2a260c8db40838c62342409386811a9619ec00f808303564a1438580030776059c02081c1069e18a434f85e124de1adc1848339108a2144988895282cf342438581270cf6020c0d5928500060eec0b381950f6e1a7c91c88831ded073e6848dbe835718c468481270d0219ec00f870b0006020c1dd81ab008233141ee834f0bc2070431487b70d3e129438182cb05d21adc4c48931035a33b20e0c983176d06ae684870b024e1a0433d800301060eec0b386e91e22395c38880f510c61f8c0ca86290f6e1a7c9a692390d6e3c6489484eb063621f428685ef0a623c5440385fb0f3207742038210832b06541a7816e832b17bc1588f1482cf01ac4c1867b1a122d149958b00824f34243858003010634ca060c7bb0fa2253a041cd090106084c10d81590182007c6a580b911d20ba427590e3015a3622060cd090106084c10d81590c62065409380b902ce1adc78b82a71312030405690e2824f025c01580d101a6049c08741958426086c0ac8087010213846a58f1708c2065481988e909d636220b3c6290d4e34ea0acc71f039e13fc04d84eb1a61030668480b905d218c423f850309fa16f40e084eb0892268c4ba83d0810718c40ac844d1a123c5c04182a7032e1e1c7ae81d5162a3cda041c1590c62020c38f83dd1bba24bc24380408107) (ReplayFast.packedGroup 6 0x282c4b980d90dc2220439686ff06ca3e2c3118e311a221d2413086b50d7624c49874297852e39dc4e38a0114160f941864297941e0a5c4e38a0a86471a7c191430d89620c34507804f052e282a186c4b10dc61cb473385131a762804186933d140a2204506848900d212ac7a785ef0aca07dc893838c861b22044b987330a8e282c14b8a0f0c1e0c3429041a787ca282c0d3804e87cb0a5c1f24403852e283c39686df0e460fa44f143e5a2f6283a0d3d17b141e0a5c50581a7114e280a0d3d17b141e0a5c505897314121b843748881034e1cd4388882b0c461d0c435885910ae2834325845108ca281c40687c50af622a436289fb07763ebc7bc86591e2d069e8bd8a0f052e282c4b98a090dc222047fb885910ae20343e281a71056188c3a1886b141a192c2288465140e15ec45486c513f60eec7d78f791eae1a5c2f841a7a2f6283c14b8809141503665018a09140a4cf42aa83e508061cb42a78a0b034e1cb425885550de621fc43d845508b23a248b68697101a3b140bc92551cba21c44399317102e20cc83985ff0a1203d429888050f061d043fe861d01b1153e502916d101a37647d64403940a283c14b8a0b1bb23d9a1f2ca03140a4cf45048a01103221841f28a0f052e40648448a0b141a1b1c3af43e5903221cc76286972132283487e83c78a5a458214bc9e3052e27fc1f2913d21e60f1c2e48201140e173c30a8a0887cb19ec57043c78e160f1c4fe4297852e100c50342978c6e3424002908910b220344408d47052e0fcc1f8913d0a9e173c5008a09244e0f94501440387c21cd444084028c6f3424002863695c320ac5064abd9a8a34224fec3fd141d26460018b0e8c974b3c325498d8de244224b9c9730dc21ccc2a381590e4525ce31189df0c2a00ec6cc445d88ba374a2b6c56d0e660d3a4b4c8a5202d15b627785130d9a49b2092d32f0ada04922d7c5eb1e550136025804c89cf16bc27385fc90d7155c1ec462b8aca0e443159127031d15262a4901a905718a4147882b0c960104505482b851e1c2c1dd8f170d8f00144fd87b7056a3dcc42c87d11ede27f449b893e84ef0e4427784ff253209dc056818f05120b1c4b444df8aae137a335c3e9015e1b1c17a42798dd620ac335401d8062007413c455186361a5c88444a389462af41f489a90aa2305c2518e211579154660d80410457306c1158bbf000a43cc22481e310a2422443187e3080e2634251851713221542115c22b1a8a2e32115c4a3157a21ac1158c1890d7306c37580050e1e216457087d10f76128c55e833f210209344b944a396262d545728bbf05ae30642518c1b1a12305c311886a95cb128c0018b111626306c5aa8695182e188c3af886b049a30647db869f15ca4d32251cb1316aa000c5888695182e1d7c25183929627401434a8d99182d2b9618d89490c912b860018b1092cb21bc43a87bb0fc633ea435c0031622192c126937b0cfe277c5f345f58bea17ba348c33d12ca3f4201ec75b10d600f228ec9a91b31111605790e7072213bc89490470d221b5c36c86cb0da20afc1c3851d088a0bda363c1d9056a1b1a20fc1b5058a107a3f8c3e9211243cc42c886304021f443f18ae5080e0c6c0d28f9121b91da60018b128893001489e40ab87d20bdc17780ab0891147694c87f10b81107e20f8768873b0e745708d990a3918363068e870d210e761ce863317552cce1a88dfc93c30c6c15a8d4e8c9b278409687a90f721eec42187dd0c9a21524f0c0af07d239940ec82011f710e76599839d21021eec4f0439d873a21543e889e18fba27821cec24d073a0c6c15a82d11a9e2b821cec39d17c2101c51b87dd049a1f4442a82b505b20bd457049e1873a2f842038b4925020b7c4f04b49873a2f8420382d513c32b841f489e094cf02bc4f087dd0f761f443d48fab26252786204840704020c6c5728021034a3b2a408c6e305cd147e28f9199009d147e8cc82e70dc60cb43e7432fa5b24a3c28f82bd865e2292133c2bd05e506ee0dd82668f830d34027439d9666278461f88110e6a4d54610839d16da48543e049e19022278444b448d8dc21232408cae1111e14723e0d32714cd0e761ce821d074a0f8c3cd439d96660e746a28bab0f521f044198811116630845338b05188a47f48ce9115187e154c2289024873b04b41ce935d11663082599c0031665147634a8c4686330bb43ae83190a3924fe24987b682f3174c4338ec4805f12c449f926709564d24017817919fd2c065808a0d04122caa4f1c69513c52cf62d585ee8b3338cc2cc4b19806622749344b0587464c1a110c22101c12ab60a587d890ef07f443b49d5a5b61d3a4b8cf590f511d4e0ab8fcd1e4e1f242e487df2082184a38cc6fd0e311cc637a837b250e3f92310c33d2445179631086fd1b75111e3dd880d0bc9070e2239082815327540548bf303862ebc71f804e8bcb0d8c362919c838702a45f981c30d2e013c1c9c5e522c213d43a141c381522fcc02781c316b61cc20e1c75317020e4c0e1824d22120c6c07482df155925b6802804e8ea70e4c0e1833f0ea63d1c393824d10de21d43e887e30782101c15a831b05a2353c556475381522fcc34b86231ba60ad48bf928081530e4c5fa897112da070c0548b810ea629345fb872d160a09547a389a7146d2c16556896d12e20e4c5fa81c30152)) (q (ReplayFast.packedGroup 6 0x1a5c37885131e8e2cd202ac0a900aa38fc5da40a9980a01545da8239161602a45f49191264e28f202ac055169e032c0748449180903a602a85cc819717240f28b870ada1a9c3d68bfe80ab07945c3897d01d201542e480cb0c2a1b2c10b822301ed03a60f28b8717fe116402ac0551566442c16f800324562c2a054c1e5170e1b8c0548bb501d22d3c1ee8cfd019626a45ff809f180a447c3d385a081d303a48028c0481d307945c386e9000a422442b8f770ada03a45ff86a70e5103a60f28b870dc633f2054c1e523722e1a02ac0a9176a07945c3897d00a9032e67e845917fd015619880e92086015406586d9112a13b420b40cb865e1d72054c23303ca2e1c4be84050602301449b82c508422ffc88f80a90a120bb46b9888b0196037c351832704ce0ec482380e900aa1b5c368862d0f1e06ec09192de8a1307945c38233169e1b641a5876716161a5c4098b5a88431014206c2e7058a1b3c97482ec860308cc5a781e5170e000c5638b0a846740140f28b87060230120f2c421081a173420686df03ca44945da41e58dea0cfc4bc85090e4e3f9428b85210f721eec3e288430fba0df41bd8f6f0786101c20481e504660bf416a8f8e8a4310342848521147a3f947e89231025a2fa46e280a90bb234fc5fd450986ea0ef443788750f761f443f188e71ede101c12684230a1114867f285c913922ffc841917b0151103660286e9077a0b6c002870f10b21f4493e824d12fa14845da840d0a634cdc15a88548a43301437483bd05b6001438788630fc621643e8927d049a3d4c20389d50a130ad418d8d4f156511ae6b885510d7511662e98591015110860018b0a860300141ed83fd08921a5c1808bff0bce1b2c3b343018b92447c3538f2b01510a163e889d284eb116459681170842388459482751a11079e406881d09bd045e08b8b2b03ce42645968005022e2cac84c8b2d084224dc13287f115f9079e08b8b2b0d3e10841ef8b29008205d4596411788d6045c00290051659045e2358421022e079c5968301165219f4196828516110c060f38b2d08420ade135908a83cf108433d82c503cd045e57e82650a12045a0f3d14d1651045e5748fc910e21f2443787d11ede1be421082cf22124a5492980f30a79039e7e4886f0fa241ec0f38f6f10e21f24884929524a60df407982b7022e0c043d785db01cd142613290a915fa2ba437c846b084223dc47c86990d36196439882cf252a350c3e481e30fbe419c203446b95fa108416788f70de21164596908910b2215c43187d11eee1f143f1846b15d23f247f286970d3214241328409080e3dbc94a81e301e60c02284c4211fbe0104594446b88b22cb484488630fc6215c7bb86f115fa108416788f711f2214480a87ed080e1a6434d884e88b3399c21042ed87b60bb2210c46b0c461164596872d084214243a48f8a8a131d0c27a86ba884311ac3af842100321e82210c459165a1cb438a8459165a1b7c396900522262c6c57480d902ae142453a88fb0e1211dc210450995d23c9c854851304c911ae594869514e9116653a840f08411156453804e88431a54594440f8e163662206c7350819099e1ed832704cd10361d1833704910f9648e8d21025a0694495426584ca1084290427587460c0a132c3e500062bc4002826517421a542328a9510b220e43dd8459049a0d84361840e84cb099422a84a3081a43942288f6700d62e4a132c265152a1a542108ba084cb00145d186eb0e1e216440687bb10721154251800315e2116412683610d860cec2078ba10dc2099413a87430c4634bc298445980062bc422a84a3081a150c40687bb002a448c09684510afd11560018af1200a2e9422a84591742119442c85f109c91196002908888b310348028ba5000a000c57891d116962e8c12686eb117d115609681af08191086709840c881f1034322845123251036207804f0819103e20790991745103e21084a3081e000c8028af1166e444c2848a24881f19443968b85081e362c5c98d9f09120ee4782440f881a115421084a3144a000c57881331bb2103a22ac24d0ebe1032210c455174a10345c2800315e2108459b86ef08b22e8c33f870d10b21eec23244598006340c5784421881a374422a8ba5000a10345c28ba308422e4c38f8f50884310343af894108d610840c94455a00a1152206c54f144a000c5d08459174a2e143408af10c3a04b42f28b770d2a1c4c54a885910c6399441c87e3040233c4206824d06363ba486e86c3057e191422884ae8bcb087473285e48c3b404c2f8c695049a102c54a454f970a2e840018af108b22e94340871310b220342a78695152a0cb42f8860f849a00822f8c71310b220e434a8a9512823ba480986c3025a19144b1845104d200522f2c6951529153e2518457222911665d0900508b114c66038b9288ab1154290c45917411156396871508aa444c5124509826648c434887b90cb249c222cc4591c7e2ddc396800315e22cdc7338ad91529128636f8f8288b301045d244559726229c5c2872d200a11ac59b8455174612240018af108b21ee4232d1550ebd11665c98b370f8a3f0425044558e3217948a24403824a37ea1f2d00517490e363f28db686cb318c66f84b719b10c364fc8a7902662b0a14bcb991456055c59d41a78006036614b8403141625cc06c81a70806) (ReplayFast.packedGroup 6 0x624007c093011e040415f8e3f1372051c4ce8435104221cc18c88ab0696252c00789ad03ca0db4494400f857e040471f834b12960cd4049808f1372051c4ce8435103a20bc40f8817101e155c18c88ab080a02c400780bf01763c1c3798f1f1f5a16dc90e8d1d238e04b425983af121208343cb90630f0612543fe865f247d0d2e049808f020238fc4dc8147133a10d441187d706871d9417b433582020afc71f85cf1371051e08082bf1c7e0c644558147121226e4047809306690c6615f81011c7e26e404780930006242418c899d066b34e441187d70eca46e44a543198266352218ac69513b1040671f831481ff06d41f1808b011e024c04680910e6a43c48ac86cf1912322c6338523090e1a2407f8101091d0c5644789d90d2a0eb446d42f78006242216bc56d12950afe71f89ca8533124c6e9425f841226da124c00315ed091e2828f6b034a138c3034059a08e0fa405580590685074e1a58318837b1a0429341a18ba644f20a6c2c90551037e1ee8565131e06d43c885a5112901f606f84a4803713f428180ad0629001e19b8735000e1aec1eb907d07de0fb41ea82a8800f0f8c39a83350f36085403e8599066e05fc00383030492074c00d407d866e4e0405c9084800f0b5c11d83e30f361cd419b8405198a01f476f8d9d000e3b3404c83ea8037006c155402f834200bc7064107877609d200cc019161d025e6e285630b060fa46fc8fd7012e16940a6813f020e03f40278c2306760fa446f816f031e0bdc14c410783163f5c6e280fd0ac61bfc2458441027e38fc1f480970b4a1b8c9aa872f110a041c1c7824705e9025e1968dc5027e07140a583e905820c546e2814d038a0fa40a5813f012e0b0401982f3184603f4735909d0e5a37e47eb804f06760b140c782bf269a1a341ad82db05261aac93280c9037a097c69a42f78886105a160d09f05ed0a660198895058103f607e86d906a60d5414c83150d260264019846724490c5604d89a48533371402983e9173503be07782fd1f52260207ec0fd1b89041e8ee803281fb1c1c09f832d07d2158c371909302960cca042c6e108d2191c07e401b853a1cd435d801b0e6a0f8c10a829f085a37bc18a838b0109006e39a801b07c60e04219401b853e006c1f1829d0e6a10cc081842d062a07bc083829912ee4d3214cc6b70cde1a9426b801701c1041e39a829d2665006e24f801b053e0a6439a9243020d127e1f1829f093d041e0838088893f35f483e4487914a0f3a02bc47f00ae0bda22ec48724ce343a213cbeb18810f7e0018b1e87771ea4132405d80ba109a1d3c72d22a10e4e3968f8286df06c41b7818f122a2c543474323867a415c7e841f9864606dc3968fc50e0207e471f81b6864706dc1918393144d0c8e0db872d0e2a0e9c19180e6874f06dc73b83a7144e287c0db800301b21cb48028a11067a1bd41ef8a210646039c1cb83bb04c90e5e305854d0e363a4415383971c090c8e0db84b10cfa0c8c51443dfa2f606da1ddc55522da203442686351f590e9e0db8393a00a000c06c8a110ebe09340db872d2142117219dc003077506de19d8a21074e0e4c42b8f77036e25cc8418264836f06dc1328a2b0676447c51041b7944e0e9c1c988571eee0cec5108a2b0d2a279c0db8a2323ae1a5c75f43a78676288451583a7144e19ec3408a2901ce378c88f8264874f28ac3af824d000a2844001914901b10e4e8448a2a86770e4c5138a2b0c460cec4ef80e70cfe28a41ef8d3a86770e4c5138623074e287c5159089067609944358d0714450cee1c9833a874f0e4c36a8a268727000c515839301b21a544f3908910b220343dd8839074e287c235845108ae448c2a180e688d715fc0968015049a4de21d3ca2b07261a544f383e92112215c7bb88891b9a18ac1328a2325ba1a5c823853a872719ec3408a2900d6039a19dc973144d08e60738fef0e5e3a6c4f7909913ee367c33e84891e0a26a41db89e913de1bdc2a3846a81cf039c00180d90032000c07380550ebe093406c82392292290211cc0e700aa08e41d387430c461cb421f82d7066e0edc81184d5122108e607380550e5a28b4001900501b2284c24f86970725039e69280e7145a08e406c833b1482137455e9089143a216493e87d1049a14c219dc0e70cce28b2073c0031a4a039c19d8a41059e142450e83db1351142606c8891111a0cfc51b9081250241bc96487b9056a0bec0ef80f31eee1edc51f8dcf1f79039e19d8a41111a093400180d904aa09444f5849702ea401450e869714260cfc37a925301ce442407990ad25110cee26e833b034e422443187e3049a1a544f58497143a43cc20388f11ea513763858631000a19ec16d8a3f126e349219dc8932112216441c87bb0006036434a927d26f627ac1b08a1d14260b14361833b07b6222c8d3864505521144891449f8dea0cf45ad8fc922120934438831b0c9e1f246c0810488b308240e144219c463f4220dc6ef1ba90ece38b896887631bb489f43ada0ea225a1d2c3dd18710cbe1ee83ac862318bc1d9430186aa1dca176c0d10621097e37184dc8467106c31342238752127a0f2c3a514fd06ee04c825e82b738843e741238df6056a074d3210d8a4922065c6f30aaa02a6841902b10de18e470b401980aa25b402a804f0e5a1b843af8e21049a006449f8dd316a2))) (q (q (ReplayFast.packedGroup 6 0x23c530856d14b6351450d80910006458c06c40918f723ddc1b6408f811a28d44b98a65160a08646e1408d9b3202340fc8a65000603643268dc2811b0f7428e8a65011a0b146e1408da31e3722045c33f254e1d443dc8643210101c6096866a80a7079c231882f19c5003e007885901fd003e07f800300e2014c05888af001e1c2c04586950f8223fa038c07100a602c440e80a5080a003c0018cf3022e025c20f88ef048e23ca038c29900a71f441ae876500a601c445a8695057a090c3af407180a60d7405887d1012209340388491057901c6058805301220b3c3e88765001e1b8c42f87f7011601041ba800501fa24e412e86ed011a114423d846d08ce1f64499896b06d2254c24484c7120a1fe4296832d00e203bc68a408d8fa21d9440e87bb011e024c8d59001011902463e88765001e0d742bb881d0f7620e4047809306ce0d848b1812d0d861b1448681c9000a0af43228451235602362dc893c80a7051c007835d01621eec046809100a609348b180bf08f611e46bf877f052213e40028d90817f02c43dd8053049a0d9c096896306c21b1404581470b0e38542b48193017d04762758c370d19014e05881470f76047423d864f2002014c27780bf903a023c04980be80a71eec23d9001103a023c049850100a6385405fc0bf0d2a16e4465411d816201a405881e50466022c08e82cb1a0908ce045811d0596273208ec33d0d86022c13c82d7057e359c08e80330ebe08cc14842d78116023c04980911c561a4c08e818e857f022c27c864f052208cc4e64291857e003a13cc33d0d86003c0458de104f20a4427c8b2304660afe020891e8523024c0488e7d06be372a13cc08d012235d41af8d5a8467003c002808b005a13a43178291181609ec1b4869704f1079605888571eee1eec0458363025a37840f286d70ad21f6460586970622003c0208fc9123d079605887bb1fe60d8a0a3c0a510c61f8c3dd856f014a09341b3812d0812080473240bf811e024c2dc89b281631f440458147017e02c449a80a303c902c63b280b083cb02fc0a388630fc6262c058881d0f76023c04982d7049a41141b040bf828e218c3f1881d001e023c049808d012210d40f280bf057e26cc0018233058a010400280af1b210afe126808b01460afc14cc00305310afe04580a309de1f443dd8839001e0d741b082bd00821b0c9128005100102fe40e82bf05ae000c05f42d7814a0d742b78232857f1f44007808b0126023427780a300060af402080af000a36c214cc7d1011e024415f41e59c42051e0f282d705320b5c34a81470126023c40e843511961f443b2856d11690b5e40e87d1011e024c0488995086a26cc2b683c512890afe1e288e085331a5446140ff9fee003a052c0ff001e119407f80a5001e34244478f73123d03fe052885903ca0a6400187d101fe003c68480050e6a3e0436686cb0b7e003a07fc0ff05790a6642c8003103a0a644598232857b1e7c47f4233903a1f440478093017e0af43b28232857b20743e889350eca02fa14cc00f157a1cd40478093136610d44e28994848720743dd808f012609341b086c50b724af4277893c846710d449e40bf811e024c05f41c9846624d205fc8eb086a23ca052c00f039225cc4ae8041000607244b9895d0e66003c045869508ca22e442c83e91f061f4418486cb065a02fc97790430eba02945f841c9801e090c491895d00821a5445c800312462574007808b0b7a0a3c0e4424392b2003c047809103ca257402086951172000c4718d93125a107c4ab82258b9e1122106c44509de1aac27f41e5881e003a0e4c3690b2e02fa0a3c003115d040634a8054817f238c3b2892c8163000c475400f828e003c46d80b1017d003e080814707d2003c0458093011a252c1a187d5104207244dc80af09de11146d083c91a2507260a3808f012610d44ce80970b7626b205fc1471396000c484820d137202fc41187d703921d944a541c9828e272c10689b903ca236c1f481c91252023404883510b9e0b1429b860d015e363a106c14705ae003c0a38967000624240f2864d11b5079616781471396072449481e51372023c049828f06d21bc469c85cf104221cc34a872513b21a5c14c875e83cb051c0478091000624241a7894b1b26093412a875f13b107260a382f7028e272c0f288db028e08344a5800f083e0722106c147001e19344b341e5801e051c4b3808f012207944a5934705be364a0f2c14713960d3c0e4c1c91371051e00781468393023c0498d391fc20db20c4c1330c41037e0da898f07ba159406f832f0b4a24044d14147a2f206240a383ab011e024c0468d9b039238ba0c4c14707f6023c049808d1c6a07246d041478312051c04680911b1a07260e489a8831307940c4820d1cce1a24046872d21320da435a868904864b440188543270e0e3432c86571b050836344916083cb02343448db503131a240f24147828e1a240c441e589ee45820c4c1471cce090c047808d22c242641b484f71aca35bc32c8d6c828f023c0488e2c820302bc080808b058a41342d88d668203022c82182c51ace06b442040bf811e024c69c40bb8fae1782007ce3f001d02c634a897313b1003e05d800f21d61b2c0018909016208941f1873701160cc497782bd129621e41f2812d05da324c07040bb91b6003c24683148163) (ReplayFast.packedGroup 6 0x1a5455a801914ee0412149d0050031041600c900502ea0cb439689a905260bc47b68689055614041dc8104852705d43519005065a0e9c39682eb09ee1a4c368862f1fba0a4c4e1410180321cb425081008643155c81541018032098402a834b0642006408088bd0e5a401401d8a7d06aa1a5c35a8f8912360c6c5588dd7155d0d5619e86f10c363ef45ad886f10e221d412b82510c7e1eec42687c9106a1f8c3348fd1022a4b04204843d0302163c0f0800e86a71634012434b800616a2190c0191c7e2a6c080819384c20062073cf99064218a46094019809e00641a58019009e040402a80e7032600ac1aa83e906a60d6c1ae84ef088a1aac94c435d88ca216440687bb107200140018b0717ca2fe4172cf3b05ca15e4235435b8032119442c881d101a001426f8e0904550d5600c846510c220cc42c881d101a2aac5588355155e0d5e2ab85cf0a290d5600c800510d10d4e7c182b1800a33a20c9c8b3003201540c9853f00060ac41f4833191be0cc2193c3271b090cc605783e90dc60cc429d908d05810cc68de825d19410b6e0a284288563000c02a8019117a29bc55a858115361ba418e41938a7e119442b8f77157a0d441a78e8d029a0fdc1fa82a902ce46f40dd918f15622ad47cd8aae829b0f741e783cd056206b40a640e780aa064c22580e680330d5416d8019130e16f216dc99106ae2d4c37a835317fa0cf416d833117da155c3a5880b264e47f4073435786aa013c02a80190c3624dc1ce433185b61cd400c835507b6427216dcb5306aa00641a98bfd05b6300c2e7881324550b6e1aa840d00330b6c00c8ab706a60fa45c48003161e0cfc5fe8987015e299c5dc873506620e7c16080e7212e14ec5f6401982020b6c1ba80030c62006216dc04f05b50d4e1a98355956e013c0804353875a2ee42b68b8900061934587434b808201521a1c35721a10b96002905e8293143c2118149252909ae07982ec80af465c02b40918cb60242130c2610e5a09aa15bd285217509c60f7830a84d7240c1508f8a811f023c75542618e5a1aec35a8261056e1cb437085130f3109260f4829082bb0924618815d04d609243af8c3084930924138839d08ca21643dd8003163e05741968021015e09348409043172d09c6802824984922f2c0018b1f02ba09c46168041073a1b7c3978c5b0c9a2e5a15ecfc91fca145c19e87e30f861d54203840922c63ebc07981e3057909c65af8003163e09c41248bcb12ca0572138c6b906da309a0aecacb05ca09c41a18a531596000c58f8249179625cc8028c2d02ba2d7a1a1d11304e10b9634a8c30849338fc1244271881e0e72124c39d0492103c6184249873a0f7c34a8acb00820cac1248d45172d092602080050d2a2b2c307927c82bb0cf40ae836106c64594918824d025a30c46f08c0e82bb08243de415b9bfe1db205bc2e5092502ae1ee8674810b056c1a18bc306962f1405591850c4602dc001875f04c209c43248af7010a19fc2378bac810b09345de862309462544844937b07b22cfc0428ba6816f15b405591850ebe13bc95e40ab81560934124826b178102ae0ad84a302ba174c5dd85cf177a17244a880ab120202dc420415d86960cb45e2834317861bc40ad84a302ba3ecc34b852d0d6d0d2e1a18bc30de2056c251835306960e9c0ba852d0d2e219c392434b8006401459f834b049a2bdc54e82550ebe2f021a9c15b0946174c8bd8bba8697056c251917b17761cb457b83bf22d909261248041178a1cb436f86951f062a72124c249200a2f12124c46510b2215c3dd8f7706962dc484082488697056c2518343178615b47cd8bbc82b70d2c8cc815a869725cc8c2434380062bdc84c8bc5068624dc54e869517824514126828f22922cfa1a1d34d0d3e2f1429f8bc121ca4b4c4a44335920e2e3a197d005151a2a64002832f08ae22dc1328f67108e1c4c54885530aae21845498833203a09da197c00314d62a3422b846510b2112c406911503f1003e0078744863b003c5264319801e216a18ac00f0f290c4600791a485bb003c16e4309801e1f9a17bc00f086d0bb6007903e85af003c74942bf801e0c7215ec00f21f1009600780248533003c2994291801e1dc2009c00f002509e6007873c8187003c0614247801e1dba121c00f0ff508ce00790648433003c3ba420f801e1d1a0f2c00f0f49072600787b28373003c425419383260a3c58281c904aa07940ad800f117a2ad454d8aab0dd229348058a8d03722aba0f2cdcd0dc6064c0e48255051e2c14399800f0dd23e0c10788bd156a293454d41c9800607940bf85a90a8e30320c9c00504321a540c986e30392179a10cc19303cb1b8c2f3869503c9072684481c910b1079600183e914dd07263dd9081041d064e002800302b6422442c869514de4804555415b865a056a054c3410dea15542e980a8817702ec42a41479542484456740ff8d2a2a82077cabb0d2a305205fc695164902c61db8006814b04cc22340938536226201ec03d006d024668c8d410cca355a047cf1b0cba3c0a046c08d146a000c047824d0122227c19880208123248c047c08f0122271c5324091811a28d439a808f0dc63e8c6e1408f811e023451a924301ce1cd40488df101260f8c28e87231946465c66b409388a21d0c5254091811a28d400188ad1c42243a047c08d146a)) (q (ReplayFast.packedGroup 6 0x2b0c22b8cd709f64dfa02dc017007a331401f81970e4207541da83a9194600e465c8ccf05a239ac65b404d807a331401f8197002e1c840ed403f807e005e662803d0e42040c0cc8089002e1d340f580b8807f00f439086e30dca013201ecc5f0126006401e8cdd097a33a201ec0930032317c0f680b70126317c03c86e10dc613ec22084d10056016c8cb8ca318e231dc01f803d05f2104464a40b7807232e204ec03926d5024e2a1807980724dfa028c1fd0801011e32e839c807301e401c801900a2011c06d80930a52253405b8c570d5e058a049c0db008e014401c86af013a316466d82a3012602f204ec0470072036c3578051003212e404e8c5c81b70144086404780a2011c14e829b18a9011e0b4803900f21c746cf8169008e00e400c86e10dbe036c46c832d073a1a0456e40db81b60144365868d18c6014403c80391f32316400c84b902e613d462e41698ce21b2c03c80391f321a32028c03900f201447cc871d269a367a028cce90072006425e8cdc808f00e400c80790dc21b2c36486e30dca0b3c023801d0546465c14a91d5095605f2023c04700a205a462f803900f205ac268801903db335c2618ce882d705a401c801902d613ec0bec36502e6107462c4173896a12f462b416b98e631b425e8c4882d30a9c0b484f718d105a6365826c80a305a4028809d854e330a028c169008e014401c8019013a317466d84bd19cd05a602380510072006404988cd013b00e442980391a1e0062049c03900f2024c7cc885309f9024e1538cbf054e00e400c84b91991014601c801900f21b843718c6f012631ac27084ff18da110c25d847f00a23122049c039003212fc6394047813a00e403c804719d2024c27080bc82c7130c25f8c5c817b006437086e319b612fc2628cd3017a3162049ccdd007201e47cc934d2691011e01c8019012612f425b84bb19ca011c66c40938126043663180db854e3322049c09d0072006437086e3096a12e40498cd518ba02f64a780bd00a219e2049c039003212d466b80478d9613d41364039a6da33141538c5f0126325401c8093198a011c03c8721030a061c06d81d503e631d206dc03901263314023818500f2320439086e30dca07cc4b0404799d21b7c0468005066e011a049c09301b601e436486cf0d9a07bc0f881ed03d60e5466385c3042e043206dc6cb060e042438e8806812700e4365871d0dbe0a6c212833b01b60c1c04940db82121b243678d971b460adc0f7839a8127024c3da403980721c74049c0dd019a08f201cc91313120cdc03c86c90d9e1b7c36680db00720ea4527816919920e5400281fd04de30a466340398192036c19b808702fe01e4366809305360a8466788450ba207f40fa85c3021a07f40fa84b1192e320c6308ceb1966329464680ed214a00e411787590eb61d8481a878b0ef2209c1bb837902c601041fd825b077a42e486541638c7e1a0a086c6e10dbe0412049c09303de32ea049c079012632ea082cc29008228ea049c08702f901e603c86c9012601e4364871d199201ac9a688991bba006414e8c55098613d465e407980f202de1538cc480f3041436486cf0dbe05ac19b80b705260e7404682b1049a0abc023807918c6043406e8173190a0e6c0c288451931043619486cd131218940868e030706334203cc33702d6041436f80b705260e7404682b1049a0abc023832900f2314c01c816304522624086c10d0a5240da114c6c90d9e03740b9839b18fa21140c28c9082c7162c36786cd1956236425e86af195e03c42098cad0a4a26242f4928a80f30cdc0b581050dbe02dc149839d011a0ac412682af008e0ce4194865d00f205cc1c18ccb021a167a03cc6df016e0e7432c865d020a05ac19b833905260234158824d055e011c1ba832d0b161b24367839b045201e46328c4b0d5e1fcc2948c5d18c226245f8884503ea24bc6278c4d096221243c48162845333843f9822880f3041436786c9066e05ac36f80b705260e7404682b1049a0abc023839b06720aec64386af0fe614a463f8c83108a131403c893b18f10aee08286cf0d920cdc0b586df016e0a4c1ce808d05620934157804707360ca438e818505761acc64d81ef02190aee08286cf0d920cdc0b586df016e0a4c1ce808d05620934157804707360ce436687f30b450ac636486cf0576331402382a118a2327432e8659193e32a4294898902e631ec1cd818503de323a05bc1050dbe05ac19b86cb05620aec17580050d5e0cec34780b7055d0bae37183390dbe0cb437087210dca40dc15d801f000a0cec05c82af10fa3bcc6498cba8577329c1508cc8856304140b58337049a0abc158804682d70cdc0b541939b5240e20b5c16b0a86064c0b586af020a0cb415d82a119d2006436582f105d613d434642f18dc21c7436f84c318a2314c63286410cb22da45ee839d0dde166c7fb42eb80321b2c62b84bd19a6235c34642bb80321b8437186e5055e332462a801d098612f415d91971df905ae0c9833905d60a4c0b5859e85d7270481b416b82d640dc36486cd0b4620546674293865a1b8436f86e5003e0e249a18ca68327041436791fa820b0a6c66240538b9e014a00cc293003104062e7832080ab1f1c3ee886f1f5e3f3409184071fca3f2418280f30bba0c5200cc0552132006202ac10116a2064c02a8003161a) (ReplayFast.packedGroup 6 0x967fb88630fc6215c3e288590f7646440428b57258210240c08fd0802300448898039004a01e45a0800315f60cf451780ff178e00bc04291030f8e3f32017c039004a01e45a08a2f178e055c01e801900062bec19e801101623a44017848917a502c601c802500f22d049908bce80f338fc008403d802245ec0088397002238fc01c85ef004a2f1c5e78b410ba600f451781bf02ae2dd41ee81251c39009603c80250022000c1308b248127075c97282f280f3005c0088393004a1a540018a72804b009401ed11300210096058869500f200f42fc8011017a0cf401286212642024a05ec039022100f60818039022202f4081807900220cf401e872f021a1d4c7e88093825a3714049403d807a004205ec103007200440b18261017a051c60a4163807200945b0414780221cbc03c810d2461044605e801082071a5405840ef867a4b22058c0b101de10140088acf028e03fc862809f200a2a0207fd17b002103be00880ef01fe3a6c56240ff81de00e4540833d00221cbc3a9807881df005c008872f1f0501e605889f1002201e476c925d03f203bc12a8a370636151c7ae40ef8206004203cc0790072295c50a862323820092058ce67002101e600b80110d2a0e4c4f84025867a01e40588a4301de1f1c3ee886f25823ebc20384091fca420c17e85d5004a4c5c0888d5281df1eec3e891631fa203bc126813101fe101c18d82df13e20fa41779095058a07e207fc20b040a0cf43ef87db0fc21f247bb883325823ebc7e4908326760c1414840ef9fa204c48b18043049a226c37a833d013e350c72c84090bae08d43ef87c92582003c2ac923f0c76187c52b914514b102c60088fe30fb63ddc7e48697078e053a03cc9af094629540cd923102661ee43dd86911eee1f747e48fe5080e102418281e30a2e016e0798308807b098461a4039a00a00460b98163002203bc6cc8bd116c600f41149089016230ec33f801900062c9402d803900f230d2058c16301de00446cc803d16c62e741a087b7056a44841e0403d802e05cc0778163002236645e88b63136a33f461a803d18761a7c3148f09040208240938a56807b005c01e82cf1b3203bc67e8c350162016e0b18173002236640778bd116c6447c612805b050200fc60a8fd71b4e295a01fc33d223e20c479d90591e123de469481310416145c124403d81de058c0b98011007e00f407f819917a226c45b18b9d00b624dc61d81d385020c6469441999c4200fa07fc03d007e03bc0b9801101fe000c93a8aee81ff0fa459281d3173900f601f80ef01fe00f4710819881ff03bc0b98e2117a100fe0778d9915a100f60b186e9007a49f47a9874f049a278201ec01101de00f47108b62807b05cc008803f01fe058c33f8019067e03bc71089b1007903fe0778ad31c4230ea01fc33f01de058c00886510f6e0ad41e092810fae1f4412688750fba1d7c80a897f080e10245b1851703c60c4401f40ef802201040b1401182c6119443187e310ae3ddc42f883b10b21f4400283750dd205cc0ed80ef01fe2a844648a9321e6101c428901503c60bfc079851703ca091c3d5878d002208dc0d483c281ff058c23280ef1b321a5411440ef802e03fc0ed816308ca218467e8d9901de07cc34a8c35045e00640018819164a30948c88f3b0e0e295c096816d02e6058c34a8bd107ba249423288630fc62144204869704020ba41d4923302ca2c62117c17302c61a545e883dd124a119443187e30a86020410880ab07ea0fdc2fb885083e7005c0b98aa119fa0f744928163000a1ba442887ed0d2e08040a38bd9024e05940c740ff802e076c0b180050dd205cc0f980ff07ba179c34a8acf154211243f690c51fae051a07fc1f303b605cc07f816303e614fc0ed80050dd205cc11788c915262b4c879831d14e60c3c15c8146845f1a540f9c45502c611940f9822990b21eec0b98bd100062e745928217a1020cfc05f41f387ba249414680170f820f742f38c3502c6447c61241db83b638840f6c3e900060cc20edc01703b60b9c71081ed0c66000c0b1846510b220343dd8839000a2bbc13282e5171507b63198b9c83b707b400181da83cb0f041e286c3068e0d140d48793209220a40f280c30d3a019c33641ed82c6119442c81eb8f7642043d4824d025a00520edc163000a05cc3f88afa8333000c59240b1800602c20cbc01721e105f616c8f6e82c7058c6cc8c3c82e7005c8924163802e44940b98b9f17aa1a5456a864d02c505ce6cc8c3d0c66493a0b5c3dd06a22fc41e68a39263905a629c857482c7000c593410d8f721eec7bb87dd1fca3b84204410384c2295a06dc457003102fe43187e310b21f4430040bd84c22d8a05bc0f3039102c605f8a72813b000c058409384c23092044c00315fd01e618d860a80b73e143aa903a809b000c575403f9f0a16543e38697050900f601e8039931a101c32c8038807b1ba4385831b007a0bec01f85951a861cc428b804781e6078c0e4403f84f61964238824d1e8d00f6385885525021f4c12687c923e611c201cc7df0f923e1200bc09d1382331401e8017053e00e200bc017007a134c03c4039996233a436586c90dbe337433b8046802f00fc662803d00b600e4390804d076a0ea41778197002e333c735934a80b70a9401e404d8032270401c86e10dbe1b8c026805b15be)))) (q (q (q (ReplayFast.packedGroup 6 0x4c4a050cc431866420c43a87e3061e2cc4204820b04020f74050801103e730cc2ad8c43210621bc40e85d3246e3da40d28fdb188630cc8418873106621bc40685d3183e418440c81350af610e42fe40a1986602841fb8c43210621d43f181b5048a098c096906081430d44050931d0e7e00420d6cc4317be2cc40d289db03ca2ea41ee81b5036206b40e9801103f6101c18d81f315be02bc133802108fa0b044b787cc83f71f743ed881d1eee3df20f9c2df24562dac147839d1f3621bc3dd881d203e0d820f2cbdf038a193483782df15bd071e2b28865104a449c0968b31038e1ee43d48ba907ba06d483f8343110d071e4128b311086071c61992570bc62ea40d29312838f3ddc43286f301c6071c26041db983e05cc5ef82090812000c3ee80a51661074e2fc85c90ba641c47958c32839b014c60f41cb8ad60e1c6d281a50b921b020e2cff1262506fe5d487bb0f52420409681a5148a2b7c3e8833f035f0b641e0419980062cc20a1c201041239940a1808c82ef01c4396817717921a540868a9e82ef0984038cbcd1b322f242fd800315f21a548448a9f10b21eec3e8805d0c662dca02ed0810f5209340384017802e01720b7c017094d05a600b823e82c7005c2304149802e0cca0a3c01717dd049600b8d2e823f005c6774111802e0c4a086c0171f05040e00b8cfc81ff005c08f40e3802e179a047c0170a25020e00b908c8063005c3914029802e1b72004ce770011006e37d837e801311b40048daf035d00264cc8df90bde00c4014846d238a006c004834d020a490c1fd8082806300c424d408386763be2018c0950a75006e00d803108da151408783dd0012161c4b186d70ad2020c591816901560d0c60588a51629020e23685870db615141ee91c5010202b4919853903b206b44ee822d05920eca018c46d021e14ec0a5846d0a8a043c1ee8009006205a405582cb068622941b7401b87ba11b40d78541134204fc00d81c5068500262a1846d1bf213f427584ed051e431c82a80031bf211b408783eb224613f4275854502d60a3c453800908ca21643dd8857010609d43b1842704ca4004953861b15ae067c5eb4083914e00242369123000637e427e8fb50022138c2328859103a1eec00283b10106400486f408394e21a5458e400988da043c6fc91c502d2020c0d78541122e160c29d842f03960024145861101c607ec0fe935a810737e4236810f238a46ac0b490050a8613f40408211168e0a3c1ce90c709b617bc61480830dae09cc09f85868107020c2c3813f00360a2c75c868904960a9404740838da61f6414580831d720a94344824a81c701a42368df9218e135a004c46d0a8a37e423680090dae3e5408e8aad01c20a2c16393830399002600481770ad2161a06fc0170dae0aca05ecbf11665022623a8059808200f60b9803d000601645a18aff0dde0cf40448bc9219604b46e2408982e601645a186ef003202245eb871110ae3f0442c881d007a02f4008834f1a562de205ec5cb0ab63dac80484e3269a2f72058c01705cd016602c8173000600f404480b1067a3fdc7848d5d20b2215c4318181017903567fb885710c602f67bb87c5009902c608b911f1e122c747eb87028113005c0b9870b007a04a467e833b02dd0166001805900322a1404480b116ba3dd442c8857103a3f042b68011253a17647b4857d16d102c60b9803d00060164542808901623fdc430883316ca24847eb80df142e097c00840b1802e000c5428cfd01132bac0cf8b3880b3005c01e80971fee215c7bb805916ba420c1738b6480b300f40b98059083e005c04b8d2905ce28ea02cc01900b219fc0018ff701c6215c4318af31eee0af202cc03d012e1ba41f4817300061c3c42c885710c63ddc3f187ed04020224203831b01623f941fe85c90bb21a5c02c801081632c740608b9481131c3c42b8f77083e00440588089163902c69bd86550e9d02262ec8fe4807b05cc00c802f000605fc01e808512b62d0c57f833d1fee357442c8857026204d43dd880d0f8a3e146948f7b20b208d42e481e90d2e02240b085d908a6003a044c91b002100f60bf803d11fa2bac7b98f091a523dec42c885710c617240f185170fa23ddc3f1840701e60bfc18a90830b9e2c740088f2b1c4e4c34579403d802e05fc01e83dd1fee216442b886110c6203440e8f770f8a20cc0268b5719fa15b45b2801100f326dc10080d4809b35748a48043067a1bbc99c87e31e123de46949059057a101c7d7851705fe078c330827f01e608cc17b9194807b00f40bf803f9fee216442b88630f761f443e287e311ce44ec021835f007e1d5c59c403f8812101c07986ef08363e1499c81e105fa05245c7803f1ef234a428b8314807b0b3c1f4803d1fee216442b88630f761f447bb87c50fc6239c203824d06360bbc15a88551672250c15e81d31f0900f61678ff710b2215c4318f770f8a1f8c01e8b5713260cf496082bd080e3f247848fe51f5e07a41408699016d00f620f803983ce0042017c173004a069c0b98025009a05cc0128ff710ae3ddc0178f091fca080410485c90006185408b402f82e60224012cff710ae1f1442c87bb004a0b3c017919116ae1dac042402f9fee218c3f188570f8a3ddc50b88a114623f947c2840705fa0c62012cff710b21eec43187e3004a285c4fa91831461) (ReplayFast.packedGroup 6 0x58407284e70bfe1ffc85c407f810e47e2022c02d1fee215c3e28f7710c6001c5b2804d264e2f5a015c007026600b4147802b0a8601140c884b108ca216440e880d000a00b40cc83a9010e05346968f13169a3c3407884510a0e09f42ac857a80f702ac42c402b800e04cc096802d005601160388a5c805705cc147802b08ca215c7bb802d008a01ec03f817115ad01162328859103a00b41ee856d002201149258c2b017a2ccc0ea9233035901fe1d4802b0032119443080071be2353403d8f0100fe2064244842680ff00b45e4819f172901ee6f883a9017a05b411181a300fe037c47a889d051226ac834812a80f33cec00340459fee21844198859103a203403c4007805a001c4b9800302e62bfc02280890a9a260a022c7330a8e01ea003c0450e6a0cdc993800301b2001c1d190cf01110116001802d008a103c3b48af3000609d47fb88611066216440e880d0ada0d5c0084045800609d401681a715fe2394042804503422be430b80b8834f1ba40018275005a447c3888d2924163a0c7bd885910c617242eb85d50022082c3e887e3116249dc20382ff034223f458e81c91c4e0b5497141a18e1611dc0274193805a02147638a4682cb02bc08683e90419053627184ef002228ec07240b5802228ec2da8fd9016903de46280108173188c4ef8088808303cc07b402d805a01042328859000a02e40a6824d09ca04b488d8451064e12ba0a0c4ab1f324d3209dc3e905ea005404182c3027605046b5414d881600b203dc46510c61f8c20391a110a1008e03d836b004649ec82340b9805a02bc1f4804104ba02e4001846510c61f8c42c8631064e0cb446f92f103da05341c8801107f211cc0f38201081202120a6c32d00420dcc086844d137502e6020802d07c20cac84983a300061cd483e800707e60fc40d382a9044e02e48b9402d82e600b208bc5c10021029e3048010805b053434a804108ca218c3f1802d0a8601c4551881b10a101c600280a6805b053434a804108ca21844198005005a1c2c0388265116e0cbc5458a8f0c56004412f81a1036e3f5c548407180060534020800500e2045c053d20b10d20042038c0190c62053434a804108ca2184419885f0fee001439c880d0f7600b419f908104ae02fc45d8aa3051e2a9c30d80a7010a01c422b91910a5a18140c984ce814f22ec19f8165014e27a2038c70b010a489c0de801104ee01c20b2cfd70c5605dc7d28010814f35548c2862b014d0536020846510ae3ddc39980e30a8e1ba40ac86150b9245ac39240ab8f76085a016c1030082119443187e3000a1a54016856d002202ac55188cf13e61024203913d07fa080c10385db01ef0bfc0e440ab8ada00441128040805b00b405583dd01c61c2c020822b000a0d3c053ce09002100b61ee81451fae40cc0948041069e0d442f781ff12c605341fa82a9237a228c0dd802d0c5e26146de84eb014e10a2055c04108ca216440e880d1d1a0f742b68011244e00642a18081042202ac1fb81ad068600cc18081650dae086c07b41ad834a06c41e58673086906ae28580bd817a01642a1819115ea352c47440bd835602f20ccc223093102f62328859101a3f5c10f84a3017a06642d781af002212740d68018835f05b422485c90b4d06b691381ac817b087410d80bd03330c3c10f827504ca119442c87d10f76087410081ad0d2a01740cc40bd9d1a02f20d6c21f0356080410e8120835711944308833040200143f785c902da1c1c4db8ec3002106667418aa282433a0c5eb40a1824202840d641218242023462180a117be22cc0ed4143a12241ea090c0a1264e2f7a050c1990286028408181208143050c1ee80a1002230cc6dc86f30e5221d43f18409080e080407980e3188607cc7f1808c828702845d4833f028630cc6dc86f31c7a1ca418d886f0f761f4484083c1049a0ad41688d4f15bd050e05081a918862ea419f801103f6050c56f828f073a3e6c43787bb0fa206bc84041a98a8e06ac07140c38b3a3f32050c0a10ad6000c59881730ada0e1c5d481a503c9028661980a1018615b45d440c38de605cc5ef800316620ef419f80c30e5221bc43a87d10fc60f0c2048201037d030e0018b31067e172406187d10786069427785c48187177c2ee817317be17e437980031662275c3ee886f0812101c39380f305fe0c540619049035224ac09981c7183d06a62ef800316620cfc37985ab0352377c2af897106c60ad43dc86190e950286619817317be000c5988c430142420c2e98b6b10de0cf404f87bb0fa208047e8812d220a2ea40df83c283971cd408641ad80ee2f7a0a1c09702422ea4621864d1662050c20481cd0fba1f6c00887d11eee072a090cc4303a615b4008812108121f743ed881d1eee1cac39486970d7e452c9ab85b2824307ec1a883dd0e0e310c20289db04020824532830f02ca2f640d6814903aa0d0c09041fb98862dac1148ba903a607ec04f820914c908a60018c43166208a42e7836d221648ac4378875049a0b7c3e889bf15bd08a6598858b080a00446b0856b0b9206b42e141fb96d63f5c60f817f0b16310c1de81d31fca027c437887104021eec40e87c900062cc49608fd1132e04b47f39105002102866218c33210621d43f180a11fc62992050cc431866420c43a87e310de1f441878b31081208040508ba9037e)) (q (ReplayFast.packedGroup 6 0x394090409d8006009202fc01909ea4d3200cc0190012013c0b640198a86006202ac5d301d10066396871504c2017c1ba85470a5a1144001911309aa02740bd815d0032294406c8a3114ba0cf42e987312456442c13d91008033006413a8b1d2106049c0ab899b10e1006637c833d003205dc615820901d500660938157067a05fc5eb89bd258201544cd87cb0f761f7c21887f7020e10240c3801882bb05746208b2f14c605fe2e9833d02ae3c9a0bdc01d02ba05ec13a8a5f02ae4a5c9aa850c82f7174c9aa908310de21cc3dd88330c062c0419e932122ca27da02fd0051c7e017a04ec3b70475017e2a3805f222605ec396871504c202745a18b5d08b2285a04ec09d00bd05ee1308b65013b150c00e405f8a8e40145b3872d0e2a05742e9852d2226286404e8b4500be20b441b8f770fc63b144d391f682e300ac2c2416f942e007450c416d812a0074002416b823a04820b4c4b10a5d0596258845a8033132400c4159899600620a6c4cd003104ee24180188257121400c407380e60062093c489003100462e1801082431714008411f8b8e004208ec4ef0021043e2788010820b13cc00840f58bd60042078c5ed002103960da801081bf15c400840d58ae6004205ac56b0021020e1f38370804304ec0104071883209c202cc3dd0169003e031800e809b3e54093402581aa01640418d99000a1a5401280b1064e0fa4057816504ea4bc40088053009a0b6c04b808d08b201c206ac1cb07c6009434a851d000901563ee80550811030639985471bb902fe22e8018817b1a5401f40b9867e0cf401c40b586b2358a056c1b30021028634a8005800a0282055c005255d0236002808c8147001414b4099800a0c3204ac0050739022600286bc810f00148df4083800a242a03fc005182101ee0028b9880f300146174071800a2c82036c00516f901760028bda80b30014581404d800a2c5a025c005158501160028ada80830014554403f800a237201ec005153100e60028b3a805f00145c8402d800a2a22013c005159900960028a78803b19f400c4007a4ee0042002c0250112007436986d10e0e001c0fb8004803b0074003c0071b9a054c2a38158803b001c00e85630aca0016012840f005a022400285ef14763d8a00ec007081e009404481ed000e0094044801d08f6000c2078169264614ec2078025011200140168099004e025446981911b821abc169401d800e062c017801d007e13f200ec02f003a00e401e8501007f138c00380250b0615940088553081e00b4044846510b2207451d85b2807b001c0e885888073001c08780250b06022401c80ad0fb20a2c04182ad05560ea40254039800e00942c1810f0da61b6c0b785650ad2103c0448005003200b428085190a9617bc51d816b18023c6c48c806c805f001c8e280250032151c493934f00963e643c2402b8aca004200ec24d000e043c0158549003a1b5c2b28011081e0094003818b005a0224232885710b21eec08e816b005e42049268b94805f103c012808908ca215c7bb8003005a255458e401d8006103c017801d004a0064003818b005a043c126808908ca215c7e088590f76449c3588587113a0904096802906ce1c1458e8b2f253a46ac008402f800e043c0348268805709340158011081e00b400380250112119442c87bb000600bc13a8367025a347c6f391b0805f00940388088805746ac00340258012001e0038e210049001e0158039005a001c51888a1008200b4015802e800f001c8c8803d00720094003802d010a0fa401f8b8f008a11948cc8058808b216443180c10fc6410201fc11f004900f601c802b000e46440c984a280732304012402b804a38840158025000e00b41f4803908ca21643dd87d1007a01e409680af1cca01740f381d90402087405e8011036a04846668b94807b02c40124039804a01648cc817f00564c9c01c824d00b2021c003802d1e763fdc1af885710c63ddc3e2803d009a2f5c02c8025000e00b4841804d17920cb40358f0f1a9d00f61268025005a2d0c05f8497167100e60128007005a45247fb892110b2356459c80a3007100ae0128e21005600b44c9803d007e2f04020c0050dd20094167885108921fb43a7851703c6010201fc02507c21aa4251803f017a48f201fc02d0d0d00ae012802b076a0c0a015c02523320094710802d178205fc251802b005a009471081ab0d0d00ae01680251c42001c06a8b56804b103c012802d00562f0401f80590a86260a01fc025007e01c4251403f88ca0094016802b1782001c03d8103066900ae015924300b100ae0168025157e065c5c78007000a0e8c93e82df066e3b7a012c03f000e00b40158045004900ae03b802a807f00ac582803f008b112c015403f805a0114003803f0266119443187e310b21eec4fa8a2702f646048404045820600aa01fc46510b21eec6858006805701e40158059000e00b401f9243004900fe016802b1fee215c3e28059000e04cc0968087008a01fc05580bd033a054405a9105007e106c5a140b5805601647fb88611066216440e880d096200440b089b717063aec07a83fe815700ac096805900fe001c0998045005a1ba405a83dd015608041098fb10b9228ec66086db16dd02d6003802d007e267a055c02d0e163fdc430883310b22074406812d077a44140088105016a) (ReplayFast.packedGroup 6 0xec002408982e649aa043ce890009021676a8004810705cc14340819ff6001203fcfc5000901f6397800480f71bfc00240798dfa001203bc17302ed01d60b9808480db05cc4af406b82e6256a034c17307f501760b9840080b305cc518405782e62bfa029c173146501360b98b44809705cc53d404582e62b8a021c173168501060b98a6c807f05cc552403d82e627a201cc17316f500d684c800480630ee4002402f800a1a54396810d01ee2ae2016c72d000900ae4368004805326a40024027a2260012012c3ab0009008e8bd80048043401400240178b92173c008401581b64632003c261000b366404e8023000a001c00b801500421a8403e4015802e002400f8007004637c40a08005002a0162011c005002e002400a801f015e138497880590041001600b8023004a007c05880a1004e00b418d86f30012005400280c11e6202540b686970c3644bc3934025800a02c400386950079008e00b802310220094014800480470094002802300531a540204023804a001c011806c802b009400b801f013a00a400a802b03d621bc018802f02ed00c604e80290c9a0052011c1eb10de009400b801f00461934017d08300b900ae28f8028802b001c00a828f002e007c03d80950012049a00ac007004a005c00f802907d202741fd80390056051401780ab2456093400a402f805235e400b402b802e009400f833b0146100a014c0050d2a0094003809d000a005c00f8041007a009c014804502520234004802d0de6019c095813b00561ca439385c90bb2177c17f80a7034a41bc67b892b04a2095c079804c805b38f40e285c90bb20694053402b90de21d43dd87d10fc642043d48855262610241288043025e0bec0ef826a8053019c00b857703861e8c84180bb08b20814079886f0f761f4484087a92626010c0898009027204ac3be8ff48043007c015811d0bea047401040259166005a010c02b022d005e0018025005a072c01480170c9a021200bc0290006009401681cb005e005c326805c802f005c6cc8021005b00bc01483bd002e366400286950096011406d8031269a025430d86f1006a00fc0638751004e154c07b811f0b920694016870702221b6472a8146805b00b40a18e9c807f0cfc04e403582c20b34405403189c6390408e402f80520ef400b8d99000a1a54058804b1be22f8c08e8557000a036c1de8d3b012a186c3788751067e0ae401240298052038c1f48d99000a1a5401740299b32001434a8029005f00c401e4029802e3664319802f04ca0086029810d015e0fa408e84ff02c6140435582e900ad005e00b8d99000a1a5401080270de600c401e80291bc6025430d86950096009c2aa82b901160092014c0211b32001434a8031007a012c00b8027008a174c054802d02e6010406581c31c8a0cfc104812d004a0e8404640218c660084017854301624a6413284630239008e32681768043150c00b9199004201fc03c929900a60472010d1990396008425180850386420c3d1820110de0c6c1f487d1015e024a010d1991b320fa401180251c4a023446f8543015e0c9c108802125e20fe44dd402387d2072c2a1810d015e08c410892992246008c271811d08a248640ec40179b32001401483e901c6005c319806b012a1bc430d854300060cb46a580250d6e02e434b8fbd10de213401a855703d600ba01ac11d01ee18f40754029802e3664002806b012a1bc430d858b0d2a00c4025803d005a0d040019243004a0104014804502022bb407b4017a4861c1c6cc8005089e1a542a1806b012a186c0348031007e012c01e80410de2005c012833f010222740148045020202d408e811f015a0522014c031007a1cec0a980990875005e6cc80050d2a00fc2a18707089e0d2403a80b5006a00a400b862f010501d66cc80050d2a01ac04a830f0572023402285cf04121e1a034c00307d236642a1844f11be0cb418b825d113a1adc0928685253101660438b3d1e9d013e2e485cf01ed013609782ec802303940084035823a13f2019c33d0dea350a00fc0970daa00248bd803302da007c2b1803500d2449c44a8d3a806745ec36a80331fae001c459833b1b7d00ce8028033009e1054019cffd1b8a0014003813f029603f46f880bd13a100c66cc80078142040c0cb8633007e0f74003804d0a5a00cc1ba8351006246f40b381bb00b20f4c3bb81a5246e0222019c04d0a5a18cc01f803307ba46f40b388a303760dbc1a1404d8c6600fc0478045000e173c02083dd00ea00b47f2887310663e341008209011a2f641d2818f009a1aac351803102ce070203ac633008a001c14780950de204da019c103006318cc6cc8005006218cc6cc8005013a001c01980750b9e01dc01686f5067a48ac31d810080ef001c14780951f3621bc439880d103a20cc1ab40759b320282019c6330d2a012a018c6950089001e07280070136031406780d101a63a3407480770be5001e08183dd006200cc003810f01d2047c295807480670f7416483d307a21b649c1400781be0f741a180c903ae075467688ed112a00cc1e9800701aa046c1d2887703fa047c04680fb0d1603fc1c286e68193032407481f1211d032607883dd01c2042408580c907ba03d40ca853481eb06541e840e181c225ec0f78399002103c610a822081bf037c082811e81d703c407a85f281d3))) (q (q (ReplayFast.packedGroup 6 0x164c09a813101e6177417640138012005c00780130037004403a40138026003a00bc0090042001c012800f16ae009c50b8013800202944378fbc80230004037400f8352001c011800f004e036413a8011163a1a5453884d9039d0046004802701b209d4010805515d62b9c4ba86950d2e022c534400f801e0104003869500ad003e0588275001e022c34b81790021003e29681ce80173f443dd87dd0f721f147bb92c10d223f947e481550a2e0c14203805b08110026004802d086100260108009005a007c03f8079001602fc04e86ba801701a4016807f0da6160c02f8f368003003c00180210002001c005802515d5002e00080210d2e001c016802700261a6434d86510d661ad4005831b0652027404d809102b6101c04b808300e21f740ee87bb002e196432b816f1be60614724401780c239340768219048640bc3ac803706ce06e41418df68027000434b80130042000c0078045005a001c04586b50086012c02e809b003a095473c86651d2d004e00786510d2e00b400586b28003008c0008003001e0dd43288697005a00ec35986b51b3e026c0ad8eb9012e07d402882750b9e05aa007c697010d0006007833d0de2004c3e3886f06fa008c03b80010b1a1ca2000c00f0002004c43786f1067a008c03b861b26de1ee47e88361025a190c7f285d90ea205c403a40138002003c378833d0c3621343dd8fd1025a005c00f80770ab605c2007c01300ca003c000861b067a1a6434d86f1008e4b040a8809f00ce17243ee884d0aa61634017807b0b45004e0078001067a1a6434d80131f5e159c019401981b6186c28840138002186c19e801306ea1bc41bd87c70f96213441d85530cda120400c80770b1e156c2aa80751c3e00ac0b84019810a1724398401780ea155400840138002003c30d833d0de2194434b801300ea02043698583003235c40144013804601dc2aa884d0f8e006c04580270079003e34a800186ea194434b800f000e00b435a86b3004e0ca404e809b00b2000432c8665010e002c048815b010600c406b8e108017146c46b8e0109510006003800f0d2e009c02c802d0d6a026c04e83290de200041ba83231d6a04b4041803110b90006003800f0d2e00040138059005a1ad404d809d00da002c34c869b0ca6004c129824f010e00ec00b8077003e01d4099842101ed005e19e86f10ca2162c00d80890f8e024475c884d00e6177c2ae855f05d9004e19e83610f721f1400d8011804601da007c00700020cf434c869b0de200fc05080650cc209fc32c866500d64b040248fbf0fea20f48b18fd104a6028c885800f03020042007c58d03d204640af800f0f0215643bd81388023101c3f0910b03d217248b182530232154c7e892310306005c008856105da09e400982e301f2200c3f5845f02d20562051c001014201247df91ca80931bc434d869900020194330827f00d64b043328659067a1f7c4388409080e3f940f1831f057e0b747cf87e905be0b841b087bf0f721fdc3a5858d02320a4483c883f1fc60a64184814d0aae15840b2804905d9028619e8faf00d71f1c3e487bb0fbe460a01fc33d0d2e00fc7d787c90fbe101c0168b7e807f0cf434c869b0de2198403587d30fa23efc3e487dd258210247d3803e80d71bc434d869900020194330806b004e02840be81f881431bc434d869900020194330806b067a1a5c0be80a1005a2dfc06140a180462e52035c33d06c203bc94b922b1f6e1ee40f1831f10861d2c08c858d0522082418485ad0aae41ec5c7801f172900fe19e87d30fae1f447df883d10ea1f747e881151fca10241a9840680031a5c0008007011600fa005c00700d5000619e869b0de202840318001001602cc99c92970f9209643ef879d064a101a050c6970146028403d833d0d321a6c37880471f5e4b043308151013e172403387dd109a154c2d140678812019c20340a3867a1a6434d86f10d2e028a04fc09f00ce442a051c007004e022c4fa88d1008e3f32050c00701162b22017c33d00ee1a6434d86f10d2e1a54017865906f6011c04588c6805f01dc37886950c360cf434b802f080e1f743dd884d06c6154c050812d0266022c2c28ab8805f1a6403b86f10d2a1a6c0198065008e4b04033809f03d20cf420487dd0f760d8c30d884d01de0b5c1ba86970142053c017406783c202da023c7550f9221d43ef87290812011c20340338c360cf4378803306f61cc40f187cb0f9220ec3ef866d080e019c05b40a1800e00b403b80270006022c06c8a5113de095435a831b1f6d0146328854d2692008404086d1005a1a5c21f868f1eda01440ad402b831a00aa04ec2a70055026e14d802a80bb0a84015403183de0172012c02b004a1a54016809300622ec454140318056009434a8093009600c44f2802d01361a5c26c86b2813700ac34a80250062024c4f2804b041200d454386f124a500be28b858d022a095c12a8251005e16b42b0820f0f62251c79b8e4308563b6a017c12d0b9204f40998171005d026614082ff0b29025630d833d0dea48ac7f287311e4e40ac04f825104aa095c437828103c203cc3dd8fd11f4e0bdc1924089895a033406e80e680fb00b49bb89ee80a301f4044809500a2220c309405182e60142002c2390009025e0b9830a812b05cc35640939cce0012046c7150009022e0ba80048077) (ReplayFast.packedGroup 3 0x14c02692310f721f14728808d00ed00060078017067a006c00980010032009c00e40018012006c00b8027001e004400d8013002e003c00a80010036004c00780170d2a009c002809313de00f44f991d3009e025200ac133067a005200ec009002301d40008011003d004e004801b002e009c0078013003a000400fcb5b04aa024c4f6401d803a155430d8001247e496200ec02d011a009c0008b5b04aa01f200dc009002e00b40038027001e023400e801f0336006a00fc01100ed007600486f9067a291c02c88a114a200048e98fc90b2a02642aa886f10e221d413f923f0f761f2440b87e30c3e198c7e881230812)) (q (ReplayFast.packedGroup 2 0x36012800f000a000400b922b1f6e2d6c077929703c6145c17f80f300c6003410c4017801e09540028027002e024c000800f11aa27dc54b8133031237ac0054017805a023a004c009149100560048b5880270024560401180123072005d17d00150016016808f006a002401680750002003c01c80270042) (q (ReplayFast.packedGroup 1 0x40058005004e0022002c00b00020044002800f00420054037869701161a54009400b8042009c0078005000200344e78a6316d204cc0c484210015) (ReplayFast.packedGroup 0 0x18007006a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29168 : (runProg 6 (evenMask 217) (s29168,get4 s29168 0) p29168).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4217 := (m.poolC true [21, 42] [2] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4493 := (m.poolC true [35, 50] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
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
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h31 h44 h46 h54 h63 h64 h78 h84 h102 h108 h116 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u110 := (R u126 (R u102 (R u78 Z2394 78) 102) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s29168 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3689,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z758,Z4787,Z758,Z758⟩,⟨(R Z1604 u127 127),Z5688,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z7258 u31 31),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u84 Z183 84),Z3988,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z935,Z5214,Z935,Z935⟩,⟨Z1765,(R (R Z6218 u44 44) u108 108),Z1765,Z1765⟩,⟨Z2680,Z7509,Z2680,Z2680⟩⟩,⟨⟨(R u71 Z364 71),Z4292,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1141 7),Z5347,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),(R Z6762 u116 116),(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,⟨(R u121 Z3048 121),(R (R (R Z7750 u28 28) u44 44) u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z547,Z4494,Z547,Z547⟩,⟨Z1372,Z5523,Z1372,Z1372⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z6962 u31 31),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3739,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u78 Z798 78),Z4817,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1644,Z5781,Z1644,Z1644⟩,⟨(R u121 Z2535 121),Z7301,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),Z4025,(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨(R u84 Z1007 84),Z5239,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1799,Z6378,Z1799,Z1799⟩,⟨(R u120 (R u117 Z2854 117) 120),Z7556,(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩⟩,⟨⟨(R u65 Z422 65),Z4348,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1203 u20 20),Z5388,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u71 Z2016 71),(R (R Z6825 u44 44) u108 108),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3206 126),(R Z7771 u31 31),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z597 u108 108),Z4590,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1423,Z5566,Z1423,Z1423⟩,⟨(R Z2237 u108 108),(R Z7003 u31 31),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3799,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z847 65),Z4847,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1689 65),Z5838,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2576,Z7387,Z2576,Z2576⟩⟩,⟨⟨(R u7 Z315 7),Z4208,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1054,Z5272,Z1054,Z1054⟩,⟨Z1831,(R Z6546 u28 28),Z1831,Z1831⟩,⟨(R u57 Z2941 57),Z7631,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u78 Z477 78),Z4396,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R u57 Z1248 57),Z5435,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u102 Z2067 102),(R Z6867 u116 116),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨Z3321,(R (R Z7808 u44 44) u108 108),Z3321,Z3321⟩⟩,⟨⟨(R u78 Z680 78),Z4652,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),Z5611,(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7062,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3569⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3863,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z894 84),Z4887,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u102 Z1739 102),Z6018,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2626,(R (R Z7470 u44 44) u108 108),Z2626,Z2626⟩⟩,⟨⟨(R u71 Z333 71),Z4259,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u54 Z1092 54),Z5305,(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R (R Z1870 u108 108) u116 116),Z6650,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7694 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z517,Z4451,Z517,Z517⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5481,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2100 57),Z6917,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3357,(R (R (R Z7844 u44 44) u108 108) u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z710 7),Z4704,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 Z1541 126),Z5645,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2423,(R (R (R Z7168 u44 44) u108 108) u116 116),Z2423,Z2423⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3696,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z777,Z4792,Z777,Z777⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),Z5753,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨Z2489,Z7265,Z2489,Z2489⟩⟩,⟨⟨Z189,Z3996,Z189,Z189⟩,⟨(R u84 Z944 84),Z5220,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1773,Z6246,Z1773,Z1773⟩,⟨(R u117 Z2761 117),Z7519,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z368 71),Z4307,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1161 71),Z5356,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1984 7),(R Z6783 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z3069 u127 127),(R (R (R Z7755 u28 28) u44 44) u108 108),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z573,Z4554,Z573,Z573⟩,⟨Z1379,Z5530,Z1379,Z1379⟩,⟨(R (R Z2188 u108 108) u110 110),Z6975,(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3756,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z803,Z4821,Z803,Z803⟩,⟨Z1651,Z5794,Z1651,Z1651⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7323 u31 31),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u102 Z289 102),Z4042,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u84 Z1017 84),Z5245,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1814,Z6398,Z1814,Z1814⟩,⟨(R u117 Z2864 117),(R Z7590 u28 28),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u65 Z431 65),Z4363,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u120 (R u84 Z1215 84) 120),Z5397,(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R u71 Z2022 71),(R Z6842 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R Z7780 u31 31) u116 116),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z621 u14 14),Z4603,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u84 Z1428 84),Z5575,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2241,(R (R Z7018 u44 44) u108 108),Z2241,Z2241⟩,Z3517⟩⟩,⟨⟨⟨Z61,Z3830,Z61,Z61⟩,⟨(R u65 Z856 65),Z4863,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1698 65),Z5954,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2607 u116 116) u118 118),Z7416,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨(R u71 Z320 71),Z4221,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u117 Z1064 117),Z5279,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1840 u44 44),(R (R Z6562 u28 28) u116 116),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u121 Z2949 121),(R (R Z7643 u28 28) u31 31),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u78 Z483 78),Z4403,(R u78 Z483 78),(R u78 Z483 78)⟩,⟨(R u121 Z1265 121),Z5445,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u102 Z2071 102),Z6871,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z3326,(R (R Z7819 u44 44) u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u78 Z686 78),Z4666,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1481,Z5619,Z1481,Z1481⟩,⟨Z2401,(R Z7080 u116 116),Z2401,Z2401⟩,Z3575⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3875,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z902 84),Z5193,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u102 Z1744 102),(R Z6062 u28 28),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2634,Z7476,Z2634,Z2634⟩⟩,⟨⟨(R u7 Z337 7),Z4274,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1107,Z5320,Z1107,Z1107⟩,⟨(R (R Z1895 u38 38) u53 53),(R (R (R Z6694 u44 44) u108 108) u116 116),(R (R Z1895 u38 38) u53 53),(R (R Z1895 u38 38) u53 53)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7716 u116 116),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z525,Z4464,Z525,Z525⟩,⟨Z1325,Z5494,Z1325,Z1325⟩,⟨(R u121 Z2119 121),Z6925,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3375⟩,⟨⟨(R u7 Z723 7),Z4771,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5666,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨Z2434,(R (R Z7198 u44 44) u108 108),Z2434,Z2434⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3713,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z782 u14 14),Z4799,(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1634,Z5759,Z1634,Z1634⟩,⟨(R (R Z2502 u108 108) u110 110),Z7277,(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4003,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z958,Z5226,Z958,Z958⟩,⟨Z1782,Z6298,Z1782,Z1782⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z7533 u31 31),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u1 Z389 1),Z4320,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1169 71),Z5375,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1992 7),(R (R Z6802 u44 44) u108 108),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R Z7759 u28 28) u44 44) u108 108),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z578,Z4563,Z578,Z578⟩,⟨Z1388,Z5549,Z1388,Z1388⟩,⟨Z2207,(R Z6980 u116 116),Z2207,Z2207⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3760,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z817 1),Z4832,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1656,Z5802,Z1656,Z1656⟩,⟨Z2560,(R (R (R Z7358 u28 28) u44 44) u108 108),Z2560,Z2560⟩⟩,⟨⟨(R u7 Z302 7),Z4192,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5251,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1818,(R (R Z6434 u44 44) u108 108),Z1818,Z1818⟩,⟨(R u120 Z2924 120),(R Z7599 u31 31),(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨Z450,Z4374,Z450,Z450⟩,⟨(R u120 Z1223 120),Z5406,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R (R Z2053 u38 38) u56 56),(R Z6849 u31 31),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u126 Z3303 126),(R Z7786 u31 31),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u78 Z631 78),Z4625,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u84 Z1434 84),Z5590,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2313,(R Z7025 u116 116),Z2313,Z2313⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3840,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z873,Z4870,Z873,Z873⟩,⟨Z1712,Z5974,Z1712,Z1712⟩,⟨Z2613,(R (R Z7444 u28 28) u31 31),Z2613,Z2613⟩⟩,⟨⟨(R u71 Z325 71),Z4229,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1077,Z5286,Z1077,Z1077⟩,⟨Z1845,(R (R Z6594 u31 31) u116 116),Z1845,Z1845⟩,⟨(R u121 Z2955 121),(R Z7654 u31 31),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z493,Z4432,Z493,Z493⟩,⟨(R u121 Z1274 121),Z5449,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u120 Z2076 120),(R (R (R Z6879 u44 44) u108 108) u116 116),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z3334,(R (R (R Z7828 u44 44) u108 108) u116 116),Z3334,Z3334⟩⟩,⟨⟨(R u78 Z695 78),Z4674,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R Z1497 u125 125),Z5626,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2406,(R Z7139 u31 31),Z2406,Z2406⟩,Z3591⟩⟩,⟨⟨⟨Z141,Z3883,Z141,Z141⟩,⟨(R u84 Z906 84),Z5199,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u102 Z1751 102),(R (R Z6086 u44 44) u108 108),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R Z2660 u116 116),(R (R (R Z7484 u44 44) u108 108) u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u7 Z341 7),Z4280,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1125 u118 118),Z5333,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u117 Z1911 117),(R (R Z6727 u44 44) u108 108),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R (R Z7734 u28 28) u31 31),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z535,Z4479,Z535,Z535⟩,⟨Z1339,Z5511,Z1339,Z1339⟩,⟨(R u121 Z2126 121),Z6940,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3385⟩,⟨⟨(R u71 Z740 71),Z4776,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1584,Z5673,Z1584,Z1584⟩,⟨(R Z2450 u127 127),(R Z7218 u31 31),(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3722,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z794,Z4808,Z794,Z794⟩,⟨Z1640,Z5769,Z1640,Z1640⟩,⟨Z2507,Z7282,Z2507,Z2507⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4016,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z999 84),Z5233,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1793,(R Z6342 u116 116),Z1793,Z1793⟩,⟨(R u63 Z2842 63),Z7552,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u1 Z402 1),Z4336,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u71 Z1175 71),Z5382,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2007 71),(R Z6816 u116 116),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z3120 u108 108),(R (R (R Z7765 u28 28) u44 44) u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z589,Z4571,Z589,Z589⟩,⟨Z1392,Z5557,Z1392,Z1392⟩,⟨(R Z2214 u44 44),(R (R Z6992 u28 28) u31 31),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3472⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3776,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u1 Z830 1),Z4841,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u1 Z1666 1),Z5821,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u54 Z2566 54),Z7383,(R u54 Z2566 54),(R u54 Z2566 54)⟩⟩,⟨⟨(R u7 Z306 7),Z4203,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1048 u53 53),Z5268,(R Z1048 u53 53),(R Z1048 u53 53)⟩,⟨Z1824,(R (R Z6518 u44 44) u108 108),Z1824,Z1824⟩,⟨(R u120 (R Z2928 u118 118) 120),Z7615,(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩⟩,⟨⟨(R Z462 u14 14),Z4387,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u120 (R u84 Z1227 84) 120),Z5425,(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R u102 Z2057 102),Z6857,(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨Z3317,(R (R (R Z7793 u31 31) u44 44) u108 108),Z3317,Z3317⟩⟩,⟨⟨Z641,Z4643,Z641,Z641⟩,⟨(R u84 Z1440 84),Z5596,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7043 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3859,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z887 u20 20),Z4878,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1732,Z6002,Z1732,Z1732⟩,⟨Z2620,(R Z7455 u31 31),Z2620,Z2620⟩⟩,⟨⟨(R u71 Z329 71),Z4236,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u54 Z1083 54),Z5293,(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R Z1866 u108 108),(R Z6622 u116 116),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u121 Z2962 121),(R Z7676 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z509,Z4443,Z509,Z509⟩,⟨(R u121 Z1280 121),Z5468,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2091 57),Z6885,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3351,(R Z7832 u116 116),Z3351,Z3351⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4687,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R u126 Z1533 126),Z5633,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u63 Z2413 63),Z7158,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3613⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3955,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z915,Z5206,Z915,Z915⟩,⟨(R u102 Z1755 102),Z6174,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R Z2664 u116 116),(R Z7499 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z360,Z4287,Z360,Z360⟩,⟨Z1129,Z5343,Z1129,Z1129⟩,⟨(R u102 Z1957 102),(R Z6746 u116 116),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u57 Z3033 57),(R (R Z7738 u28 28) u31 31),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z543,Z4489,Z543,Z543⟩,⟨Z1361,Z5515,Z1361,Z1361⟩,⟨Z2145,Z6953,Z2145,Z2145⟩,Z3397⟩,⟨⟨(R u71 Z748 71),Z4782,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1600,Z5680,Z1600,Z1600⟩,⟨Z2454,Z7232,Z2454,Z2454⟩,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3690,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z764,Z4789,Z764,Z764⟩,⟨(R Z1605 u127 127),Z5691,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z7259 u31 31),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩⟩,⟨⟨(R u84 Z184 84),Z3990,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R Z938 u20 20),Z5215,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1767,Z6222,Z1767,Z1767⟩,⟨(R (R Z2692 u20 20) u56 56),(R Z7510 u116 116),(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩⟩,⟨⟨(R u71 Z365 71),Z4295,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1145 7),Z5350,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R (R u102 Z1976 102) u110 110) u118 118),(R Z6770 u31 31),(R (R (R u102 Z1976 102) u110 110) u118 118),(R (R (R u102 Z1976 102) u110 110) u118 118)⟩,⟨(R u121 Z3058 121),(R Z7751 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z548,Z4496,Z548,Z548⟩,⟨Z1373,Z5524,Z1373,Z1373⟩,⟨(R (R Z2183 u108 108) u110 110),Z6964,(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,Z3425⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3741,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u78 Z799 78),Z4818,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1646,Z5789,Z1646,Z1646⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7308,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u102 Z286 102),Z4026,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u84 Z1008 84),Z5240,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1805,(R (R Z6386 u44 44) u108 108),Z1805,Z1805⟩,⟨(R u120 (R u117 Z2855 117) 120),(R (R (R Z7562 u44 44) u108 108) u116 116),(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩⟩,⟨⟨(R u65 Z424 65),Z4351,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1204 u20 20) u56 56),Z5390,(R (R Z1204 u20 20) u56 56),(R (R Z1204 u20 20) u56 56)⟩,⟨(R u71 Z2018 71),(R (R Z6835 u44 44) u108 108),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126),(R Z7776 u31 31),(R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126)⟩⟩,⟨⟨(R Z598 u108 108),Z4594,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u84 Z1425 84),Z5567,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R Z2238 u108 108),Z7009,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3821,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z849 65),Z4860,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1692 65),Z5841,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u54 Z2579 54),(R (R (R Z7393 u44 44) u108 108) u116 116),(R u54 Z2579 54),(R u54 Z2579 54)⟩⟩,⟨⟨(R u7 Z317 7),Z4215,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u117 Z1056 117),Z5275,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1834,(R Z6550 u28 28),Z1834,Z1834⟩,⟨(R u57 Z2946 57),(R Z7634 u31 31),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u78 Z478 78),Z4397,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u57 Z1250 57),Z5437,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u120 (R u102 Z2068 102) 120),Z6868,(R u120 (R u102 Z2068 102) 120),(R u120 (R u102 Z2068 102) 120)⟩,⟨Z3322,(R (R (R Z7813 u44 44) u108 108) u116 116),Z3322,Z3322⟩⟩,⟨⟨(R u78 Z681 78),Z4653,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),Z5612,(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7072 u28 28),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3570⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3864,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z895,Z4889,Z895,Z895⟩,⟨Z1740,(R Z6022 u116 116),Z1740,Z1740⟩,⟨Z2629,(R Z7472 u116 116),Z2629,Z2629⟩⟩,⟨⟨Z334,Z4263,Z334,Z334⟩,⟨(R u54 Z1095 54),Z5314,(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨Z1871,(R Z6666 u116 116),Z1871,Z1871⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7698 u31 31),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z519,Z4452,Z519,Z519⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5482,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2112 121),Z6918,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3359,(R (R (R Z7849 u44 44) u108 108) u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z714 7),Z4768,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5663,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2428,Z7182,Z2428,Z2428⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3707,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z778,Z4793,Z778,Z778⟩,⟨(R (R (R Z1631 u28 28) u31 31) u64 64),Z5754,(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R (R Z1631 u28 28) u31 31) u64 64)⟩,⟨Z2490,(R (R Z7268 u44 44) u108 108),Z2490,Z2490⟩⟩,⟨⟨Z194,Z4000,Z194,Z194⟩,⟨(R u84 Z945 84),Z5222,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1776,Z6270,Z1776,Z1776⟩,⟨(R u117 Z2764 117),(R Z7520 u116 116),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 Z369 71),Z4308,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1163 71),Z5357,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1986 7),Z6787,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3071,(R Z7756 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z574,Z4559,Z574,Z574⟩,⟨Z1381,Z5543,Z1381,Z1381⟩,⟨Z2189,Z6976,Z2189,Z2189⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3757,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z804,Z4824,Z804,Z804⟩,⟨Z1652,Z5796,Z1652,Z1652⟩,⟨(R u121 Z2548 121),Z7337,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u78 Z290 78),Z4043,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5248,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1815,Z6422,Z1815,Z1815⟩,⟨(R u120 Z2912 120),(R (R (R Z7593 u28 28) u44 44) u108 108),(R u120 Z2912 120),(R u120 Z2912 120)⟩⟩,⟨⟨Z436,Z4364,Z436,Z436⟩,⟨(R u84 Z1219 84),Z5398,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u71 Z2023 71),(R (R (R Z6844 u28 28) u44 44) u108 108),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R Z7782 u31 31),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u78 Z626 78),Z4614,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u84 Z1429 84),Z5579,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2295,(R Z7020 u116 116),Z2295,Z2295⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3833,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z859,Z4866,Z859,Z859⟩,⟨(R u65 Z1700 65),Z5962,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2608 u116 116) u118 118),(R (R Z7419 u44 44) u108 108),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨(R u71 Z321 71),Z4223,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u117 Z1067 117),Z5280,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1842 u44 44),(R Z6574 u31 31),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u121 Z2951 121),(R Z7646 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u78 Z484 78),Z4415,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R u121 Z1268 121),Z5446,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u120 (R u102 Z2072 102) 120),Z6873,(R u120 (R u102 Z2072 102) 120),(R u120 (R u102 Z2072 102) 120)⟩,⟨Z3327,(R Z7821 u116 116),Z3327,Z3327⟩⟩,⟨⟨(R u78 Z689 78),Z4667,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1487,Z5620,Z1487,Z1487⟩,⟨Z2402,Z7112,Z2402,Z2402⟩,Z3577⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3880,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z903 84),Z5194,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1746,Z6070,Z1746,Z1746⟩,⟨Z2635,(R Z7477 u116 116),Z2635,Z2635⟩⟩,⟨⟨(R u7 Z338 7),Z4275,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1110,Z5321,Z1110,Z1110⟩,⟨(R u117 (R u102 Z1900 102) 117),(R Z6702 u116 116),(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,⟨(R u57 Z3020 57),(R (R Z7719 u44 44) u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z526,Z4474,Z526,Z526⟩,⟨Z1328,Z5497,Z1328,Z1328⟩,⟨(R u121 Z2121 121),Z6926,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3378⟩,⟨⟨(R u71 Z733 71),Z4772,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1580,Z5667,Z1580,Z1580⟩,⟨Z2438,(R Z7200 u116 116),Z2438,Z2438⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3715,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u78 Z785 78),Z4801,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1637,Z5761,Z1637,Z1637⟩,⟨(R (R Z2503 u108 108) u110 110),(R (R Z7279 u44 44) u108 108),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4004,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z969,Z5227,Z969,Z969⟩,⟨Z1787,Z6326,Z1787,Z1787⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z7536 u31 31),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u1 Z392 1),Z4322,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1171 71),Z5376,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1993 7),(R Z6809 u31 31),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R Z7761 u28 28) u116 116),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z583,Z4565,Z583,Z583⟩,⟨Z1389,Z5552,Z1389,Z1389⟩,⟨(R Z2210 u44 44),(R Z6983 u31 31),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3762,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u1 Z823 1),Z4833,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1658,Z5805,Z1658,Z1658⟩,⟨(R u54 Z2561 54),(R Z7359 u28 28),(R u54 Z2561 54),(R u54 Z2561 54)⟩⟩,⟨⟨(R u7 Z303 7),Z4196,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5252,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1819,Z6438,Z1819,Z1819⟩,⟨(R u120 (R (R Z2925 u116 116) u118 118) 120),(R (R (R Z7601 u31 31) u44 44) u108 108),(R u120 (R (R Z2925 u116 116) u118 118) 120),(R u120 (R (R Z2925 u116 116) u118 118) 120)⟩⟩,⟨⟨Z456,Z4375,Z456,Z456⟩,⟨(R u120 Z1224 120),Z5410,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R (R Z2054 u38 38) u56 56),(R Z6850 u31 31),(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨(R u126 (R u120 Z3304 120) 126),(R (R (R Z7787 u31 31) u44 44) u108 108),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u78 Z632 78),Z4627,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u84 Z1435 84),Z5591,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R (R Z7032 u44 44) u108 108) u116 116),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3841,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z881,Z4871,Z881,Z881⟩,⟨Z1714,Z5978,Z1714,Z1714⟩,⟨Z2614,(R Z7446 u28 28),Z2614,Z2614⟩⟩,⟨⟨(R u71 Z326 71),Z4232,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1079,Z5287,Z1079,Z1079⟩,⟨Z1851,Z6602,Z1851,Z1851⟩,⟨(R u121 Z2956 121),Z7667,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z496,Z4434,Z496,Z496⟩,⟨(R u121 Z1276 121),Z5452,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2083,(R (R Z6880 u44 44) u108 108),Z2083,Z2083⟩,⟨Z3337,(R (R Z7829 u44 44) u108 108),Z3337,Z3337⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4675,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R Z1498 u125 125),Z5627,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u63 Z2407 63),(R (R (R Z7141 u31 31) u44 44) u108 108),(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3593⟩⟩,⟨⟨⟨Z159,Z3885,Z159,Z159⟩,⟨Z907,Z5200,Z907,Z907⟩,⟨Z1752,(R Z6094 u116 116),Z1752,Z1752⟩,⟨(R Z2661 u116 116),(R Z7488 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 Z342 7),Z4283,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1126 u118 118),Z5334,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u117 Z1914 117),(R Z6738 u28 28),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R (R Z7735 u28 28) u31 31),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z538,Z4480,Z538,Z538⟩,⟨Z1340,Z5512,Z1340,Z1340⟩,⟨(R u121 Z2128 121),(R (R Z6942 u44 44) u108 108),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3386⟩,⟨⟨(R u71 Z742 71),Z4777,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1585,Z5674,Z1585,Z1585⟩,⟨(R Z2451 u127 127),Z7220,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3733,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u78 Z795 78),Z4811,(R u78 Z795 78),(R u78 Z795 78)⟩,⟨Z1641,Z5772,Z1641,Z1641⟩,⟨(R u57 Z2509 57),(R (R Z7283 u44 44) u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4017,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1001 84),Z5235,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1794,Z6346,Z1794,Z1794⟩,⟨(R u63 Z2843 63),(R (R Z7553 u44 44) u108 108),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u65 Z415 65),Z4338,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1182,Z5383,Z1182,Z1182⟩,⟨(R u71 Z2010 71),Z6817,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z3123 u108 108) u116 116),(R (R Z7766 u28 28) u116 116),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨Z593,Z4582,Z593,Z593⟩,⟨Z1393,Z5559,Z1393,Z1393⟩,⟨Z2232,(R Z6995 u28 28),Z2232,Z2232⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3784,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z840 65),Z4842,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1672 1),Z5823,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u54 Z2567 54),(R (R Z7384 u44 44) u108 108),(R u54 Z2567 54),(R u54 Z2567 54)⟩⟩,⟨⟨(R u7 Z308 7),Z4204,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1049 u53 53),Z5269,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1825,(R (R Z6534 u28 28) u31 31),Z1825,Z1825⟩,⟨(R u120 (R (R Z2930 u116 116) u118 118) 120),(R (R Z7619 u44 44) u108 108),(R u120 (R (R Z2930 u116 116) u118 118) 120),(R u120 (R (R Z2930 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u78 Z467 78),Z4388,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1235,Z5429,Z1235,Z1235⟩,⟨(R u120 (R u102 Z2059 102) 120),(R (R Z6859 u44 44) u108 108),(R u120 (R u102 Z2059 102) 120),(R u120 (R u102 Z2059 102) 120)⟩,⟨Z3318,Z7797,Z3318,Z3318⟩⟩,⟨⟨Z644,Z4644,Z644,Z644⟩,⟨Z1443,Z5608,Z1443,Z1443⟩,⟨(R Z2321 u61 61),(R (R Z7049 u44 44) u108 108),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3860,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z888 u20 20),Z4881,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z1733 u38 38),Z6006,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2621,(R (R (R Z7457 u31 31) u44 44) u108 108),Z2621,Z2621⟩⟩,⟨⟨(R u71 Z330 71),Z4247,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u54 Z1086 54),Z5296,(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨(R Z1867 u116 116),Z6634,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u121 Z2963 121),(R (R (R Z7683 u44 44) u108 108) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z512,Z4445,Z512,Z512⟩,⟨Z1282,Z5474,Z1282,Z1282⟩,⟨(R u57 Z2095 57),(R (R Z6897 u44 44) u108 108),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3352,(R Z7835 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z4688,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R u126 Z1535 126),Z5636,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u63 Z2415 63),(R (R Z7159 u44 44) u108 108),(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3614⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3985,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z917,Z5209,Z917,Z917⟩,⟨(R u102 Z1756 102),Z6178,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2668,(R Z7503 u31 31),Z2668,Z2668⟩⟩,⟨⟨(R u71 Z361 71),Z4288,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1132 7),Z5344,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u102 Z1963 102),(R Z6754 u28 28),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u57 Z3034 57),(R (R (R Z7739 u28 28) u31 31) u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z544,Z4490,Z544,Z544⟩,⟨(R (R Z1363 u28 28) u31 31),Z5516,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R Z6955 u44 44) u108 108),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3413⟩,⟨⟨(R u71 Z749 71),Z4784,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1601 u127 127),Z5681,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2463,(R (R Z7248 u28 28) u31 31),Z2463,Z2463⟩,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3691,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z768,Z4790,Z768,Z768⟩,⟨Z1606,Z5696,Z1606,Z1606⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z7262 u31 31),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u84 Z186 84),Z3992,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R Z940 u20 20),Z5216,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1770,(R Z6226 u116 116),Z1770,Z1770⟩,⟨(R u117 Z2757 117),(R Z7513 u31 31),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u71 Z366 71),Z4296,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1148 7),Z5354,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1977,Z6773,Z1977,Z1977⟩,⟨(R u121 Z3059 121),(R (R Z7752 u28 28) u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z551,Z4506,Z551,Z551⟩,⟨Z1374,Z5525,Z1374,Z1374⟩,⟨(R (R Z2185 u108 108) u110 110),(R Z6969 u116 116),(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3752,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u78 Z800 78),Z4819,(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1649,Z5790,Z1649,Z1649⟩,⟨(R u121 Z2541 121),Z7309,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u78 Z287 78),Z4030,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u84 Z1010 84),Z5241,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1808,Z6390,Z1808,Z1808⟩,⟨(R u120 Z2857 120),(R Z7569 u31 31),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u65 Z427 65),Z4352,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1205 u20 20) u56 56),Z5391,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u71 Z2019 71),(R (R Z6839 u28 28) u31 31),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7777 u31 31),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z599,Z4598,Z599,Z599⟩,⟨Z1426,Z5570,Z1426,Z1426⟩,⟨(R Z2239 u108 108),Z7010,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3823,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z851 65),Z4861,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1694 65),Z5845,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2584 u58 58),Z7405,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u71 Z318 71),Z4216,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u117 Z1058 117),Z5277,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1837,(R (R (R Z6554 u28 28) u44 44) u108 108),Z1837,Z1837⟩,⟨(R u57 Z2947 57),(R (R Z7639 u44 44) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u78 Z479 78),Z4399,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R u57 Z1253 57),Z5438,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u102 Z2069 102),Z6869,(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨Z3323,(R Z7815 u116 116),Z3323,Z3323⟩⟩,⟨⟨(R u78 Z683 78),Z4654,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),Z5615,(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7076,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3572⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3866,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z897,Z4892,Z897,Z897⟩,⟨Z1741,Z6026,Z1741,Z1741⟩,⟨Z2632,Z7474,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z335 7),Z4264,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1103,Z5315,Z1103,Z1103⟩,⟨(R Z1893 u38 38),(R (R Z6674 u44 44) u108 108),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R (R Z7701 u31 31) u44 44) u108 108),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z522,Z4462,Z522,Z522⟩,⟨(R (R Z1312 u28 28) u58 58),Z5488,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u121 Z2115 121),Z6919,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3372,(R (R (R Z7851 u44 44) u108 108) u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z716 7),Z4769,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u126 Z1544 126),Z5664,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2429,(R Z7192 u28 28),Z2429,Z2429⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3708,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z779 u14 14),Z4794,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5755,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2500,(R (R Z7274 u44 44) u108 108),Z2500,Z2500⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4001,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z948 84),Z5223,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1777,Z6282,Z1777,Z1777⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z7524 u28 28),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z370 71),Z4315,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1165 71),Z5358,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1987 7),(R (R Z6789 u44 44) u108 108),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R Z7757 u28 28) u116 116),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z575,Z4561,Z575,Z575⟩,⟨Z1386,Z5544,Z1386,Z1386⟩,⟨Z2202,(R (R Z6978 u44 44) u108 108),Z2202,Z2202⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3758,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z809,Z4826,Z809,Z809⟩,⟨Z1654,Z5797,Z1654,Z1654⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7339 u44 44) u108 108),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u102 (R u78 Z291 78) 102),Z4044,(R u102 (R u78 Z291 78) 102),(R u102 (R u78 Z291 78) 102)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5249,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1816,Z6426,Z1816,Z1816⟩,⟨(R u120 Z2913 120),(R Z7594 u28 28),(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨Z440,Z4371,Z440,Z440⟩,⟨(R u120 (R u84 Z1221 84) 120),Z5401,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨Z2030,(R (R Z6846 u28 28) u116 116),Z2030,Z2030⟩,⟨(R u126 (R u120 Z3301 120) 126),(R (R (R Z7783 u31 31) u44 44) u108 108),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u78 Z628 78),Z4615,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u84 Z1431 84),Z5588,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2308,Z7022,Z2308,Z2308⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3835,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z864,Z4868,Z864,Z864⟩,⟨(R u65 Z1701 65),Z5966,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2611 u118 118),(R Z7421 u116 116),(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u71 Z322 71),Z4224,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1070,Z5283,Z1070,Z1070⟩,⟨(R Z1843 u44 44),(R Z6578 u31 31),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u121 Z2952 121),(R (R (R Z7648 u28 28) u44 44) u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u78 Z485 78),Z4416,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R u121 Z1270 121),Z5447,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u120 Z2073 120),(R (R Z6874 u44 44) u108 108),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z3328,(R (R Z7823 u44 44) u108 108),Z3328,Z3328⟩⟩,⟨⟨(R u78 Z690 78),Z4668,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R Z1495 u125 125),Z5623,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2403,(R Z7131 u28 28),Z2403,Z2403⟩,Z3579⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3881,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z904 84),Z5195,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u102 Z1749 102),Z6074,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2637,Z7478,Z2637,Z2637⟩⟩,⟨⟨(R u7 Z339 7),Z4278,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1116,Z5328,Z1116,Z1116⟩,⟨(R u117 (R u102 Z1903 102) 117),(R Z6722 u31 31),(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨(R u57 Z3021 57),(R (R Z7723 u44 44) u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z529,Z4477,Z529,Z529⟩,⟨Z1336,Z5501,Z1336,Z1336⟩,⟨(R u121 Z2123 121),(R Z6930 u116 116),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3382⟩,⟨⟨(R u71 Z736 71),Z4774,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1581,Z5670,Z1581,Z1581⟩,⟨Z2440,Z7209,Z2440,Z2440⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3716,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u78 Z787 78),Z4805,(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1638,Z5762,Z1638,Z1638⟩,⟨(R Z2504 u110 110),Z7280,(R Z2504 u110 110),(R Z2504 u110 110)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4010,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z997 84),Z5228,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1788,(R (R Z6334 u44 44) u108 108),Z1788,Z1788⟩,⟨(R u62 (R u54 Z2790 54) 62),(R (R Z7548 u44 44) u108 108),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u1 Z396 1),Z4330,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u71 Z1172 71),Z5377,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1995 7),Z6811,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z3118 u108 108) u116 116),(R (R (R Z7763 u28 28) u44 44) u108 108),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨Z584,Z4567,Z584,Z584⟩,⟨Z1390,Z5553,Z1390,Z1390⟩,⟨(R Z2212 u44 44),(R (R Z6988 u44 44) u108 108),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3469⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3763,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u1 Z825 1),Z4836,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1659,Z5817,Z1659,Z1659⟩,⟨Z2563,(R Z7364 u31 31),Z2563,Z2563⟩⟩,⟨⟨(R u7 Z304 7),Z4199,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1023,Z5253,Z1023,Z1023⟩,⟨Z1821,Z6446,Z1821,Z1821⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),(R (R Z7603 u31 31) u116 116),(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩⟩,⟨⟨Z460,Z4383,Z460,Z460⟩,⟨(R u84 Z1225 84),Z5419,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z2055 u56 56),(R Z6851 u31 31),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u126 (R u120 Z3305 120) 126),(R (R (R Z7791 u31 31) u44 44) u108 108),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u78 Z635 78),Z4628,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u84 Z1437 84),Z5592,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z7033 u44 44) u108 108),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3854,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z882,Z4876,Z882,Z882⟩,⟨Z1720,(R Z5990 u28 28),Z1720,Z1720⟩,⟨Z2616,(R Z7447 u28 28),Z2616,Z2616⟩⟩,⟨⟨(R u71 Z327 71),Z4233,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u54 Z1080 54),Z5290,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z1857,Z6610,Z1857,Z1857⟩,⟨(R u121 Z2957 121),Z7673,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z499,Z4436,Z499,Z499⟩,⟨(R u121 Z1277 121),Z5466,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2086 57),(R Z6881 u116 116),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3339,(R Z7830 u116 116),Z3339,Z3339⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z4676,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R Z1499 u125 125),Z5630,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u63 Z2409 63),Z7146,(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3595⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3886,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z909,Z5201,Z909,Z909⟩,⟨Z1753,Z6102,Z1753,Z1753⟩,⟨(R Z2662 u116 116),(R Z7491 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u7 Z343 7),Z4284,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1127 u118 118),Z5340,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u102 Z1951 102),Z6742,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R (R Z7736 u28 28) u31 31),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z540,Z4482,Z540,Z540⟩,⟨Z1341,Z5513,Z1341,Z1341⟩,⟨Z2131,Z6947,Z2131,Z2131⟩,Z3388⟩,⟨⟨(R u71 Z745 71),Z4778,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1590,Z5675,Z1590,Z1590⟩,⟨(R Z2452 u127 127),(R (R Z7223 u44 44) u108 108),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3735,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u78 Z796 78),Z4814,(R u78 Z796 78),(R u78 Z796 78)⟩,⟨Z1642,Z5774,Z1642,Z1642⟩,⟨(R u57 Z2516 57),(R (R Z7287 u44 44) u108 108),(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨Z247,Z4018,Z247,Z247⟩,⟨(R u84 Z1002 84),Z5237,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1796,Z6350,Z1796,Z1796⟩,⟨(R (R Z2848 u53 53) u56 56),Z7554,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R u65 Z418 65),Z4340,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1184,Z5384,Z1184,Z1184⟩,⟨(R u71 Z2012 71),(R Z6820 u31 31),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z3200 126),(R Z7769 u31 31),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z594 u108 108),Z4583,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1421,Z5560,Z1421,Z1421⟩,⟨Z2233,(R (R (R Z6997 u28 28) u44 44) u108 108),Z2233,Z2233⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3787,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z843 65),Z4843,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1674 1),Z5826,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u54 Z2572 54),Z7385,(R u54 Z2572 54),(R u54 Z2572 54)⟩⟩,⟨⟨(R u7 Z309 7),Z4205,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1051,Z5270,Z1051,Z1051⟩,⟨Z1828,(R Z6538 u28 28),Z1828,Z1828⟩,⟨(R u57 Z2939 57),(R (R (R Z7628 u44 44) u108 108) u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u78 Z472 78),Z4391,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u57 Z1239 57),Z5431,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2061,Z6863,Z2061,Z2061⟩,⟨Z3319,(R (R Z7799 u44 44) u108 108),Z3319,Z3319⟩⟩,⟨⟨Z651,Z4649,Z651,Z651⟩,⟨Z1447,Z5609,Z1447,Z1447⟩,⟨Z2334,(R Z7051 u116 116),Z2334,Z2334⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3861,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z891 84),Z4883,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1735 u38 38),Z6010,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2623,Z7462,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z331 71),Z4248,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1088,Z5298,Z1088,Z1088⟩,⟨(R (R Z1868 u108 108) u116 116),(R (R Z6638 u44 44) u108 108),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7691 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z514,Z4447,Z514,Z514⟩,⟨Z1288,Z5475,Z1288,Z1288⟩,⟨(R u57 Z2097 57),Z6910,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3353,Z7836,Z3353,Z3353⟩⟩,⟨⟨Z705,Z4702,Z705,Z705⟩,⟨(R u126 (R u78 Z1536 78) 126),Z5638,(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨(R u63 Z2418 63),(R Z7161 u116 116),(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3615⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3986,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z928,Z5210,Z928,Z928⟩,⟨(R u102 Z1757 102),Z6182,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2669,Z7506,Z2669,Z2669⟩⟩,⟨⟨(R u71 Z362 71),Z4289,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1135 7),Z5345,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R u102 Z1971 102) u110 110) u118 118),Z6758,(R (R (R u102 Z1971 102) u110 110) u118 118),(R (R (R u102 Z1971 102) u110 110) u118 118)⟩,⟨(R u121 Z3046 121),(R Z7741 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z545,Z4492,Z545,Z545⟩,⟨(R (R Z1364 u28 28) u31 31),Z5519,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6956,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3415⟩,⟨⟨(R u71 Z751 71),Z4785,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1602 u127 127),Z5685,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z7251 u28 28),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3692,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z775,Z4791,Z775,Z775⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),Z5700,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨Z2488,(R (R Z7263 u31 31) u116 116),Z2488,Z2488⟩⟩,⟨⟨(R u84 Z187 84),Z3994,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z943,Z5217,Z943,Z943⟩,⟨Z1771,Z6230,Z1771,Z1771⟩,⟨(R u117 Z2758 117),(R (R Z7518 u44 44) u108 108),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 Z367 71),Z4306,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1158 71),Z5355,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1981 7),(R (R Z6775 u44 44) u108 108),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3060 121),(R Z7754 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z557,Z4508,Z557,Z557⟩,⟨Z1377,Z5526,Z1377,Z1377⟩,⟨(R Z2187 u110 110),(R Z6973 u31 31),(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3428⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3754,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z801,Z4820,Z801,Z801⟩,⟨Z1650,Z5791,Z1650,Z1650⟩,⟨(R u121 Z2542 121),Z7314,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u102 (R u78 Z288 78) 102),Z4031,(R u102 (R u78 Z288 78) 102),(R u102 (R u78 Z288 78) 102)⟩,⟨(R u84 Z1013 84),Z5242,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1813,(R Z6394 u116 116),Z1813,Z1813⟩,⟨(R u117 Z2863 117),(R (R Z7588 u28 28) u31 31),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u65 Z428 65),Z4362,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u120 Z1212 120),Z5395,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u71 Z2021 71),(R Z6841 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R (R Z7778 u31 31) u44 44) u108 108),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z620 u14 14),Z4602,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1427,Z5572,Z1427,Z1427⟩,⟨(R Z2240 u108 108),Z7016,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3824,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z854 65),Z4862,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1695 65),Z5855,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2596,(R Z7413 u28 28),Z2596,Z2596⟩⟩,⟨⟨(R u71 Z319 71),Z4217,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u117 Z1062 117),Z5278,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1839 u44 44),(R Z6558 u28 28),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7641 u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z482,Z4400,Z482,Z482⟩,⟨(R u57 Z1254 57),Z5444,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u120 (R u102 Z2070 102) 120),(R (R Z6870 u44 44) u108 108),(R u120 (R u102 Z2070 102) 120),(R u120 (R u102 Z2070 102) 120)⟩,⟨Z3325,Z7818,Z3325,Z3325⟩⟩,⟨⟨(R u78 Z684 78),Z4655,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5617,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R Z7078 u44 44) u108 108),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3574⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3868,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z901 84),Z4896,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u102 Z1743 102),Z6038,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2633,(R (R Z7475 u44 44) u108 108),Z2633,Z2633⟩⟩,⟨⟨(R u7 Z336 7),Z4266,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1104,Z5317,Z1104,Z1104⟩,⟨(R (R Z1894 u38 38) u53 53),(R Z6682 u116 116),(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨Z3018,(R (R Z7714 u44 44) u108 108),Z3018,Z3018⟩⟩,⟨⟨Z523,Z4463,Z523,Z523⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5489,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2117 121),Z6920,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3373,(R Z7852 u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z720 7),Z4770,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u126 (R u78 Z1545 78) 126),Z5665,(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨Z2431,Z7196,Z2431,Z2431⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3710,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z780 u14 14),Z4797,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1633,Z5756,Z1633,Z1633⟩,⟨(R (R Z2501 u108 108) u110 110),(R Z7276 u116 116),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4002,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z952 84),Z5225,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1779,Z6294,Z1779,Z1779⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z7525 u28 28),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨Z386,Z4316,Z386,Z386⟩,⟨(R u71 Z1167 71),Z5361,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1990 7),(R Z6791 u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7758 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z577,Z4562,Z577,Z577⟩,⟨Z1387,Z5545,Z1387,Z1387⟩,⟨Z2204,Z6979,Z2204,Z2204⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3759,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z814 1),Z4830,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1655,Z5800,Z1655,Z1655⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7356 u28 28),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u102 (R u78 Z293 78) 102),Z4191,(R u102 (R u78 Z293 78) 102),(R u102 (R u78 Z293 78) 102)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5250,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1817,Z6430,Z1817,Z1817⟩,⟨(R u120 Z2914 120),(R Z7598 u31 31),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨Z443,Z4372,Z443,Z443⟩,⟨Z1222,Z5403,Z1222,Z1222⟩,⟨(R (R Z2051 u38 38) u56 56),(R Z6848 u31 31),(R (R Z2051 u38 38) u56 56),(R (R Z2051 u38 38) u56 56)⟩,⟨(R u126 Z3302 126),(R Z7784 u31 31),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u78 Z629 78),Z4621,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1432,Z5589,Z1432,Z1432⟩,⟨Z2310,(R (R Z7023 u44 44) u108 108),Z2310,Z2310⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3837,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z869,Z4869,Z869,Z869⟩,⟨Z1706,Z5970,Z1706,Z1706⟩,⟨(R (R Z2612 u116 116) u118 118),Z7428,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨(R u71 Z324 71),Z4225,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1076,Z5285,Z1076,Z1076⟩,⟨(R Z1844 u44 44),(R (R (R Z6586 u31 31) u44 44) u108 108),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u121 Z2953 121),(R Z7649 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z490,Z4422,Z490,Z490⟩,⟨(R u121 Z1271 121),Z5448,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u120 Z2075 120),(R (R Z6878 u44 44) u108 108),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z3333,(R (R Z7827 u44 44) u108 108),Z3333,Z3333⟩⟩,⟨⟨(R u78 Z692 78),Z4673,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R Z1496 u125 125),Z5625,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u63 Z2404 63),(R (R (R Z7133 u28 28) u44 44) u108 108),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3589⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3882,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z905 84),Z5196,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u102 Z1750 102),Z6082,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2658,(R (R Z7483 u44 44) u108 108),Z2658,Z2658⟩⟩,⟨⟨(R u7 Z340 7),Z4279,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1124 u118 118),Z5332,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u117 (R u102 Z1905 102) 117),Z6725,(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨(R u57 Z3022 57),(R (R (R Z7728 u44 44) u108 108) u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z532,Z4478,Z532,Z532⟩,⟨Z1337,Z5509,Z1337,Z1337⟩,⟨(R u121 Z2125 121),Z6931,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3384⟩,⟨⟨(R u71 Z739 71),Z4775,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1582,Z5672,Z1582,Z1582⟩,⟨(R Z2448 u127 127),(R Z7217 u28 28),(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3719,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u78 Z788 78),Z4807,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1639,Z5768,Z1639,Z1639⟩,⟨(R (R Z2506 u108 108) u110 110),(R Z7281 u116 116),(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4014,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z998 84),Z5230,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1791,Z6338,Z1791,Z1791⟩,⟨Z2825,(R Z7550 u116 116),Z2825,Z2825⟩⟩,⟨⟨(R u1 Z398 1),Z4334,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1174 71),Z5380,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1997 7),(R (R Z6814 u44 44) u108 108),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z3119 u116 116),(R (R (R (R Z7764 u28 28) u44 44) u108 108) u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z586,Z4570,Z586,Z586⟩,⟨Z1391,Z5554,Z1391,Z1391⟩,⟨(R Z2213 u44 44),(R Z6990 u116 116),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3471⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3764,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u1 Z828 1),Z4840,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u1 Z1663 1),Z5818,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2564,Z7377,Z2564,Z2564⟩⟩,⟨⟨(R u7 Z305 7),Z4200,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1046 u53 53),Z5256,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1822,(R (R Z6478 u44 44) u108 108),Z1822,Z1822⟩,⟨(R u120 (R (R Z2927 u116 116) u118 118) 120),(R (R Z7614 u44 44) u108 108),(R u120 (R (R Z2927 u116 116) u118 118) 120),(R u120 (R (R Z2927 u116 116) u118 118) 120)⟩⟩,⟨⟨(R Z461 u14 14),Z4386,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u120 (R u84 Z1226 84) 120),Z5424,(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R (R Z2056 u38 38) u56 56),(R (R (R Z6852 u31 31) u44 44) u108 108),(R (R Z2056 u38 38) u56 56),(R (R Z2056 u38 38) u56 56)⟩,⟨(R u126 Z3306 126),(R (R (R (R Z7792 u31 31) u44 44) u108 108) u116 116),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z638,Z4631,Z638,Z638⟩,⟨(R u84 Z1438 84),Z5593,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7036 u116 116),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3858,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z884,Z4877,Z884,Z884⟩,⟨Z1726,Z5998,Z1726,Z1726⟩,⟨Z2619,(R (R (R Z7449 u28 28) u44 44) u108 108),Z2619,Z2619⟩⟩,⟨⟨(R u71 Z328 71),Z4235,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1082,Z5292,Z1082,Z1082⟩,⟨(R (R Z1865 u108 108) u116 116),(R (R Z6614 u44 44) u108 108),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R u121 Z2961 121),(R (R Z7674 u44 44) u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z503,Z4439,Z503,Z503⟩,⟨(R u121 Z1279 121),Z5467,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2089 57),(R Z6883 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3341,Z7831,Z3341,Z3341⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z4685,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R u126 Z1530 126),Z5632,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u63 Z2411 63),(R (R Z7154 u44 44) u108 108),(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3596⟩⟩,⟨⟨⟨Z163,Z3895,Z163,Z163⟩,⟨Z910,Z5203,Z910,Z910⟩,⟨Z1754,(R (R Z6154 u44 44) u108 108),Z1754,Z1754⟩,⟨(R Z2663 u116 116),(R Z7492 u31 31),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u7 Z344 7),Z4285,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1128 u118 118),Z5342,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u102 Z1954 102),(R (R Z6744 u44 44) u108 108),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u57 Z3032 57),(R (R (R (R Z7737 u28 28) u31 31) u44 44) u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z541,Z4486,Z541,Z541⟩,⟨Z1355,Z5514,Z1355,Z1355⟩,⟨Z2136,(R Z6950 u31 31),Z2136,Z2136⟩,Z3390⟩,⟨⟨(R u71 Z746 71),Z4779,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1591,Z5678,Z1591,Z1591⟩,⟨(R Z2453 u127 127),(R Z7225 u116 116),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3737,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u78 Z797 78),Z4816,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1643,Z5777,Z1643,Z1643⟩,⟨(R u57 Z2521 57),(R (R (R Z7288 u44 44) u108 108) u116 116),(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R Z268 u14 14),Z4020,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u84 Z1004 84),Z5238,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1797,Z6374,Z1797,Z1797⟩,⟨(R u120 (R u117 Z2852 117) 120),(R Z7555 u116 116),(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩⟩,⟨⟨(R u65 Z421 65),Z4347,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1196,Z5385,Z1196,Z1196⟩,⟨(R u71 Z2013 71),Z6823,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z3203 126),(R Z7770 u31 31),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R Z596 u108 108),Z4584,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u84 Z1422 84),Z5564,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2236 u108 108),(R Z6998 u28 28),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3789,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z845 65),Z4844,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1678 1),Z5830,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u54 Z2573 54),(R Z7386 u116 116),(R u54 Z2573 54),(R u54 Z2573 54)⟩⟩,⟨⟨(R u7 Z310 7),Z4206,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u117 Z1053 117),Z5271,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1830,(R Z6542 u28 28),Z1830,Z1830⟩,⟨(R u57 Z2940 57),(R Z7630 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u78 Z473 78),Z4392,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u57 Z1242 57),Z5433,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u120 Z2062 120),(R (R Z6865 u44 44) u108 108),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨Z3320,Z7802,Z3320,Z3320⟩⟩,⟨⟨(R u78 Z679 78),Z4651,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1464,Z5610,Z1464,Z1464⟩,⟨Z2336,Z7056,Z2336,Z2336⟩,Z3568⟩⟩,⟨⟨⟨Z88,Z3862,Z88,Z88⟩,⟨(R u84 Z892 84),Z4884,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1737 u38 38),(R (R Z6014 u44 44) u108 108),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2625,Z7468,Z2625,Z2625⟩⟩,⟨⟨(R u71 Z332 71),Z4256,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u54 Z1089 54),Z5301,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R (R Z1869 u108 108) u116 116),(R Z6646 u116 116),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R (R Z7693 u28 28) u44 44) u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z515,Z4448,Z515,Z515⟩,⟨Z1296,Z5476,Z1296,Z1296⟩,⟨(R u57 Z2099 57),Z6911,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3355,(R (R (R Z7838 u44 44) u108 108) u116 116),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z707 7),Z4703,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 Z1539 126),Z5641,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u63 Z2420 63),(R (R Z7167 u44 44) u108 108),(R u63 Z2420 63),(R u63 Z2420 63)⟩,Z3616⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3987,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z932,Z5213,Z932,Z932⟩,⟨Z1762,Z6214,Z1762,Z1762⟩,⟨Z2674,(R (R Z7508 u44 44) u108 108),Z2674,Z2674⟩⟩,⟨⟨(R u71 Z363 71),Z4291,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1139 7),Z5346,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R u102 Z1974 102) u110 110) u118 118),(R (R Z6760 u44 44) u108 108),(R (R (R u102 Z1974 102) u110 110) u118 118),(R (R (R u102 Z1974 102) u110 110) u118 118)⟩,⟨(R u121 Z3047 121),(R Z7742 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z546,Z4493,Z546,Z546⟩,⟨(R Z1365 u28 28),Z5522,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6957 u116 116),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3422⟩,⟨⟨Z754,Z4786,Z754,Z754⟩,⟨(R Z1603 u127 127),Z5687,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z7253 u28 28) u44 44) u108 108),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3666⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29168 ok29168)
