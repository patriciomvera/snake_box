import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def s14821 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 7010438364923710062604) (lf 90117) (lf 90117)) (lf 16040583343) (lf 15504023779) (lf 136348502573176)) (node (node (lf 6346382602072256233604) (lf 891813892295540772) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 1548461) (lf 1859795) (lf 8855446047466539712540)) (node (lf 118209782161559) (lf 127007486173379) (lf 3277089) (lf 9150666024534118629430)) (node (lf 2886000675) (lf 14698569875) (lf 1080947482513244184) (lf 8855446081551400173658))) (node (node (node (lf 7158066364012550996100) (lf 855785094202769428) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 3691405331) (lf 15369535652) (lf 1008889885857628184)) (node (node (lf 2214731785) (lf 108863999836230) (lf 2214731785) (lf 2214731785)) (lf 12819243169) (lf 16577781975) (lf 9150666019036560490540)) (node (lf 10805780631) (lf 13490512069) (lf 3391803) (lf 123153758814266)) (node (lf 15369347237) (lf 2040023) (lf 1080962875944468532) (lf 8855473106447699329120))) (node (node (node (lf 73735) (lf 8781370837496880168982) (lf 73735) (lf 73735)) (lf 30239992635415) (lf 8121098343) (lf 9150566928849641881624)) (node (lf 12013707411) (lf 5033746499) (lf 2105585) (lf 9150566944242804670516)) (node (lf 1286173) (lf 13557596300) (lf 3342687) (lf 8855419050058031251528)) (node (lf 11879637129) (lf 122610245066907) (lf 963880280748900424) (lf 7305577260705321746440))) (node (node (node (lf 13490135177) (lf 909828290133966874) (lf 13490135177) (lf 13490135177)) (lf 12416639157) (lf 16175194319) (lf 981870486714007580)) (node (lf 99516339658901) (lf 1646789) (lf 3162383) (lf 8412616117599299239990)) (node (lf 4228112411) (lf 62127843434569) (lf 3416479) (lf 1117002667207360584)) (node (lf 792728653582860428) (lf 123710025195727) (lf 1117012563684425818) (lf 7305703361494888349704)))) (node (node (node (node (lf 286739) (lf 6272613637970259607564) (lf 286739) (lf 286739)) (lf 1450157) (lf 1892579) (lf 9150287705672744402968)) (node (node (lf 81605370723245044590002182) (lf 909828290939273254) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 12684992669) (lf 2023543) (lf 9150611967044938924060)) (node (lf 7896026202252887867526) (lf 8486466154191170060422) (lf 3309873) (lf 1035937872303685690)) (node (lf 15235063971) (lf 47834326425623) (lf 810733703893778460) (lf 9150612001129799385178))) (node (node (node (lf 2483200005) (lf 999900282278887444) (lf 2483200005) (lf 2483200005)) (lf 12282388643) (lf 6912794663) (lf 8412616101106624823320)) (node (node (lf 5436088337) (lf 1071967774337515594) (lf 5436088337) (lf 5436088337)) (lf 12685090977) (lf 2039929) (lf 981883680853540916)) (node (lf 12416393365) (lf 1486230763019452426) (lf 3195205) (lf 125352782102586)) (node (lf 125905692565637) (lf 1843401) (lf 963870384875814966) (lf 1117015861346893920))) (node (node (node (lf 1122439) (lf 882806692101259286) (lf 1122439) (lf 1122439)) (lf 105015777091763) (lf 7584129097) (lf 9150593950447406153752)) (node (lf 14161207443) (lf 15235326147) (lf 3318163) (lf 9150593965840568942644)) (node (lf 88521223397525) (lf 6376005711) (lf 3285391) (lf 8486511190180933402696)) (node (lf 96768164659336) (lf 122060489179290) (lf 1035937874518523976) (lf 7305586267904576503816))) (node (node (node (lf 352267) (lf 891813892027105312) (lf 352267) (lf 352267)) (lf 16711622839) (lf 7584211025) (lf 8412616103305648078876)) (node (lf 99516339626117) (lf 1876165) (lf 3195157) (lf 963870384271835190)) (node (lf 53328528744465) (lf 12396644407632502259728) (lf 3441023) (lf 8412724221582542372950)) (node (lf 3288719399) (lf 123160269340878) (lf 1080987064931844192) (lf 909828288926007304)))) (node (node (node (node (lf 1204357) (lf 720652911562194956) (lf 1204357) (lf 1204357)) (lf 1450129) (lf 1859747) (lf 8264952076524132401176)) (node (node (lf 1695889) (lf 891803991053746214) (lf 1695889) (lf 1695889)) (lf 69823216672815) (lf 8121147447) (lf 9150666010240467468316)) (node (lf 18143619768341) (lf 4899528773) (lf 3506485) (lf 1026938369496236090)) (node (lf 8338730055520019054755) (lf 12618104419007622332438) (lf 1080949681536499740) (lf 1035947769519194202))) (node (node (node (lf 13221568645) (lf 828747003898052630) (lf 13221568645) (lf 13221568645)) (lf 169328347856916) (lf 1108016365720846502) (lf 900803496814116888)) (node (node (lf 10805715081) (lf 891817185193279550) (lf 10805715081) (lf 10805715081)) (lf 17248493729) (lf 2097340) (lf 8412616116499787612212)) (node (lf 1269787) (lf 14698504387) (lf 3260743) (lf 131949851967546)) (node (lf 10847144907794593103878) (lf 1646745) (lf 1116992772206690358) (lf 9150666049822886068324))) (node (node (node (lf 1122313) (lf 999900282413105174) (lf 1122313) (lf 1122313)) (lf 135802505322647) (lf 15235375275) (lf 9150611964845915668504)) (node (lf 1220629) (lf 15235375299) (lf 3383707) (lf 8855473082258443518004)) (node (lf 846764701413228692) (lf 7449731143) (lf 3375481) (lf 8855464086054305038408)) (node (lf 1400875) (lf 794653) (lf 109960223506504) (lf 828750301493461000))) (node (node (node (lf 1400971) (lf 1071957877122252832) (lf 1400971) (lf 1400971)) (lf 12416622745) (lf 140753663541424) (lf 8043744272225569259548)) (node (lf 6641530511650192507012) (lf 1630279) (lf 3293463) (lf 9150566945342316298294)) (node (lf 10625756950164750401552) (lf 1761491) (lf 123154362793995) (lf 9150611998930776129622)) (node (lf 7449468967) (lf 53332689952801) (lf 1080989263955099748) (lf 7305766411889671651336)))) (node (node (node (node (lf 1335431) (lf 8191029990041315360788) (lf 1335431) (lf 1335431)) (lf 3691421747) (lf 15369781444) (lf 9150395792063801491480)) (node (node (lf 1695879) (lf 891817192172601406) (lf 1695879) (lf 1695879)) (lf 12819341489) (lf 7986667575) (lf 9150485875051465343020)) (node (lf 1261025489527685140) (lf 5436416069) (lf 3424567) (lf 1026943867054456890)) (node (lf 15369281699) (lf 16577650887) (lf 900818890580885556) (lf 8486529217773582450784))) (node (node (node (lf 11074183301) (lf 7010483406417541988374) (lf 11074183301) (lf 11074183301)) (lf 846777897163571348) (lf 9076870067985174806694) (lf 963853891597418520)) (node (lf 1543675923) (lf 1153025970829459616) (lf 1720444884563509310) (lf 8855401024664405458996)) (node (lf 85772310036618) (lf 13624713357) (lf 3342673) (lf 8855401035659521736776)) (node (lf 15503646887) (lf 16711753881) (lf 123154362794042) (lf 1117019159881777254))) (node (node (node (lf 9731907717) (lf 828750302701420570) (lf 9731907717) (lf 9731907717)) (lf 9076626847213796245654) (lf 15168258218) (lf 9150666008041444212760)) (node (lf 99516339626131) (lf 13490495683) (lf 3260681) (lf 981884780365168694)) (node (lf 2214846491) (lf 14966972615) (lf 3506553) (lf 9150620998433449492552)) (node (lf 1417261) (lf 69825498701911) (lf 1035945571099918422) (lf 828753600028393480))) (node (node (node (lf 10537279629) (lf 8781505950983259668512) (lf 10537279629) (lf 10537279629)) (lf 2039993) (lf 1666396739890462770) (lf 8486484144393913319452)) (node (lf 84022336846697872777953286) (lf 113812943986883) (lf 3162395) (lf 8855464076158700388406)) (node (lf 15100813465) (lf 14698602707) (lf 963853892201398296) (lf 9150666042126304673878)) (node (lf 16040468655) (lf 15101321377) (lf 1117019160485757030) (lf 891787498379329544))))) (node (node (node (node (node (lf 155653) (lf 7305586270103599759372) (lf 155653) (lf 155653)) (lf 11216124826914795126800) (lf 1876195) (lf 6641530511643681980440)) (node (node (lf 253969) (lf 101166076264484) (lf 253969) (lf 253969)) (lf 1548445) (lf 1859763) (lf 9150593952646429409308)) (node (lf 118209782145171) (lf 127008023044291) (lf 3162407) (lf 1080963974583681078)) (node (lf 11208532131) (lf 1613973) (lf 1116976279532273688) (lf 9150593986731289870426))) (node (node (node (lf 872488965) (lf 882806691967041556) (lf 872488965) (lf 872488965)) (lf 12282405043) (lf 1892455) (lf 1026904284635545624)) (node (node (lf 3288473609) (lf 999907981276201030) (lf 3288473609) (lf 3288473609)) (lf 17248542897) (lf 16577781943) (lf 1080958477025542188)) (node (lf 10268893321) (lf 13490512009) (lf 3522875) (lf 1035953265466703930)) (node (lf 12148056197) (lf 1761433) (lf 1116991672695062580) (lf 9150621011627589025888))) (node (node (node (lf 188423) (lf 828753600967917590) (lf 188423) (lf 188423)) (lf 34638307581975) (lf 7584145481) (lf 981868290106933272)) (node (lf 14161191059) (lf 13356277955) (lf 2105569) (lf 8412724202890844700724)) (node (lf 18143888236565) (lf 1605772) (lf 3490145) (lf 9150566955237920948296)) (node (lf 12416589989) (lf 122610245001371) (lf 981894678989979720) (lf 666607517010395144))) (node (node (node (lf 7379382255801213173892) (lf 999900282681540634) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 101717107974297) (lf 16175194287) (lf 1008892084880883740)) (node (lf 10537345173) (lf 15369576645) (lf 3244303) (lf 8486403093894271664182)) (node (lf 4228112407) (lf 62128917192783) (lf 3359103) (lf 8265123247394833252438)) (node (lf 846773498580123788) (lf 122610245099727) (lf 119855828156506) (lf 855785093397463048)))) (node (node (node (node (lf 548899) (lf 828750301761896460) (lf 548899) (lf 548899)) (lf 16174686381) (lf 15504007363) (lf 7379472332187444281368)) (node (node (lf 1187979) (lf 101166210482214) (lf 1187979) (lf 1187979)) (lf 1564735) (lf 8523817079) (lf 1026906485403975708)) (node (lf 963870386017198214) (lf 8486466157489772093574) (lf 3375413) (lf 1080973869248479290)) (node (lf 11476983971) (lf 52232641372183) (lf 819740903148535836) (lf 1026940570264436826))) (node (node (node (lf 9463472261) (lf 891794095449096212) (lf 9463472261) (lf 9463472261)) (lf 12282388627) (lf 61029808365639) (lf 8486403077401597247512)) (node (node (lf 5436219409) (lf 122058139484240) (lf 5436219409) (lf 5436219409)) (lf 12685025441) (lf 25233924214) (lf 1008905279020417076)) (node (lf 10805780617) (lf 12175256455500754599946) (lf 3162439) (lf 1080990361923141690)) (node (lf 8412526040113556504708) (lf 2040033) (lf 1008906381149601846) (lf 8855473108646722584676))) (node (node (node (lf 1237127) (lf 891813891356016662) (lf 1237127) (lf 1237127)) (lf 105015642841255) (lf 8121000009) (lf 1008889887871205400)) (node (lf 12013756563) (lf 13624729795) (lf 3449251) (lf 8486529193584326639668)) (node (lf 88521223397517) (lf 7449747535) (lf 3359091) (lf 8855446071655795523656)) (node (lf 101166211170440) (lf 120410617757850) (lf 1080973870792310856) (lf 675614716265152520))) (node (node (node (lf 614411) (lf 909828290536620064) (lf 614411) (lf 614411)) (lf 12416639129) (lf 17181843694) (lf 8486403079600620503068)) (node (lf 10537312389) (lf 1613957) (lf 3162391) (lf 8265123229802647207990)) (node (lf 10625473221738958618640) (lf 12396716465226540187664) (lf 3506559) (lf 8855446079352376918102)) (node (lf 3154468903) (lf 122610177982670) (lf 1117015861950873696) (lf 101164197216264)))) (node (node (node (node (lf 1335429) (lf 8781370831999322030092) (lf 1335429) (lf 1335429)) (lf 1974449) (lf 1876069) (lf 8412526029114077249560)) (node (node (lf 1433739) (lf 8191246172719034187814) (lf 1433739) (lf 1433739)) (lf 12819292335) (lf 8523800679) (lf 1080949680932519964)) (node (lf 13745439023113) (lf 5436416071) (lf 3522869) (lf 1008926169741606970)) (node (lf 1351717) (lf 12618104422856248573974) (lf 1116978478555529244) (lf 9150666044325327929434))) (node (node (node (lf 10000375941) (lf 7010456384819777716246) (lf 10000375941) (lf 10000375941)) (lf 169328347742228) (lf 1071983720075411622) (lf 8043744270026546003992)) (node (node (lf 11879456905) (lf 891820483728162884) (lf 11879456905) (lf 11879456905)) (lf 17248428193) (lf 69826438225983) (lf 8855337974269622157364)) (node (lf 85231410240267290920763402) (lf 1663171) (lf 3293511) (lf 8265105225299742343240)) (node (lf 10847144912193109417990) (lf 2039961) (lf 100064618856502) (lf 1080989263351119972))) (node (node (node (lf 9739988966106397196292) (lf 1071957876451164182) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 7010591510958326464662) (lf 15973761226) (lf 1026904286380720152)) (node (lf 29139004497941) (lf 8338874188302428700867) (lf 3178761) (lf 9150620987438333214772)) (node (lf 846764701413228684) (lf 13893198023) (lf 3408249) (lf 9150611991234194735176)) (node (lf 11745468587) (lf 1826911) (lf 981902375571374166) (lf 7305631303900850290696))) (node (node (node (lf 1663115) (lf 7305766425083811184672) (lf 1663115) (lf 1663115)) (lf 16711622837) (lf 17181843632) (lf 8855401011470265925660)) (node (lf 1237015) (lf 56630687899719) (lf 3326231) (lf 8412724203990356328502)) (node (lf 10805813401) (lf 1794259) (lf 702645113813434392) (lf 1026938371241181270)) (node (lf 7449600047) (lf 6510223393) (lf 1117018060974129252) (lf 7305793433487435923464)))) (node (node (node (node (lf 1335443) (lf 828750302298767380) (lf 1335443) (lf 1335443)) (lf 3959857203) (lf 15369781412) (lf 7379517368183718068248)) (node (node (lf 1695919) (lf 909831590682116158) (lf 1695919) (lf 1695919)) (lf 12819341473) (lf 16712130791) (lf 8855401020266358947884)) (node (lf 1261021641035644936) (lf 44535120437257) (lf 3506487) (lf 1035951066443415610)) (node (lf 125905692565667) (lf 9076798001593970114710) (lf 963869285364187188) (lf 8855464099248444571744))) (node (node (node (lf 13221666949) (lf 7453205264187376533526) (lf 13221666949) (lf 13221666949)) (lf 846776247694688404) (lf 7584145509) (lf 8265123213309972791320)) (node (lf 1812127763) (lf 1153025970560958624) (lf 17249018097) (lf 8412697181293080428596)) (node (lf 119857237680266) (lf 1654980) (lf 3359063) (lf 9150548940839411433544)) (node (lf 8486322024707295297670) (lf 1117015867253129368) (lf 136348502523962) (lf 1117024657439916144))) (node (node (node (lf 10268778629) (lf 7010483408616565243930) (lf 10268778629) (lf 10268778629)) (lf 9076653869361651826838) (lf 1957999) (lf 8855247889082935050268)) (node (lf 10537312403) (lf 1614019) (lf 3293449) (lf 1008906378532044854)) (node (lf 2214846487) (lf 16040714439) (lf 3539321) (lf 1035937873914544200)) (node (lf 97318390292621) (lf 69825364451415) (lf 1080981567373705302) (lf 7305658325498614562824))) (node (node (node (lf 95118293049477) (lf 891800692518862880) (lf 95118293049477) (lf 95118293049477)) (lf 1414164371814629418) (lf 2023651) (lf 8855419025868775440412)) (node (lf 84023517438318590189256710) (lf 127007083520195) (lf 3178785) (lf 9150611981338590085174)) (node (lf 15100813457) (lf 14430134467) (lf 1008889888475185176) (lf 1080981566769725526)) (node (lf 12819226795) (lf 17248821409) (lf 1117019160754192486) (lf 8191246156226359771144))))) (node (node (node (node (node (lf 286725) (lf 8781325796003048243212) (lf 286725) (lf 286725)) (lf 11879702701) (lf 15369789635) (lf 7379400274593406222360)) (node (node (lf 647185) (lf 855785095410728998) (lf 647185) (lf 647185)) (lf 12685058221) (lf 1728691) (lf 8486529180390187106332)) (node (lf 819738705199775878) (lf 7896134315035445444742) (lf 3227943) (lf 1008916274136809530)) (node (lf 11476967587) (lf 14094467220) (lf 1116976279800709144) (lf 8486529214475047567450))) (node (node (node (lf 1409359877) (lf 891813891221798932) (lf 1409359877) (lf 1409359877)) (lf 12148170915) (lf 7449927751) (lf 1116976278525132824)) (node (node (lf 5435957257) (lf 1071965575314260038) (lf 5435957257) (lf 5435957257)) (lf 17248542881) (lf 16577650871) (lf 8043600170231632674868)) (node (lf 88520954912905) (lf 13490495625) (lf 3350935) (lf 1080989262411497530)) (node (lf 15369412773) (lf 16711950551) (lf 98965107228724) (lf 9150666047623862812768))) (node (node (node (lf 319495) (lf 8191102048734865047574) (lf 319495) (lf 319495)) (lf 11437512784544503578646) (lf 8121016393) (lf 8412724187497681911832)) (node (lf 10403111059) (lf 13624713411) (lf 3187075) (lf 8486511179185817124916)) (node (lf 18143888236557) (lf 1695823) (lf 3514795) (lf 981894678385999944)) (node (lf 11879620745) (lf 122060489244874) (lf 1008916276754251848) (lf 8191020976244990836744))) (node (node (node (lf 106507) (lf 891797393983979546) (lf 106507) (lf 106507)) (lf 1515703) (lf 16040911055) (lf 1026906483658801180)) (node (lf 10268876933) (lf 15369576645) (lf 3260687) (lf 8855337975369133785142)) (node (lf 1318945) (lf 62128917192777) (lf 3383707) (lf 8412697199984778100822)) (node (lf 846771849111306380) (lf 123160269373654) (lf 1026943869403299936) (lf 882806691161735176)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7305631306099873546252) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 11879686289) (lf 15504007331) (lf 8855211858086892765208)) (node (node (lf 1187975) (lf 999900283486847014) (lf 1187975) (lf 1187975)) (lf 34638576148527) (lf 8121147495) (lf 8855473069064303984668)) (node (lf 963870385950048390) (lf 8486466157489704943750) (lf 3391797) (lf 1117002666804314170)) (node (lf 12013887651) (lf 12618104422856248672326) (lf 900805696441352220) (lf 8855473103149164445786))) (node (node (node (lf 10000343173) (lf 8191246162823429537812) (lf 10000343173) (lf 10000343173)) (lf 1482805) (lf 61029808136231) (lf 8855337958876459368472)) (node (node (lf 9731940489) (lf 130854232637520) (lf 9731940489) (lf 9731940489)) (lf 12416589985) (lf 140754200477880) (lf 7896107282434980642868)) (node (lf 12416458905) (lf 14698537163) (lf 3211591) (lf 1117019159478976570)) (node (lf 1368103) (lf 1843353) (lf 1035927978913873974) (lf 9150621013826612281444))) (node (node (node (lf 1368199) (lf 909828289865531414) (lf 1368199) (lf 1368199)) (lf 105015642742935) (lf 8121098313) (lf 8486529178191163850776)) (node (lf 14161240211) (lf 14161600707) (lf 3514795) (lf 8855464075059188760628)) (node (lf 86322065875085) (lf 5302214727) (lf 3424627) (lf 9150593976835685220424)) (node (lf 101166882275464) (lf 794715) (lf 1117002667811340360) (lf 8191029983444245594120))) (node (node (node (lf 1155211) (lf 101165807829024) (lf 1155211) (lf 1155211)) (lf 16711622839) (lf 140753663541424) (lf 8855337961075482624028)) (node (lf 12147990677) (lf 15369543813) (lf 3227927) (lf 8412697182392592056374)) (node (lf 87046200935750735069642768) (lf 1728595) (lf 3539327) (lf 9150593984532266614870)) (node (lf 7449468971) (lf 1843297) (lf 123154363039840) (lf 999900281473581064)))) (node (node (node (node (lf 1597573) (lf 6051207677487115059220) (lf 1597573) (lf 1597573)) (lf 16174686353) (lf 6778806309) (lf 8486313005409049673752)) (node (node (lf 1695883) (lf 891813892698193962) (lf 1695883) (lf 1695883)) (lf 12819284142) (lf 8523800663) (lf 8855256905078282829868)) (node (lf 18143619768329) (lf 44535120453641) (lf 3359031) (lf 1026940568519524410)) (node (lf 55528894341157) (lf 14967038151) (lf 1116987274648551468) (lf 1080983765792981082))) (node (node (node (lf 11074117765) (lf 7453178242589612261398) (lf 11074117765) (lf 11074117765)) (lf 99517816152213) (lf 1108012517094375590) (lf 8265105198911463276568)) (node (node (lf 11879587985) (lf 8781650087062056714310) (lf 11879587985) (lf 11879587985)) (lf 855787295642878112) (lf 1720444884563640414) (lf 9150485879449511854132)) (node (lf 85232590831888008332066826) (lf 1794251) (lf 3162443) (lf 8412679177889687191624)) (node (lf 12282290339) (lf 16711950537) (lf 109960223064122) (lf 1117018060370149476))) (node (node (node (lf 9740205138888510980100) (lf 891795194960723990) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 9076653869361651925158) (lf 15973761194) (lf 8855473066865280729112)) (node (lf 10182728842672787832836) (lf 1613893) (lf 3211529) (lf 9150666023434607001652)) (node (lf 846763051944411276) (lf 14966972619) (lf 3424633) (lf 1026930674659786824)) (node (lf 11611234467) (lf 53332690034775) (lf 1008923973335646294) (lf 720650712538939400))) (node (node (node (lf 9887580933094851559428) (lf 7453340377673756033056) (lf 9887580933094851559428) (lf 9887580933094851559428)) (lf 16711622837) (lf 811059) (lf 8265123215508996046876)) (node (lf 30238650343447) (lf 98530627489893313900199942) (lf 3408153) (lf 8855446061760190873654)) (node (lf 10805813393) (lf 1728707) (lf 810731504870522904) (lf 8855473100950141190230)) (node (lf 11879702695) (lf 1585320401457250336) (lf 1117018061242564708) (lf 882780299124572168)))) (node (node (node (node (lf 1597587) (lf 8191075026037589147668) (lf 1597587) (lf 1597587)) (lf 3959873587) (lf 125909249589412) (lf 8412535036313332006936)) (node (node (lf 927837190414745734) (lf 104465953325118) (lf 927837190414745734) (lf 927837190414745734)) (lf 12819308721) (lf 16712130775) (lf 8855419034664868462636)) (node (lf 1261025489527685128) (lf 4899512329) (lf 3522871) (lf 1080987063388209210)) (node (lf 12148121765) (lf 1843415) (lf 1035926879402246196) (lf 9150612004428334268512))) (node (node (node (lf 13221798021) (lf 720658409120333846) (lf 13221798021) (lf 13221798021)) (lf 846777897163456660) (lf 8121016421) (lf 8412697165899917639704)) (node (lf 10134659219) (lf 1153024871049330848) (lf 2105593) (lf 8486484157588052852788)) (node (lf 981870491076804746) (lf 13557596300) (lf 3490135) (lf 963880279876485192)) (node (lf 12416508069) (lf 1794139) (lf 9060728890) (lf 7305541231908302716936))) (node (node (node (lf 13490004101) (lf 7453205266386399789082) (lf 13490004101) (lf 13490004101)) (lf 9076653868811560468630) (lf 69826572574823) (lf 8043600157037493141532)) (node (lf 12147925139) (lf 15369543875) (lf 3326217) (lf 1026920777309962294)) (node (lf 4228128799) (lf 16040845519) (lf 3187075) (lf 9150666034429723279432)) (node (lf 95119232770189) (lf 105784551419033653416149022) (lf 1117010364392734806) (lf 8191102041038283653128))) (node (node (node (lf 10537246853) (lf 909815091028377632) (lf 10537246853) (lf 10537246853)) (lf 1414164371814629402) (lf 2023635) (lf 9150566931048665137180)) (node (lf 84023517546408279781031942) (lf 127007486189767) (lf 3211553) (lf 1026920779055136822)) (node (lf 1008894837687255184) (lf 14430134419) (lf 1026904286984699928) (lf 1117010363788755030)) (node (lf 16040452267) (lf 140752589668512) (lf 1117024658043895920) (lf 5903633720499123699724))))) (node (node (node (node (node (lf 548869) (lf 5903651734897633214476) (lf 548869) (lf 548869)) (lf 1450159) (lf 15369789603) (lf 8043483061248158040088)) (node (node (lf 385055) (lf 891813892429758502) (lf 385055) (lf 385055)) (lf 12685058205) (lf 135255098540210) (lf 8855464061865049227292)) (node (lf 963853893275631750) (lf 8486430125394151096454) (lf 3309863) (lf 1026930672914726970)) (node (lf 12013838499) (lf 1761367) (lf 83571944439832) (lf 8855464095949909688410))) (node (node (node (lf 4630585349) (lf 101165002522644) (lf 4630585349) (lf 4630585349)) (lf 12148170899) (lf 7449927719) (lf 8043681219631762702360)) (node (node (lf 3288604689) (lf 111063023091786) (lf 3288604689) (lf 3288604689)) (lf 12685090993) (lf 1117028512710705334) (lf 8855256909476329340980)) (node (lf 10268876937) (lf 110514207752328) (lf 3547567) (lf 1117018059967332410)) (node (lf 15369281669) (lf 16711868617) (lf 900819990092513334) (lf 1080987064327864416))) (node (node (node (lf 581639) (lf 855785094336987158) (lf 581639) (lf 581639)) (lf 11437512780695877238806) (lf 8121098341) (lf 8855446045267516456984)) (node (lf 12013723795) (lf 14161584323) (lf 3195139) (lf 8855446060660679245876)) (node (lf 18143888187405) (lf 5436465227) (lf 3424613) (lf 8412724213885960978504)) (node (lf 101166882275492) (lf 122060489244826) (lf 1026930675263766600) (lf 828744803935240200))) (node (node (node (lf 221195) (lf 882806692772347936) (lf 221195) (lf 221195)) (lf 12416639129) (lf 1080995317645164718) (lf 7896107269240841109532)) (node (lf 12147957909) (lf 13490495621) (lf 3293455) (lf 9150485880549023481910)) (node (lf 18143888220177) (lf 53331750363153) (lf 3408255) (lf 9150566962934502342742)) (node (lf 846773498580074636) (lf 123160269373646) (lf 1035951068658057312) (lf 891813890416492552)))) (node (node (node (node (lf 1106053) (lf 7453205258689818394636) (lf 1106053) (lf 1106053)) (lf 16174686381) (lf 1859779) (lf 7379508360984463310872)) (node (node (lf 1433745) (lf 1071957877524906022) (lf 1433745) (lf 1433745)) (lf 69823216705591) (lf 8121147479) (lf 9150620974244193681436)) (node (lf 1253401) (lf 1646665) (lf 3424565) (lf 1008923970718318650)) (node (lf 15235113123) (lf 12618104422856248672278) (lf 1026906486007955484) (lf 9150621008329054142554))) (node (node (node (lf 11074084997) (lf 5903651740395191353366) (lf 11074084997) (lf 11074084997)) (lf 169328347856932) (lf 1108016365720846534) (lf 9150485864056349065240)) (node (node (lf 11879456909) (lf 1071978769453793374) (lf 11879456909) (lf 11879456909)) (lf 17248493745) (lf 2105533) (lf 8265042163909842763828)) (node (lf 6789122479188201341064) (lf 1695947) (lf 3227975) (lf 1117024657037197370)) (node (lf 10846928735012479320070) (lf 2040009) (lf 1080963975187660854) (lf 1035953267077333092))) (node (node (node (lf 1630343) (lf 101165136740374) (lf 1630343) (lf 1630343)) (lf 135802505322663) (lf 16040878251) (lf 8855464059666025971736)) (node (lf 7748434236364146507923) (lf 15235342531) (lf 3547567) (lf 9150611980239078457396)) (node (lf 88521223348365) (lf 7449731147) (lf 3252619) (lf 8486529204579442917448)) (node (lf 101166882259080) (lf 745501) (lf 1117002668079775816) (lf 7305604282303086018568))) (node (node (node (lf 1269899) (lf 999900283084193824) (lf 1269899) (lf 1269899)) (lf 1515701) (lf 16175186096) (lf 9150485866255372320796)) (node (lf 12147925125) (lf 15369543813) (lf 3277079) (lf 8855419040162426601526)) (node (lf 10625756950164884652056) (lf 6107619411) (lf 109960223064075) (lf 8855464093750886432854)) (node (lf 4228243495) (lf 6510338081) (lf 1035953267681312868) (lf 1071957875511640072)))) (node (node (node (node (lf 1204359) (lf 828744804740546580) (lf 1204359) (lf 1204359)) (lf 1466419) (lf 1603336999258325028) (lf 8855247886883911794712)) (node (node (lf 1433735) (lf 891809488611885104) (lf 1433735) (lf 1433735)) (lf 12819341497) (lf 8523800631) (lf 8855337969871575646252)) (node (lf 18143619751945) (lf 4899528713) (lf 3408183) (lf 1117012562409111610)) (node (lf 12148056227) (lf 14967038103) (lf 819754097288069172) (lf 1117012562812010586))) (node (node (node (lf 13221601413) (lf 828750302432985110) (lf 13221601413) (lf 13221601413)) (lf 846777897163571364) (lf 1108016365720617126) (lf 8412679151501408124952)) (node (lf 792721505079361672) (lf 1153025970829459632) (lf 1720444884563640382) (lf 8412679166894570913844)) (node (lf 120407060603027) (lf 13893198019) (lf 3195211) (lf 8486466154184659615816)) (node (lf 12282355879) (lf 15101141145) (lf 117656804573242) (lf 9150666050922397696102))) (node (node (node (lf 9740205143287027277830) (lf 8191246163922941165590) (lf 9740205143287027277830) (lf 9740205143287027277830)) (lf 9076653869361651925142) (lf 15973564586) (lf 9150620972045170425880)) (node (lf 10268876947) (lf 1459205866317692932) (lf 3227913) (lf 1080962875072053300)) (node (lf 846764701413179532) (lf 16040714443) (lf 3449251) (lf 8855473093253559795784)) (node (lf 783720904639398026) (lf 69825498701915) (lf 1026938371845161046) (lf 8191075019440519381000))) (node (node (node (lf 95118293082253) (lf 855771895499833376) (lf 95118293082253) (lf 95118293082253)) (lf 1515673) (lf 679987) (lf 8412697168098940895260)) (node (lf 47832447000599) (lf 98531217785703672605851654) (lf 3490073) (lf 9150593966940080570422)) (node (lf 15100813469) (lf 1728659) (lf 900803497418096664) (lf 9150621006130030886998)) (node (lf 12819243183) (lf 17248821471) (lf 1080990363466727526) (lf 7453376393276635529224)))) (node (node (node (node (lf 1597603) (lf 8191102047635353419796) (lf 1597603) (lf 1597603)) (lf 3691405347) (lf 125909249589412) (lf 900803493190123544)) (node (node (lf 1140957193) (lf 909835988728627270) (lf 1140957193) (lf 1140957193)) (lf 12819308705) (lf 16712130743) (lf 9150566939844758159404)) (node (lf 88520954929301) (lf 5436416009) (lf 3359035) (lf 1117015860944044090)) (node (lf 11611185285) (lf 1761481) (lf 1080962875676033076) (lf 1026943868799320160))) (node (node (node (lf 1105927) (lf 8191075027137100775446) (lf 1105927) (lf 1105927)) (lf 1499191) (lf 6913040457) (lf 8486484142194890063896)) (node (lf 10403094675) (lf 4765294659) (lf 17248952545) (lf 8855419039062914973748)) (node (lf 119857170497674) (lf 1654924) (lf 3318163) (lf 8412697192288196706376)) (node (lf 11208532105) (lf 6376087579) (lf 963880280480464968) (lf 828743704423596040))) (node (node (node (lf 13490069641) (lf 891813891624452122) (lf 13490069641) (lf 13490069641)) (lf 12416639157) (lf 16175194343) (lf 8412535038512355262492)) (node (lf 86321931657349) (lf 15369543875) (lf 3195149) (lf 7896107283534492270646)) (node (lf 2080595991) (lf 53331750412361) (lf 3219847) (lf 1080973870188331080)) (node (lf 846773498580123812) (lf 123710025195735) (lf 117656804900950) (lf 7305676339897124077576))) (node (node (node (lf 11611119757) (lf 1071944679627030560) (lf 11611119757) (lf 11611119757)) (lf 1548469) (lf 2023603) (lf 8412724189696705167388)) (node (lf 100615582834835) (lf 127008023060679) (lf 3244321) (lf 9150620988537844842550)) (node (lf 2617548835) (lf 14698569923) (lf 1035911486239457304) (lf 8412724223781565628506)) (node (lf 12819226791) (lf 1859683) (lf 1117024658312331376) (lf 828744804203675660))))))
set_option maxRecDepth 524288 in
private def p14821 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x264607b8850931f12f4256415380da01bc0a9498d8432034c118498b80da01bc0aa49898aa6143448e49878932153249cc07300de24e22adc20903c1132e2658568899f0914267855a930b071415e4153850605cc0a944f789ee15a24bcc28112f1260e0c6818f090d1d5e24984b686170d6c1854751805e018a270c44b088e1d5a099c441088a10f43a840bb82be02ec0994075804601d20fdc07103f60272006c00d09a9010e02184e0825702c409580629303102c251848692ff0d4421282f6821b0314086430786a60c1a4bec223050e08e247bc28f11ed25ee03f815691930d74464497984120af24bbc0e704e208e24bac4bd09610c1e165830692e712ec25843df866a0f7a4b8c373070925be138823c92cf122c2018335078a259c229496d85d20e12236c4c1042611b24b5c27f034a08f24b4c4bf0961259e22d83d30969259613f84b092c709fc11c4961866a0f2a4afc2e9083d25761e5895b817e04e24acc3d3078d255e201845292ab05dc15c4953866a0f124a8c4070041253e26082130579253626084b0929703ac1c24949880e1014010494786e60f1211dc0ed04752516201841a8aab1554255494383f60a521a7c06b069e139a470c8e105060274036815292830b0c190830492230bdc4888054927f102422943e387c60de41e244e981221024274493d819604e207cc163048603e21efc37907be0f1249dc0bf029204e22abc55708cd24b6208892c92730dcc1e542cf859e0b3424342b3850e08da155c2b3055612c249bc47b095924d6111823692670c8c03142a7854e12c2498c403083124be025809c9227118404e48cb817a04322b2c35d09d1157e10088ca8abb100c22c4557881210d22a5c21b04f504d605d81348a93006c0d5454781b2065c0104135879a04d22a2c187035513a610084668593006c0638239035500960ac8143004a245a029c02509d2014a163c2c9058e121a2a1c28302a5096e12d81068a830994129425b894a0952129c25308fe096a26dc1b312260bda022c04509b5131602384c4865701ac195450783de141a02ac04100a9014e02080528267019c09941af808a06ba09ac06702690bde02382f6865301ac19442f5808e0bd20d9c045036503ee02180fa81f3010c07c407580ca01d227bc55709ed14662ab85188a6b155c2a344e78aba139a293c55d0a69148e29385228a7b15142a145398a8a14f223cc56508f1149629285408a53149429c45018a921402006c55f0019131e2af852888f3152c23c400d898e003248bc0a10082245a0c0c0450301242e05d80431215236e03888da837701340dd41d780e2075a183c04f060d042e025810a821b012c08640638092018a040c06d010104260258108820f012c083413980de04e209ec06f02790c2602783088617013c1854305809e0c12466c2cb1199245e48b8052820b012c082492d881e0082274c4d50abe13a406a48d38986234a1fcc3f902f90c36027830c85770f9c1f4837907950ad615d84af056913e62ae84f89257049c0a8492986b210e20d8c0450361139646783848113139404449118a56134a483c2070139153e13582548a6f01b4039833e86570b04195418183d60602297c55f0a6d138e05a817c89c3022448880fa800f022427084e30aba153c269852f000e0bd229fc24d0529141e0b080670a0d001e00380548007090c00145078176090c07e44e789c2022226dc4e70361015e020805680070104001853f0a0e06bc0048005120d000e02084db09e2000a493c18503c524960fc846a922f245c0b5492387060c9a2b0c5670a43158429045558aae15522b5c53d0a8a15aa490c21b046123c6478822e923f12541ec84b8923b086c11745138a26149c2ad84aa92370874147827c92330d741f344c9815a1322282c54f0a09245e27f84d78a9e135a487c11502d503f60218089122203f228fc5650a3d233e01688ce89bf157c26f450382ee0af2264c06d00560202262c5030a0e131426484d30a66243a48ac4e30111243e48780549227141c29f85328007014c00180f889db153c276491189da153c271450989921422487c00705ed243616e841889d7157427548fd80a6022447e84d29217057c07c49098aba140a295c55d0a5504ee037813a83ef0a540fb82bc920f03e402984eb0aba134a482c55f09d1240e2648506920305dc1fe48ff815205aa273c507011213242734181830206ba47ec55d09c123ee047829484db09b425648d7834a235a09fc06f027d14761098472899f133c28e48e18506238247bc4d111cd158e24588f709a313442b148f98202096247bc48b097123d610d88f3895608c4478c5530a1b158428644d189a2154425548ef844608e2476c0d1046123ae24584aa91d3061c01048e7892e12e228ac5650a2923962b185650a15238e10c82308a9b03dc12244f78a9a11e2266c4cd09ed132e2658519048914ee2b2853a8a1f155c28748e182ea01e40a948df8932237607b838e91b707ec0eb48d9866a0cea46bc26f11ab09fc11b48d3850212c2468c09102f9233e02480b1024a018a277c54909dd062604a80990041061e0c38189090d233602783530609232e1ae809c919307e423348c7898612c2462c2890961230e14184b0918312dc45fc551117b15942b148bb891e12aa45cc491095522de1ba83770041) (q (ReplayFast.packedGroup 6 0x10be250842e8927000c2e24437843223c21fdc3cd0c790d26140834887f3111c22586b287ef111c225866c87e30f643b243ef85d6252a1eec48b0aa90f061408974872b000c2e6436585c626621b0c49308ba12d21afc37d090d083610681e6869308240f3432b81e60e3a18ec7c111710b2617681a9083d0ab61718326855311743ab4297800616620d0c1a10835080e10482b483d7000c2c641e9892e23da0edc1a30a8d076605e82c8815b01b405641b1887a1382012c117004905b61a6832a829709fc4bb414784de25aa070c0e1133d00d601a81aa828710b4002413d86ba07f404e413386b20e544a0412d890610d2002c005036104a622384410e4504462248443089a1eb207ec43b0892111c3ac40fb8ea604cc3a740cd819a0f02056c049015a157a053c373078d028e206802080d30d544dc4053881e0ccc2294043830606ea005c0370101000e02580490016000c02983130f95002e02988b3014601a400580fd0086044c053804905621f52053c11309620aa402487d48087029c00180fb07560e8402188aa81fb029c00580d1061e044407e83ed02520eec2c183f3086d04a607e83ed07de22aa07ec00b0222029c2bd83ab0016044407dc0a70b06029c17484368157134425a40a784ee01a2051c313000501a6024805312221faa029c3170005010e1c585788007010c0278003063e2282001c00b0086014c156806902260a7c034804f009a0c7c4488897116207a4051800280d3013c025806881130c7441540538086014c027831f10f501a618f885480a701a404480430016012c02788550172045c05080528113002c02780170282050c034813910c901a618f8043809e012400587e707f602ac3e980430ff20fb4024804f00961f240ad80b9022203ec27684ff09e6149400b80a902da0a5c0a081430f9e04f41de84b107ee1fec1a483dc80870124027804b0f92002c3f383fb01561f4c0ad80b9022203ec27684ff0ff202a4034816d0282051c02187bc80d30fc4094404381520124027804b0f92056c05c811101f613c428484ef009a1f6c046803f001e020402187df014e076c1b283610fc215c40f48088808702a4024804f00961f240ad80b9022203ec27684ff009a1f6c00b806903d6010c1af89c102d9029e046800f01020764026804f00921f6c0ed87e103d2029c10140ab809e012402587c901721f0c3fc8049009e012c3e4829f0fe2058c02687db055a1f840f4824307f202ac09680fd0a0e01943e7814b0f7904b609687d706be0d842be85e88f8705dc1fcc12d009a013c02487db00961f24046801707f21fec156829f0fc21fc43fc80ab0692141c3e143fb8092013c4dd800b00961f243f389c302221f4c1fd89c4938726ec4e183fb009e01243f389c5855212c24e1c9c313760eac2c189c7097e27124e3c00b0092013c3f389bb07da1f4c3fc80a9052e12c24e2c44d0b01270e1d689ba852f0124027804b0f92056c05c804d0fb6270c0b684ff09da03e414b49c3809e012400b81411383050c3e14297852e1fc24dfc2e9083226f624083849377012402787e71376013c02482770fcd26ee1c3830f04f20eea4d7c3bb0fe70dc41c2431186221fca459c04f009226bc3f9c8b30fe526be024831091670c643fc431186260c422bec9690af920ae18f88b2854f0abc15347f587aa177a001c16300051f0e09c87ce8017002c3e1882b00920c4c3fa482b8f86002c02780490ff20c641c187f28f870c740058383009e0c7c18b88b28f83154c28688e28017002c02780490f820c7c415400b862e012400587c292db005c00784c1096225944d748fd8802106a3fac38306230c443fa457d8fae253221bc44b0af910ce21b847b0865219e01188fc8fef212408a886682530c4c024804f02520c7c3f34129863e04a21f9c37112d90d9e24584b4853b0cd422941298626012402787fb0fee0d7c1b3809907e6043c094812d0f821f4c14e838707d10a76024804f00961f240ad80b9009a1f6c02181ef03d21fc414e87e08fef0124027809900d6019c3fb87cf13730f0c1f343f3809e0c4c024804d0fb6012c3e4835f06ce0c3c455808d07760e1c1f987d302fa0a7c3f88163048607bc28387cf029605243de87c100ca02e407e497b80fe0d0a2cac5950b4606542f94911809e012418987e68017013c02483130f8100160058005122122ae13c897b097a0ecc1d788ab0aed26c60258049136125ee4db83af12f526de24f8269131d25ee25e89b704f222ae45584ad12f60c4c4d549b78b4e26dc025899d04f225ec42849b781ee16fc24e899c936b0a2c12e497b813212741f448ab813225ec45549b1903626c43df804b009226ce08887c69363012c40d80490fa1206e40d8115022e205a40dc81b022620da455c279115526be14180f0935b045443747d7811a0a0c0be47c5809601243e687d702221f1245ac429084e22d24d5c04f114525ee1d083e88a730a244bd451b8a72146a4d4c04f0096012442587e7022a21a2262c04d0096088c12c41b1898a06c24d3c17f03e206c2015c02b015a018a29fc1ff0a7d0f061e0813e934b0dec1688486823f047c08343e3865a0f8a4d1c37113431294243499f84c625f24cec279131d266e19a83409333100420c4997851201fc0f149958936263a4c9c19d04790f26039806f0791) (ReplayFast.packedGroup 6 0x45e0898117107d09a615688ab0b8a043c13489b10fae25d225ac2ad096a14642e344b58772043c0688097055a013c026804b115618042d1849508ba16c42dd89210a1622f448f84b50516116c12e8483087217e41b0896d0bf916e6027804d090616ec490850b117a12d422d842d087217e222ec5a3043203dc22e8579892a132c48f4231809608c44c885b08463168c300804d0096094c12c828b042e08c448f43b98af216e415688ab077217522bcc2ad0b0615e445545eb8bd622323e5c3d10559146600185188b730ec41ca459990a226b43f64489800616fa04bc5b90b32025c23e84890bbe22ec00185530f961742244c09713561224055845b009a025c25485b9094e013c21949ab8912025c026804b0a820a2c2b144898b320ab404b85b9091211f44d585df000609144e387dd84361f7447949ab855a0f6404b85b90b3211f400188bb135609124fac8bb1357154c3e5c50d0f961f7606887cf85c20e123e5c9210b7917b61d882968b33025c15685b90b360264027804b07d216941ec859910ae17b42ba80f7135609942cb45ed809a013c449804b10ae158c451824304ce165a2ccc2ad0b72166c2d283d901320fa404b804d009601242f687dd108a166c2d283d9062e16641d8857501ee165c05584a3084a16722f6c04f009a10a42ce843308b602aa2f5c04b0486214204bc5b9055a025c2d1859b0bcf22ac1ec85a48bcb04c448d45e3855a178c1ec83d70ba5175600182448af3161c1ec8578812f16e41568003012e17364558519875e09162df83d90ba1025e2dc809704ca16c413b8583043217742d880f7055a1224027804d0c02171c253843308b612d42b48519048a117614785ba812f000c2e685b90bba0ab404c8097009617242fe83e90c02171c42883b10b0603dc2d884a30bf2119c22e88ae8b93013402482130399171e30083d90bb917162d483d90b6516e62dc849d073e0e522dcc4a1000616e41cf85c88b7312942dc800309120e7c2d382190b8a1f3c3f945c5873e000c174843d0b8d16e61cf8296855b000c2e282ad073e17522d5c04d0096124e241847b04b1009e286821b0f9611e2006c02700190ab624985eb091e013c02684ab0aa222f415685e70866116c2dc85ab13ea0a2c4fb45b9809a013c15685e70866116c24985b90bd50ab624985eb000617140278049087a0ab42f245b98bda22c414785b893ef12dc2f6411d814a02a408e400d801a0152249c3af092527d6027804d0096128c4ef848304b9131625184c493e701fc1a0494f84fe253a480c4c31201047e05e811e93e300bc47449ef805a018a4f6c21b041b034c479407780ee08324f5c2e9126127a6036807306810f262578472857701bc03982bb079103fe07f825893cf130446149e58802278e25181b90fb52436202890c93c3120c23d825693bf128c21a49cb852e0e5400184370b4d26ce1b98377027d2606203819b08351d663ac89cb0f05206e11189808f7f206c3e889b30f7d0d7e250835e858b01cc16249dd939a2682448c47d112126861bc89a0820b031408242c5858a00824edc2010529060e1c2839d08fa12141bb88b7075a060c4abc10704b11fee3fd83ca830b100c4ab8459030a274212dc25b04a5133e24584cf11d5276625189cd090d275e16189ce93ab09644e9c0c9090d274622c846303ad036606c8020939f08941138020939b08a411580209163122c45840ab891602aa4e5c3d90ecd1fd609b83ca8bc717b43fa85e291f312941be822b090d190e25288f88c7304041294635890a0952319c6330c760f6c31a40c38c860f5431c40c18182030c24349c98436086436d49c78b720f642db49c58916123c3bd49c38916124438149c1821a0542368c43d088e1b424ddc2c3061126e636a84490d6926d60e68751038d1ede21f87b68a0f125428348dd87b623724a7c26f129d267e4a8823691bb0dbc46e46a18d42065436a48f7887e23da4ccc4a1090e028e20580a28a6b0b8419d450f86ea25aa283c53b117a0dbc1ed838f097203cc4da44758ad60e3a1eec4c10a0d0b5648f83dd0ad108ce29a850f046608bc068847505aa0e124bbc8b712d70b6c1c24951832e068c0104941894606e420582fb086910be252842e924b0dec4c0491180fa055a47bc78d082f09e44ca42d585aa105a478c3cd0f2918ce1eb83d90c6523b61e6878689eb143427a48e585f20b4a460c2cf061922ce04883e891632304255489786de0f5446f489186f21f6a217c26b11f10bfe17f842e90cb128c17f843490ab125c25b482b865a0cea3fdc35507d11fe600185768fc30f343204199880e066420f423191ca08c2256c48b11e506f60de84ac8a8f038c2a347df894606e420084308f970db423b87ca8fb710d4218830586b60c123e7c0d111e51f2e47683848f930ba44cc47c389920c9a1f8c3d707e11f060e084328f7b128c20684868f5b1e241e6879c815f00cc05780808eb30f6c1eb876c8eaf1d3c3c183cf0d051d3e1e683d10cf91aee35d83cd0d851c8e37983cd0dd919b61ed87688bd3101c0cc841a8afb1284243457b807a15c601c83848aab130428e454782e6055a292c3d909691426210841b05da2542283c213056d13ce492847289e3128c12c44ef832a10de21b88b8842b085404e449f897609b624f826c89c30654268c219045d))) (q (q (ReplayFast.packedGroup 6 0xa3c473430587460ec44668309060a24fa374c49109161ba23dbc7590f2d1ec606b80e5004110760d2841c8a4b125429245878662161a1bcc15b06f101de14180768c87120432141b1824e06c202ac02300a90e2625083888ea301244f8466b84562752325c44911ed190e1bf88908a0b125446e41d980220762276c2290f79085616182148087010c0e640f9807223a2004c4ed0a0a002407c463985320a8e15184b086a307c41a845d181d6036c051436d81ee1502195c36d065617122a0c28f043a15e226dc21d130d10b60dc8540837b126c20088fd037a1f6a032c0650082027c433435186a210b426d45ab88b2114c0fe84668b37130c4b2456581ee13d22a1c1ff037513a62dc848112c10f0e0ca8249931223aa100c5b30861006610080190529083e22484470ec10066141835d0032231c1f440198a860a0c0ab80bf027e00642cd806f094a25342b284e91342092c124838913ba00b401c81ca8033150c1418157040200644db82948033013c026820106ba174448c83e9052a12942ab84c112da013c0268019050608041e1829504ce0af42d589df0aca083c4e845d185160f4c1d48003072a158c2e8459b8b36157a31ac373066a25741c242e385c61082319c04f13ad18060da86428bdb09ac0db82930c7113d6069811909ea238a088c7590f5103ee07d81110bda112c22287aa8bdb04443d8841302221eda2f5c01f03ae07f402945e786e20dd44f1420b8982082a231c4631225107620e88d68bc70bac1c245df84fe25ba12fc27f058a00e412f4473837210ca131c22304c6190a105c20b08e5175600e801501e1174e2e287ce8b9b0b841dd45c791a20fa22e2c47d090a095a2e1c4c305062552106c219041908ee143823a899f0a3c10e80f7099d16f648d828f026225642b145bb938204ba2dcc33508b116de4bb802080fb01f417583408b67120c23d8254828b20c40a287fe836300b449940fd84fe097a07dc0fb036203f43ae45af88ce0d5c22c45ad865e24fa2d2c403083d0486090810689e70c5c4bf434b85820ca20d7c34b03e6245205ac0b5125d031e06389d2801300240d740438086073a230c8b90df90de6050890e859b0de44a942458fee1f9210ac2cd070902561f38095013905fe25d846b08c213cc239824502fe0852122c3ab0b4a22ac1e982ad009e012c00185d1048a0f5c1cd83790b85169645583d308fa12744a985e28afb0dc42be459f837207322cec06d0b3701bc2a142bb850e03b44c54095812a0aea2cbc1131041022618b808882ff025449c817e883b120c20e412d88fe04b21f5c0f710290e96039807108b105fe1f383a507d501160bf81ef0089162617489bd12bd161e00e837f0aff04e41e5457582e6038c29c43e1865a0f841e2455d80e201cc2ae453d865e0cea058c0b10ea1030e31980c30c95030606080208a3309644ea89a3020d12e6058817c88eb125423a84b884f70a3c10e827a89ef0cc416944cb88fa18d20a1c3510285015604f8054896b099423bc1b9038d0e4623b8390895f006c07844799306075a22ec98311b510e60ae8832800b10a400242f785820d3417b427d843a09f2215c8870486226220dc66b08921a32062c0c5020d0d4e1a982cb06190fd632983ad0f3d042605e81088773039c11e438f871227343214275807a06aa11bc275034a0e3c11b84af126e106a1c7c48308350e26205830308690d8627b84b885eb06e4251840908610b1613f8268853f09fc148c1a504d1097e12f88ee84d3097c49a425d807a0b1210bc3a307d1068624b84cb11cd063e1a682c105e905a60eb818f08a50476152829b0961045620181a08133123c47a4097812e0ab4027804d0096045413488bb0aa222f404c85a507b2247c055828b08b60f442c4811d0b2e097424184390b3a0d844f3859e823b0264156811504d216942f6857507b222ec2a8853b023a11dc46f4099822a09a404b829f071205a415688bb0aa222f404c83e905220f641b08217015616bc22d846c852309942d94169855a09942e285b30b5a02ac22d8168842f22ec2a888bd091e013c026804b07b2247c055828b08b6097410b88b505210e2604b811504d20a7c10c838f04ee0472148c04f009a012c449884508560e2423c411d822a0ab413483d90156116c45d8551117a000c04c83e9009e012c024811d02d215fc1b0846d0b0105a6027804d0865047645d8551117a247c14883d90156156429e84cd0a2a123c07b82470f9a215c2148351000a04740b483f4871f045413480030ba20e3c1d88586871f000c2e888bb0aa214ec24780f713ea0db41b985e3071d0a7e15688bb0aa222f4001809907d2012c1dc829f0ba20ec42c380f710a2178c1b989f487730ab4001848f01320fa4026804b077216cc2e882590b7a12143ee43b99176154445e804f009a012c1ec891f0156228c446828b08b610a412984330b590a7e02683d90bd6247a134c1150b3609a406885df091623d42db4269800616fc15683cd0ba608c61b987ce822b04542ee8117915614641564115855a04542f385a2822b0ab400185cd07720454156845d0c01045625a83b901320fa404b82ad009609a42e385b1022a045c1328850822f012408982650fd9045608a8601092a013c026804b105a207c118829f0b72097208ac04b0f8a045c40e81151031) (ReplayFast.packedGroup 6 0x10d61d880fa885703e41c2441d844603f412080bd04b10fae335895687af06e443243bf894606e42cf8431040e119429b81cd042202721cac4a9043a03ec15f83bf089a0e521dfc4a3081206e4218845b0f6602ac1e983d70f0e190c4a942bf8e8e11343cd421d843a0afa1bdc3d901550afe33f83cf05c218d43bf424182aa0b1210ec3d1079a0b8431a867682f30dec120404d88be11b201ec5550079003e0bc800e807b01343b086e70e1a00f433783cf0e860f443a683ad073a18bc39d81a181ee087414781a1130d00f6026870d0dce1d4c3b0803d0d6a0afc026870d0dce08741df8760807b0a0c2e780ed047609bc4b18385047a089c112803d03f50afe3a1827d0a1624740c98081057d09f614788bd0a3e09f447343b581ee15e20d0c5170342148413ec3d3076a09f21dfc28f079a1d341ce83ad0e7618bc07b83db03410ed609880a683d30a3c282851b09b5013602a814b009a0ed422383bf0e9623ac0f483cd0aa60f4c3a085210bca029a1dfc3ad0c5a133c1ce8738876b0a3c1da874705aa1cd41b888eb0aa60f3429085bd0e7d0ed61d68629099e0e7439a428584de0a12107c3bf03d1013602686e082971d54107875e81cf039c0a543a786e209021cac3d10cd10e3e1e7874086ff029c31342bf857e1ad2027c289009d0d8e0e58363038d00c60e581c700620d8e059806280ab0154386430581da207a16bc4810bcd0afe0ca8698839308440e442ad87a219ba001c003104104f6001813c854f000c416429f80060dfa14bc0030fb503e600180f88477000c11d425d80061ec2122c0030ba1028e00180a28483000c4cc423780060e3a110c00308c5087e001825c83f7000c2db41eb800627620edc0031291025600180948393000c48341838006060a0e1c00313b905c600189ce82cf000c4e6415580062542096c0030a11046600181fa822f000c47040f58006076a06cc0030abd0276001809c8043000c01040c7800622da04bc28312e5023614189748103082442240558e0e111c385404f80fe0792026c6e5088e1b9a025c07f02a9012625083ba807f121c011c0031259005e001899e801f09dc15a400d800603a406c4007817a041a002c0c7020d000e0018279000e001400183a10911001e0028003076a000c1d389950bb2172411b85db0876175a002c38700060eac08b4003800600340028007107e1d42003c00304de1d42002c2e10007003414188c703920a9c1ca81c9042605c40018581089a15da001c003039218e41ca800d009a012c02482530b4e12440028847110a1f8c2cb8241022603b44798296800b012c02681c90426172c156804f0092001c42588430f8e213c0f780a506c60012003c171055a012c02682530b4e0eec1c3856f0392084c2e5804f009200fc21580f504861f6444580a506c6001c14685b4801b00341ce82ad073e07aa006c0550392003c00b8171001a03c40118171001a020404b405582e2003404b805501030ea43fc405580aa09942d48003001a025c04083a90b4d02060018167041a1d4414b4055801e005c0b8800d01e20724104804b0b06164c2ee85a301a601540408265072a0b8c2d8859507d502060b885830392013402589b102ca0a8412985650b6101560e481c300470aac4d8400d8392084c027804d04de00340a38963025a008c0e4826f04fe003411e804d009e258c0968304801b09bc0e4800d053e0b1426283050392084c011c5fd0bf217ca006c171001e09bc04681c904120204027804b0092000c00685830bba16c41ca80f710961f1c3ff802300aa135426382e110920afc16b400d8b52000c25585510ab21454266800d0b4e1f2c2c5400d82e200342b987cb0ff1003600180d104de09fc20e8119001a059e1d4858c8233000c0b2811901ee0ea42df400d8986000c068803f13520ae41d48383051615bc2df8245130e03dc15f8221043e046408d8167001910761568383083a0f440e482130b22111c2c74305834a084c18284350bde0c1621e84470bed05c618280e702e110d610981a50be107262818435009a01240e481cd032609944e545038ea210d6026804904de07320b8c5df034a10d20b7c4c30506140a041c171010605ba033c06b00ce20d22f7c4410bdd17e621d85f8908b0a2403f81e68ea30e7c3a841eb87a207aa41fc0ed050e0e142428238848b012c0248244876b0ed41d3809685cb0b944984833853a12044a947cb87521f2a3a8c3a9012d10d60a58305875a0e8c04b414b84ee052c2ef8537090a11fc241822707620ecc41989510ea20c1402684348b53123c24885a8886b073421a8839842603ea419c14b090a25aa23cc74d08921e920fec45308b207f423c401d803a005c40f81db04d120be39784490e1920b6037809c8dd3123c3744821916e0e121bfc38106fe008221cc79b0ede0f643d9416182c2057c0ad816310b5058621c815902c220e221cc439105d165e2cb87e2850b0a144c9413d80e204f2336c66d0f3d0306024802d0181207e130897c847712141ba837712a208ea40ec47f090610c2005c33f00160cea40cc193123906462088190902b0f3c35f461187a218423f2c67f079e1dfa235c45f08d51f6e4e680210822268a0f0c06d03c11f5e1e78608819f040c06747cd8e3a110438d43f987f226e21fbc3f70d0d1f16147891e8f7b)) (q (ReplayFast.packedGroup 6 0x9861e8865a83cb01c403681e484b3205432d420d841a08e2124c0eb01b6076a0fac1f5037503be4af855d01de1622106c485049104b6486812c81cf09fc07341f1892208320a1c1f10285055e30e80d30cbd039e137815701cd08ee07682bb04de08ea0aac6ef079a1bd2081c223094609840dc8259020624940aa4287834600ec11e426b879a09561e88676847708ec12a4269803a055411e425592d60032124c225003a178c0b8424581ee0e444c3401784de09fc242837706ea005a11bc66507a21c62118c28304ee05cc2dd42018d020f3c3c0403587e200d202dc39f05c2016c29a40e985ce0b640b8400d81d2068c0cb800c81d30a1c159823d01d205c2006c287001a05c411c40e185d203820bbc4a90079055e0d283b8829704ac15a408981120c42013c371079624f401341298cbe0f443794113921a2792070c9bf0842036c07041018986230a07fc5e9034e0082079c29304a503be20284070039038648685370832120423d842a81a312fc28e40ab880623e2007c9eb001d026641583e880b70d4c3e1834280ab084c1e4400f8aaa003a01bc2830a8d00d6336877e8063047c129402786e6121a00ec0ef0401003e00e845f001d007600784a5006a112c2548537037209941c4841d08c6052c02a83f90916007447582490aa615440c984150062009a00ec2650372129429b842f046e120c02d83be801f003c0808036801f00d42238037089602ac00781b9094600d4223844b095214dc132809902960fe420e80d102261d02007c01d006a111c4e2844b0952003c04c862d13da0152068c36f094603cc1ed848301a1003e1328037003a05040dc84a3006a111c22580ff001e0edc0ab8177071d02661d48036803b06e42518037006a111c254853704ca026400e83f70cb6250420e401d8a6e007407083f8813300d422380370132099401a8447089612a429b80e102de052c02a820907861a5a055c3a90e7102661d483f6806f00d4223843d006e1e841e88035087a111c01b868d006a10f422380370eea1e8401a8099060a1b4204cc035087a111c1e6878d091e12a407d83730fba1caa01bc4a9006e0eec01a8447089600dc3a584a903721ce40a5826b015500de01a8447076200dc25185370372250404c876b0c8e123c132841d0e3a27b4363409987a200de01a844703720ec401b826501321a04055867281eb12140b382e71295034624584a313be10c4178845b071a15ac1b3409984ca128c0dc809908b622c41458005885a16cc00240998372128c29b8473086212041228321070900de01a84470d2600d4223801d0f4e1dec36b87310132034411888f0806b00d41ce803701e9040625483a901f500de09487b302521dbc080864f0946123c01b8687006a14dc1d481b904ca1c944f686cd0446107407981130f0d080606e802082ef190c2bf4157919a10cc1ab8556825304a407a400f8526081c007413382f6099410882b48253113401a812907521cd2094c48f0946113401b8035095214dc0dc826502020ea40a5866900aa18a44f686b10446107408980f30e7d044e321881a82030eb401a40f387b60dbc12a8259051603cc23a40ff845603fa01bc03701eb12a407a80fa806f04043d9876f091e00d429b81b9003a1b341418265098605dc07082b9057a1c9414582930422086c04e80370f0e0dbc1ed836107fe278c18089de820306e42268035095214dc1418265098605dc15c82bd05160a4c108809d01c2052c39a80370e7e0f6c2b140e1850605dc13284c305720a4c07082bc81eb0ea401a40e18422027417e890101b211ca01bc64307c100d601a82bf073e00d41ca879b08821e6400e86c3057e250425181b90a6e1da424782650f3e1c6410d88bb11e609242a880d1032608c40e5877f00ba059c2834035806a0c141ca401d8946038414382230a6e207c00e826104d206e407a82590712041a01ac1010d9a00d422f81010f56123425480fb0762193c25585510a761dbc39288f501a209943d9843905aa0dec145842506560e4c1c2811306420c943f3403583720404366839504ca1ecc392821b006a12b4055824901a21dbc0c98371073e00c41c24035850606e40b9803501c60b5c0a88157070a00dc19c88ed0a6e04dc4a380a30266277a080c395060a1104254810101f604a436587af043612b41e680d104621e12080c2650202113425481b90402118c02a814b0d62086c2568249079a03440c9873f0062190c1c2446388120f5a100c1b904ca04042268395095208040a580ab0e6908060dc826504021dcc35b8711091623d412483cd01a2064c3b281cb06e610d619283848403250429b82010d760b8423140ab894602aa100c1b90946099421a872901570f64055856308b60a2c100446386e613b41c283ef01b6008221ac21b091e25040dc84a3050614dc13284ab11e6154c068850d123a064c25a81cb00ba059c12a8259054203140a84101872a12a421a817304ce040423140358372128c141817304ce01842cf81cb041211b4240840d0a8a00d406f815688db099c03083be88c7113423183b10d6104060dc84a30a6e040411b80df00b604ba231c1b9094612a42368193039601840a584630e6911b6236877304921c42236c1b9094622ec2a9850d123a1ca4231c2d506f60a2c22d881d0a9d117e254839f01f5) (ReplayFast.packedGroup 6 0x96c149811d022d04861418011002a0fbc075891101ea11f4152812104ad02f605e839d11a606e425184090a3208a4335808b012607744f140bd8372128c2048519090a105c05e81f703d60bac1f786350ead07de20483030666088a058c1f7009a127c32b84c1118602c41d4843f0c5d07de0fb81fe82230444016c961026e00b20ffc9b70cb210ec32b41f7894606e420b84090cd614642428221073a102432481ff079a0a5c320830303ed088e16d82d28443105c05e83a9082602cc31740bd817a0eea106c481090a0faa0b8c97106e60fbc06d81710041080619989f283ff0fbc05840bd9282128c0ea81dd018e008405e87ce83bb06e4251801100ba0b9c4ab81cb090a15c205ec22b017a077205bc28302e602da0fec33503f904f64a9829d0b7222cc09e41f785b613da0f0c3730039049e4a98335024d07760dc84f0829f13c405e895680f708a4300407783c20a040f3807b0056031c19283850646036c03b8020819f0df406741198516132a029c2db00a60ccc18540a381460b6c19981dd068101de104828900460d2403b81df05a6053c19b81190569078603881e083ab006c11481b512ad013e0ea804e83eb1204011813712c1049e093845283af0ccc0104155802e016c14188c70896016c209815502ee0b844bd415582aa1304461805a82ab112c209817703ee111c4e184ab0aa214ec1cf81ef02aa185c36386a70d72225c35f4155938612ac2a8853b03ae07d4277815483ef112c20983b102ed04fe0fb82b881d30bec0744117827e14f408b40df8b9a037c0a8407980be01e206fc9b3070902de06f891080f301e410880b683eb183434a869d0a0a1a6a0f7c3a90131065e110847080b7111c225805b0826082c0bb88d3032d016e0f784470826112c02d8177032f02640cb405b898205dc235805a83df112c20981ee81330cd41cf82e10132251a0f7c3a902ed00e601c854901e107ae20481ea83af1a8c27787028013090c00441c7893209120ddc0170a8900260f7800883630dcc4b8893b003906962408249070905e60bc8021090a0c0c1cd41a3867a0cb404e419d84d61f92062c107018a0e0400e419784020f441e6867a82e30a7c19883cb029a0cfa0a5c3a90ead051e0da81b70135040e08186908117008c045412786ba16aa092c1d1026213a2088c3e3066a16aa081c3d10f4903f64f780e6805b1044016408b81160082060c0c1070900b6011802d00e20c42077c2cf03122302049c40f011717ac045402d8046113c049802c81d30b2c17c85aa81cf073c0fa81ca81bb196432b843b0ca1030624083a5018d00d601a878b079a1e7a059c361089a112c32740b18c120f44324404989360122051c40f0115026e0eb8320802f166c1378017001a09fc11c8537090a03a41c2401781da005a018c031056900b620783110312119a00bc0dd002e00341d7802d011f003c3ab408b86661162016c9390b0e090200ec7fb078d005e00e808b001a0ebc25380dd04fe14dc016819704de09a416c8017046a121c168833a8117037413f8537005a065c1378269001a0bec00b82d90346028c1b740898f3a0f44344402f8eb204443db83d50ef900b6006826f11aa11fc29b802d04fe08f40748483044a030402f848503620dba016c26f039e09bc16282070376235411282270a6e003413f826901d20bec193401d873e0036106826f01120d9c13f802d001a0b1407e825f038a06fc467827304c6018c148808b020603ea006c02d003a039c29b800d002a022413f80b100c6023c1088295056900b64a7808904fe233c05881250479007600e80890a6e235c0d2814708fe120c11280c105be107a00ec01d011209fc0ce8209050a079c093802a803b022401681bf038a00bc29b84c906ce09fc00e8239090a11fc0b883890166052c077809b02460e6c2c383e6816702240e2802f04fe02c403188fb056900761b38223003a128407d401d811200b4017853706ce065c11a827f003a0b1c4d2833a805b022413f823d119e00b40e381ff056900b6044827f047a00b4059812700c5088e24e898e811308ec044820d873a0d9a077c307050e0cf2044c367074209fc4a680ef011209fc14880fa81f314dc01140ef8112088c1388366811302241b3837101ce09bc13f8537041a0e644d780dd01de0bf407c8235059d0bf6073826f04fe23541128305040e06ea077c30305f90226137827f0a6e083407781a5011103be13f826f0a6e08340778089811200f21b7c33305a50d7e427889d0486222a0ddc8d5039608940dd42fd85fa15f4113822504d10a1e143863282f30d7c0bc802084e310242be40b1816209c21a9c7250f66193c37c84cf0edd0c160e683050086150c261835286cf0d9c073859b07750d9e13f897483ff07fc14a43618cb21124328435382fa0ad200ec17100390cae195842708522292195c887084a223a190c5af08a90c4622a845700e6008a139c27f04e612f415e4271919e08f2092c271098209fc0e28125056e23bc4ed846e86170c2c169417d811e05f2182c1cd0a860ada106c38305b60832180c38b11490bf6241840b081a007600e823885af110c32642bf87d2026e04d8294824b04944c241db83b6059c4d140e58b9a25c206bc55d0b12257c06b80e503b50aee48e86d885530a3c15442b38b120ba44c081a90005)))) (q (q (q (ReplayFast.packedGroup 6 0x504104820700ce006403b807b00f2019203dc075100d01e602f804102be0d3c0f6816900ea202203bc17304ee21aa033c063021e015c26e852909a613e40b98055028201b40e4834506b2019c43e885d10760da40af813480cf09dc0b9810f00ae134c293834b10d1018e087805709b2140413b814102d60de40ac8831021e015c26c850102820de401284d509be134c295817304ee01440978055042201bc0a681c901b20d644268075100a01744014025821e015c26c850109aa137c269852b04ee01440b9812f00aa050410882070b8602541ac835d004a05840a6806306f2057403a880080c7017c031816300cb01d43fe406390ea21cc02ec2c109e5009613b82070422170c0b9809506ba0d641a2810f00ae136428084d509be134c2938051025e01540a0816b004a053402f805d10ea0d2c439405f80ea204a02ec04103e601941a7880e804b043c02b84d90a0205040b58277040e08442e18173012a0d741ac834509ba14a426b804100aa01740128067107a06bc420405d90ee21e4234836a804b015c26c850102d6134c27c84eb09ae21a44358859004a242c14680ba80b30284052886c80ab01cc1aa81c880a7170c10b401f822a0b942ae801700a6001c05580ff0aba005c02980070156004c00f81da80a7157413280550222157402940558806157413280d70bda01ec088809a808f005c1d68537007f0e740034031807e1d740078177128a064c37284910956154c28684d1006100fe01f83b30c5900fe018870b07561d2c10d875f136e0e84372802d051e0ed2018c0170d6500b62aa8031011a1ce439d802d08821cda018c667005a1cdc39c803108821cea018c3ab07a21cca016c02d0e6a00fc0aa8030807f005c2e0800f0e760ecc003402d822600b2018c4170e7500b600b86ad0dbe086401685530a1a08bc017c19311f900b620b873b11d61cf2013c1a903360082012c04700d60d3448a401d801e055200dc3151131005618f83130fe1004604c83088017010402387e6800f0014172855504ca001406188d3022d001600183a90009000e002801100ba099400389410372059c05e8002800f001400882650006002c0e080070c72094a005c015001609940028011136e000c0188007003a01e200ac265000a00444db800312b60784047400b84ca0014008800300ba06d40db81bf018e0054125824f090e002c06d803e8017017c04e800b0502018c0ef4015837e06d413282b5023e278400a828300ee0f74079401584ca12e415a400380ba000c0da802d0869000e1928002802300141328011094606e42cf81d50412072c0ee81aa80230994008801504120014016801b004a001c013801d0542084c4db8265005d009e01c81ca804b0994003825280370824132801b05060164150813280370824132802705320a840e58121004a078409c801b01bd009e4db826504a603140474011802200540da8005004e03ac1c180db0042072417c8326804f26dc0078265004e0222008c015000a26dc132801105320a8429f805900a9004600a800500220a0c155805982a226cc3e74011800a005402c89b701ca06d41328025020e004417080c080b3081c13288d1016a174a00ac265002a0732016c47d0419005600a824f049606d40028059005a03ac06d80ef124500b6132802d00b200542aa853f136e256c0f0802f801e0f94017859901b9018e228853480b30054132802d0aaa14fc4db87bf001e037202ac0e5004b04ec012402d823a005613281cd000a0154132801513c217140db81b5056a073c0cf805900c605d406d809d005a0622031c8d10baa0c34491405984ca00542e9405584ca00542e281b501be073a00ac265056a041c064811f0f9d001613280550372001402c821100c6004400a81070926278a02cc00504ca015406180910372051c278826502de26d4115805902ce03c42874147898609944bc84a303aa041c00881ab0969001613280550946030c26180910372051c0e4800509260ff41ae8928800b01540a38005020e004402a81b904ca030c261809112f20a640ec8362828f09942cf409180aa06e400280c304ca05ec15089b480ab030c4db80911072099426182bd00aa03ea048c0050536030c4db896901f500161328091094606e4002413384a6072c090c1d9020d024606189b7012203ea061c9b7077500961f287bf01861fb44378863004a20a2067c22b019d045e1d6811105d2066420185a501e6069c003818281e7051c079809a81af17a44a280ab030a087c498405388060ba406b8199034e031c001805304b903fe049802101fe0bb42d2411188021f7c0dc89df06b607240dc8401094619ac4ef847701fe0b0c49840e985ae18a206fc1ab04ea15c205ec4a3029d02c62b6891e8133175410a40918426130c099819680170244197800a80f30a4c08e82830776037c17080db022d00b619b82d911c90076170839f06e605c40da8253052600740d8814d00f2068a015c111005a04f2013c0bd0162104c07484a506e204843ab8099066a254c4ae8027072e278408e87bf00560cfa090c39f0506253407d40f5845206d40c38983032103a6074875701320eea074c283077612c409080e908fa075406340e9850612c44a683bb02420b841c280db004603a401081b501e903a6074836e81eb036c0f782e101ea) (ReplayFast.packedGroup 6 0x17402c4027801e017438f400b80161c7c02f870500561b6c01384450e35009e00b80270d5500ae005800f0e3d002e02f87c9001600ac38e400b80be12ec1d0890d037a002a02fc71900ba1c7c225870480bb105c02e800b80161c6402f871a80170e84005806080bb1c6c38e87cd0886017438f40618766188202cc1550e3d00ae1d7870508861c6a005c70f075e1c1425d849f121a1b6c0de871b05e6005c355800b0a16263407086628017005c355870f0db6145429d81c7051609e438786db01ee043c005810b097a00ac33185c701a620dc15c82b500c20a044ad80af028900ae00583e5021e12f40f0805900c5002e25e870f0db603dc08789c909320ebc382800b0cc6263406984f50a16144403081650a2a13340848383048e046c3fb81ad06360d7a005c7210e1e002c38983db02162142005c0c5014e251c4238851119a12cc005828306ae0adc15c81f90055018e25e862100c2034c3318283056e0aac15c40618c421b6c38780f70216205a02fc43f00bb0ebc38240598506052409f405780ae106c3424057887e110c343405583260654171878880a71b0433e898d0de1013e1d883af07520b8400b804f0c9200fc3f0404f8762013c02982e5003a193a029c053073e0ec400782e513ce016c30e8637117622fc31187c50ca5014e1d483b105ca0074322404f87620ea402782e5088e1912028c3d10c0d013e1d8844705ca07bc1fd402f805e185c027860f00a218543e484490c250146027860f005e110c30b404f805e185c1d7804f0c3100be4f386030c2227ac309802f0952014201fc99b06e625c401f896080a3007430c404f889a1104223860f0c2a0d943094045802e1ad2020c0410dae23ac2a88259117a0dcc02289670d99011613086c7073a0eb42d08413000a016a020c00f01c20554366403f806602fc0a680f0805f0eac30c4019866a0a3c00c845b1066115c1e981d111ce158413d402b82ea0a9a013c02f086d009614f87f50041006e09b838112c1006624b828f096e159c290827b024a246a00ac01501b6006420182c90aba009c027802080330b7410040158aba0aca009c01b0d1e0054009878f00360062009c3df0e5a005c369801b00261bfc3bb8025075a195a012c68f131a142c28a84db051e1ee200dc1010f460f343c789e70035004e02380251186004a012c7a3002613041e6878f00370dcc1f7802a8027005c0094019879e1a3a009c6d30d1e004c32b83ad002b0f443d140138d1e08b42fd810f07a200fc3d1400b915e0c044294009802612ba000c27702e6002400080630506006400a800b0571006600c831706261f5200cc87b063e1f4a005c4bd04260024187853700c600640e287c1001604b407d401982e6084402c835d004900060a9800106ba0722000c21304ee00240b9830f0002018c3e08153038a0a0c005812d002a0ae425e80fa801709dc0058137002a170c1d183e4802b0a0c151400b82e60a0c49540018c7209dc004810f028200941a2835906ba002c02080a1002a05740b5891709f6000427381f300310056005802506b209dc004801b1139002e13b87e3004a0d6413b805500120d7402280a9021e05040ae88ff09f6002c3f787e9002a0d3a022c2770fd500560f98014804b09dc0294019915a1fbc18a88a480130024012805502e609dc10987d110da21ac030803108d221c402b801900be21a2004c02504ee014400480630fcd0026028800900d605cc13b821300c207040e2803100ba2324211801900be22644508887110205741a380a900890066056801880bb09dc02e806386b2054c0e4405f86b2014a02ec8a108d22292028c009004a09dc08781410426015c02e82f700a214c429985011206017c47f815d02b6018c3f1405d85e201740e0832a80bb10943f74051842609dc004805705820094087814105ee14c429985011206017402f88ff02b6018c02887c680c7018401884690246214a02fc7eb115a07040e2888b134e220a02ec10f047e017447f87eb115a07041a8888a80bb08fc043815b0366017403081c10062223c234888a80bb1f1c12687d880af232421182f70a5a14bc02b405981b201b400c4057869a0d2a028c39700bd0026012805504ee043c0a082110426014442687e9114e056c03081c1015205ac018888909fe14dc23480091152036444d4051804a015413b81230fd1009602a817304ee043c0a08211040e0144012805900ae1364280805d02d605740ac806310c2226c037892f01b20d644548397113e050c02f824d1111018e087827702e6016402b84d90a02050402e808307da05ac0ac815d09a6149c484852b004a0824031818f070e0f941de816c80c70fb40288277072e017c11f83e906b2226442f824d04a2033422e88870302225202ec27702e60154435810f04ee05cc02c805709aa137c0a0807500ba018c1ae81c900da202a031c17304ee21c202ec141021e09dc0b9805900ae135426f807500ba21a4405835900da072202ec10f00ae134c295805c80bf232c118402580aa05cc01280850142027c052887d102201b40e4835906ba21ec43f82c109e614b42978328804b05cc13b8051025e015408781410422015c26984d50a56137c012806300ca01bc0a681c901b2017c1ac886b00ea0174406406580c60094087805709aa137c269805502e6)) (q (ReplayFast.packedGroup 6 0x3c0004027875e0b9401583a900520554013821c8053009c1d4802c804f0ea4070804f00560e7c0f7800b00520f3401386f70eda07a43d4402982aa00a42a8853b079a1da437985050f3d00b60f7875680570ec41cf82e113d2001a000c9eb000100462bd81ba800300b40aa80010e460554000800b0052154c1e685210f3e009c107891a8003055400880290aa614340008921063a1b72000c155005200042a9402991d61182000c01102aa00040168939001a143401489e7004900a601580290aa223aa014c4a90052055c13e802a805b0e740aa8003000211340688352805301a40354001875a0554000810f00521a2c1e883f480530e8c3748155000200a401684ab0aa209f411b402d82aa04a2014c3ad02aa0674000c10f002205540a0828302e60e8c1d680e302a2043413b8001001600d41f2802d10a221bc21b831d005202e406a890509fa0f34041402d82aa00f2000c277006e038c1d683a302e625c419c894700020afc15a402b8dfa1a2c0f88652803f00841dd401d89862312008c155001a000c008844d0d99004600681550006013422286ca801700ac008800b01c2025c00883a1076600fc00f801d0006192c008401f8efe007c38a86ed0c7a0db43b2401f936e004200ec3af0023007c00e8715002200fc005828300561dfc4a68787001e11343768003051e0b541cf876480570404005401d803a004200fc01f0022002c4f3802a803f004400f803f091625140c98513009500ae00b86bf08821f2435e401180221e4c4f3800a802300443c482e9001600443c485e1034a004420c878880231c5c00880158892000a008c0110a1a005434f80170d822064040800a802b004428680170d82086c02a822e802300fc2b3802d0892000c38b800b081204043c180110ece0f5c17f80650de1004629287c508b60bd4378400b802a0044007800a802b26dc00540118eae011c005c00b002a00440a580028023004400a800b005611243c4402b8022005400580170de200ac01d80530a1622f43e48013007e0aa438b402b802a002c01583ad0f0500ae00a800b0e9d005600a8011089a0b9400140158022016c00a844d0005005633b83a90091004600589eb00221e4c02d8786802327ac008805b002a09543bf4015802227ac02d83a9009a000c2228784802303443ab800b87560ecc1d08011001600fa008c05f0ec5002e00b800b00221a9401780f70a821aa2008c00b07ca005400880d30cba0db43304011875e0f640018017082e09e431f82f30022228a00ac05107b212541d7800307a2197407b88e30a1614ec1c982f30089002e1d78017005619d4375863b043226342858515002a002a022c4170cf100f61e686f2805b10ec0364015892a0a3c2a6400380060eac00a4007802e001a00ac0150006105c01e87490dc61d6c0018045005a0ecc033836d0e1101161d08002807b017402c80318aaa01d200ac9b7000727ac02c800302aa003c001c05d000619bc1e7874306e60114018801500b200f421d8013094610240fe4015802a234c3a64015855a000e3868101000600543a6801f0dce1d841e680190e85005602280310e9a173c02c803d0876004c1e6874306e60fbc276801b0115000e080800d0b9e008400a8575000600f202ec41300b9011602289e713d619bc01e822d0b9e0f443a6839d00c101be1e8802a80d31b744c686648047008c2a5405f87a219c2025c4d1057501261e8877e807f01243cb803f075e1d12024c03f0e8a0074172878a807f00fc3cb844d088a1e540268790807f105c2aa879108861e5201dc03f0ca20ba446c864100761f5a01fc03b0c12155420983cf0c8207bc03b403b8aaa005c2c281010c920f343208025866a00fc00d837300fa0b6c07c8127027a0e9c012818d0b71008e29180b080430a04010804b070625ea010c02101da053406d80eb00de0a042588023073a012415780710075012601080db00de03ac0118281041605341d18033020a0e7c1b8807303c611642ad8311040a01a42d78049030e017a039c021029200cc4a182028043143c1048539073e0dc41f7812b00fe01bc14080710042032c140899709620ac401981d304e2010a038c92703cd00ce00b8079090608a4115807b006600ee01d845900e200841d185d505b627ca01dc07303ad00ce03d803b00660d0a03dc3710bc601e4114822b050201ec0f281fa80f701e424183a500f208a411580a3004101e613889a308060e841cf820b01f501de059806680eb10ec21f803080db111c009406b8c4a003c4f581550c45019622d806480cf0174036806b0c160034017863100ce00c44db817f0c361384285851f12e60a0c30f860512360f3c098837e80db0074317406b80ce082c018406780ce18bc4f5844700b1019e25e806704da186a033c631082e18ac006802f087601644a2819309a2142c45e82a90c3d019614788548083010436a406388ca16b202fc4a102f101764f5805980ba1b8402f805880c30eb4002405f80ba26dc370405d847e05dc3a9805d0eaa1c1c147823f02ee1d4c00686b104321d541d0802d076a0ecc314405d87561d1a02cc00f0ea500ae02e802b0d8e016436284430d5d00ae01586c90976147202ec02b075e1b2202cc02b082e1b22015c02b0d8a27ac21e86c280571f2400e86c2804f009c00582e50e32) (ReplayFast.packedGroup 4 0x52007c371007a003c067839f000e0fbc0fd84ed0025003e1ce802d079a00f41b88007009a0fbc28782968007003c41189bb104a000c413400f801e209a00ec1010756001a009c0130062000200cc01d0031000e1898002801f0c64001400b866a002a002c027000a000a003c007005e27ac0078000800f012c029803f01a20f3c005893900aa00ec028800f004a00dc01581a1000e008a02ac3ad007d014e3e4800080a30e7401f404b804e000c00989eb087e0002017c555005d00fe025803f05d22362025c001001e1554025404f87a200ba026c1370015001622480e100030004002403b800200ea025c0010205004e0008012809300043504047800211e2022c001105d00fe0008756807b00042ff403780021de201ac0010d0500be0008690805b00043d2402b80021eea012c0010e5d008e0008700803f03d4045401d86e6002a00dc2cd001500661e2800a800b0064080802b045a006c39386890076034c490850b00321ed42fa83cf00160e7413e80050df5006e1d680198f5a022400b87b50202007401280190df6099c05b86cf0e4e1e742fa833503ea024c00d808b08b2070c0c581d10ee204f408c802280330064393401d803a15d400f402593ce17d4012402b802e1b3a00fc027003d00a602b8002801f009c00a4001804e))) (q (q (ReplayFast.packedGroup 3 0x9e44db83af09ca010a005c3c10009001e0468005803a002c2aa83cd005a0014003400b8096018c00083e900160062003c3cf0069000600089e7004900061d0800f00220dc40008027002a005c0248041046615a41ce8047000e008c01583cd008a1ef41e9801a80230e741d0800f0002009c02380150042013a007c0e10049001e1d08011001e03ac003400f8022003c17787f28023003c1f9801101b6001a008c3a3001e005c07080f0801f0e8400380110b3a003c252837101d600cc06d801e8023001c1b8800f006612941328011073e03ac09581cb0372004a007c3a10aaa003a012c3a1000d003e0078001073e) (ReplayFast.packedGroup 2 0x260028007075e00341d989b704f2105c4ce847d08f6002c0078011056a10641c288fb0072002407e4011800a267423e83af0766084400889ef07090046002800b133a11ec23e841704f226dc00383af001a0ecc1c28419001200e4073400f800a001c1d983ab09c600141d98007075605f44ce847d082e)) (q (ReplayFast.packedGroup 1 0x24174800b000a15541d7800d082e00241c1800707560004001802901a601ba005c555000a002417483b3075e105c005864f00621952005c01501d1) (ReplayFast.packedGroup 0 0x504f2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14821 : (runProg 6 (evenMask 217) (s14821,get4 s14821 0) p14821).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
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
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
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
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h64 h79 h84 h93 h96 h102 h104 h106 h108 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u116 := (R u52 Z2666 52)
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
  have good : Claims4 f s14821 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z6908,(R u1 Z4 1),(R u1 Z4 1)⟩,(R u71 Z1175 71),(R u121 Z2535 121),(R Z4730 u127 127)⟩,⟨⟨Z294,(R Z7524 u28 28),Z294,Z294⟩,(R u126 (R u96 Z1541 96) 126),(R u121 Z2961 121),Z5039⟩,⟨Z529,Z1803,Z3472,Z5506⟩,⟨(R u1 Z823 1),(R u121 Z2128 121),Z4038,Z5820⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z7128 u28 28),(R u65 Z34 65),(R u65 Z34 65)⟩,(R u57 Z1251 57),(R (R (R Z2612 u116 116) u118 118) u122 122),(R Z4819 u93 93)⟩,⟨⟨(R u7 Z339 7),(R (R Z7749 u28 28) u104 104),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u96 Z1640 96),(R u121 Z3058 121),Z5310⟩,⟨(R u108 Z579 108),(R u108 Z1846 108),Z3591,(R (R Z5571 u93 93) u127 127)⟩,⟨(R u84 Z903 84),(R u108 (R u106 Z2271 106) 108),Z4304,Z5844⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z7201,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1355,(R u52 Z2671 52),Z4881⟩,⟨(R u65 Z421 65),(R u1 Z1672 1),(R u126 (R u96 Z3305 96) 126),Z5395⟩,⟨Z652,(R (R (R u102 Z1975 102) u110 110) u118 118),Z3757,Z5684⟩,⟨(R u84 Z1002 84),Z2334,Z4480,Z6741⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z7356 u28 28),(R u84 Z187 84),(R u84 Z187 84)⟩,(R u84 Z1422 84),(R u117 Z2854 117),(R Z4971 u93 93)⟩,⟨Z478,(R u106 (R u102 Z1749 102) 106),Z3382,Z5448⟩,⟨(R u7 Z719 7),Z2036,Z3875,(R Z5707 u127 127)⟩,⟨(R Z1125 u118 118),Z2429,Z4644,Z6832⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z6934,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u96 (R u84 Z1219 84) 96),(R u121 (R u117 Z2544 117) 121),Z4749⟩,⟨⟨(R u7 Z317 7),(R Z7591 u28 28),(R u7 Z317 7),(R u7 Z317 7)⟩,(R u126 Z1546 126),Z3018,Z5045⟩,⟨Z543,Z1815,Z3550,(R Z5527 u93 93)⟩,⟨(R u65 Z847 65),Z2204,Z4058,Z5826⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z7134 u28 28),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u121 Z1276 121),(R u52 Z2623 52),Z4843⟩,⟨⟨(R u7 Z343 7),(R Z7758 u28 28),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u96 Z1644 96),Z3071,(R Z5332 u93 93)⟩,⟨(R u108 Z588 108),(R (R Z1894 u38 38) u53 53),Z3633,(R (R Z5576 u93 93) u127 127)⟩,⟨Z909,(R u108 (R u106 Z2279 106) 108),Z4334,(R Z5852 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z7249 u28 28),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1368,(R u52 Z2678 52),Z4887⟩,⟨(R u65 Z428 65),(R u65 Z1695 65),Z3326,Z5401⟩,⟨Z679,(R u7 Z1986 7),Z3823,Z5688⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z2345 u110 110) u125 125),Z4494,Z6757⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z7446 u28 28),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u96 Z1427 96),(R u52 Z2884 52),Z4996⟩,⟨Z483,(R u106 (R u102 Z1755 102) 106),Z3413,(R Z5480 u127 127)⟩,⟨Z776,(R Z2052 u38 38),Z3883,Z5796⟩,⟨(R u7 Z1135 7),(R (R Z2452 u79 79) u127 127),Z4662,(R Z6842 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6941 u104 104),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u96 (R u84 Z1225 84) 96),(R u121 (R u117 Z2551 117) 121),Z4792⟩,⟨⟨(R u71 Z322 71),(R Z7613 u104 104),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1571,(R u57 Z3022 57),Z5054⟩,⟨Z547,(R u52 Z1821 52),Z3569,(R Z5553 u93 93)⟩,⟨Z859,(R Z2213 u44 44),Z4110,(R Z5831 u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z7178 u28 28),(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z2661 u116 116),(R Z4848 u127 127)⟩,⟨⟨(R u71 Z365 71),(R Z7777 u104 104),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u96 Z1651 96),(R u126 (R (R (R (R Z3210 u110 110) u118 118) u122 122) u125 125) 126),Z5357⟩,⟨Z599,(R u102 Z1902 102),Z3647,(R (R Z5585 u93 93) u127 127)⟩,⟨(R Z940 u20 20),(R u108 (R u106 Z2283 106) 108),Z4362,Z5860⟩⟩,⟨⟨⟨Z141,(R Z7254 u28 28),Z141,Z141⟩,Z1386,(R u117 Z2764 117),Z4892⟩,⟨Z440,(R u65 Z1704 65),Z3341,Z5409⟩,⟨(R Z701 u110 110),(R u7 Z1996 7),Z3858,Z5695⟩,⟨Z1023,(R u62 (R u46 Z2364 46) 62),(R Z4510 u127 127),(R Z6783 u28 28)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z7452 u28 28),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R u96 Z1432 96),(R (R Z2928 u104 104) u118 118),Z5021⟩,⟨Z487,Z1765,Z3428,Z5486⟩,⟨(R Z784 u32 32),(R u121 (R u106 Z2112 106) 121),Z3947,Z5805⟩,⟨(R u7 Z1148 7),Z2463,Z4682,Z6849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z7050,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u57 Z1239 57),(R (R (R Z2607 u116 116) u118 118) u122 122),Z4797⟩,⟨⟨(R u71 Z329 71),(R Z7734 u28 28),(R u71 Z329 71),(R u71 Z329 71)⟩,(R u96 Z1634 96),(R u57 Z3034 57),Z5256⟩,⟨(R (R Z569 u28 28) u44 44),(R u52 Z1830 52),Z3575,(R Z5566 u93 93)⟩,⟨(R u84 Z894 84),(R u108 Z2223 108),Z4266,Z5838⟩⟩,⟨⟨⟨(R u65 Z69 65),Z7193,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1337 u122 122),Z2665,(R Z4875 u127 127)⟩,⟨(R u1 Z389 1),(R u96 Z1655 96),(R (R Z3234 u61 61) u64 64),Z5387⟩,⟨(R (R Z646 u79 79) u93 93),(R u102 Z1957 102),Z3696,Z5677⟩,⟨(R u84 Z952 84),(R u108 Z2288 108),(R Z4394 u93 93),(R Z5868 u127 127)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z7297 u28 28),(R u84 Z179 84),(R u84 Z179 84)⟩,Z1391,(R (R (R u117 Z2770 117) u118 118) u125 125),Z4901⟩,⟨Z472,(R u106 Z1740 106),Z3355,(R Z5423 u93 93)⟩,⟨(R u7 Z707 7),(R u71 Z2021 71),Z3863,Z5700⟩,⟨Z1076,Z2407,Z4602,(R Z6808 u28 28)⟩⟩,⟨⟨⟨(R u102 Z288 102),Z7460,(R u102 Z288 102),(R u102 Z288 102)⟩,(R u96 (R u84 Z1438 84) 96),(R (R (R u57 Z2948 57) u58 58) u61 61),Z5031⟩,⟨Z514,Z1792,Z3441,Z5496⟩,⟨(R u96 Z803 96),(R u121 Z2121 121),Z4014,Z5814⟩,⟨(R u71 Z1165 71),(R u108 Z2487 108),Z4702,(R Z6864 u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z6910,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1205 u20 20),(R u121 (R u117 Z2538 117) 121),Z4735⟩,⟨⟨(R u7 Z304 7),(R (R Z7526 u28 28) u104 104),(R u7 Z304 7),(R u7 Z304 7)⟩,(R u126 (R u96 Z1542 96) 126),(R u121 Z2962 121),Z5040⟩,⟨Z535,Z1805,Z3498,(R Z5507 u127 127)⟩,⟨(R u65 Z840 65),(R u108 (R u106 Z2177 106) 108),Z4042,Z5821⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z7129 u28 28),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u121 Z1265 121),Z2613,(R Z4820 u93 93)⟩,⟨⟨(R u7 Z340 7),(R Z7751 u28 28),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u96 Z1641 96),(R u121 Z3059 121),(R Z5311 u127 127)⟩,⟨(R u108 Z581 108),(R u108 Z1853 108),Z3596,(R Z5572 u93 93)⟩,⟨(R u84 Z904 84),(R u108 (R u106 Z2272 106) 108),Z4306,Z5845⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z7217 u28 28),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1358,(R u52 Z2672 52),(R Z4882 u127 127)⟩,⟨(R u65 Z422 65),(R u65 Z1689 65),(R u126 (R u96 Z3306 96) 126),Z5397⟩,⟨Z653,(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118),Z3762,Z5685⟩,⟨(R u84 Z1007 84),Z2336,Z4482,(R Z6743 u104 104)⟩⟩,⟨⟨⟨Z189,(R Z7359 u28 28),Z189,Z189⟩,Z1423,(R u117 Z2855 117),(R Z4972 u93 93)⟩,⟨(R u106 Z479 106),(R u102 Z1750 102),Z3385,Z5449⟩,⟨(R u7 Z722 7),Z2038,Z3880,Z5789⟩,⟨(R Z1126 u118 118),Z2438,(R Z4646 u127 127),(R Z6839 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z6936 u28 28),(R u1 Z17 1),(R u1 Z17 1)⟩,(R u84 Z1221 84),(R u121 Z2547 121),Z4772⟩,⟨⟨(R u71 Z318 71),(R (R Z7592 u28 28) u104 104),(R u71 Z318 71),(R u71 Z318 71)⟩,Z1553,(R u57 Z3019 57),(R Z5046 u127 127)⟩,⟨(R Z544 u79 79),Z1816,Z3563,(R Z5529 u93 93)⟩,⟨(R u65 Z849 65),Z2207,Z4062,(R Z5827 u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z7153 u104 104),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u121 Z1277 121),Z2625,Z4844⟩,⟨⟨(R u7 Z344 7),(R (R Z7760 u28 28) u104 104),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u96 Z1646 96),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z5333 u93 93)⟩,⟨(R u108 Z590 108),(R Z1897 u53 53),Z3642,(R Z5578 u93 93)⟩,⟨Z915,(R u108 (R u106 Z2280 106) 108),Z4342,Z5854⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z7250 u28 28),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1378,(R u52 Z2680 52),(R Z4888 u127 127)⟩,⟨(R u65 Z430 65),(R u65 Z1698 65),Z3333,Z5403⟩,⟨Z680,(R u7 Z1987 7),Z3833,Z5690⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z2346 u110 110) u125 125),Z4502,(R Z6759 u104 104)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z7447 u28 28),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u84 Z1428 84),(R (R (R Z2925 u104 104) u116 116) u118 118),Z4997⟩,⟨(R u106 Z484 106),(R u106 (R u102 Z1756 102) 106),Z3422,Z5481⟩,⟨(R Z779 u32 32),(R Z2053 u38 38),Z3885,Z5799⟩,⟨(R u7 Z1141 7),(R (R Z2453 u79 79) u127 127),Z4666,(R (R Z6843 u28 28) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6945,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u96 (R u84 Z1226 84) 96),Z2560,Z4793⟩,⟨⟨(R u71 Z325 71),Z7615,(R u71 Z325 71),(R u71 Z325 71)⟩,(R u96 Z1584 96),(R u57 Z3029 57),(R Z5055 u127 127)⟩,⟨Z548,(R u52 Z1824 52),Z3570,(R Z5559 u93 93)⟩,⟨Z864,(R Z2214 u44 44),Z4114,Z5835⟩⟩,⟨⟨⟨(R u65 Z66 65),Z7179,(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z2662 u116 116),Z4868⟩,⟨⟨(R u71 Z366 71),(R Z7798 u104 104),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u96 Z1652 96),Z3231,Z5360⟩,⟨Z620,(R u117 (R u102 Z1903 102) 117),Z3649,Z5673⟩,⟨(R Z942 u20 20),(R u108 (R u106 Z2284 106) 108),(R Z4366 u127 127),(R Z5861 u127 127)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z7256 u28 28),(R Z162 u20 20),(R Z162 u20 20)⟩,Z1388,(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z4893 u127 127)⟩,⟨Z452,Z1706,Z3351,Z5410⟩,⟨(R Z702 u110 110),(R u71 Z2016 71),Z3859,Z5696⟩,⟨(R u117 Z1053 117),Z2401,Z4590,Z6786⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z7454,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R u96 Z1433 96),(R (R (R Z2930 u104 104) u116 116) u118 118),Z5026⟩,⟨Z493,Z1773,Z3430,Z5488⟩,⟨(R u96 Z796 96),(R u121 (R u106 Z2115 106) 121),Z3974,(R Z5806 u127 127)⟩,⟨(R u7 Z1149 7),(R u46 Z2469 46),Z4686,Z6856⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z7072 u28 28),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u57 Z1242 57),(R (R (R Z2608 u116 116) u118 118) u122 122),Z4801⟩,⟨⟨(R u71 Z332 71),(R Z7735 u28 28),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u96 Z1635 96),(R u121 Z3046 121),Z5282⟩,⟨(R (R Z570 u28 28) u44 44),Z1831,Z3578,(R Z5567 u93 93)⟩,⟨Z897,Z2241,Z4278,Z5840⟩⟩,⟨⟨⟨(R u65 Z70 65),Z7196,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1339 u122 122),(R u52 Z2667 52),Z4876⟩,⟨(R u1 Z398 1),(R u96 Z1657 96),(R u126 Z3301 126),Z5391⟩,⟨(R (R Z649 u79 79) u93 93),(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118),Z3716,Z5678⟩,⟨Z969,(R u108 Z2293 108),(R Z4414 u93 93),(R Z5872 u127 127)⟩⟩,⟨⟨⟨(R u84 Z181 84),Z7298,(R u84 Z181 84),(R u84 Z181 84)⟩,Z1392,Z2825,Z4949⟩,⟨(R u106 Z473 106),(R u106 (R u102 Z1743 102) 106),Z3357,(R Z5424 u93 93)⟩,⟨(R u7 Z710 7),(R u71 Z2022 71),Z3864,(R Z5701 u127 127)⟩,⟨Z1105,Z2413,Z4610,Z6811⟩⟩,⟨⟨⟨Z290,(R Z7469 u104 104),Z290,Z290⟩,(R (R Z1469 u30 30) u61 61),(R u121 Z2955 121),Z5033⟩,⟨Z515,Z1794,Z3469,Z5497⟩,⟨(R u96 Z804 96),(R u121 Z2123 121),Z4022,(R Z5815 u127 127)⟩,⟨(R u71 Z1169 71),(R u108 Z2499 108),Z4704,Z6866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z6916,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u96 Z1210 96),(R u121 Z2541 121),Z4739⟩,⟨⟨(R u7 Z306 7),(R Z7588 u28 28),(R u7 Z306 7),(R u7 Z306 7)⟩,(R u126 Z1544 126),(R u121 Z2963 121),Z5042⟩,⟨(R Z540 u79 79),Z1813,Z3501,(R Z5525 u93 93)⟩,⟨(R u65 Z843 65),(R (R (R u106 Z2187 106) u110 110) u122 122),Z4044,Z5823⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z7130 u28 28),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u121 Z1270 121),(R u52 Z2619 52),(R Z4824 u93 93)⟩,⟨⟨(R u7 Z341 7),(R Z7753 u28 28),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u96 Z1642 96),(R u121 Z3060 121),Z5319⟩,⟨Z583,(R u108 Z1859 108),Z3613,(R Z5574 u93 93)⟩,⟨(R u84 Z905 84),(R u108 Z2274 108),(R Z4310 u127 127),Z5850⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z7224,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1364 u28 28),(R u52 Z2674 52),Z4883⟩,⟨(R u65 Z424 65),(R u65 Z1692 65),Z3318,Z5398⟩,⟨Z654,Z1977,Z3763,(R Z5686 u127 127)⟩,⟨(R u84 Z1008 84),(R (R Z2342 u110 110) u125 125),Z4486,Z6745⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z7378 u104 104),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u96 (R u84 Z1425 84) 96),(R u117 Z2863 117),(R Z4973 u93 93)⟩,⟨(R u106 Z481 106),(R u106 Z1752 106),Z3386,Z5451⟩,⟨Z758,Z2047,Z3881,Z5790⟩,⟨(R Z1127 u118 118),(R (R Z2450 u79 79) u127 127),Z4650,(R Z6840 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z6939,(R u1 Z18 1),(R u1 Z18 1)⟩,(R u96 Z1222 96),(R u121 Z2548 121),Z4781⟩,⟨⟨(R u71 Z319 71),(R Z7594 u28 28),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1564,(R u57 Z3020 57),Z5048⟩,⟨(R Z545 u79 79),Z1817,Z3564,(R Z5530 u93 93)⟩,⟨(R u65 Z854 65),(R Z2210 u44 44),Z4074,Z5829⟩⟩,⟨⟨⟨(R u65 Z63 65),Z7155,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1288,Z2632,Z4846⟩,⟨⟨(R u71 Z361 71),(R (R Z7762 u28 28) u104 104),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u96 Z1649 96),(R (R Z3119 u116 116) u122 122),Z5354⟩,⟨(R u108 Z591 108),(R u102 Z1899 102),Z3644,(R Z5579 u93 93)⟩,⟨Z917,(R u108 (R u106 Z2281 106) 108),Z4350,Z5855⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z7251 u28 28),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1384,(R u52 Z2683 52),Z4889⟩,⟨(R u65 Z431 65),(R u65 Z1700 65),Z3337,Z5405⟩,⟨Z683,(R u7 Z1990 7),Z3837,Z5691⟩,⟨(R (R u84 Z1021 84) u116 116),(R u62 (R u46 Z2351 46) 62),Z4506,Z6761⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z7448 u28 28) u104 104),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R u84 Z1429 84),(R (R Z2926 u116 116) u118 118),Z4999⟩,⟨(R u106 Z485 106),(R u102 Z1757 102),Z3425,Z5482⟩,⟨Z780,Z2083,Z3886,Z5800⟩,⟨(R u7 Z1145 7),Z2454,(R Z4670 u127 127),(R Z6845 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z7039,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u84 Z1227 84),(R u52 Z2564 52),Z4794⟩,⟨⟨(R u71 Z326 71),(R Z7645 u28 28),(R u71 Z326 71),(R u71 Z326 71)⟩,(R (R (R Z1605 u79 79) u93 93) u127 127),(R u57 Z3030 57),Z5219⟩,⟨Z551,Z1825,Z3572,(R Z5560 u93 93)⟩,⟨Z882,(R u108 Z2220 108),Z4246,(R Z5836 u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z7182,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1322,(R Z2663 u116 116),Z4869⟩,⟨⟨(R u71 Z368 71),Z7831,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u96 Z1653 96),(R (R Z3232 u61 61) u64 64),Z5361⟩,⟨Z621,(R u117 (R u102 Z1905 102) 117),Z3661,Z5674⟩,⟨(R u84 Z945 84),(R u108 Z2285 108),(R Z4374 u93 93),(R Z5862 u127 127)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z7273 u104 104),(R Z164 u20 20),(R Z164 u20 20)⟩,Z1389,(R (R (R u117 Z2767 117) u118 118) u125 125),Z4895⟩,⟨(R Z462 u42 42),Z1712,Z3352,Z5415⟩,⟨(R Z703 u110 110),(R u71 Z2018 71),Z3860,(R Z5697 u127 127)⟩,⟨(R u117 Z1056 117),Z2402,Z4594,(R Z6788 u104 104)⟩⟩,⟨⟨⟨(R Z269 u38 38),Z7455,(R Z269 u38 38),(R Z269 u38 38)⟩,(R u84 Z1435 84),(R u57 Z2946 57),Z5029⟩,⟨Z499,Z1787,Z3433,Z5491⟩,⟨(R u96 Z798 96),(R u121 (R u106 Z2117 106) 121),Z3986,Z5808⟩,⟨(R u71 Z1161 71),(R (R Z2479 u44 44) u64 64),Z4688,(R Z6858 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z7079,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u57 Z1248 57),(R (R Z2610 u116 116) u122 122),Z4807⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R (R Z7736 u28 28) u104 104),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,(R u96 Z1637 96),(R u121 Z3047 121),Z5289⟩,⟨(R (R Z571 u28 28) u44 44),(R u52 Z1834 52),Z3579,(R Z5569 u93 93)⟩,⟨(R u84 Z901 84),(R u108 (R u106 Z2269 106) 108),Z4294,Z5841⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z7197 u104 104),(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1340 u122 122),(R u52 Z2668 52),Z4877⟩,⟨(R u65 Z415 65),(R u96 Z1658 96),(R u126 (R u96 Z3303 96) 126),Z5392⟩,⟨(R Z650 u93 93),(R (R (R u102 Z1972 102) u104 104) u110 110),Z3722,(R Z5679 u127 127)⟩,⟨(R u84 Z998 84),Z2295,(R (R Z4418 u93 93) u127 127),Z6724⟩⟩,⟨⟨⟨(R u84 Z183 84),Z7301,(R u84 Z183 84),(R u84 Z183 84)⟩,Z1393,Z2830,Z4958⟩,⟨(R u106 Z476 106),(R u102 Z1744 102),Z3359,(R Z5425 u93 93)⟩,⟨(R u7 Z713 7),(R u71 Z2023 71),Z3866,Z5705⟩,⟨Z1108,Z2423,Z4614,Z6815⟩⟩,⟨⟨⟨(R u102 Z291 102),(R Z7474 u104 104),(R u102 Z291 102),(R u102 Z291 102)⟩,(R (R Z1470 u30 30) u61 61),(R u121 Z2956 121),Z5034⟩,⟨Z519,Z1797,Z3470,(R Z5498 u127 127)⟩,⟨(R Z806 u79 79),(R u121 Z2125 121),Z4026,(R Z5816 u127 127)⟩,⟨(R u71 Z1171 71),(R (R Z2504 u104 104) u110 110),Z4722,Z6902⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z6917,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u96 (R u84 Z1213 84) 96),(R u121 Z2542 121),Z4743⟩,⟨⟨(R u7 Z314 7),(R Z7590 u28 28),(R u7 Z314 7),(R u7 Z314 7)⟩,(R u126 Z1545 126),(R (R (R u121 Z2964 121) u122 122) u125 125),Z5044⟩,⟨(R Z541 u79 79),Z1814,Z3505,(R Z5526 u93 93)⟩,⟨(R u65 Z845 65),Z2189,(R Z4046 u127 127),Z5825⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z7132 u28 28) u104 104),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u121 Z1271 121),(R u52 Z2620 52),Z4841⟩,⟨⟨(R u7 Z342 7),(R (R Z7754 u28 28) u104 104),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u96 Z1643 96),(R Z3069 u127 127),Z5324⟩,⟨(R u108 Z587 108),(R (R Z1867 u104 104) u116 116),Z3620,(R Z5575 u93 93)⟩,⟨(R u84 Z906 84),(R u108 Z2276 108),Z4322,(R Z5851 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z7248 u28 28),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1365 u28 28),(R u52 Z2677 52),Z4886⟩,⟨(R u65 Z427 65),(R u65 Z1694 65),Z3319,Z5400⟩,⟨Z663,(R u7 Z1981 7),Z3778,Z5687⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z2344 u110 110) u125 125),Z4490,(R Z6754 u28 28)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z7445 u28 28),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u96 Z1426 96),(R Z2876 u127 127),Z4993⟩,⟨(R u106 Z482 106),(R u106 Z1753 106),Z3388,Z5452⟩,⟨Z769,Z2048,Z3882,Z5794⟩,⟨(R Z1128 u118 118),(R (R Z2451 u79 79) u127 127),Z4654,(R Z6841 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z6940,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u96 Z1223 96),(R u121 (R u117 Z2550 117) 121),Z4787⟩,⟨⟨(R u71 Z321 71),(R Z7596 u28 28),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1566,(R u57 Z3021 57),Z5049⟩,⟨Z546,Z1818,Z3566,(R Z5552 u93 93)⟩,⟨(R u65 Z856 65),(R Z2212 u44 44),Z4098,Z5830⟩⟩,⟨⟨⟨(R u65 Z64 65),Z7173,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z2660 u116 116),Z4847⟩,⟨⟨(R u71 Z363 71),(R Z7767 u28 28),(R u71 Z363 71),(R u71 Z363 71)⟩,(R u96 Z1650 96),(R u126 Z3203 126),Z5356⟩,⟨Z593,(R u117 (R u102 Z1900 102) 117),Z3645,(R Z5584 u93 93)⟩,⟨(R Z938 u20 20),(R u108 (R u106 Z2282 106) 108),Z4358,(R Z5856 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z7252 u28 28) u104 104),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1385,(R u117 Z2758 117),Z4891⟩,⟨Z436,(R u65 Z1701 65),Z3339,Z5406⟩,⟨Z689,(R u7 Z1993 7),Z3854,Z5693⟩,⟨(R (R u84 Z1022 84) u116 116),(R u62 (R u46 Z2358 46) 62),Z4508,Z6772⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z7450 u28 28),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R u96 (R u84 Z1431 84) 96),(R (R (R Z2927 u104 104) u116 116) u118 118),Z5000⟩,⟨(R u106 Z486 106),(R u106 Z1758 106),Z3427,Z5485⟩,⟨(R Z781 u32 32),(R u57 Z2095 57),Z3927,Z5804⟩,⟨(R u7 Z1146 7),(R u46 Z2458 46),Z4674,(R Z6847 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z7043 u28 28),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1235,(R (R Z2585 u54 54) u58 58),Z4796⟩,⟨⟨(R u71 Z328 71),(R Z7713 u104 104),(R u71 Z328 71),(R u71 Z328 71)⟩,(R u96 Z1633 96),(R u57 Z3031 57),Z5255⟩,⟨Z557,(R u52 Z1828 52),Z3574,(R Z5564 u93 93)⟩,⟨(R u84 Z892 84),(R u108 Z2222 108),Z4254,(R Z5837 u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z7192 u28 28),(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1336 u122 122),(R Z2664 u116 116),Z4870⟩,⟨(R Z386 u104 104),(R u96 Z1654 96),(R (R Z3233 u61 61) u64 64),Z5384⟩,⟨Z632,(R u117 Z1909 117),Z3663,Z5675⟩,⟨(R u84 Z948 84),(R u108 Z2286 108),(R Z4386 u93 93),Z5866⟩⟩,⟨⟨⟨(R Z166 u20 20),Z7275,(R Z166 u20 20),(R Z166 u20 20)⟩,Z1390,(R (R (R u117 Z2769 117) u118 118) u125 125),Z4896⟩,⟨(R u106 Z470 106),(R (R Z1734 u38 38) u42 42),Z3353,(R Z5416 u127 127)⟩,⟨(R Z704 u110 110),(R u71 Z2019 71),Z3861,Z5699⟩,⟨(R Z1070 u93 93),Z2404,Z4598,Z6790⟩⟩,⟨⟨⟨Z287,(R Z7456 u104 104),Z287,Z287⟩,(R u96 (R u84 Z1437 84) 96),(R u57 Z2947 57),Z5030⟩,⟨Z503,Z1788,Z3437,Z5492⟩,⟨(R u96 Z800 96),(R u121 (R u106 Z2119 106) 121),Z4002,Z5809⟩,⟨(R u71 Z1163 71),(R u108 Z2486 108),Z4698,Z6863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z7104,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u57 Z1250 57),(R (R Z2611 u118 118) u122 122),(R Z4814 u93 93)⟩,⟨⟨(R u7 Z335 7),(R Z7748 u28 28),(R u7 Z335 7),(R u7 Z335 7)⟩,(R u96 Z1638 96),(R u121 Z3048 121),Z5290⟩,⟨Z573,(R u52 Z1837 52),Z3589,(R Z5570 u93 93)⟩,⟨(R u84 Z902 84),(R u108 (R u106 Z2270 106) 108),Z4302,(R Z5842 u127 127)⟩⟩,⟨⟨⟨Z88,Z7199,Z88,Z88⟩,Z1341,(R u52 Z2669 52),Z4878⟩,⟨(R u65 Z418 65),(R u1 Z1663 1),(R u126 Z3304 126),Z5394⟩,⟨(R (R Z651 u79 79) u93 93),(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118),Z3756,Z5681⟩,⟨(R u84 Z999 84),(R u46 Z2299 46),Z4478,(R Z6738 u28 28)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z7355 u28 28),(R u84 Z186 84),(R u84 Z186 84)⟩,(R u96 Z1421 96),(R u117 Z2852 117),Z4960⟩,⟨Z477,(R u106 Z1746 106),Z3373,Z5445⟩,⟨(R u7 Z716 7),Z2035,Z3868,(R Z5706 u127 127)⟩,⟨(R Z1124 u118 118),Z2428,(R Z4618 u127 127),Z6822⟩⟩,⟨⟨⟨(R u102 Z293 102),(R Z7482 u104 104),(R u102 Z293 102),(R u102 Z293 102)⟩,(R u126 (R u96 Z1539 96) 126),(R u121 Z2957 121),Z5036⟩,⟨Z522,Z1799,Z3471,Z5501⟩,⟨(R u1 Z814 1),(R u121 Z2126 121),Z4030,Z5817⟩,⟨(R u71 Z1172 71),Z2507,Z4724,(R Z6907 u28 28)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14821 ok14821)
