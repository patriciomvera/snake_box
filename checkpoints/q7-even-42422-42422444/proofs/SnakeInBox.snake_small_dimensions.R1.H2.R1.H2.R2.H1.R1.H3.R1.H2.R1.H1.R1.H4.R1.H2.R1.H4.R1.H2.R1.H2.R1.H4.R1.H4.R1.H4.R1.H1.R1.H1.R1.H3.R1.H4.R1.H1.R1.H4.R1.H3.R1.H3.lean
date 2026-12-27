import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1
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
private def s40937 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2089087) (lf 57349) (lf 57349)) (node (lf 6375596055) (lf 1026919677798285319) (lf 6375596055) (lf 6375596055)) (node (lf 16711688377) (lf 8412535051706494795828) (lf 16711688377) (lf 16711688377)) (node (lf 14564384969) (lf 1103475376589717516) (lf 14564384969) (lf 14564384969))) (node (node (lf 1188989884648439812) (lf 3277079) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 12148056197) (lf 126453166162004) (lf 12148056197) (lf 12148056197)) (node (lf 106115557105825) (lf 1026920777310175286) (lf 106115557105825) (lf 106115557105825)) (node (lf 6778806307) (lf 6124985639985762959368) (lf 6778806307) (lf 6778806307))) (node (node (lf 3288604689) (lf 3162443) (lf 3288604689) (lf 3288604689)) (node (lf 97318390292645) (lf 774704903452196892) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535120453641) (lf 1026930672914825288) (lf 44535120453641) (lf 44535120453641)) (node (lf 1630363545429098538) (lf 882780299124572168) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 14563860617) (lf 3449251) (lf 14563860617) (lf 14563860617)) (node (lf 3557187603) (lf 8634103132980131954716) (lf 3557187603) (lf 3557187603)) (node (lf 16040845519) (lf 8486529212276024311894) (lf 16040845519) (lf 16040845519)) (node (lf 7584210993) (lf 747685504442744864) (lf 7584210993) (lf 7584210993)))) (node (node (node (lf 1204357) (lf 17249067257) (lf 1204357) (lf 1204357)) (node (lf 10625612834976808796176) (lf 900819990092513334) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1548469) (lf 8855337974269622157364) (lf 1548469) (lf 1548469)) (node (lf 122610245066907) (lf 1103512761327796256) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 1269899) (lf 3211559) (lf 1269899) (lf 1269899)) (node (lf 15503515811) (lf 1026940568519524363) (lf 15503515811) (lf 15503515811)) (node (lf 14161584323) (lf 8486529194683838267446) (lf 14161584323) (lf 14161584323)) (node (lf 6778806309) (lf 7010456377123196321800) (lf 6778806309) (lf 6778806309))) (node (node (lf 5570224147) (lf 3178841) (lf 5570224147) (lf 5570224147)) (node (lf 4228259887) (lf 8633886960198017777692) (lf 4228259887) (lf 4228259887)) (node (lf 119310502125705) (lf 8855419050058031251528) (lf 119310502125705) (lf 119310502125705)) (node (lf 15906726061) (lf 6272559594774731063308) (lf 15906726061) (lf 15906726061))) (node (node (lf 972878685320429704) (lf 810733703893778460) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 9002857885867424759972) (lf 8043591158634331406380) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430134419) (lf 9150612001129799385178) (lf 14430134419) (lf 14430134419)) (node (lf 2007219) (lf 891802891542118436) (lf 2007219) (lf 2007219)))) (node (node (node (lf 1409359877) (lf 3318163) (lf 1409359877) (lf 1409359877)) (node (lf 12953329809) (lf 900825487650652224) (lf 12953329809) (lf 12953329809)) (node (lf 11732417495893667069982) (lf 8634058110177997701172) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 12913148743045081579550) (lf 134702523875376) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 253969) (lf 3211569) (lf 253969) (lf 253969)) (node (lf 12416589961) (lf 1080989262411497479) (lf 12416589961) (lf 12416589961)) (node (lf 13490495621) (lf 8486403099391829803072) (lf 13490495621) (lf 13490495621)) (node (lf 61029808136231) (lf 8781388844198808289288) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 10182981046450943836164) (lf 3391845) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16040452263) (lf 7896071240443822080028) (lf 16040452263) (lf 16040452263)) (node (lf 14698504387) (lf 9372026963314640552008) (lf 14698504387) (lf 14698504387)) (node (lf 69826438324271) (lf 7305631306099873546252) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 18143888236565) (lf 1116978477548142603) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015777091735) (lf 9150485875051465343020) (lf 105015777091735) (lf 105015777091735)) (node (lf 52232775721031) (lf 8855491123045232099428) (lf 52232775721031) (lf 52232775721031)) (node (lf 8523800679) (lf 7305703380186586021930) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 11074183301) (lf 3260685) (lf 11074183301) (lf 11074183301)) (node (lf 8338730055520019054755) (lf 1035937874518523976) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 140200551833759) (lf 9150666023434607001652) (lf 140200551833759) (lf 140200551833759)) (node (lf 140202699612319) (lf 1103512763877933126) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 1695883) (lf 3408193) (lf 1695883) (lf 1695883)) (node (lf 129204227498147) (lf 1144040757645852683) (lf 129204227498147) (lf 129204227498147)) (node (lf 127007486189767) (lf 8634058116775067467840) (lf 127007486189767) (lf 127007486189767)) (node (lf 8121016421) (lf 7453250292487068925960) (lf 8121016421) (lf 8121016421))) (node (node (lf 12282159251) (lf 3260783) (lf 12282159251) (lf 12282159251)) (node (lf 16174686383) (lf 1026906483659014172) (lf 16174686383) (lf 16174686383)) (node (lf 1695823) (lf 1117018059967332436) (lf 1695823) (lf 1695823)) (node (lf 140203907735759) (lf 891794095449096212) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 103914654638221) (lf 1080958477629521964) (lf 103914654638221) (lf 103914654638221)) (node (lf 12416639157) (lf 9371927868729675431980) (lf 12416639157) (lf 12416639157)) (node (lf 135804653068439) (lf 1103469878763061256) (lf 135804653068439) (lf 135804653068439)) (node (lf 9372063017957162926262) (lf 111063023091786) (lf 9372063017957162926262) (lf 9372063017957162926262))))) (node (node (node (node (lf 548869) (lf 1720444884563509310) (lf 548869) (lf 548869)) (node (lf 12819112095) (lf 1035926877187244043) (lf 12819112095) (lf 12819112095)) (node (lf 12819341467) (lf 9150404814656219037748) (lf 12819341467) (lf 12819341467)) (node (lf 16711885015) (lf 1103490769752735756) (lf 16711885015) (lf 16711885015))) (node (node (lf 13490004101) (lf 3195163) (lf 13490004101) (lf 13490004101)) (node (lf 8412526040113556504708) (lf 131950455947348) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 9445602264933595545776) (lf 1116992771199762486) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 106993846205060452603936802) (lf 6124994647185017716744) (lf 106993846205060452603936802) (lf 106993846205060452603936802))) (node (node (lf 10805715085) (lf 3178833) (lf 10805715085) (lf 10805715085)) (node (lf 103915728511117) (lf 8486276978811053899804) (lf 103915728511117) (lf 103915728511117)) (node (lf 48933703852101) (lf 1117002666804412488) (lf 48933703852101) (lf 48933703852101)) (node (lf 131407411962059) (lf 7969885227341442498568) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 14563942549) (lf 3219847) (lf 14563942549) (lf 14563942549)) (node (lf 12148170899) (lf 8634112140179386712092) (lf 12148170899) (lf 12148170899)) (node (lf 1513271052884099088) (lf 9371972927815693402198) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 140753663541484) (lf 101165807829024) (lf 140753663541484) (lf 140753663541484)))) (node (node (node (lf 1204359) (lf 17249018097) (lf 1204359) (lf 1204359)) (node (lf 10805829789) (lf 981884783385329718) (lf 10805829789) (lf 10805829789)) (node (lf 12953559213) (lf 981883680853753908) (lf 12953559213) (lf 12953559213)) (node (lf 122060489179290) (lf 134701180911652) (lf 122060489179290) (lf 122060489179290))) (node (node (lf 9887580933094851559428) (lf 3326247) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 127005875298467) (lf 1053962166686400523) (lf 127005875298467) (lf 127005875298467)) (node (lf 15235342531) (lf 9371972910223507357750) (lf 15235342531) (lf 15235342531)) (node (lf 1099008066820260036) (lf 8191047997842755108872) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 14161191059) (lf 3342681) (lf 14161191059) (lf 14161191059)) (node (lf 7449468971) (lf 7084369465202851627036) (lf 7449468971) (lf 7449468971)) (node (lf 110514207752328) (lf 8634103157169387765832) (lf 110514207752328) (lf 110514207752328)) (node (lf 1941733) (lf 7231790286609372577804) (lf 1941733) (lf 1941733))) (node (node (lf 85232590831888008332066826) (lf 900805696441352220) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9002857885867424645268) (lf 819749695819005996) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5973385299) (lf 9150621008329054142554) (lf 5973385299) (lf 5973385299)) (node (lf 1859795) (lf 855785095410728998) (lf 1859795) (lf 1859795)))) (node (node (node (lf 2483134469) (lf 3482023) (lf 2483134469) (lf 2483134469)) (node (lf 2886000675) (lf 1035933476740448320) (lf 2886000675) (lf 2886000675)) (node (lf 17114341567) (lf 8486529193584326639668) (lf 17114341567) (lf 17114341567)) (node (lf 14967070927) (lf 134701986218032) (lf 14967070927) (lf 14967070927))) (node (node (lf 647179) (lf 3375413) (lf 647179) (lf 647179)) (node (lf 101166211170440) (lf 1117018059967332363) (lf 101166211170440) (lf 101166211170440)) (node (lf 1630279) (lf 9371846814931498893376) (lf 1630279) (lf 1630279)) (node (lf 127008828350631) (lf 7010510420318724866056) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 10537312389) (lf 3424615) (lf 10537312389) (lf 10537312389)) (node (lf 62126769446959) (lf 8633941003393546321948) (lf 62126769446959) (lf 62126769446959)) (node (lf 129207314800843) (lf 1053959967663112276) (lf 129207314800843) (lf 129207314800843)) (node (lf 110621361578709332567834670) (lf 828753600296828940) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 1946378253) (lf 864785690750451723) (lf 1946378253) (lf 1946378253)) (node (lf 105015642841255) (lf 1026915279752036396) (lf 105015642841255) (lf 105015642841255)) (node (lf 103367511432038939215151174) (lf 9372063007504822370404) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986798647) (lf 891806190077001770) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 73735) (lf 3244303) (lf 73735) (lf 73735)) (node (lf 29140078338053) (lf 1080973869248479243) (lf 29140078338053) (lf 29140078338053)) (node (lf 1441187619047604256) (lf 8412580088802280210486) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 17248805081) (lf 5460866824533992112136) (lf 17248805081) (lf 17248805081))) (node (node (lf 1433759) (lf 3547567) (lf 1433759) (lf 1433759)) (node (lf 15771984035) (lf 1117021359777448042) (lf 15771984035) (lf 15771984035)) (node (lf 127008023109831) (lf 8486529200181396406336) (lf 127008023109831) (lf 127008023109831)) (node (lf 8121016393) (lf 8781442887394336833544) (lf 8121016393) (lf 8121016393))) (node (node (lf 14429905047) (lf 3408241) (lf 14429905047) (lf 14429905047)) (node (lf 16174686381) (lf 1116978477548601372) (lf 16174686381) (lf 16174686381)) (node (lf 7449747535) (lf 1117019159478976596) (lf 7449747535) (lf 7449747535)) (node (lf 131407411994799) (lf 720658409120333846) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 846764701413228684) (lf 1144008871808172043) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 136902151184567) (lf 8855473077860397006892) (lf 136902151184567) (lf 136902151184567)) (node (lf 9076798002144061571222) (lf 1103478674856214536) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1153058410315284696) (lf 891820483728162884) (lf 1153058410315284696) (lf 1153058410315284696))))) (node (node (node (node (lf 286731) (lf 140204310388927) (lf 286731) (lf 286731)) (node (lf 14966579355) (lf 1053941278180196404) (lf 14966579355) (lf 14966579355)) (node (lf 12819194011) (lf 8633941016587685855284) (lf 12819194011) (lf 12819194011)) (node (lf 1794139) (lf 1103478675661520916) (lf 1794139) (lf 1794139))) (node (node (lf 13490069641) (lf 3326235) (lf 13490069641) (lf 13490069641)) (node (lf 56628540203047) (lf 136347495596043) (lf 56628540203047) (lf 56628540203047)) (node (lf 9445602263833815416992) (lf 8855401025763917086774) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 15369789603) (lf 7453160220494521352200) (lf 15369789603) (lf 15369789603))) (node (node (lf 11879587985) (lf 3293521) (lf 11879587985) (lf 11879587985)) (node (lf 8707709976289488486564) (lf 6715425576528734748700) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 48933166948361) (lf 8486466154184659615816) (lf 48933166948361) (lf 48933166948361)) (node (lf 1071986469458690250) (lf 8191264170624869285896) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 12416458889) (lf 3408255) (lf 12416458889) (lf 12416458889)) (node (lf 1466531) (lf 8855491083462813499420) (lf 1466531) (lf 1466531)) (node (lf 5839167571) (lf 8855491115348650704982) (lf 5839167571) (lf 5839167571)) (node (lf 974947) (lf 7010528450110397169700) (lf 974947) (lf 974947)))) (node (node (node (lf 1335435) (lf 17248952513) (lf 1335435) (lf 1335435)) (node (lf 12953329821) (lf 1035927976698888203) (lf 12953329821) (lf 12953329821)) (node (lf 12684992669) (lf 1080962874132299828) (lf 12684992669) (lf 12684992669)) (node (lf 745501) (lf 1103478676869480486) (lf 745501) (lf 745501))) (node (node (lf 95118293082253) (lf 3260715) (lf 95118293082253) (lf 95118293082253)) (node (lf 12416508069) (lf 1080983766665396314) (lf 12416508069) (lf 12416508069)) (node (lf 55531042054213) (lf 9150639002936354357302) (lf 55531042054213) (lf 55531042054213)) (node (lf 1099008066820014244) (lf 720650712538939400) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 12013756563) (lf 3244383) (lf 12013756563) (lf 12013756563)) (node (lf 11879702699) (lf 8412535038512355262492) (lf 11879702699) (lf 11879702699)) (node (lf 1663051) (lf 8634112164368642523208) (lf 1663051) (lf 1663051)) (node (lf 62129856929895) (lf 7969660049559096819724) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10537361555) (lf 1026906483658555403) (lf 10537361555) (lf 10537361555)) (node (lf 11437260579116744491030) (lf 864785692092792876) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 5973385285) (lf 9371999951612480929882) (lf 5973385285) (lf 5973385285)) (node (lf 2040053) (lf 101166210482214) (lf 2040053) (lf 2040053)))) (node (node (node (lf 4630814725) (lf 3211529) (lf 4630814725) (lf 4630814725)) (node (lf 11476967587) (lf 109960491597896) (lf 11476967587) (lf 11476967587)) (node (lf 140200686117039) (lf 9371972909123995729972) (lf 140200686117039) (lf 140200686117039)) (node (lf 17114587351) (lf 134703329247300) (lf 17114587351) (lf 17114587351))) (node (node (lf 81605370723245044590002182) (lf 3522869) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 58827026571307) (lf 1053968765970890854) (lf 58827026571307) (lf 58827026571307)) (node (lf 56630687883331) (lf 1035933474257272896) (lf 56630687883331) (lf 56630687883331)) (node (lf 135805189808295) (lf 747672310303211528) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 810733704834072708) (lf 3342697) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 62126769446929) (lf 7896107269240841109532) (lf 62126769446929) (lf 62126769446929)) (node (lf 13624713357) (lf 1026940568519524436) (lf 13624713357) (lf 13624713357)) (node (lf 110621361574202983892762670) (lf 7969786150348663422988) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1946329101) (lf 94563637493771) (lf 1946329101) (lf 1946329101)) (node (lf 135802505322647) (lf 1116987273641623596) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610110881991) (lf 9372026979807314968678) (lf 122610110881991) (lf 122610110881991)) (node (lf 16712130775) (lf 891809488611885104) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 1122439) (lf 3178773) (lf 1122439) (lf 1122439)) (node (lf 11611185315) (lf 117656804573268) (lf 11611185315) (lf 11611185315)) (node (lf 175926222913568) (lf 8043681236124437119030) (lf 175926222913568) (lf 175926222913568)) (node (lf 17181688024) (lf 6272523563778688778248) (lf 17181688024) (lf 17181688024))) (node (node (lf 1187857) (lf 3260741) (lf 1187857) (lf 1187857)) (node (lf 26941055131661) (lf 1117024658312331376) (lf 26941055131661) (lf 26941055131661)) (node (lf 8486466157489772093574) (lf 8855473088855513284672) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 8121098313) (lf 101164197216264) (lf 8121098313) (lf 8121098313))) (node (node (lf 10805764245) (lf 3391859) (lf 10805764245) (lf 10805764245)) (node (lf 12953460881) (lf 9150548916650155622428) (lf 12953460881) (lf 12953460881)) (node (lf 6375989319) (lf 1144042956669141076) (lf 6375989319) (lf 6375989319)) (node (lf 9372026984762366017742) (lf 891795194960723990) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 2214846491) (lf 864790093830291508) (lf 2214846491) (lf 2214846491)) (node (lf 12953526453) (lf 9150638997438796218412) (lf 12953526453) (lf 12953526453)) (node (lf 1777753) (lf 1103490769484300296) (lf 1777753) (lf 1777753)) (node (lf 1153058410180837560) (lf 8781623067663315697738) (lf 1153058410180837560) (lf 1153058410180837560))))) (node (node (node (node (lf 548899) (lf 1153061708850118846) (lf 548899) (lf 548899)) (node (lf 1318945) (lf 1116991672963498036) (lf 1318945) (lf 1318945)) (node (lf 104466222497946) (lf 8043681235024925491252) (lf 104466222497946) (lf 104466222497946)) (node (lf 6107521051) (lf 1103512760522489876) (lf 6107521051) (lf 6107521051))) (node (node (lf 221195) (lf 3277089) (lf 221195) (lf 221195)) (node (lf 10847144912193109417990) (lf 1080981567373705302) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 5033746499) (lf 8634058111277509328950) (lf 5033746499) (lf 5033746499)) (node (lf 15772442819) (lf 6125012661583527231496) (lf 15772442819) (lf 15772442819))) (node (node (lf 1812111379) (lf 3391829) (lf 1812111379) (lf 1812111379)) (node (lf 8707709976289488437388) (lf 7896017197248293535772) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5436416009) (lf 9371909869724328706120) (lf 5436416009) (lf 5436416009)) (node (lf 1071985919098699946) (lf 5682263784414951669772) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 828750302433935496) (lf 3539327) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 169328347856916) (lf 9372026939125384740892) (lf 169328347856916) (lf 169328347856916)) (node (lf 5839151123) (lf 9372062999808240975958) (lf 5839151123) (lf 5839151123)) (node (lf 1666396739890462770) (lf 7453277329477995986980) (lf 1666396739890462770) (lf 1666396739890462770)))) (node (node (node (lf 1597603) (lf 3195139) (lf 1597603) (lf 1597603)) (node (lf 12953329821) (lf 1116992772206690358) (lf 12953329821) (lf 12953329821)) (node (lf 69823350956087) (lf 8855401024664405458996) (lf 69823350956087) (lf 69823350956087)) (node (lf 69825364451415) (lf 1103512761730449446) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 10537246853) (lf 3440941) (lf 10537246853) (lf 10537246853)) (node (lf 12416508041) (lf 1117012563684425818) (lf 12416508041) (lf 12416508041)) (node (lf 13490495683) (lf 900825484228100160) (lf 13490495683) (lf 13490495683)) (node (lf 7449927719) (lf 7010501413119470108680) (lf 7449927719) (lf 7449927719))) (node (node (lf 29139004465171) (lf 3514795) (lf 29139004465171) (lf 29139004465171)) (node (lf 11745452199) (lf 9150404801462079504412) (lf 11745452199) (lf 11745452199)) (node (lf 12175328519692063694858) (lf 8855491107652069310536) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 62129856897071) (lf 828747003226963980) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 14698143899) (lf 1053928083772227612) (lf 14698143899) (lf 14698143899)) (node (lf 11437512784544503480342) (lf 8043681230626878980140) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 12544182333624451366932) (lf 8634112179761805312100) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 8523817079) (lf 7453376409769309945894) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 13221568645) (lf 3326217) (lf 13221568645) (lf 13221568645)) (node (lf 12013854883) (lf 963880280748900424) (lf 12013854883) (lf 12013854883)) (node (lf 17114325175) (lf 9371981916323250487348) (lf 17114325175) (lf 17114325175)) (node (lf 122610245099727) (lf 134706147819630) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 1433745) (lf 3522871) (lf 1433745) (lf 1433745)) (node (lf 10994736874783114616842) (lf 1080990363735162982) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 98531217821735768159698950) (lf 1144019866924777536) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1108012517094375590) (lf 6494019600652427411464) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 10256777031044682629126) (lf 3457387) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11879702701) (lf 8633977032190565351452) (lf 11879702701) (lf 11879702701)) (node (lf 13557596300) (lf 1144034160575987796) (lf 13557596300) (lf 13557596300)) (node (lf 132507192090799) (lf 828747003763834900) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 86322065875085) (lf 1035922479140667403) (lf 86322065875085) (lf 86322065875085)) (node (lf 9076653869361651925142) (lf 8486484153190006341676) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122609976631447) (lf 9372063010803357253738) (lf 122609976631447) (lf 122609976631447)) (node (lf 17114783927) (lf 891817192172601406) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1122313) (lf 3326229) (lf 1122313) (lf 1122313)) (node (lf 125905692565667) (lf 125351037141003) (lf 125905692565667) (lf 125905692565667)) (node (lf 106115691389089) (lf 9150485880549023481910) (lf 106115691389089) (lf 106115691389089)) (node (lf 17181638816) (lf 7453115184498247565320) (lf 17181638816) (lf 17181638816))) (node (node (lf 5435957261) (lf 3227975) (lf 5435957261) (lf 5435957261)) (node (lf 1351106279510458404) (lf 1144050654123114616) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 48933166964805) (lf 9150666030031676768320) (lf 48933166964805) (lf 48933166964805)) (node (lf 1621361844068057160) (lf 7305766411889671651336) (lf 1621361844068057160) (lf 1621361844068057160))) (node (node (lf 10805764233) (lf 3252619) (lf 10805764233) (lf 10805764233)) (node (lf 8855301943827497320592) (lf 8855419025868775440412) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14966972619) (lf 8412697199984778100822) (lf 14966972619) (lf 14966972619)) (node (lf 9372026984762097385646) (lf 8781442897289941483546) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 2080595991) (lf 98965106884660) (lf 2080595991) (lf 2080595991)) (node (lf 16711622837) (lf 7379517383576880857140) (lf 16711622837) (lf 16711622837)) (node (lf 66526426865737) (lf 1103503963624030216) (lf 66526426865737) (lf 66526426865737)) (lf 2007277))))) (node (node (node (node (node (lf 90117) (lf 69826438225983) (lf 90117) (lf 90117)) (node (lf 6375858207) (lf 1026919680147488820) (lf 6375858207) (lf 6375858207)) (node (lf 2039993) (lf 8486322028001467220020) (lf 2039993) (lf 2039993)) (node (lf 16711885015) (lf 1103478675124649996) (lf 16711885015) (lf 16711885015))) (node (node (lf 1188989885118226438) (lf 3293463) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 15369412773) (lf 128651921014868) (lf 15369412773) (lf 15369412773)) (node (lf 141300197695665) (lf 1035927976699134006) (lf 141300197695665) (lf 141300197695665)) (node (lf 7181492323) (lf 7305577260705321746440) (lf 7181492323) (lf 7181492323))) (node (node (lf 5436088337) (lf 3195211) (lf 5436088337) (lf 5436088337)) (node (lf 97318390292621) (lf 7895981168451274506268) (lf 97318390292621) (lf 97318390292621)) (node (lf 5973286983) (lf 1035937872303784008) (lf 5973286983) (lf 5973286983)) (node (lf 1630363545428901930) (lf 8191237149027105013768) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 14564139159) (lf 3473785) (lf 14564139159) (lf 14564139159)) (node (lf 12282405043) (lf 8855464061865049227292) (lf 12282405043) (lf 12282405043)) (node (lf 1513271052884099144) (lf 8634103164865969160278) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 62129856716849) (lf 855785095008075808) (lf 62129856716849) (lf 62129856716849)))) (node (node (node (lf 1335429) (lf 17249067249) (lf 1335429) (lf 1335429)) (node (lf 1297071879269629968) (lf 900819985864507403) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 1548461) (lf 9150485879449511854132) (lf 1548461) (lf 1548461)) (node (lf 122610245001371) (lf 1103475378200330276) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 1400971) (lf 3227943) (lf 1400971) (lf 1400971)) (node (lf 12282355879) (lf 1026940571136852058) (lf 12282355879) (lf 12282355879)) (node (lf 15235326147) (lf 8634103147273783115830) (lf 15235326147) (lf 15235326147)) (node (lf 6778560549) (lf 7231817306008113594376) (lf 6778560549) (lf 6778560549))) (node (node (lf 10134659219) (lf 3211609) (lf 10134659219) (lf 10134659219)) (node (lf 7449485359) (lf 8855247889082935050268) (lf 7449485359) (lf 7449485359)) (node (lf 119310502109321) (lf 9150566955237920948296) (lf 119310502109321) (lf 119310502109321)) (node (lf 16175177957) (lf 6493920523659648335884) (lf 16175177957) (lf 16175177957))) (node (node (lf 972878685320413320) (lf 819740903148535836) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 9002857885867424759956) (lf 8412526040109193527340) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14698569923) (lf 9371972930014716657754) (lf 14698569923) (lf 14698569923)) (node (lf 2023651) (lf 828755801064947750) (lf 2023651) (lf 2023651)))) (node (node (node (lf 2483101701) (lf 3326211) (lf 2483101701) (lf 2483101701)) (node (lf 1335331) (lf 105562176651328) (lf 1335331) (lf 1335331)) (node (lf 12953575607) (lf 8855419039062914973748) (lf 12953575607) (lf 12953575607)) (node (lf 12913288357382309134366) (lf 1103489672657010736) (lf 12913288357382309134366) (lf 12913288357382309134366))) (node (node (lf 385041) (lf 3244337) (lf 385041) (lf 385041)) (node (lf 828759099600830600) (lf 1080989263955099748) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 125907571875973) (lf 8633977051981774651456) (lf 125907571875973) (lf 125907571875973)) (node (lf 108203214782563297027211302) (lf 6272640657369000624136) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 10537312403) (lf 3424613) (lf 10537312403) (lf 10537312403)) (node (lf 16040583343) (lf 8043645193033766928412) (lf 16040583343) (lf 16040583343)) (node (lf 15772246211) (lf 9372062992111659581512) (lf 15772246211) (lf 15772246211)) (node (lf 69826438291535) (lf 7010501415318493364236) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 18143888236557) (lf 1116978478823964700) (lf 18143888236557) (lf 18143888236557)) (node (lf 101717107859607) (lf 9371846803936382615596) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232775720983) (lf 9150639028225121796196) (lf 52232775720983) (lf 52232775720983)) (node (lf 8523800663) (lf 7969786166841337839658) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 13221666949) (lf 3326221) (lf 13221666949) (lf 13221666949)) (node (lf 1351717) (lf 1035937872303685643) (lf 1351717) (lf 1351717)) (node (lf 9371810785588483047582) (lf 9372026952319524274228) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 140202699579599) (lf 134703731048522) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 1302663) (lf 3440961) (lf 1302663) (lf 1302663)) (node (lf 15772000427) (lf 1144040758518464614) (lf 15772000427) (lf 15772000427)) (node (lf 127008023060679) (lf 8855419045659984740416) (lf 127008023060679) (lf 127008023060679)) (node (lf 6913040457) (lf 8191120055436793167880) (lf 6913040457) (lf 6913040457))) (node (node (lf 14429642899) (lf 3285391) (lf 14429642899) (lf 14429642899)) (node (lf 132504104607919) (lf 1035913683047972892) (lf 132504104607919) (lf 132504104607919)) (node (lf 5436465227) (lf 1144039658134208596) (lf 5436465227) (lf 5436465227)) (node (lf 140203907735727) (lf 7453178242589612261398) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 103914386137229) (lf 1080958476085461003) (lf 103914386137229) (lf 103914386137229)) (node (lf 12416639157) (lf 8486529189186280128556) (lf 12416639157) (lf 12416639157)) (node (lf 135804116066455) (lf 1103472077786349576) (lf 135804116066455) (lf 135804116066455)) (node (lf 2039929) (lf 1071975470918910040) (lf 2039929) (lf 2039929))))) (node (node (node (node (lf 155655) (lf 141304358887647) (lf 155655) (lf 155655)) (node (lf 14966595743) (lf 1035926879670681652) (lf 14966595743) (lf 14966595743)) (node (lf 12684976283) (lf 7379562419573154644020) (lf 12684976283) (lf 12684976283)) (node (lf 16711885001) (lf 134699570298892) (lf 16711885001) (lf 16711885001))) (node (node (lf 13490004101) (lf 3244315) (lf 13490004101) (lf 13490004101)) (node (lf 1368103) (lf 131948912214027) (lf 1368103) (lf 1368103)) (node (lf 9445602264933595545760) (lf 1144014369366638646) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15504023779) (lf 6272568599774962565128) (lf 15504023779) (lf 15504023779))) (node (node (lf 11879456909) (lf 3211601) (lf 11879456909) (lf 11879456909)) (node (lf 103915460010125) (lf 8633850931400998748188) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436416069) (lf 1144024264971288648) (lf 5436416069) (lf 5436416069)) (node (lf 131407411962027) (lf 8191246156226359771144) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 12416360585) (lf 3416479) (lf 12416360585) (lf 12416360585)) (node (lf 1499315) (lf 8855473069064303984668) (lf 1499315) (lf 1499315)) (node (lf 12396716465226540187664) (lf 8855473100950141190230) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1153054011731837104) (lf 1071957877122252832) (lf 1153054011731837104) (lf 1153054011731837104)))) (node (node (node (lf 1335431) (lf 2105593) (lf 1335431) (lf 1335431)) (node (lf 12953329823) (lf 1026920777309929483) (lf 12953329823) (lf 12953329823)) (node (lf 12953559197) (lf 1026919677798547508) (lf 12953559197) (lf 12953559197)) (node (lf 120410617757850) (lf 1103500666968145956) (lf 120410617757850) (lf 120410617757850))) (node (node (lf 9887652990688889487364) (lf 3162411) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 127005875364007) (lf 1080983764853276679) (lf 127005875364007) (lf 127005875364007)) (node (lf 14161633475) (lf 8855473083357955145782) (lf 14161633475) (lf 14161633475)) (node (lf 1099008066820260004) (lf 6125039683181291503624) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 10403111059) (lf 3473755) (lf 10403111059) (lf 10403111059)) (node (lf 4228243495) (lf 7379517370382741323804) (lf 4228243495) (lf 4228243495)) (node (lf 972888033719779464) (lf 8855464086054305038408) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 15906676909) (lf 7305577262904345001996) (lf 15906676909) (lf 15906676909))) (node (node (lf 10404368998033204142090) (lf 85767544340491) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 1499191) (lf 8043600165833586163756) (lf 1499191) (lf 1499191)) (node (lf 48933972369429) (lf 9371981937213971415130) (lf 48933972369429) (lf 48933972369429)) (node (lf 1859763) (lf 882806693175001126) (lf 1859763) (lf 1859763)))) (node (node (node (lf 4630618117) (lf 3547567) (lf 4630618117) (lf 4630618117)) (node (lf 3422871587) (lf 1116998268757737483) (lf 3422871587) (lf 3422871587)) (node (lf 106115691372719) (lf 8634103146174271488052) (lf 106115691372719) (lf 106115691372719)) (node (lf 17114587355) (lf 1103500667773452336) (lf 17114587355) (lf 17114587355))) (node (node (lf 385055) (lf 3391797) (lf 385055) (lf 385055)) (node (lf 101166882275464) (lf 1117018061242564708) (lf 101166882275464) (lf 101166882275464)) (node (lf 47833655337027) (lf 963875879145603136) (lf 47833655337027) (lf 47833655337027)) (node (lf 135805726941383) (lf 7231871349203642138632) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 12147990677) (lf 3178857) (lf 12147990677) (lf 12147990677)) (node (lf 35737416605713) (lf 8855301932278463594524) (lf 35737416605713) (lf 35737416605713)) (node (lf 129207314768067) (lf 1080981565829988436) (lf 129207314768067) (lf 129207314768067)) (node (lf 110620845065368920025317422) (lf 7010528436916257636364) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 18143888187405) (lf 864785695783780396) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015642841239) (lf 1035922479140995116) (lf 105015642841239) (lf 105015642841239)) (node (lf 103367511432038939215151126) (lf 8855491124144743727206) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986667575) (lf 891813893100847152) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 188423) (lf 3260687) (lf 188423) (lf 188423)) (node (lf 55528894341157) (lf 1117002667811340360) (lf 55528894341157) (lf 55528894341157)) (node (lf 175926223028272) (lf 8855301946572114755638) (lf 175926223028272) (lf 175926223028272)) (node (lf 14967054497) (lf 5682227753418909384712) (lf 14967054497) (lf 14967054497))) (node (node (lf 1695903) (lf 3178821) (lf 1695903) (lf 1695903)) (node (lf 8633859947400709554314) (lf 1117024657037197319) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7896134315035445444742) (lf 8855464081656258527296) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8121098341) (lf 855785093397463048) (lf 8121098341) (lf 8121098341))) (node (node (lf 100615985488019) (lf 3457393) (lf 100615985488019) (lf 100615985488019)) (node (lf 106114751766673) (lf 1144000075715477532) (lf 106114751766673) (lf 106114751766673)) (node (lf 5302214727) (lf 1144040757645852756) (lf 5302214727) (lf 5302214727)) (node (lf 140203773485263) (lf 8781370837496880168982) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 846763051944411276) (lf 819754091852234763) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1515703) (lf 9150620983040286703660) (lf 1515703) (lf 1515703)) (node (lf 9076770979996205891734) (lf 134702523547656) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1153058410315284664) (lf 8781560015069509140550) (lf 1153058410315284664) (lf 1153058410315284664))))) (node (node (node (node (lf 548875) (lf 140204310257855) (lf 548875) (lf 548875)) (node (lf 12819095703) (lf 1080962874132037643) (lf 12819095703) (lf 12819095703)) (node (lf 12013887643) (lf 9150449850652492824628) (lf 12013887643) (lf 12013887643)) (node (lf 6376087635) (lf 134702523645972) (lf 6376087635) (lf 6376087635))) (node (node (lf 1646729) (lf 3178785) (lf 1646729) (lf 1646729)) (node (lf 10846928735012479320070) (lf 136348770959444) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1597507) (lf 9150548930943806783542) (lf 1597507) (lf 1597507)) (node (lf 15772475619) (lf 675614716265152520) (lf 15772475619) (lf 15772475619))) (node (node (lf 792721505079361672) (lf 3342673) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 8707655931444491223180) (lf 7084360458003596869660) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 4899512329) (lf 8634040106774604464200) (lf 4899512329) (lf 4899512329)) (node (lf 1071986469458690218) (lf 972852292208951304) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 14563942537) (lf 3441023) (lf 14563942537) (lf 14563942537)) (node (lf 1466515) (lf 9150638988642703196188) (lf 1466515) (lf 1466515)) (node (lf 6107603027) (lf 9150639020528540401750) (lf 6107603027) (lf 6107603027)) (node (lf 974899) (lf 7453250307880231714852) (lf 974899) (lf 974899)))) (node (node (node (lf 1597579) (lf 2105537) (lf 1597579) (lf 1597579)) (node (lf 1319069) (lf 1035927979182309430) (lf 1319069) (lf 1319069)) (node (lf 1564735) (lf 1116991671688134708) (lf 1564735) (lf 1564735)) (node (lf 696349) (lf 134702523793446) (lf 696349) (lf 696349))) (node (node (lf 10537279629) (lf 3309867) (lf 10537279629) (lf 10537279629)) (node (lf 11208532105) (lf 1117012562409111559) (lf 11208532105) (lf 11208532105)) (node (lf 11953868501719538221060) (lf 9150666024534118629430) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1892455) (lf 6125057697579801018376) (lf 1892455) (lf 1892455))) (node (node (lf 14161240211) (lf 3277151) (lf 14161240211) (lf 14161240211)) (node (lf 11879702695) (lf 8486322014807327686684) (lf 11879702695) (lf 11879702695)) (node (lf 58829979639883) (lf 8855473093253559795784) (lf 58829979639883) (lf 58829979639883)) (node (lf 69826572574827) (lf 8191020978444014092300) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 120407060603027) (lf 1026906486276390940) (lf 120407060603027) (lf 120407060603027)) (node (lf 11437512784544503578662) (lf 8043645201829859950636) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 5973385237) (lf 9150666044325327929434) (lf 5973385237) (lf 5973385237)) (node (lf 2007269) (lf 972878685722574886) (lf 2007269) (lf 2007269)))) (node (node (node (lf 9463472261) (lf 3227913) (lf 9463472261) (lf 9463472261)) (node (lf 12013838499) (lf 963880277192015879) (lf 12013838499) (lf 12013838499)) (node (lf 140200686117023) (lf 8634112153373526245428) (lf 140200686117023) (lf 140200686117023)) (node (lf 14967038111) (lf 134703463465030) (lf 14967038111) (lf 14967038111))) (node (node (lf 1187979) (lf 3359031) (lf 1187979) (lf 1187979)) (node (lf 58826892337187) (lf 1080990361923141639) (lf 58826892337187) (lf 58826892337187)) (node (lf 98530627489893313900199942) (lf 1053947873035190336) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1108016365720846534) (lf 7969741112153366380552) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1237015) (lf 3359083) (lf 1237015) (lf 1237015)) (node (lf 11215908654132681342992) (lf 8043681221830785957916) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 15906463885) (lf 1035947767908483156) (lf 15906463885) (lf 15906463885)) (node (lf 132507192090855) (lf 8781442889593360089100) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 88521223397525) (lf 981879285827190828) (lf 88521223397525) (lf 88521223397525)) (node (lf 135801968320663) (lf 1144008871808499756) (lf 135801968320663) (lf 135801968320663)) (node (lf 122610110881943) (lf 9372063008604333998182) (lf 122610110881943) (lf 122610110881943)) (node (lf 16712130743) (lf 8781541988576371720240) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 1237127) (lf 3195157) (lf 1237127) (lf 1237127)) (node (lf 12148056227) (lf 117657073008724) (lf 12148056227) (lf 12148056227)) (node (lf 106115691421881) (lf 8412616117599299239990) (lf 106115691421881) (lf 106115691421881)) (node (lf 14899937440) (lf 6493884492663606050824) (lf 14899937440) (lf 14899937440))) (node (node (lf 1140957193) (lf 3342661) (lf 1140957193) (lf 1140957193)) (node (lf 24741897609229) (lf 1144046255204073483) (lf 24741897609229) (lf 24741897609229)) (node (lf 8486466157489704943750) (lf 9150620994035402981440) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1621357445350457416) (lf 972878683709308936) (lf 1621357445350457416) (lf 1621357445350457416))) (node (node (lf 10134659209) (lf 3424627) (lf 10134659209) (lf 10134659209)) (node (lf 16174817457) (lf 9371909845535072895004) (lf 16174817457) (lf 16174817457)) (node (lf 7449731143) (lf 1117024657037197396) (lf 7449731143) (lf 7449731143)) (node (lf 9372026984762366017710) (lf 828750302701420570) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 2214846487) (lf 900818890580885556) (lf 2214846487) (lf 2214846487)) (node (lf 12953526453) (lf 9150666019036560490540) (lf 12953526453) (lf 12953526453)) (node (lf 48934106603593) (lf 1103492968507588616) (lf 48934106603593) (lf 48934106603593)) (node (lf 2105589) (lf 1071975465952673872) (lf 2105589) (lf 2105589))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1153061708849987774) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10625612834976808796176) (lf 1144013269854748683) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 103366039781530) (lf 8412616116499787612212) (lf 103366039781530) (lf 103366039781530)) (node (lf 52232909840411) (lf 1103478675795738646) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 352267) (lf 3326241) (lf 352267) (lf 352267)) (node (lf 88859811120685952352403462) (lf 1080981567642140758) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5570650179) (lf 8855419040162426601526) (lf 5570650179) (lf 5570650179)) (node (lf 15772442787) (lf 6272586614173472079880) (lf 15772442787) (lf 15772442787))) (node (node (lf 3422724115) (lf 3359063) (lf 3422724115) (lf 3422724115)) (node (lf 1433647) (lf 8043591149838238384156) (lf 1433647) (lf 1433647)) (node (lf 5973286921) (lf 8412697192288196706376) (lf 5973286921) (lf 5973286921)) (node (lf 16175177963) (lf 5903624713299868942348) (lf 16175177963) (lf 16175177963))) (node (node (lf 972865490509791368) (lf 126452897726475) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 1387137825643986964) (lf 9372062967922403770396) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 102157552558725185994768402) (lf 8486529214475047567450) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2023669) (lf 7969786163542802956324) (lf 2023669) (lf 2023669)))) (node (node (node (lf 7158066364012550996100) (lf 3227907) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12953329809) (lf 1116992771199516683) (lf 12953329809) (lf 12953329809)) (node (lf 69823350956079) (lf 9150548929844295155764) (lf 69823350956079) (lf 69823350956079)) (node (lf 69825364451407) (lf 1103478677137915946) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 11610988677) (lf 3457325) (lf 11610988677) (lf 11610988677)) (node (lf 12416589989) (lf 1035953265466703883) (lf 12416589989) (lf 12416589989)) (node (lf 125907571876035) (lf 7896107289032050409536) (lf 125907571876035) (lf 125907571876035)) (node (lf 6912794663) (lf 7305649318299359805448) (lf 6912794663) (lf 6912794663))) (node (node (lf 46732801122323) (lf 3195235) (lf 46732801122323) (lf 46732801122323)) (node (lf 12819226795) (lf 9371765730346996776988) (lf 12819226795) (lf 12819226795)) (node (lf 99740291233317385788735498) (lf 9150639012831959007304) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 69826572574767) (lf 7305604284502109274124) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14698111123) (lf 1053928081825431563) (lf 14698111123) (lf 14698111123)) (node (lf 101717107957927) (lf 8412616112101741101100) (lf 101717107957927) (lf 101717107957927)) (node (lf 1761367) (lf 8855473108646722584676) (lf 1761367) (lf 1761367)) (node (lf 8121147495) (lf 891803991053746214) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 10000375941) (lf 3178765) (lf 10000375941) (lf 10000375941)) (node (lf 15235080355) (lf 981894678989979720) (lf 15235080355) (lf 15235080355)) (node (lf 17114325167) (lf 8855491096656953032756) (lf 17114325167) (lf 17114325167)) (node (lf 140202699612375) (lf 1103490773510832196) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 1695889) (lf 3309887) (lf 1695889) (lf 1695889)) (node (lf 10994736874783047434250) (lf 1117019160485757030) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 118210990497987) (lf 8412679173491640680512) (lf 118210990497987) (lf 118210990497987)) (node (lf 1108016365720617126) (lf 828755799051681800) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 10256777044238822162438) (lf 3539307) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 106114751783085) (lf 8855337961075482624028) (lf 106114751783085) (lf 106114751783085)) (node (lf 15839346828) (lf 1035953265466703956) (lf 15839346828) (lf 15839346828)) (node (lf 140203907735783) (lf 7305604288900155785236) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 103914386186381) (lf 1035922481624170540) (lf 103914386186381) (lf 103914386186381)) (node (lf 9076626847213796245654) (lf 8634058105779951190060) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 118211661586583) (lf 9372063014101892137072) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577781975) (lf 909835988728627270) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1188959098322862084) (lf 3162391) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12148121765) (lf 125353654517844) (lf 12148121765) (lf 12148121765)) (node (lf 106115691323553) (lf 9371846809433940754486) (lf 106115691323553) (lf 106115691323553)) (node (lf 1859683) (lf 630578719991365640) (lf 1859683) (lf 1859683))) (node (node (lf 2214731785) (lf 3260743) (lf 2214731785) (lf 2214731785)) (node (lf 1351106279510458380) (lf 6715389547731715719196) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 4899528773) (lf 9372062987713613070400) (lf 4899528773) (lf 4899528773)) (node (lf 1925227) (lf 7453340364479616499720) (lf 1925227) (lf 1925227))) (node (node (lf 12416458903) (lf 3375481) (lf 12416458903) (lf 12416458903)) (node (lf 1466419) (lf 9150566931048665137180) (lf 1466419) (lf 1466419)) (node (lf 16040714443) (lf 8855419057754612645974) (lf 16040714443) (lf 16040714443)) (node (lf 9372022478413690945710) (lf 8781505947684724785178) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 4228112411) (lf 98961684070411) (lf 4228112411) (lf 4228112411)) (node (lf 16711622837) (lf 819754093865517108) (lf 16711622837) (lf 16711622837)) (node (lf 1549287205854937160) (lf 1103512759717183496) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 2007229))))) (node (node (node (node (node (lf 155653) (lf 1720444884563640414) (lf 155653) (lf 155653)) (node (lf 10805829787) (lf 1026919677798285323) (lf 10805829787) (lf 10805829787)) (node (lf 12819341491) (lf 8633895980591412068404) (lf 12819341491) (lf 12819341491)) (node (lf 1777879) (lf 134702523580428) (lf 1777879) (lf 1777879))) (node (node (lf 9731907717) (lf 3326231) (lf 9731907717) (lf 9731907717)) (node (lf 15369281669) (lf 128649974677515) (lf 15369281669) (lf 15369281669)) (node (lf 141300197630113) (lf 1053942375477051446) (lf 141300197630113) (lf 141300197630113)) (node (lf 6913024067) (lf 666607517010395144) (lf 6913024067) (lf 6913024067))) (node (node (lf 5436219409) (lf 3244363) (lf 5436219409) (lf 5436219409)) (node (lf 95119232770189) (lf 8043555121041219354652) (lf 95119232770189) (lf 95119232770189)) (node (lf 48933166964745) (lf 1053952271081701448) (lf 48933166964745) (lf 48933166964745)) (node (lf 1630361895557480490) (lf 7453376393276635529224) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 10805747849) (lf 3539321) (lf 10805747849) (lf 10805747849)) (node (lf 1482931) (lf 9150611967044938924060) (lf 1482931) (lf 1482931)) (node (lf 1513254010252492816) (lf 8855464093750886432854) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 7583965233) (lf 891813892027105312) (lf 7583965233) (lf 7583965233)))) (node (node (node (lf 1597573) (lf 2105599) (lf 1597573) (lf 1597573)) (node (lf 1297071879269613584) (lf 900819990360948790) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 1548445) (lf 9371846808334429126708) (lf 1548445) (lf 1548445)) (node (lf 122060489244874) (lf 1103478676735262756) (lf 122060489244874) (lf 122060489244874))) (node (node (lf 1663115) (lf 3260711) (lf 1663115) (lf 1663115)) (node (lf 15503581351) (lf 1035947767908483083) (lf 15503581351) (lf 15503581351)) (node (lf 13624729795) (lf 8855464076158700388406) (lf 13624729795) (lf 13624729795)) (node (lf 1603336999258325028) (lf 7305604282303086018568) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 10403094675) (lf 3227993) (lf 10403094675) (lf 10403094675)) (node (lf 3154468903) (lf 9150395794262824747036) (lf 3154468903) (lf 3154468903)) (node (lf 118760746303684) (lf 9371927884122838220872) (lf 118760746303684) (lf 118760746303684)) (node (lf 1974509) (lf 828743704692031500) (lf 1974509) (lf 1974509))) (node (node (lf 1269787) (lf 819740897712504843) (lf 1269787) (lf 1269787)) (node (lf 9002839869819446395028) (lf 8633886968994110799916) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14698569875) (lf 8634112174264247173210) (lf 14698569875) (lf 14698569875)) (node (lf 2023635) (lf 828759099599880230) (lf 2023635) (lf 2023635)))) (node (node (node (lf 4630585349) (lf 3350935) (lf 4630585349) (lf 4630585349)) (node (lf 2617548835) (lf 1026926274868150283) (lf 2617548835) (lf 2617548835)) (node (lf 12953575599) (lf 9150566944242804670516) (lf 12953575599) (lf 12953575599)) (node (lf 105785658223678075989245982) (lf 1103490772168654896) (lf 105785658223678075989245982) (lf 105785658223678075989245982))) (node (node (lf 647185) (lf 3309873) (lf 647185) (lf 647185)) (node (lf 101166882275492) (lf 1080989262411497483) (lf 101166882275492) (lf 101166882275492)) (node (lf 15369543813) (lf 8855337980866691924032) (lf 15369543813) (lf 15369543813)) (node (lf 131407143526599) (lf 6494001586253917896712) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 12147925139) (lf 3457381) (lf 12147925139) (lf 12147925139)) (node (lf 1450033) (lf 8412580074508629049372) (lf 1450033) (lf 1450033)) (node (lf 15772377291) (lf 981902372551442516) (lf 15772377291) (lf 15772377291)) (node (lf 69826438291503) (lf 7453223273088327909388) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 2214830107) (lf 810742494416699403) (lf 2214830107) (lf 2214830107)) (node (lf 135802102669479) (lf 963864884029325356) (lf 135802102669479) (lf 135802102669479)) (node (lf 48934106488855) (lf 9150666049822886068324) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523800631) (lf 8781442906086034505770) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 13221798021) (lf 3162383) (lf 13221798021) (lf 13221798021)) (node (lf 29140078338083) (lf 1080973869248479239) (lf 29140078338083) (lf 29140078338083)) (node (lf 1581121) (lf 9372062981116543303732) (lf 1581121) (lf 1581121)) (node (lf 140202699579551) (lf 134704670638160) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 1433735) (lf 3473729) (lf 1433735) (lf 1433735)) (node (lf 11745452195) (lf 1117021358502264839) (lf 11745452195) (lf 11745452195)) (node (lf 127007486173379) (lf 9150566950839874437184) (lf 127007486173379) (lf 127007486173379)) (node (lf 8121098343) (lf 7305703361494888349704) (lf 8121098343) (lf 8121098343))) (node (node (lf 12282224791) (lf 3309935) (lf 12282224791) (lf 12282224791)) (node (lf 12953460909) (lf 1053928081825890332) (lf 12953460909) (lf 12953460909)) (node (lf 5436465223) (lf 1053968763756265556) (lf 5436465223) (lf 5436465223)) (node (lf 140203773485287) (lf 7305631311597431685142) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 720662262378037388) (lf 1116987273641295883) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12953526455) (lf 8855464070661142249516) (lf 12953526455) (lf 12953526455)) (node (lf 9076798002144061571270) (lf 1103473177297993736) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121147481) (lf 891817185193279550) (lf 8121147481) (lf 8121147481))))) (node (node (node (node (lf 548871) (lf 141304358887615) (lf 548871) (lf 548871)) (node (lf 10671579287) (lf 1053941277911760948) (lf 10671579287) (lf 10671579287)) (node (lf 12819259563) (lf 864790090139303988) (lf 12819259563) (lf 12819259563)) (node (lf 1777865) (lf 1103464382010146836) (lf 1777865) (lf 1777865))) (node (node (lf 1187977) (lf 3277083) (lf 1187977) (lf 1187977)) (node (lf 30239724199971) (lf 131950724382804) (lf 30239724199971) (lf 30239724199971)) (node (lf 9445602264933595480224) (lf 8043744286519220420662) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15772459235) (lf 7231799291609604079624) (lf 15772459235) (lf 15772459235))) (node (node (lf 10805715081) (lf 3244369) (lf 10805715081) (lf 10805715081)) (node (lf 130303739076749) (lf 8855211860285916020764) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535120437257) (lf 8043744296414825070664) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407411765419) (lf 8781541966586139164680) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 14563844233) (lf 3359103) (lf 14563844233) (lf 14563844233)) (node (lf 12282388643) (lf 9150620974244193681436) (lf 12282388643) (lf 12282388643)) (node (lf 1513271052884049936) (lf 9150621006130030886998) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 1153054011731837104) (lf 891800692518862880) (lf 1153054011731837104) (lf 1153054011731837104)))) (node (node (node (lf 1597575) (lf 17249018049) (lf 1597575) (lf 1597575)) (node (lf 1319071) (lf 1026920779927552054) (lf 1319071) (lf 1319071)) (node (lf 12685058221) (lf 1035926877187506228) (lf 12685058221) (lf 12685058221)) (node (lf 999919527894007962) (lf 1103503965503078436) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 9887652997286160605194) (lf 3195179) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 8486322024707295297670) (lf 1080983766396960858) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15235375299) (lf 9150620988537844842550) (lf 15235375299) (lf 15235375299)) (node (lf 1099004218327990436) (lf 828750301493461000) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 12013723795) (lf 3162463) (lf 12013723795) (lf 12013723795)) (node (lf 7449468967) (lf 819740899725983772) (lf 7449468967) (lf 7449468967)) (node (lf 118760746303624) (lf 9150611991234194735176) (lf 118760746303624) (lf 118760746303624)) (node (lf 1941677) (lf 7453151215494289850380) (lf 1941677) (lf 1941677))) (node (node (lf 10404368998033136959498) (lf 981870486713761803) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 30239992635415) (lf 8412535047308448284716) (lf 30239992635415) (lf 30239992635415)) (node (lf 5704933445) (lf 8855491117547673960538) (lf 5704933445) (lf 5704933445)) (node (lf 1728691) (lf 891813892429758502) (lf 1728691) (lf 1728691)))) (node (node (node (lf 2483200005) (lf 3383707) (lf 2483200005) (lf 2483200005)) (node (lf 6644097059) (lf 1116998270033264704) (lf 6644097059) (lf 6644097059)) (node (lf 106115691372703) (lf 8855464075059188760628) (lf 106115691372703) (lf 106115691372703)) (node (lf 14967070879) (lf 1103512762401538096) (lf 14967070879) (lf 14967070879))) (node (node (lf 647199) (lf 3424565) (lf 647199) (lf 647199)) (node (lf 101166882259080) (lf 1144039658134208523) (lf 101166882259080) (lf 101166882259080)) (node (lf 47834058006599) (lf 981890277923520576) (lf 47834058006599) (lf 47834058006599)) (node (lf 135805726941351) (lf 7305658325498614562824) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 12147925125) (lf 3228009) (lf 12147925125) (lf 12147925125)) (node (lf 62126769446957) (lf 9150449837458353291292) (lf 62126769446957) (lf 62126769446957)) (node (lf 8634058124478159274122) (lf 1117010363385823316) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 110621361578709332567638062) (lf 7969759128750899150860) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 2214830101) (lf 900814488306286603) (lf 2214830101) (lf 2214830101)) (node (lf 105015642742935) (lf 1053936877918912556) (lf 105015642742935) (lf 105015642742935)) (node (lf 103367511405016791359471638) (lf 9150639029324633423974) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 17114800375) (lf 1071957878195994672) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 319495) (lf 3293455) (lf 319495) (lf 319495)) (node (lf 55528894275589) (lf 1117002668079775816) (lf 55528894275589) (lf 55528894275589)) (node (lf 175926223028256) (lf 900819986669961270) (lf 175926223028256) (lf 175926223028256)) (node (lf 17248805025) (lf 6051162634893771505672) (lf 17248805025) (lf 17248805025))) (node (node (lf 1695919) (lf 3195205) (lf 1695919) (lf 1695919)) (node (lf 1417261) (lf 1117024658043895920) (lf 1417261) (lf 1417261)) (node (lf 8486430125394151096454) (lf 9150611986836148224064) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7584129097) (lf 891813890416492552) (lf 7584129097) (lf 7584129097))) (node (node (lf 118209782145171) (lf 3482023) (lf 118209782145171) (lf 118209782145171)) (node (lf 132504104607917) (lf 8412679153700431380508) (lf 132504104607917) (lf 132504104607917)) (node (lf 6375989323) (lf 1080992560946430036) (lf 6375989323) (lf 6375989323)) (node (lf 140203773452495) (lf 828753600967917590) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 846764701413179532) (lf 864790093561856052) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 16711622839) (lf 9371981911925203976236) (lf 16711622839) (lf 16711622839)) (node (lf 9076798002144061472918) (lf 1103486371437723656) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9445854497302812229816) (lf 972886377069412422) (lf 9445854497302812229816) (lf 9445854497302812229816))))) (node (node (node (node (lf 286739) (lf 140203773386943) (lf 286739) (lf 286739)) (node (lf 14966579351) (lf 1080962875944468532) (lf 14966579351) (lf 14966579351)) (node (lf 104466222563498) (lf 900818887158333492) (lf 104466222563498) (lf 104466222563498)) (node (lf 6376087627) (lf 1103486372243030036) (lf 6376087627) (lf 6376087627))) (node (node (lf 1138699) (lf 3211553) (lf 1138699) (lf 1138699)) (node (lf 10847144907794593103878) (lf 139647037456468) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 4765294659) (lf 9371909859828724056118) (lf 4765294659) (lf 4765294659)) (node (lf 15504007363) (lf 8191029983444245594120) (lf 15504007363) (lf 15504007363))) (node (node (lf 1204243) (lf 3195219) (lf 1204243) (lf 1204243)) (node (lf 8707709976289488486540) (lf 7379508363183486566428) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5973352521) (lf 8855401035659521736776) (lf 5973352521) (lf 5973352521)) (node (lf 1071986469458493610) (lf 999873890375827464) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 14564139169) (lf 3473791) (lf 14564139169) (lf 14564139169)) (node (lf 1482805) (lf 9371999917527620468764) (lf 1482805) (lf 1482805)) (node (lf 6107619411) (lf 9150666042126304673878) (lf 6107619411) (lf 6107619411)) (node (lf 811059) (lf 7969759141945038684196) (lf 811059) (lf 811059)))) (node (node (node (lf 1335443) (lf 3162371) (lf 1335443) (lf 1335443)) (node (lf 106113677893777) (lf 1080963975187660854) (lf 106113677893777) (lf 106113677893777)) (node (lf 35738356211759) (lf 1144013269855010868) (lf 35738356211759) (lf 35738356211759)) (node (lf 1826911) (lf 1103490771497566246) (lf 1826911) (lf 1826911))) (node (node (lf 11611021453) (lf 3375405) (lf 11611021453) (lf 11611021453)) (node (lf 12416589991) (lf 1117012563415990362) (lf 12416589991) (lf 12416589991)) (node (lf 11953940559313576148996) (lf 9372026953419035902006) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 6913024039) (lf 6272631650169745866760) (lf 6913024039) (lf 6913024039))) (node (node (lf 7748434236364146507923) (lf 3318163) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819243183) (lf 8633895967397272535068) (lf 12819243183) (lf 12819243183)) (node (lf 12175256455500754599946) (lf 9150620998433449492552) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 62129856929839) (lf 8781316788803793485836) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 14698127515) (lf 1035913683047514123) (lf 14698127515) (lf 14698127515)) (node (lf 11437512784544503578646) (lf 900814489111822380) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 48933972254741) (lf 9372026973210245202010) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007221) (lf 999900283486847014) (lf 2007221) (lf 2007221)))) (node (node (node (lf 10000343173) (lf 3260681) (lf 10000343173) (lf 10000343173)) (node (lf 15235063971) (lf 963880280480464968) (lf 15235063971) (lf 15235063971)) (node (lf 12819292335) (lf 8855473082258443518004) (lf 12819292335) (lf 12819292335)) (node (lf 17114587343) (lf 16443179088) (lf 17114587343) (lf 17114587343))) (node (node (lf 1187975) (lf 3408183) (lf 1187975) (lf 1187975)) (node (lf 10994466657705893576714) (lf 1080990363466727526) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 98531217785703672605851654) (lf 1080969471202066496) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1108016365720846502) (lf 8191102041038283653128) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 47832447049751) (lf 3391851) (lf 47832447049751) (lf 47832447049751)) (node (lf 11216124826914795126800) (lf 8412616103305648078876) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 15906414733) (lf 1080983764853276756) (lf 15906414733) (lf 15906414733)) (node (lf 140203907735787) (lf 891813890684928012) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 88521223397517) (lf 981879282806915083) (lf 88521223397517) (lf 88521223397517)) (node (lf 7010591510958326464662) (lf 8043744281021662281772) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311441649815) (lf 9150666053121420951658) (lf 119311441649815) (lf 119311441649815)) (node (lf 17114783975) (lf 8781560002974881234992) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1368199) (lf 3227925) (lf 1368199) (lf 1368199)) (node (lf 15369281699) (lf 125351037140999) (lf 15369281699) (lf 15369281699)) (node (lf 106115691421873) (lf 8486403093894271664182) (lf 106115691421873) (lf 106115691421873)) (node (lf 140752388292768) (lf 7010393326728413020168) (lf 140752388292768) (lf 140752388292768))) (node (node (lf 2214731789) (lf 3162439) (lf 2214731789) (lf 2214731789)) (node (lf 26941055082509) (lf 1144050653854679160) (lf 26941055082509) (lf 26941055082509)) (node (lf 1646665) (lf 9150639008433912496192) (lf 1646665) (lf 1646665)) (node (lf 1621361843396968520) (lf 999900281473581064) (lf 1621361843396968520) (lf 1621361843396968520))) (node (node (lf 12416376981) (lf 3506547) (lf 12416376981) (lf 12416376981)) (node (lf 16174686353) (lf 8412697168098940895260) (lf 16174686353) (lf 16174686353)) (node (lf 7449862223) (lf 1144046255204073556) (lf 7449862223) (lf 7449862223)) (node (lf 8855513644349823500462) (lf 7305631313796454940698) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 4228128799) (lf 900818886352863243) (lf 4228128799) (lf 4228128799)) (node (lf 136902151184565) (lf 9372026947921477763116) (lf 136902151184565) (lf 136902151184565)) (node (lf 66526426882133) (lf 134699301863432) (lf 66526426882133) (lf 66526426882133)) (lf 2105581)))) (node (node (node (node (lf 1106053) (lf 1153061708313116862) (lf 1106053) (lf 1106053)) (node (lf 1297054836638056464) (lf 864791188308672523) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 104465551409306) (lf 8486403092794760036404) (lf 104465551409306) (lf 104465551409306)) (node (lf 12765570287405265141786) (lf 1103512760656707606) (lf 12765570287405265141786) (lf 12765570287405265141786))) (node (node (lf 614411) (lf 3227941) (lf 614411) (lf 614411)) (node (lf 11745419427) (lf 1117010364661170262) (lf 11745419427) (lf 11745419427)) (node (lf 13356277955) (lf 9150566945342316298294) (lf 13356277955) (lf 13356277955)) (node (lf 8634112179769926238370) (lf 6493947543058389352456) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 5570207763) (lf 3424599) (lf 5570207763) (lf 5570207763)) (node (lf 3288719403) (lf 8412526031313100505116) (lf 3288719403) (lf 3288719403)) (node (lf 119310502125765) (lf 8486484168583169130568) (lf 119310502125765) (lf 119310502125765)) (node (lf 15906726117) (lf 6051198665889813790732) (lf 15906726117) (lf 15906726117))) (node (node (lf 972878685320429716) (lf 774704906874748956) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 169328347742228) (lf 7379508371979579588652) (lf 169328347742228) (lf 169328347742228)) (node (lf 14698602707) (lf 8634103167064992415834) (lf 14698602707) (lf 14698602707)) (node (lf 2007267) (lf 8781442902787499622436) (lf 2007267) (lf 2007267)))) (node (node (node (lf 1089541) (lf 3252619) (lf 1089541) (lf 1089541)) (node (lf 1319057) (lf 1116992772475125814) (lf 1319057) (lf 1319057)) (node (lf 69823350956063) (lf 8412697181293080428596) (lf 69823350956063) (lf 69823350956063)) (node (lf 69825364418639) (lf 134701583564842) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 11611119757) (lf 3522861) (lf 11611119757) (lf 11611119757)) (node (lf 11879620745) (lf 1035953267949748324) (lf 11879620745) (lf 11879620745)) (node (lf 15369543875) (lf 8043681241621995257920) (lf 15369543875) (lf 15369543875)) (node (lf 61029808365639) (lf 738665111048454152) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 46732801187861) (lf 3342691) (lf 46732801187861) (lf 46732801187861)) (node (lf 16040452267) (lf 7379562406379015110684) (lf 16040452267) (lf 16040452267)) (node (lf 14698537163) (lf 9371999941716876279880) (lf 14698537163) (lf 14698537163)) (node (lf 69826438324327) (lf 7453178237092054122508) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 8043492070650799079562) (lf 1080949679992307723) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 101717107957911) (lf 8486403088396713525292) (lf 101717107957911) (lf 101717107957911)) (node (lf 52232775721043) (lf 9150621013826612281444) (lf 52232775721043) (lf 52232775721043)) (node (lf 8121147479) (lf 8781559997477323096102) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 11074117765) (lf 3195149) (lf 11074117765) (lf 11074117765)) (node (lf 12013887651) (lf 981894679258415176) (lf 12013887651) (lf 12013887651)) (node (lf 17114325151) (lf 9150639001836842729524) (lf 17114325151) (lf 17114325151)) (node (lf 122610245099679) (lf 134703328395332) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 1302667) (lf 3350935) (lf 1302667) (lf 1302667)) (node (lf 11745468587) (lf 1117019159478976523) (lf 11745468587) (lf 11745468587)) (node (lf 127007083520195) (lf 8855401031261475225664) (lf 127007083520195) (lf 127007083520195)) (node (lf 9076870067985174806694) (lf 7010528434717234380808) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10256777044239291965446) (lf 3162479) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 132503030849709) (lf 9150485866255372320796) (lf 132503030849709) (lf 132503030849709)) (node (lf 129755929673868) (lf 1053967664244621396) (lf 129755929673868) (lf 129755929673868)) (node (lf 132507192058063) (lf 7305631310497920057364) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 88521223348365) (lf 1053936877918584843) (lf 88521223348365) (lf 88521223348365)) (node (lf 9076653869361651826838) (lf 8855419034664868462636) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804653068487) (lf 1103458883646619656) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577781943) (lf 108863999836230) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 9740205138888510980100) (lf 3211543) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11611185285) (lf 126452897726548) (lf 11611185285) (lf 11611185285)) (node (lf 141300197744817) (lf 963870381587464246) (lf 141300197744817) (lf 141300197744817)) (node (lf 6913040483) (lf 8190984947447971807240) (lf 6913040483) (lf 6913040483))) (node (node (lf 3288473609) (lf 3293511) (lf 3288473609) (lf 3288473609)) (node (lf 1351104630041640972) (lf 7084324429206577840156) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 48933703852103) (lf 963880277192114248) (lf 48933703852103) (lf 48933703852103)) (node (lf 61030076604459) (lf 8781505937789120135176) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 14563942551) (lf 3408249) (lf 14563942551) (lf 14563942551)) (node (lf 3691421747) (lf 9371927859933582409756) (lf 3691421747) (lf 3691421747)) (node (lf 14966972615) (lf 9150566962934502342742) (lf 14966972615) (lf 14966972615)) (node (lf 1974385) (lf 891797393983979546) (lf 1974385) (lf 1974385))) (node (node (lf 6375596059) (lf 981883683873701940) (lf 6375596059) (lf 6375596059)) (node (lf 1581241) (lf 7896026217641687826484) (lf 1581241) (lf 1581241)) (node (lf 12691900403601495457864) (lf 1103463281961631756) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 1941693))))) (node (node (node (node (node (lf 286725) (lf 1720444884563640382) (lf 286725) (lf 286725)) (node (lf 10805829783) (lf 1026919680415924276) (lf 10805829783) (lf 10805829783)) (node (lf 12819341483) (lf 8855256909476329340980) (lf 12819341483) (lf 12819341483)) (node (lf 14564384969) (lf 1103489670241091596) (lf 14564384969) (lf 14564384969))) (node (node (lf 1122437) (lf 3162395) (lf 1122437) (lf 1122437)) (node (lf 125905692565637) (lf 131948912214023) (lf 125905692565637) (lf 125905692565637)) (node (lf 7121298999747529801888) (lf 1080963973643927606) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 6913024035) (lf 5682272789415183171592) (lf 6913024035) (lf 6913024035))) (node (node (lf 9731940489) (lf 3342667) (lf 9731940489) (lf 9731940489)) (node (lf 97318390243469) (lf 8412490002516081475612) (lf 97318390243469) (lf 97318390243469)) (node (lf 4899528713) (lf 1080973869248577608) (lf 4899528713) (lf 4899528713)) (node (lf 130307900137643) (lf 891787498379329544) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 12416458901) (lf 3187075) (lf 12416458901) (lf 12416458901)) (node (lf 12148170915) (lf 9371972895929856196636) (lf 12148170915) (lf 12148170915)) (node (lf 12396716465226540187664) (lf 9150611998930776129622) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1657386792661942320) (lf 909828290536620064) (lf 1657386792661942320) (lf 1657386792661942320)))) (node (node (node (lf 1138823) (lf 17249067201) (lf 1138823) (lf 1138823)) (node (lf 10805829789) (lf 100061195714571) (lf 10805829789) (lf 10805829789)) (node (lf 12953559221) (lf 963869282075836468) (lf 12953559221) (lf 12953559221)) (node (lf 122060489244826) (lf 134702523777060) (lf 122060489244826) (lf 122060489244826))) (node (node (lf 1155085) (lf 3309863) (lf 1155085) (lf 1155085)) (node (lf 15503646887) (lf 1035947770391609434) (lf 15503646887) (lf 15503646887)) (node (lf 14161600707) (lf 9150611981338590085174) (lf 14161600707) (lf 14161600707)) (node (lf 125909316706469) (lf 7453178234893030866952) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 12013707411) (lf 3277145) (lf 12013707411) (lf 12013707411)) (node (lf 4228243499) (lf 9371756723147742019612) (lf 4228243499) (lf 4228243499)) (node (lf 972888033719779464) (lf 8486529204579442917448) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16175177901) (lf 7010429357724455305228) (lf 16175177901) (lf 16175177901))) (node (node (lf 10404098780955983101962) (lf 864776899422322716) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 9002857884217955877012) (lf 9371756731943835041836) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 981902380672499858) (lf 8855473103149164445786) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2023603) (lf 8781442903887011250214) (lf 2023603) (lf 2023603)))) (node (node (node (lf 1409392645) (lf 3449251) (lf 1409392645) (lf 1409392645)) (node (lf 2885984291) (lf 1035933474257109003) (lf 2885984291) (lf 2885984291)) (node (lf 12953575583) (lf 9371927873127721943092) (lf 12953575583) (lf 12953575583)) (node (lf 14967070935) (lf 1103492971191943216) (lf 14967070935) (lf 14967070935))) (node (node (lf 385035) (lf 3326257) (lf 385035) (lf 385035)) (node (lf 96768164659336) (lf 1117018060974129252) (lf 96768164659336) (lf 96768164659336)) (node (lf 1026930679425286276) (lf 9150485886046581620800) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 131407143526567) (lf 828753600028393480) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 99516339626131) (lf 3539301) (lf 99516339626131) (lf 99516339626131)) (node (lf 35737416622125) (lf 8486367050803601473564) (lf 35737416622125) (lf 35737416622125)) (node (lf 120410416439491) (lf 1026938369496236116) (lf 120410416439491) (lf 120410416439491)) (node (lf 110621361578709332567834702) (lf 7969732107153134878732) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 15944730714125) (lf 819749693805658123) (lf 15944730714125) (lf 15944730714125)) (node (lf 135802102669463) (lf 981879282807242796) (lf 135802102669463) (lf 135802102669463)) (node (lf 52232641372183) (lf 9372026978707803340900) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986798679) (lf 891813892698193962) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1105927) (lf 3211535) (lf 1105927) (lf 1105927)) (node (lf 55528894275619) (lf 1080973870792310856) (lf 55528894275619) (lf 55528894275619)) (node (lf 35738356162593) (lf 864791189650931766) (lf 35738356162593) (lf 35738356162593)) (node (lf 9371950412022486253726) (lf 134706147213392) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 1695879) (lf 3522881) (lf 1695879) (lf 1695879)) (node (lf 15772016811) (lf 1117021358502264843) (lf 15772016811) (lf 15772016811)) (node (lf 127008023044291) (lf 9371927879724791709760) (lf 127008023044291) (lf 127008023044291)) (node (lf 7584145481) (lf 8191147077034557440008) (lf 7584145481) (lf 7584145481))) (node (node (lf 14429708439) (lf 3342703) (lf 14429708439) (lf 14429708439)) (node (lf 11879686289) (lf 1080949679992766492) (lf 11879686289) (lf 11879686289)) (node (lf 6376005711) (lf 1080990361923141716) (lf 6376005711) (lf 6376005711)) (node (lf 131407411994831) (lf 7453205264187376533526) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 846764701413228692) (lf 1116987274916986924) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 12953526455) (lf 9150611975841031946284) (lf 12953526455) (lf 12953526455)) (node (lf 8191327264458147414166) (lf 1103475376321282056) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 206716307161176) (lf 8781560010671462629438) (lf 206716307161176) (lf 206716307161176))))) (node (node (node (node (lf 155659) (lf 140204310388959) (lf 155659) (lf 155659)) (node (lf 12819095707) (lf 1053941275965161483) (lf 12819095707) (lf 12819095707)) (node (lf 12819259547) (lf 8412580087702768582708) (lf 12819259547) (lf 12819259547)) (node (lf 2040025) (lf 1103473178103300116) (lf 2040025) (lf 2040025))) (node (node (lf 13490069641) (lf 3293467) (lf 13490069641) (lf 13490069641)) (node (lf 56628540137507) (lf 136348502523988) (lf 56628540137507) (lf 56628540137507)) (node (lf 9445602264933327044768) (lf 8412679167994082541622) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 15369789635) (lf 7305586267904576503816) (lf 15369789635) (lf 15369789635))) (node (node (lf 11879456905) (lf 3260753) (lf 11879456905) (lf 11879456905)) (node (lf 6936768500368374268044) (lf 9150359765465805717532) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5973286981) (lf 8412679177889687191624) (lf 5973286981) (lf 5973286981)) (node (lf 129207851638955) (lf 909801896888844296) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 14564139157) (lf 3383707) (lf 14564139157) (lf 14564139157)) (node (lf 12282388627) (lf 9371981903129110954012) (lf 12282388627) (lf 12282388627)) (node (lf 1728595) (lf 9371981935014948159574) (lf 1728595) (lf 1728595)) (node (lf 140753663525040) (lf 828753601907441700) (lf 140753663525040) (lf 140753663525040)))) (node (node (node (lf 1204363) (lf 2105585) (lf 1204363) (lf 1204363)) (node (lf 12953329823) (lf 1035927978913873974) (lf 12953329823) (lf 12953329823)) (node (lf 12685058205) (lf 1053941275965423668) (lf 12685058205) (lf 12685058205)) (node (lf 745557) (lf 1103512761596231716) (lf 745557) (lf 745557))) (node (node (lf 9731940485) (lf 3244331) (lf 9731940485) (lf 9731940485)) (node (lf 11879637157) (lf 1080983764853276683) (lf 11879637157) (lf 11879637157)) (node (lf 1613893) (lf 9371981917422762115126) (lf 1613893) (lf 1613893)) (node (lf 9003074083391570215076) (lf 7305631303900850290696) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 14161207443) (lf 3211615) (lf 14161207443) (lf 14161207443)) (node (lf 7449600047) (lf 8043600157037493141532) (lf 7449600047) (lf 7449600047)) (node (lf 118760746287240) (lf 9371972920119112007752) (lf 118760746287240) (lf 118760746287240)) (node (lf 1957999) (lf 666609716033650700) (lf 1957999) (lf 1957999))) (node (node (lf 10671595675) (lf 1026906486007955484) (lf 10671595675) (lf 10671595675)) (node (lf 34638307581975) (lf 9371765739143089799212) (lf 34638307581975) (lf 34638307581975)) (node (lf 5704933397) (lf 9150639022727563657306) (lf 5704933397) (lf 5704933397)) (node (lf 1108019663920054450) (lf 909828290939273254) (lf 1108019663920054450) (lf 1108019663920054450)))) (node (node (node (lf 4630683653) (lf 3178761) (lf 4630683653) (lf 4630683653)) (node (lf 11208532131) (lf 109960223162440) (lf 11208532131) (lf 11208532131)) (node (lf 140200686117047) (lf 9150611980239078457396) (lf 140200686117047) (lf 140200686117047)) (node (lf 14967038159) (lf 134702926594110) (lf 14967038159) (lf 14967038159))) (node (node (lf 647215) (lf 3473717) (lf 647215) (lf 647215)) (node (lf 1400875) (lf 1053968763756265483) (lf 1400875) (lf 1400875)) (node (lf 56630687899719) (lf 1026926274868314176) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407143297191) (lf 7453232278088559411208) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 99516339626117) (lf 3309929) (lf 99516339626117) (lf 99516339626117)) (node (lf 62125695672337) (lf 900805693018800156) (lf 62125695672337) (lf 62125695672337)) (node (lf 15906463941) (lf 1144031961552699476) (lf 15906463941) (lf 15906463941)) (node (lf 110621361578709332299202606) (lf 7010555458514021908492) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 2214830093) (lf 94567060373548) (lf 2214830093) (lf 2214830093)) (node (lf 135802505322663) (lf 1080958476085788716) (lf 135802505322663) (lf 135802505322663)) (node (lf 119311441748167) (lf 9150666050922397696102) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712130791) (lf 7305766433879904206896) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 581639) (lf 3326223) (lf 581639) (lf 581639)) (node (lf 10773348923200854310916) (lf 1144024265575612488) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1441187619047604256) (lf 7896107283534492270646) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 17248755873) (lf 6124949611188743929864) (lf 17248755873) (lf 17248755873))) (node (node (lf 7600842271574581133446) (lf 3227973) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 26941055131685) (lf 1117024657037197323) (lf 26941055131685) (lf 26941055131685)) (node (lf 8486466154191170060422) (lf 9371972915721065496640) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8121000009) (lf 909828288926007304) (lf 8121000009) (lf 8121000009))) (node (node (lf 7896026205551422750854) (lf 3359091) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 132503030833297) (lf 8855401011470265925660) (lf 132503030833297) (lf 132503030833297)) (node (lf 7449731147) (lf 1117021358502264916) (lf 7449731147) (lf 7449731147)) (node (lf 140203773452463) (lf 8781442895090918227990) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1302559) (lf 864790088797028363) (lf 1302559) (lf 1302559)) (node (lf 16711622839) (lf 8855491092258906521644) (lf 16711622839) (lf 16711622839)) (node (lf 9076798001593970114710) (lf 1103489669972656136) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1121531563521802424) (lf 8781623065464292442182) (lf 1121531563521802424) (lf 1121531563521802424))))) (node (node (node (node (lf 548883) (lf 1153061708850118878) (lf 548883) (lf 548883)) (node (lf 14966841503) (lf 1116991671687872523) (lf 14966841503) (lf 14966841503)) (node (lf 104466222563482) (lf 7896107282434980642868) (lf 104466222563482) (lf 104466222563482)) (node (lf 6107586635) (lf 134700107169812) (lf 6107586635) (lf 6107586635))) (node (node (lf 106507) (lf 3244321) (lf 106507) (lf 106507)) (node (lf 10847144912192639614982) (lf 1035945568885194763) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5033730115) (lf 8412697182392592056374) (lf 5033730115) (lf 5033730115)) (node (lf 15504007331) (lf 6051225685288554807304) (lf 15504007331) (lf 15504007331))) (node (node (lf 1543675923) (lf 3342675) (lf 1543675923) (lf 1543675923)) (node (lf 8707709974640019669132) (lf 810733700471226396) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 48933703852041) (lf 9150548940839411433544) (lf 48933703852041) (lf 48933703852041)) (node (lf 1062978719843958954) (lf 5534689831825006821388) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 14564139145) (lf 3506559) (lf 14564139145) (lf 14564139145)) (node (lf 169328347856932) (lf 9150666010240467468316) (lf 169328347856932) (lf 169328347856932)) (node (lf 5839151171) (lf 9372026971011221946454) (lf 5839151171) (lf 5839151171)) (node (lf 679987) (lf 7010555471708161441828) (lf 679987) (lf 679987)))) (node (node (node (lf 1597587) (lf 3187075) (lf 1597587) (lf 1597587)) (node (lf 10805813393) (lf 1080963973643681803) (lf 10805813393) (lf 10805813393)) (node (lf 35738356211743) (lf 8412679166894570913844) (lf 35738356211743) (lf 35738356211743)) (node (lf 52232909938767) (lf 134701315129382) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 95118293049477) (lf 3391789) (lf 95118293049477) (lf 95118293049477)) (node (lf 11879637129) (lf 1117012562409111563) (lf 11879637129) (lf 11879637129)) (node (lf 11953940565910847266820) (lf 9372062982216054931510) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 7449927751) (lf 6493992579054663139336) (lf 7449927751) (lf 7449927751))) (node (node (lf 1220629) (lf 3342687) (lf 1220629) (lf 1220629)) (node (lf 16040468655) (lf 8855256896282189807644) (lf 16040468655) (lf 16040468655)) (node (lf 12175328513094792527882) (lf 9371981927318366765128) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 69826572574823) (lf 6272586616372495335436) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10671579283) (lf 1035913685531148316) (lf 10671579283) (lf 10671579283)) (node (lf 11437512780695877238806) (lf 7896107278036934131756) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 5704818709) (lf 9372063002007264231514) (lf 5704818709) (lf 5704818709)) (node (lf 2023543) (lf 1071957877524906022) (lf 2023543) (lf 2023543)))) (node (node (node (lf 11074084997) (lf 3293449) (lf 11074084997) (lf 11074084997)) (node (lf 11476983971) (lf 963880277192015883) (lf 11476983971) (lf 11476983971)) (node (lf 12819292319) (lf 9150620987438333214772) (lf 12819292319) (lf 12819292319)) (node (lf 17114587295) (lf 134704671424600) (lf 17114587295) (lf 17114587295))) (node (node (lf 1302673) (lf 3424567) (lf 1302673) (lf 1302673)) (node (lf 90068884478223274941366282) (lf 1080990361923141643) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 98531217821735768226848774) (lf 1116998268757901376) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1071983720075411622) (lf 8781397851398063046664) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 10256632915856606773254) (lf 3441003) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11216124835161333678096) (lf 8486403079600620503068) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 15839346884) (lf 1117012562409111636) (lf 15839346884) (lf 15839346884)) (node (lf 132507192090831) (lf 891789697402585100) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 103914654638235) (lf 1026915279751708683) (lf 103914654638235) (lf 103914654638235)) (node (lf 9076653869361651925158) (lf 8412697176895033917484) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122609976631495) (lf 9372026982006338224234) (lf 122609976631495) (lf 122609976631495)) (node (lf 17114783959) (lf 8781623053369664536624) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1630343) (lf 3277077) (lf 1630343) (lf 1630343)) (node (lf 99517413499043) (lf 125353386082388) (lf 99517413499043) (lf 99517413499043)) (node (lf 106115691389105) (lf 8855337975369133785142) (lf 106115691389105) (lf 106115691389105)) (node (lf 17181687968) (lf 7305541231908302716936) (lf 17181687968) (lf 17181687968))) (node (node (lf 3288473613) (lf 3211591) (lf 3288473613) (lf 3288473613)) (node (lf 11068262641749675245580) (lf 1144050653250650123) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 44535120453701) (lf 9371999937318829768768) (lf 44535120453701) (lf 44535120453701)) (node (lf 1621361844068073544) (lf 1071957875511640072) (lf 1621361844068073544) (lf 1621361844068073544))) (node (node (lf 14563860629) (lf 3539315) (lf 14563860629) (lf 14563860629)) (node (lf 132504104607889) (lf 8486484144393913319452) (lf 132504104607889) (lf 132504104607889)) (node (lf 13893198023) (lf 1144050653250650196) (lf 13893198023) (lf 13893198023)) (node (lf 9372026984762365821102) (lf 828753601236353050) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 6375612447) (lf 900818890849321012) (lf 6375612447) (lf 6375612447)) (node (lf 1515701) (lf 9372062976718496792620) (lf 1515701) (lf 1515701)) (node (lf 66526426882121) (lf 1103500665089097736) (lf 66526426882121) (lf 66526426882121)) (lf 2105533)))) (node (node (node (node (lf 1138821) (lf 1148553160883421374) (lf 1138821) (lf 1138821)) (node (lf 1297071879269629980) (lf 864791193341919286) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 1581245) (lf 8633977045384704884788) (lf 1581245) (lf 1581245)) (node (lf 122610245066955) (lf 1103478676466827296) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 1155211) (lf 3162407) (lf 1155211) (lf 1155211)) (node (lf 12282290339) (lf 1144031961552699403) (lf 12282290339) (lf 12282290339)) (node (lf 13624713411) (lf 9371927874227233570870) (lf 13624713411) (lf 13624713411)) (node (lf 1876069) (lf 828747002958528520) (lf 1876069) (lf 1876069))) (node (node (lf 1812127763) (lf 3490135) (lf 1812127763) (lf 1812127763)) (node (lf 3288719399) (lf 8486313007608072929308) (lf 3288719399) (lf 3288719399)) (node (lf 110514274869385) (lf 8634058121173113978952) (lf 110514274869385) (lf 110514274869385)) (node (lf 1941739) (lf 6124985642184786214924) (lf 1941739) (lf 1941739))) (node (node (lf 972878684649324680) (lf 774704900767711243) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 99517816152213) (lf 810742496564248620) (lf 99517816152213) (lf 99517816152213)) (node (lf 14430134467) (lf 8855464095949909688410) (lf 14430134467) (lf 14430134467)) (node (lf 2007251) (lf 1071957877390688292) (lf 2007251) (lf 2007251)))) (node (node (node (lf 872488965) (lf 3260675) (lf 872488965) (lf 872488965)) (node (lf 1581217) (lf 900825483422728199) (lf 1581217) (lf 1581217)) (node (lf 69823216672799) (lf 8486484157588052852788) (lf 69823216672799) (lf 69823216672799)) (node (lf 69825364418591) (lf 1103512761998884906) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 6346382602072256233604) (lf 3178801) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12416491657) (lf 1053967664244621323) (lf 12416491657) (lf 12416491657)) (node (lf 15369576645) (lf 8412616123096857378880) (lf 15369576645) (lf 15369576645)) (node (lf 61029808365607) (lf 8191093033839028895752) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 46732801122309) (lf 3375461) (lf 46732801122309) (lf 46732801122309)) (node (lf 12819226791) (lf 864776895999770652) (lf 12819226791) (lf 12819226791)) (node (lf 15772278987) (lf 9150666034429723279432) (lf 15772278987) (lf 15772278987)) (node (lf 69826438324303) (lf 828750301761896460) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1286173) (lf 1116978478555529244) (lf 1286173) (lf 1286173)) (node (lf 105015777091751) (lf 8855337969871575646252) (lf 105015777091751) (lf 105015777091751)) (node (lf 48934106587159) (lf 9371981942711529554020) (lf 48934106587159) (lf 48934106587159)) (node (lf 8121147447) (lf 7010555475006696325162) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 13221601413) (lf 3244301) (lf 13221601413) (lf 13221601413)) (node (lf 15235113123) (lf 1026930675263766600) (lf 15235113123) (lf 15235113123)) (node (lf 140200551833775) (lf 9371999930721760002100) (lf 140200551833775) (lf 140200551833775)) (node (lf 140202699612367) (lf 134703462613062) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 1433739) (lf 3375425) (lf 1433739) (lf 1433739)) (node (lf 11611234467) (lf 1117019160754192486) (lf 11611234467) (lf 11611234467)) (node (lf 118211393167559) (lf 8412697187890150195264) (lf 118211393167559) (lf 118211393167559)) (node (lf 7584145509) (lf 7305676339897124077576) (lf 7584145509) (lf 7584145509))) (node (node (lf 84023517546408279781031942) (lf 3244399) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12953460911) (lf 9371846795140289593372) (lf 12953460911) (lf 12953460911)) (node (lf 15839297676) (lf 1080989262411497556) (lf 15839297676) (lf 15839297676)) (node (lf 132507192058031) (lf 828753600833699860) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 103914654638229) (lf 1053936880133685292) (lf 103914654638229) (lf 103914654638229)) (node (lf 9076653868811560468630) (lf 9150566939844758159404) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122609976533143) (lf 1103464381204840456) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577650871) (lf 1071965575314260038) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 9740205138888510980100) (lf 3227927) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15369347237) (lf 126450682986507) (lf 15369347237) (lf 15369347237)) (node (lf 106115557171377) (lf 981884780365381686) (lf 106115557171377) (lf 106115557171377)) (node (lf 7181475939) (lf 8781280757807751200776) (lf 7181475939) (lf 7181475939))) (node (node (lf 5435957257) (lf 3342663) (lf 5435957257) (lf 5435957257)) (node (lf 1351106279510409228) (lf 7379472334386467536924) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 5436416071) (lf 981894675970031688) (lf 5436416071) (lf 5436416071)) (node (lf 1630363545429098570) (lf 7305793433487435923464) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 12416376969) (lf 3424633) (lf 12416376969) (lf 12416376969)) (node (lf 3557187619) (lf 8486529180390187106332) (lf 3557187619) (lf 3557187619)) (node (lf 16040714439) (lf 9371927891819419615318) (lf 16040714439) (lf 16040714439)) (node (lf 7584211025) (lf 828753601639006240) (lf 7584211025) (lf 7584211025))) (node (node (lf 4228112407) (lf 981883680853491723) (lf 4228112407) (lf 4228112407)) (node (lf 16711688377) (lf 8043600170231632674868) (lf 16711688377) (lf 16711688377)) (node (lf 1549304248486494280) (lf 1103472078054785036) (lf 1549304248486494280) (lf 1549304248486494280)) (lf 140753864851644))))))
set_option maxRecDepth 524288 in
private def p40937 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13c603b84f089d701dc275502f8f6a40ba815c4a520553fde03a8ff6a2ab20943ff51538e521ffa8a8c099023207040d340838a2e020a8a7c6990075453617e914b919e22ee4b688baa18b03f48625149905e1e3a456c72d062109be03688af04de22b28a3c3210202119c1a95145825a107285bd0b71159450e3968556920f00dc0a844f380ee13ca46dc20b0ccd229e211841891471d5444ec8231039223e49a88da891f223c4534487891e1fdc243488791ba241a14ac987110d09be4bc8989113a228c460826f052a1b7c1aa5141822e055a89fc20701dd44f624e84c6a277138c2f550d3a1a60b6a435c06d0529034643580d0a2731e142c3513780da0ebc85651358c1a19e2899c35f01dd44c61b080ee90ef258c43b512f91ea213a896c8e911ce11c2895c88911ed44a61f583d6a24f027c892c0a50ab5448e86d8222a15b42b40685089864a4222481c98912052196051833101dd01fe03480d110ca261c427807f000e422a890c36f01dd42ce06890b302b1447e04f855a8a9b02942a6511d9212161288dc075066603ba88cc50d0b09020e0419117a19e088a887c1fb0132443a88ac7830b0d444e2338b3ca2230ebc84c510f823e0ebc8665103a2061532886c03f0155442e42988aea21303f42b590faa20b158c03484992209441e03491058a021352881c02d01dd4406085878e90df21bc06850ff80d2056287ec853121943ee283883d80d220f287cc86501a143de1b9848ca1eb14042c2508ba1160a524b8c98b12e21e62876c06921d943ce42988c2a1e303ec877c069010543b6021807aa1d701a485450e988ce0d5a84cc069217624d44538293002a001c84c50bb80d2215c44190baa15b42b414c509b81a2426c11150e790fe222a84fc01b01a2427c41c48b3926a22ca872c3370ef523be4bc88ee91ff237447f488f926a223a433c86701a1428606890a1034d405606890150b09438e068858b202b405443250e1866e1e2286fd0d508e14376429885e85ab026c16a50db90fe225a86cc91311ba218a85fc09f02160c1c85f50d7847e19e286ac97f11c521064208912a10b0344842807c92ff26044bf486d90da03424cbc91f1272265a48cc98b123141de83b8396931b263c4c6907a908b041c422496b81ae03744b550d381a2427c45648ab930e22aa868c9791145433e44b885392f2214a862c06d2189433603580d12166057a865c49f0abd432604b82f50155431e45690b706a94316020807a90bb262442e5087a10e0d5285fc05d017d42c64c488aca15b42c445148f98472124244fc06d217d211604f8053017d2106068884510dd20de44f88a7106e210442788fd215921a643480d0907b03444328869106e20f442788f9215b42b403f50c392f223e2860c8a7126a23f285fc249052942f624c85c709b142ee03d800502ad42e642e90b79312230285ad0b301a142be85780d090ff25e443f50b390fe42c64bc8868a15f21ac8188156918b210446250ad8012135243dc98710f542ae035804301f642a603d90a781a24216842884e911b258c4465095a12a227a852c1f902ad428e4c3889e9113262444448f5930e23d2850c889213f2624433509d9126087284dd085112522064408963114942660ab807b212f21ec84ac987109d424e44a8873931221ca814c0a52051424642088a6a11f08e433b508d932225564c58954a117229c068884110d942261248292a10f034445f9085930e21924b5c05b017d2126424896aa10718d433b50818c5e2f7a46cc57d0ce1212e411875b1031096e42588d884b3096412d87ae909b21344c6507f82d20f6a83ec0b30abd41ee3dc8808a0f31f9c1cc907792fa232e4c588caa0e71ed4839491b92362136426897b0fcd41d621787fea0e70e0c1d150718f6220a43f547e98f6220a43f4506f8f721f9a836c253007541ae3e2880887f710940a583faa0d3237c469c98f11a50fee3d8838507f60e8a466c1530335211e466846d108e238a833c98d131e2322832c37d0731418e049852c92e725cc3cc50618f9a206282fc13302621eba82ec7b10fd1416e11c8678a0b3211c46b83b4a0af263c48d5055882e10641c882eaa0a72604466436386ee0d8c0775051816608dc0f4504f84be0cf4175504d86720baa825c71f0a8a155a824c8210fd5411e3e284390765411620b841b0146094419d82eaa087112420b50418bbe175c09a503f814a15dc252854c9e2740fc78984ff1e111fc641587f0a07f14542818f06a07b001c000831f052a0d5444f8987117d40ee211841aa073209c81bc4290ffd40d603b84ed0fb613aa819c8fb2063258c440502f88420e141d0502d8146106a12ac0e101ce00ea129c25304aa1eba815c0770aee13aa814c5790a99409e3c4878f066e40962c080eea0471e8c3d485e8a04320b43f8501f8f9e1fba80ec5630b110e7e01b84a1094605441cf87ae925b261c496501b8c161fc280cc11106f1405e47a9015930e242213bc14504ee00ea2f6c3370ef1179e2f687a50bcd404e41987fea0231cb43cf900f88621ffa806c42b0ffd25064c58940a0171e7c39687fea0131eb43d283eb054e0f6a803c0b90fee1fd411b855f00c607b2802c6cf1fed400e403900192f63ffe4c7898c9ffb04cc0de4ffb8f7e1f9a7fcc7e70f260e5a7fbc25706720ab27fac34d05f1) (ReplayFast.packedGroup 6 0x19c422482190be2291c2378459069a28c44ec8ffb0e5a108c8bd8adca4572b3c915881b102e15ec1a18774a4571e943cd87b70fae1f3454b8add14fe18bc2fa8aa50fce189c4be8955245548be45e82fca45b1e9440d879f0e3e48a2915c09d01361c0c90d872f15762074394922988121ffa913c43308d948961718712a4471514552522185c6105290fc25105d5487638f8729159e2aec90dc09d01364852409c813082d48664bf87e6a427027404d872f0eaa484a90bc09d01361c8c38d8abb159e485633f8704a4271c0c567521180da23f4861909110d20044435520f813a15bc49c520d813e0424077520b893a147427550cba1961532904c85d11ed481e24c8507240b44bc26a5203840a08dc310520190f6216a220c32108ce11028ffc04501fa144c03e51fd8d261c428fdc32108ce21b44478440a25f44bc03e51f98142195432580ef005206f28fbc6590b3a1892310c6211ff947d606d80d922ea47ce3498776a3e31dfc35b874aa3df183433951ed8f5e094c01d868f051147ae0ff83af02ad47a62ce86470c49479e0b785d30345479624e85df230d478e07c804b0155464638e919085af0bbc12382d6a3c302f40f451df808601f28c7c779231e1dda8a7c69b229d477601b8127025213cc8edc6c50d961eba8ecc33506f112a63288670894f12a425387aea143026c19390a0a1a7026c19390d2890b42544354481890a12043ff51d78ec2205a8eac24521da425414951d387060e828e8c57d09e5473e2b38938a39b01cc10980ee88ff11fc3ff51cb8fae2094328881aa39300fc28691c7a11601f28e2c8592387244c2c551c18f32096c1da51bf8e3e1c5a8ded06908d5427643d909ca3771a3435451b98e361d5438a51b188c610948d8513f80e644fa8dbc611035946d62b48938834f047c0d351b3864e0a5445591b3002a0b6a8d9c1fb034d46c61c5841aa35f111c07751ad8e4a1ffa8d5c217204946a63bc8777234f1a4c38b51a5892a134a8d1c75701dd46864a888a8a33f048c0b7519d8d6613b28cdc21d233302a442e8894a32f1284263519590d6006426a51858b0246128c9c31f0d721e043a55025868640928c8c68d0e2d463e34986d8a31b1c6c38b518ba1fa16128c4c51721de433e867821ca30f15f42755185902a45d28c1d08b00f54606394855aa2ff0e5c46588e108d545f60ac883fa06220fa186c62b0ccd0c2e186830b0ffd45ee3d887fea1b7170c10e90db02b145e62e3815ea2ef24e484e517586861de28b9c42503cd45c62da8140a2df1c5c346869b051145b624e84f2a2d7125484f51698cd641728b3c5bb22cb1acc2795163902a199a8b0c2530511457e429807ca2bb15fc24e84eca17b03f428b90bca2b7245c4645159892a13528abc71f2291431e1a183138afe03ba187c3130ffa0c3a16bc31d218e0b5a8a0d0d1121944660f080bea21f1c7c3ff510d902a0d0c231493b8d76135a48fc91f1275442642990eea20f0ecc12d8798a1ff1c8418a50f991ce11b2250c4a309421eba874c1fd1271430603d9097214942f63c185690b0d20361a1880d08c542b641287d70ca2205a855c8d31191422e42883dd90ba02a21eac3d50f4e0f72816c7850b19406e86084d4931f0eac1249089114242c416d408380d2020a483c025120d262e036908a931301b4856439f80c60e7a4c3c09d221120de0378836930307cc8554277829a09da4bcc0ff223125de19090e892eb0cac88749738ada42f24b7c0a1205925b60f9914092cf07cc87f49658aca441a4b1c097221925763d8901a80f701a403d408180d2020203ec06900f9069e04c81a6852701b414940ab812e02aa16bc09b05ad06a604c81a8835b02640d644d580de135229bc09d0a6d134e03784d289b301bc26c44d780de135a0d5c09903550a5e0368296853701b414d429980da0a620afc06b02bd0566035815882b701ac0ad415d80d605720abc06b02ad14d604e85348a73027429c40a9812e02a2056c09701590b6e04d82da8a77027429d42d981360b624acc98112e525264c08948923b260448e48d79302235a4a1c981128522de4c588b6907725e441d494d92f22532492c979124921d64bc88749273261c87c4835930e20d2480c98712b923a64c3890091cf23a447348d191d2234245ec8e91179247e49c891e92a725b44ac494592da251248bc98f122d23764c789528d132374344459b91ba166a4a8c8dd12cd253e46e8950926f237449b492991ba24a2489c8dd122523ce46e88f2926b24d44b2493d926a253a499c9631265249e4b189269133258c44c491593122452421c989108520e64c4883891db2624476479992ee1e6249dc9750f31245e4b787988d1324f4344491592761a222cdc9170b35210e48a859a8037210c00d483f907e006a41dc83b003520e641c801a906b20d400d508980da4222852c11f00d642928a8c1f122a1413e051904ea09b028c82650498f6241223f8c7b10fe1407e3d8901ea0431ec481046ab8f661aaa1d2c7b507490e9e3da83a6a00b01d480242ad80ea0ab2175c0a305d513b603b84ec82df01cc0b740bf813e02fa354c7b30d511ac63d986b08d5b1ecc35646af8f661aba1d1c7b507450ea63da83a887431ed41d047eb8f621faa3f7c7b10fdd1fb63d887ec9ffb02847fe41bd814206f2277c07709dd)) (q (ReplayFast.packedGroup 6 0x4cce38b87190e361de2998c72f100d4cbe3a9878aa65b0a0c355532b8c0e17a2994c725224d4c9e4a288cea64b09fc18753118852027c051836d26214c8e04f80a103d54c2e215809f01424c2a89dc7db22753e5e2b7874f126a21b27a7c2f305de3d3a7a1cf4305e23e5a990c0a50142192c314531f938618cc549531d8e5a0c5298dc30f13cd4c664e193178c622ae298ac15307694c4e413881aa6231c9c18a52078ad6481a987c7bf261d4c36413823f2605416682c89929eb34c341da4f39813e02847b98f3903963d62987c3b50fce4c3612d8984a4cb1ed49324963807e258c03e530b846207a283ac7b520e94c2604f80a1260f08cc0f447d18fa21fb2982c95913254c0e3288674a6031d543c646098fa2182441687eca5ff425c0ab425d84ba097c3d752fd8f5e097c20d52fb81360c7443652f98d82135a97bc11f21654bd64cd854ca5e702742b68938a5e30cac1018868a5df05341d452ed8f82201a975c11125d3082407752e782224b9610580eea5c715fc27852e188da4b7e47088e311964b764bf8ff8a5b720bc392878aa5b34aec6b752d78dde1bac69952d58dca1ba43708d2aa5a74b3c6bb52d19b5218bc6b4498d931a25ea967c62f1b6d4b363178d22a59718bc68d52c99a061b9468352c7904a19c2962c6010ce14b0e2ce923ca58319fc35252bfa54603bc050841aa57b18bc67052bb8c5e36ba86ad0d51ff54a3e3e8928ea57344bc26952b78afe205a3c9c1091e5d0ee62b28501225e135a1d8c3b10f260ee295ac2ef05a90b5e37e82d6a567186c29a52b18d9e0ab2957c49d0ab14ab643080a8834f07e40d3528f8c064a3a85cc04921714aae2b48584a55300fc05452a78e521aa2952c0ff21d945c602791708e9b1bf43a652a381460cec07752a1a07e4a7e38f8712a53b045c08f8f18a5370e4c01d5299907221424b1c85110ba258a94bc04100f542ce03590b2a217442c16a529584920b52949c06500754a464128816a51f20ac82e528d8d2a1f743d7528b81b6036440a8776a5130dac214872d250f02d418a50b7863a0d4c85b82d4a50b15cc35b84d4a1730bd405590b906a94a0e3c18356a5030834095816ea4ff174493ec57d09e1488e2bb9222a16b07cc85a815ca4f70e0c21783a2a4bf1c0421982cf08294956221838b0829487631d873f10092b8605e81ec95bb16042f64ad78c1e1fc2567c60f0ce92aee1ff9020948f052c1d14a0984f60e824cdc59d0c4d136e399880687eb266c26d8add0f6210941fa89d990561ffa237c33b08c50fd692f8ad7084a11bc570809701361fd41fa8abb0e56495438e89d912b6254c56788bd132a1ccc17d846f15c2136c56e8345069a291c1ff84890fd610cc3db880687eb1cb44ec921d0fea497c56b842509b62b7404b809b12b622f417e82fb24f609ac1a28a47141208e41fa8490a4bf109426d8add235b1ec441491aca46f1c6c3ff5223894a13b290bc94312ad45ee41487fe954b1e543524a978e461e3a53fc95b117a3fd2495c8d1072d136e53f84db159e18bc552892b224217d454b51218a8a47a2495c46f15c224ac4be906e89b7136c55d86eb15ae1c9490d895b117a025c04d882f0f1e0d141b49120925745ec495882f12aa485c26d8abb133610943ff879f24bd26d61c2841a92572b5c26d86eb1575136e26d897d116e255492a87b312561ffc212899ba46e26d2495c46f15c2027404d8833105e291c56b9253159e49ec4ec899b012a026404b809b12560b8c4da91910c62488a93dc097013648b292ac46f15c2027404d87230e3a495456b5279817a06d40f552678f721a342a2862524ce1c4293bc7df0bdd49d63ef83d8a4e720c4938c3730f1549be08886710416409a936c82f0ffd49ae04981a2a4d320bc33c52678e5e18d4402524586fa10e41da4a6384ea00ea26dd24509b6298c2fc8a7e89b749142f887291336025425f855714fe17d426d8a96a4cb109c3ff44db8a5e149435486b100ae137c26d868d0d22153401d864702c6408a931c3830749498646e88b4a4bf255490d8acf24bb06d492dc5450c5549661198672a4af0b8c81d5255959e494e3998702a4a31a34388524f8472122a926c5450c49492e2a08624a4931a4401d5247812614ba922c46f20de2b82921c83106e61242915c4bf0abd484e4be87e694631ecc8a9492b8d1a02f43fb87f505c61c5c18b8f370a860a1c13c81b100751876348868f007511be4128a31154a192c495846f0c3a28c4552864b2486484c3138817103a1e6c914492b94622a94325922a8c3b187449589531176025c04d87fd242e2b5c9228acf0e3a1c8455d89d905fa0bec1358345069a282452383f108921222922c61d1256254c90b8a31154a192c37d846ea47f027404d8702a2430bec4ec435d86ba4482909c61d1256254c909523188461ffa30ed2310c3a48fc921c7a5102e1d843b1881b1336025433b8209248308f4077523f94fe18bc5529237136a187491ec1b50c4d48ee3b18761247348cc33b52378c6629fa91ac76301dd435686a846ca46708dc11480eea46318742378a3124562a92916c34d05f548ae2a28629245a189230ec099013a18d43258651154a2a5c2ca861c88df48ac23787a50c4a45ee5528a318c5e29fa237cacf15ae027404d881b102e10cc397870312ae256c4bf88e70cee) (q (ReplayFast.packedGroup 6 0x4e227ddc1f3020242ca266c87d099a219a7d0c2d511664bea266c4cd02b13e367be9408851b011c04b811703e628e407a885f10b621fc41d8939051a055a7bec50708fd3be61008e858b8e056223fc47f00ee4ff477c8e8508fd3be60ca8ef89ee30d342384f578a263fa2784c2bb0d553c1e0ff8fca9df311fc77c80770a323e3277ccf071df211fc741807300ee3dc40f980fb0082433a77cc47f1d0603ec06a807700ea01cc00e81bf039607047838fbb1ee23d5c7be81f3017e0bb477c90bf06063e847e490ed048a0c948854ef980e601dc7b880751f763f4477c90c52222213c7f288ab08224a547e44f078a3211fa77cc077063e0cac1928fcf08223f02757c6230ab5246e3de891b0b912bb62898e5a9473072c51c4adb8136092441c4ad5808e28e607a80a8946b1c94355447f80e201dc783847f0a2a3c224b6c14110ea222a23fc07100ee3bb4307819508fe3a0c03880771dda06547838eaf020601cc74781f3022e01d476680671472087444b887f12da47ac1d58a34947307347414a35a7f23be223fce8300e201dc776847f0cee01d403b80711d9a01cc74780e314721ba43788ad507d60ff436b8a35221a502a23fc07100ee3c1c757810300e63a3c0f98df1105e1c9433b87ff0f121e3c23f8aed10fe225c10e81cb15b639da576c07100ee01cc747811700ea3b34071806712da47ac1d5910d1df12b6e06a801d037e108c05f4ac78396466a51cc07700e201d476680731d1e37c457686e70dda2b6c56383eb0e524eb451c87ff0faa0ebc9ec8ef8a8170ebc77c4eff9e023bfaa04c07700e2502c77fd4091dfd502e0388f00a813142c783540780ee01d43ed86d89e0313fc78050cfa19e01ea7f4c5191fd15016391935ea807190449b8884890724642dc447f890611fa420c8410b11500639b843925d94ffe21281bca7af01c49ff93d70a0e3bc29ebd3ff0a024f5a9ffc07100ee3bb49fec5191fb94fee3de87e6a7f303940718833104a118a9fac0fd063e24e4859884f000a01ea789cf130a0e3a12741d3f50a0e3a0a9fbc24913153a0e7418e8527e9227e192889e9d0b01dc74253f59d063c4e03b80711e254fce39387fea7df00a400e8150a7db07cc11153eb805a00743d984c69d074fac74193ef27d94fc60da838b082d4fbe03884ff031e3bc29f6d3eb1d0601dc038818f1dd94fae7418077031e14649eac5071fb93fb6016801d0e52131a7b0c97d11964192742c5190a363fb2741ce8500ee01c474185191ec13a1628380711d09092e126824b122d3a169ea8e84a7d323ec861903110d2003c0ac4f0189f63c029f3c68b0d554f963d487a30bd53f2e19591109f8f20c49b846db91960e7236bc6db0f461b5a7bac01309b13d067e382f11f953cee79d8f75038e3d0279dc1cb03823cea9f1c7b910094f862a28710a7bf1cb405e855ea7bb09149d153b18faa4ec29edc4990a694bde0fc92f6a7b30394071847308c54f5e03b807109fe3bb29eac07700e213fc74152058032001c90253d380ee01cc03884ff1d1d4f4603b807109fe3aba9e7c7230d514d0e022807d096a23b44285209a41202a21f4c7d307d24d0a9e6c72b0ffd4f2e03b80710a5945fe1be917ea793456c1cb53c7a1e60d529e2c43307bd4f0e3e693c2a3e71b648f986daa787208482e53c1853622040af53bf80ea01cc3e9838b07b54ef621c906b277711ac9dcc8e713314ede00e802b0e521cb41444ae188622b829dac425036a079a9d9c263068a0b1a9d8c07700ea1d6c36d53af88421ffa824c7cd080641229d6c07700ea4eae34586d8a7531f3482453a790aa23ec28093a589a6002403e444183ea11029d1c31f131520de41b886aa7431ea43d68260a73f0bac1c5939d8846105a9cdc49509f2134a9ccc245272f0cb443553958b0a457e8af890ca727158c29a84b311de24129c8c57f09d9475e41191d6a71f1d9c34986d2a71b036c06c88150ef54e2e3ec8818a71302fc9c3c4250ffd4e1630d81aca70707e408f815ea70301ac100886ca6ff04240ea80bea6fb167c25687aea6f70c9414d51f786660c0c12b82ea955b04bc2ed816e953314f48fb47b78f6e472c85687bf08b21eec3288aad166e4b0c54c4aad8f6e1efc8e584590c66321a54cc343104a2a643178631151a2a246b38b6715371db491c4a99868620946d38aad1aaa2ac43b6863324722de23dbc8250f761ef43df87b719222a6454d8d8b26f635ec325881b102e117c3b68d4b0c664df29bdc7bd26f54df691c8b6ea6f718bc6a55379a196156a9bbc3e50915495620f9254a6eb090433b53738a621bfa9b8c41f0ffd4dbe3ad936d8faa205a9b5c7df0f5d40de4199036a6d31f4c1f687eca4f70f8c93d53138fb2113c989536784124a8a9b2c6ff211a20129b1c3ff26854d862a2855ca6bf1a2c354535d8e664b0433f893f11ba1bfa9adc4310e5a02f418a53598976130c01d535787ee024c0cf5355887211b28d3c0a50146469a9a9cfa31f5e1bf47db53518f9e4d0a495c92b128d1216242807ca69f038406f80a501461e8c3e787cd26654d3698586311385212e3ea884aa697286409e89c2a693498417c5347814a028431453458f9e1faa9a1c82d0fd51f4630187d0a68308fc248533f8126068299ec0a5013e4cee38f855aa6731c8c3ff5337904e454a99ac3730f1d) (ReplayFast.packedGroup 6 0x531aa6fc263072d44b6896895aa9bb20bc91854db8af61e32a6cc5a50376189aa6bc44928ed535622c87d91035534e30385e4a9a31f6c36954cf87164a32a66c52500b214b2a65c57b0ef54a1e052857b06864a1aa64d0f91331531e13f8310a84b509440d54c598fe10e46ac54c386fa41daa60c423105e51e433892310f421e6c20a94c100e601d40728463032a0f6aa60c35d250e0d0c3c654bf90620db43c7528786ba4a1c077546f885251ba36dc6db0fcd52f60d881eaa9771bac3778c20a9731bac3778b5aa96f03ac23154b58dd61bb469d54b39042511aa58c06714d529060338a40a95f10e486a54ad82ce179aa51c02d294527663d889d8a957167c01d54a9868a11c286fd0df0fcd529e4178670a94b1f1421c8806a947039c2a654a1895a15329b6c82526d9527e0d780eea93b1f5436e549b895a127c35454998f521e8c2f2535f897e4d7aa4bc68b0da552561ec9493841a04ac0de544988925122a48c5f10ce1523e2bd8776a91b4df42a6548b8d1652263e786d297f3302c21c8bf8a90f1ccc39e8d32a90b0da43c646db8db625f2a41c03b072652062d087aea8ff16840b69276a8fb1174a3b5475884620bca3c87ff26ce51d2a3dc10521c545ee3d8917aa8f320bc33b54779046206c3cd87fea8eb1e849ce5473867648e28cfd19f034151264139448a8e306d4313882f202126364c687e6a8df0d9418c52d5a5aa34e2a36c60b0ce151ae260855e9ec33d847fd5469a4a61ccca33c953132a201aa32d0011ff5518e26282870d5d518625f852886df035405a836f0075517e4ac8956a8bb0db4a1b545b8e6e4bb2a2cc60f0ce1515e10280eea8ab13142af436f86de157c0328318a16b01ac85a49f380ce27caa29c27f0d6151465ae86eb16b5513e13f86aa9353019c4d4544d80ce293aa25c0930335512640e881b0faa4fe2a23c7cd103551160928150a8870b740dc80eea8830cf43bb53a781fe4e528f3c21523cd499e38f9266a1b707dc86d50a183f642828c4c0ff2311434e0fd90d2810703fc04150cf81fe433a7f2c57b1fc911fe07a847ea72703fc9d34f4f892e4e4a7a1cf4f1e854a0e0829282a5e301b4978543f81f60872a1ec5670c850ee607f83b8a3e315cc8f851f9842247e28eec57f23b9505e3d59416a7a71ef49e95025813e4092a1dc7211ef9432602490c895b701b456d4f018a0e3c029c2c1fd27092b3e1198acea5f315cc97c52d78dc24b5aa1cc0f901514bae19a92eaa61b18149865303904a4c0a93cc42524f150de392878ea39303e48e44977820225da4b9c06f12e53fb62b18feca86b08447e44a47885e291a749c10b1d2528e60238a38a5630d04958541b887241aa886c2172219410e20f904292bb20ac4ae5419904e506a9b7c3852831494638e92508fa320ac3e8527b829649ea304c82326dd100620086088c430844310504f8e16413a830c82120c150ce02e8288a8631b0441b542f836a18a2a16c1b52857189c3d6841aa853160419e80eea84f15f42e8920aa84b1e9c20a542184d60bf24eed42113ae1c744ee54218e561c8455f522fa4a62b32356c7eb20ba1b54369857d0ba2482c15886aca437486c135922f12b5284e1c583d6941f283c4fa872514261ca43768a04941f1fd4507872514261cb44e2834d13de508450b87290dd62812a10c3ff12b927fe4ff862f13f5283e04b809b2842284c393871b0e4627145078a052436508e4ad88bd05f55086a108729140950863fa86ed0dbe1bac4fa83f5142e1f3ca0fc60b20b950762248818a837113c9c5541988421052a0bc417083a108c8275415804200dc263511982124462902d205052d504e3d586d8a8231a3438e86aaa81f03f441b540d8f5a0f6aa05d09700f950261c28421082d467e8cf81a2a7fb0bbc8a353f98af60cf43868774906f481441b537b84924dea9f9c7d70b3a196c2f253eb8cb6266a9ecc82510354f5e03081509b731bac3728db8a7a717d42c885cca7a31f1c3de87c31ba54eb637686e70de236f29cbd2d51a6e1cc469e52d58e6e1ccc698529588360c04822519b8fbe177c1ed4d358dbe1bb43758d34a1cf34b496a8d26a04b01c40839024a19f145c2c550c59102057284fc69700754136418878c9fdb125c29a4fe988c6107c20d4fe58e1a4bd27e8c25720990146028850b0d4612d27e7c71f0d32150c3884fc1886220bc9f94f8d8dae1b4c1e987db02dd1dce12782ac8ee31dc407687729efb0b8c1884f15846210ac413848a9e27439c0d64f0f8f0a438a749c3031d07017c05f4e7b921a161256ac099023e07e484f4ac78d824e5a033c07300ce01c47be93d31d2521363cf879b0bdd1336313854c89972134402447f808e2b1a033c47f1d064f5c7898f7d1f1a132c27f8066851b073410e4067832a01d40388067099a3b447588047012e045c0f980f5051a28e2266c4f5032a045c03a80711e1e3b447588e7b0ad612640f984cd02b2221447f86bb09b1133603885c71e2a4fac3348fed1f821ffa265cf131f1a3df49eb81951d06045c23f807500e2019c2a88fd11f9e3f947688eb103e6072c07a8ad5051b217c42e887f099a056406784cb05193f9674180471efa3c4c9eb819501f24f440f98ac69f9f3df423f80711f9d3f4603880971f9f13fc73d4fc98c4606f27e0c7fb0fee1ff406a801d0846)))) (q (q (ReplayFast.packedGroup 6 0x16b64118609185a27e43708c3321c2511a1d6c983104651c430494d90a820dbc05285ad16920eb431989b917122d643748b932752252453b43ad90461ecc3ff89a1113a1cbca3894d729aa182429883ad0d8618cc5a08b47165216443e58683264d1b0e41187b30ffe268444e872f28e2535430494d90a82029429886330d861c0ca2393a90812189c3d486ab12930aec3c7470392920df43818b8d0d061f244d1470386fa1efc4d1868316ae53dc4be89851196255447394e50e0651e417794fa92932ce459986e916551b0e4ce8b0915f62c0c34187c906fa164448b88c929ca098c53b43ad90461ecc3ff89a1113a1cbca3894d50c1214c43198b1f16222c5458c86830f92164426785f30dfe255c48e894912b217341d686c293431f5c9f58409103516b64c1882328e25354304836f0c6616b45908b0b17022e2459a826b0cfa5394467894511761a942578b948b5b2274397882328e2535ca6a853d0a62268430493750cfe1bfc4ab894328b22bf45a38b2904d61f241be92c10b5a2562a2cc67f0dfe256c473895712861824411945f28b251e4a2392278432489aa2fc26b24c1516658486e1161d4dd65bf8b310d061f241be89a38dfe255c82989590b5e0e624d0c531163a19fc37f895712fe26843048823014a51e433885f113462c94a2392eb0f1d4c9e1be9249a8be1bfa914c37d0f92245a44ec823113a205c3d2879b2452189a870c45d1ff303bc601c3750f1d268e7fd8c029307268ca6c853d06de02944c18b49105e51e4a61822d014a51348704a778d621aac26292489307268c29e836f105e19c4307882f0ce217c4a3c80a50a62260c7fc932714ee09aca7f8a8326ea334a53bd479105e29dc9ba8ccea64f51e441789cf26ea2ec27fcd479105e27e49ba8c0c930708644c18ff9264e54246b7532784324c9ca848d6104d619fc930893f128e237447386ff0e5e52a43c65327aa022f227fccc2f2a0230aa4c1cc351ae22f4c6b18d7704d649844a3894511a2260c7fc49af86e612224d3d3270739268e1b789af29c60294a6c8b490c661ecc7e3853d105e19c4a3c85f10432530c3029459032a05f411689a3134e43860778b73a1c21e3a4d1c0a516e61e3c3c49507066e03bca5894af1345541e3c7878922360cdca5f877a96e72e6c5b987bd2a0d540e9dd94a4a1cb43943c754e3884a14f40da942d0c4e1ea43d69045082e1abc19d855105d607a4828802b26cd2d2625f8b490d521ac421281b50f564112a2cc82f28b13c2678487eaa98704443c754bf871651863ee83da94c70a145314b49897e157c35488450f56518403b8b48a3db1a2c3ee94e296931ecc25f855f0d521ac43d487a300ba47b24d7c63306de26bc41794712a06530ca85950d04d653fc5c994bf169153fe41785310cfe53faa81c82f0ce214c4a8795030c1e2e4aa80c67f2a01543e41786710c1e2e12a86cb0f297e2bf2a85cb25297e2c4aa61d4c3084a51c48bd883119d9530e5a294bf17092e56a1b855f068a029c17f49ed8cfe0df43e294e5119e23244a289170b5a4b024d7c63306de27b44d7882f0ce251c42f88b9516162e043dc826b0fce25f44a088cb073a0e5c2db8aa4a88709ac896d4c31ff526be4f686330a7a0dbc052912d105e51e4a3889af0cfe20bc0528531288609aca7fd4ff24c1510e417899d28862bf24d7d479105e2d144d79374a0ef0df483b87e6a25b18cc298882f0ce251e42f8821928e2542c33f912caa172e1ca84c7b92a0f1f9c4c288e708e254161a2878e94071f9c4be894111964b042db839c93db18cc4f69505164127b6319853d014a280c41794792a0e10944f687a10ffd541e41780a513422c4ca21c78f045e0d8a4f6c425036a50b4a21841713da51ca501c6330a7a14c4501882f0ce251e42f882192a0e51c621281b528e1541e59394af1621541621281b50c4e1e7c9364a039406540e33f882f28f2540610c912d8f121e3c39783452259498633f92c1095e157c3c4878f014e1cbc1a286ff24c20bfaa7fc93f11ba1bfc397878894070e2c58e8a03084a06d4a1684170676115c95fd051257d53f641494f2a9f33f445095375883e3f1c9ba87a1045e0d8c077904d088a53e2a7dc21908e153e619e8414a9ef17e47fd513186ea44c2a7ac7db09c61792a79c7d329e30fb43f554ef854e44a2a76c7cd102d1fa630587e8a9af107ca6b512da25a1bfaa75c34525b553a639794a4a9cf09aca72c37d072d50b6212942ca9bb4f9c36b82af25b5530613193e6a97f107c8bd547d8d061cf437f54778fd60ad43c55475a6621e22a38c6270f3e1ffaa21c1b526e21e7c3135287883e0e2c2218416952b1f745094a7d8af61e221b7c42322f60dbc411860929aa535ca3b947d246210cc3cf879b0f66189c40b8411036a4a1c54a8a77151e1b8453e4a958c66269c4df89a3292251e410c90d486df14f421180a506de50ac0dc94bf29810dbea3880a5084653642a082df06de14f4a2194bf1529510e211917b151e510ca3a4a95a8e2029421194d90a820b7c1b7853d105e5374805867128f21e843cd86270be20864208944300e62a54521860d032a0f64a57806714415176418945ca8e318cc052842329b2150416f836f0a7a51c441786712016189ca21860d1351537e1be94de980730043708c02a9c70a9c36c54e186d2) (q (ReplayFast.packedGroup 6 0x226a4c6c7b9131952a61f289aea57f2f1c5d58bd50b22269a5a4c725169126be41889ae8cbb25f44bd89551ffe485483d85310c6a18a232cc425036a4b0c20b92610cba196422a802b257d4b8697094a90db557a694693272a69579621281b52bca4b0a495c92b2581456e135837d22b5579e27d85c8aab70df4aad55e58cba11ba646c7bd0f7e3232af1c273050200eaa32c7dd054e1a5426e86d8975f2ec45d4946528352e9e5f08593174e269c5d755e188c60d0c19f86d6abbf0df43e28958abbb0ff492155db89c61492abac7df2ae95766392855eabaf0e14ac755d58b3e1a5487055d384d6539c1be87c52b56232448b86350b1e48f2ae8d0d90b09573e39295cd90461d6c3c455cb8c5e2f6aae4d5c51b65053e0a78281074d3e863758c8694070c747d049b9820a1e0c1919086934f1efc4dc45b1940616c42d989a6ab8f0dd496d55c59046570e3929386ab831bac66a55bf8b22456aa81c4390e66540aadec0d11266190296ec38b25ba284a49fc37d27910e6e33f8591122e24fc46492c10b6e0e6aa99c425006a54caad6c67f1322250445b895525820bfcad686feab7718e4a0d55b984d60df42ca915b8f96456ca7255b78f960df48ad55b5817207b2881c0a52205568e0da84250a82568c94d55b386fa1f2c4ac535187fe4d42ad8c7711f3d56be25786a4ab5b029c25785310ab156aea0d906729c92ff63e187c517f9556e135955aa8cf519cad4c67f0e01569e1a693bca5fb4bf493055a5917a251aad1c149017207aaa7fc1b5084a5524237822729fe18a4ad0c55303d1567e6cf862f1abd567681f85588cbf197c29e8628862701dc189559b87f24ea2acad261083600d4aca5599857a14a2acbc4a709e5565601c85a704b9400e80187e68d5b1a2c35655938faa2062ac8c3f7148d563e1f98a46ab1b167c3d7558b83b20e9aac4c3ff2485561e6aa834d178d53166aa8bc7199a1ccca6255858e6652923f7c3ed0fdd11be20d846f082d560e3e08d10ab030d2c1a380d0aaff1ccc3e28804aa4f1124a93505588c64152abec59d2a0d55ee31a9516aaf31d843c455678fb6559aabbc2a10db155d61f5907eaae70944a94557189c65342ab7c37d076955b63ee9566aad71c8c9f355698e461ac2ab3c4e30db155961fe81a2aac71f5ca8e5561850a1ac2aafc65b258555760338a5aaab745341cb5559897e1aa2a2ac72901725152aabc37d0f7e0ecaaaac07100ea0b2aaa9c0dd29fd554605080272a71553e94d8414aa9b13ac36b554b816603baaa4c0a100624982aa3c6910d5155162bc857b2891550e34187310e01550636c86d3054a1ddaa9fc20903cd54f63788c1caa77316c3788c1eaa73105c20c80a3253554de05080a3083154d6212929b007654ce0d89260a9f311643ec9523082a05eca7c529b87224a6aa98c69104c1549e20c841701461e9ca93552f8892122aa96cdd5069a2fc2a95c34d08d554a619882eaaa4f209c22490550832549619e8818aa470e2c22c87d925ba0f7aa90c415209e1ebaa8fc14121260872a8ec8270892206aa8dc7ad0f4a546622c83d8aa2f1ccc9f155158f660e4434887aeaa270ac43f5525f8d061cf492f92ecaa2308d4246550f8fba0a9ca86c68b0da953be3ee94eeaa170fbc21993bba776201aa84c43307dd541e36c86d52a0315fc27554ff81d2085c82a54c598fe0d34a629502a6bf1ca49af54ed8f661ca49c354e3a94a10e49dd43ef8fa60e2c21284151fa20fbaa6bc4251172238c23584710866086420a81ed059e029c17d54cb88662672a61c8bb11ca11aaa54c1370432079aa51c38b08b2105aa48c38b08b21052a3ec8450a5151ce92a844329f1512641094ec9b83370437586f11a5137066e086ef1a7116b620f9449104e16b26cecdad19c22f6c6ce8c9928bf0d34135917ea8b3016c05f4a7d895e29f29f5c72724610fbe1f78a12a6ff2f7ca738c9ca6eb0adc36b5335993a339421c8db6a64f1f7434b87aea5bb3f4420a52618836105c19d82eaa4930df483c52178f561052909c13720c945ee34882750d5543863ed87aea11b0fac4ce49a7934e4b027fcc2a10d2e09825cac63118512e0639e947d211a4bb25acc7b107161f4c3d74b4990624cd25a3c7a70db12d062ca8bc496530e2c20e4b1984d62c2e21c917e96130d14a7d4b0390461e2257ec62f19c92a963198b44952b18cc5c2436f8e4a0dba53ecaa5072d0dbe54a882f06de51e453e94a3014a15348658025021244649c4937f017e1e8420d9473082d2a561b49148950701942634a63a0a64b724dcc37d134725c4909499d854e2a524c1c109017d25263cd879d0da522765b994ca86df1c941b747038b8e3cca2d6c44928490eb6167925486df02941b7853d29b2260c411889d0ec60eb44d085ad16920294a2680ef047a51e22d6c983104626842d683ad113a1d8c29e836f014a1c0c5418ff88e07208c44e872f29aa18242988703288e45ec20486270b1e25241be89b9133a356c34189a293732f245e5867f13471f2492449498a622ea44ce8c808e0714c436189490e0526860dc845d0c4e1e9440d4949933a356c4a48d60933b19fc13586ff242e49824a4c6830dfe255c4bf94911ff51c0e5e48bd10dc22f2a361cc8919021b8464145ad875a260c44e876329b214f42a080a513f216b46158a6314ed) (ReplayFast.packedGroup 6 0x2eca7f7c26b13d9180e301905c953753146ac47d187f21f4212fc4252a922094328955f0fae57fc9628acf04be4aec21295490ca21f5c41295ff258a5354567825f2abe2a6c3178bdf188a3274691826b06fa35ae258892a953720943288acf258a557c3da862f2b920fbe3768d2284bf2a3c91d8d73153634d2016c02d07de097c11c85a71ad651e471686670b023f5e419872524e138b621281af2aa535ae12f85a725b2097c2d392d31ad657ec7eb86392b1e18bc1d6c7c30cfe35cc6198733100a26444c989552b6656a41d68c889ad7169c4198239084a355c5ef8d7d1b661f0c399958f188a09ac1cd837d193a495422182cf091a56a41a29348923b024c306852e84bf097c6b78cf50c5e36bc57a952d17e210940da841724c2106c21982e5059e053c11481e9014e530c17d425f884a552448e825f105e1c9483a8af51ad635926d2c26b2a92411420b8e2d042e409a6b5c82f0e4a41d40598da51ad63f5e3178d4c9ad736943e1862f014e20bc2128bd1151e35ac6194da5814e20bc2128bdf156a35f462287c31ad72fdc0d781d5204e51e25fbc26b082e106c21982cf05fa22d47ff947495eb1c944178425036a2fdc015926084bf247457a825f0c5e29fe2128ce517be35f46d9834d0f861ccc6b58c4504d656b44038433082a0b3c53f95a89ad735f43e18bdf19ca265493d9334932b1ccc1a693ba84bf247421281b5082e498420d8433059e3f4419d825f029e03ac32684570eee48f4a1787a50a622e0490a8953132a324c40387330daa373a649c7c30f8a324a57acd4d17a2335c6b987c3069a24646ab86392bea09acac88c32923b2bd46bb891d105e1c945fb92ce9acb1c942ad836f1a3f15e48654bf7884a06d4a38841708364144324864d254524765fb8cfb1bb60d349678919884a06d420b841b059e0cec0a7864d045250bc0f48531014e508c90a43efab8a0fba2dccd1f0dda36b21fdcdb10c5e35c21f7c425235a2764a7f83ef0c5e0fec6b686ed0c5e35b46b88d050b721cdcb058d6487f718bc21289d929fe46b41fd891919aa2f3c6a587c30c7216546b58d071b4a2474131826b2aba30c26d2cd4b0f86506c4049509190d35ae119954492331bb4399862f084a46b42dc8cb919fa2ed43e186392bea098c135955d182916e6415860b28da55147eb820b0cce16043c28ff287f710944ec94ff235a35d41fd86ed1a150fee6ba8cd917a60d347eb87312c1635aa1f7c42513b253fc8d6960d07de36b41fd86ed1a3d0fee6d68fef0e6e582c6d243efac1a10944ec94ff105646b43d8867f2b0e3fc4a858ce317ba35ec69087c30b2212c41fd87d307de565421990f90cee18d44048991123a24648ad81370b7143e610c81d322b64b0487c8946a2b7098c13583a718850fee21291ad1af62f7464d915b07f6310aa85c425235a3fc439986ed197a34345dc87c3069a538ca858c70ac2710e4a6494a49fe33fbc39e87332c16369a7f7c82b28da551410586670afa16042bc85610c1613d47eb8ff11fe63fbc08284990b0a14d4b08c9031215561e21291ad199a3554ac387331fae583e3768cfe9faf20ac305946d2a8a082c11b866701da16041bc8fd6ac1b10944ec94ff235a36c46da8ce70dda3492673cdb517c2339c1a6882b0c1651b4aa2820b046e199c076858106f23f5c3988dab2c171f3ca0f54ff884a06d4a7f84172bf3115422b814eab8b08e4adbc82b0c1e19e2a0fc82b283d55761fc83a0aa8b20ac3058678a943036c33345a7884a06d420b8445088e053e2129549036a4984828802b01de14f4324942e805b169c0a7862f2bf600b43cd87d52b8a12b66b486df1ae500b6547845d0cbe2094a9984252a9256dc61987b52b2a00b4ae295450f5e35cc22d84ad29421b7c6b4414f8cbe053c3cd87d52b921b7c6d4414f8cbe355c6be85911b5e19fc55a845d104a54cc212954929f21a7462287b5029e565401695450f5e116c256953504a6052c1d345a78cbe54cc21295490f621f34aca802d0b4e01c403b95f92aba18bca2645a7884a20943d887cd2a8a116c2d387aeac1319fc8ad445d884a11740d78416ac0f08cc33b5605a476195407780b326f1580e22d8763103156de6a68bd11ade53e433f915b191153e641284252a461164a7c92dd26ff060c33c469d993a56dc9bf45a7835e1ec432f84252a9212b4a5096010d3a008c26385a6ac03182c9e1523b904a48ec40b55ff88b6105419e881cabfb08cc89a55f783aa156a5a0c593168152860d784250d2e54d405c8a9b0caa48cca5081ed00c657da54dc8251536205aafdc5930b2a3532256c4a1095a57daafcc60b0a595516a9088188b4f57dcaa2854c805b06bc41284250f4a169c01684a1095657dca92c45b2a4a1052afbc8250ab2075405986770caa03ba32fc825084a55240da864b082e49844d0845b0056414432f80ee97b73264a218bdaa43b1bbc6054ba7974e2f4a4d1c593134545ae31c859504d61ee433f87e70db625f44bd897f026e25044b88fff20ae535c960837f0702487483d85c9068e0d2c027843d00de45aaaf3c7db0f5e427e34a909e923b26444c98941123a579c96055f58e660d34ad68804aaef1a5cabb55f384d616c2993d327007557c682b8fff0b2a18e42e5880902a64f12af7c1b5082d196632c95e4abdb265c2e555eb9226))) (q (ReplayFast.packedGroup 6 0x155a521c82f1852356413587b914531f9c36d897f026e535c1a29436944f338457a84252a9233646068bb114861ee43708cd1105e10943928d650f122dcc05380b30eba527c5fb49f999c22bd433f89f9144e2f1c5e98b9f17522ebc30989a6944f28a441784250e4a35940538c8517f6322c51387b922d62fdc63e86ef03aa32646364c859ff625f44bd88cb1ffe539c61a94af28362ffe10c9082945330a4a218c7e93f330345d8944318cd1b0e19a84628cbf1974016865f19c227e43618a2917df18bc5edcbdb188128a64fc8ce108ba197c21295490c5e19fc5148ba113a62fbc95f4a29990a2ffc514826b17de32342d84c85905e3fec4be88cb29ce27f46d646c38cba27e40168ce10d862d0661789cf979a510c64246c38cbe19744fc802d19c21094aa4867f0d862f1c4e78b9f17de2d024fcc82f084a548c3ec845925ba08cc9bf46c3805a1094aa4865d0cbe117467087e313f209ac89695cf0d8527e641789f91b5b570c392879b2c065812670c82f0f6a570a5f7c6510fae48ea32ec02d2b2219745f78ff119c2375c6d68db197ea09ac31785b10f7236d2670cce11aaa35d46b68bcf151630c43dc916b0cfe09ac3f38d4b0dc21bbc4be8d671a0e2504271860122b61a92670cce119a92fbe32e9591005a3fc43db8bef1bae36c46d6c62f1b59375e3178bdc9b6357cc5fac62f18852fbe3db8bcf186209ac83b8bef190d2d065a089a717522fbe3ec94f88cbb56440168425036a197c12f8417083646b421982cf014e36c47f88bf520de25f432e88b718b650845f74bf598c62fd46eb8d9704d61ef42d84ff18dd600b26d8d5c10dd635d45e78c3104d61ee49704d9dabc60e826b5c43908d5339e31786eb1b59338631786eb19c531963758bce8c2b1f9c3de87bf0dd632421d6c6eb1ad900b601687a1075a16e641795c287df183493443ad805a16e41c58385075a097c632930d0c2a097c1f74c998c0219e230acd6f186632246b98d571aee19fc3e287330c2a185c30993648c2b1cccaef895713261bfc30a957e98cb0eb412f838b070a2ad45d98c65192718bc6728bdf193a36cc99a945e98cb18145eac23326052ece3178c44956b2f446b78c33191235cc66b8d5704d619fc1a6879922fe35dc21991ca875b0e2c1c287a106f61eb42128ab5047220cc3ff8bb3075a2f5461d92bb25a6324c3178bdf1afa09ac1cd4c3b884a06d4ad0862a97ab45a495d867f0c5e2f7c6be8c9d04d656fa1d6d30b07160e141bd87ad1a9a2f445478d6f191209ac33f87cb187635dc5ea8d572bf618e41d64bd58f5a2f5261dd1691aae57ec9e44bb3906608e463086ed226a308a55ac38b070a0dec3d68ab5176627b4609869d0cfe2fc46c98daf1962375467a8dd90c72569a609c38b0f5a10940da923d0c561934604c0a520aa0394ad149ed97a235bc6448cd713da35dc33f95d29767304c6198c5d18c230ec6048c650cfe1ccc2c887c3259d2ad68b4860313da4aec30189ed0cfe1a763178d7d0b221a724f6cd4d17a235bc6448d570b2a5822301cc450c5e30ca2dcc82b0f4e180cae289ed0b721e8441595c307160e145d58bb3156a2ff63178ce11b62326421c8d9c97670e143d68a11141a2ecc5eac1b52b4618aa5d5ccd31ada35c45e68c2f190a2c661a68b188b731e8441595c30f4e1eb48b4941f175618bc2dc4bb38c5e31025d5cd6d0dda34124f6d5c50f4220acae1838b070a0dec5fe9049156a18bc33f92c119ce27b45ea8bab17662f745f08591269127b61358d6b04d634944f68c7099cf3fc467352c1988e3fc462186ed183145a6325923c97fb19fc3d0882b2b860e2c1c287a706f62ad49608a9b17fa45a45a08bcf17622f145e98ba9269356cc3998993294945a633f8a9b17fa20ac82e860b22d12ff66188c27181a2fec61a8bfd0e661654967d30529494b0641592c1179e417430586ed17694b0641592c120ba19fc30592cf22d34c1c3769168a60f19fc67e95b918d94b3e61886ed18294b066aa93c30c16583a8b4cd4b2b72321a55ac82b084a27643d387ad036a48f4315855322d207a245ec8250ca24b12254c8250951097e32392c2805b00b494788bd04bd251e5f9826b18c122f641982390cb3181433c43ef8c5e36cc41982390cf218041f7425f84be19646d292bb04be369432c8ab5105e1c94ae190751aca18bc053882f17be31141358e2b1a4612c49608947117a541417f4e2b884a18049348e2b03aa411255ac25f1b4a1964840825f0cb2369455a8afd95fa18bc6d286591b6e31146d9826b13da32743ef86ed1a460d34622826b0c024b3c05382ff1172250c36f92c11b5212bcaed52cf846649c633986790c9e1fd43f9948d0ab546b62129306a2b712bc2924ab5a102265431787df0f6a54cc2129549156a0f841d183a1208a578c0ec937d094215624cacafd0c5e36dc99a8c9d1b661f144ca4da58cb235dc6d28cd69fe735cc3768d089b4b2f446ab8a8f084a18147f98d73105e1c94ae186790ce241d411b8635186635940ea8da49fe72f446b7867f151e1094aa486ed1a123fcc619879919121f7c36f8d6921f3138ca3294cd2aee54d27f9cbd11ade2a3ca9984252a921ed47f98c890fbe0f841d183a1208a578c0ec937d097215627f9c7c5087226523ccc26b0f8a539cad5837d11a2184c3cc4bb38c5e) (q (ReplayFast.packedGroup 6 0x7a40c481ea94c71a34390944e9453092486949f98f76363a4f6c72105c610c405e89e184fe0c5a3f7c8110f5d185622291ae8c071c8481b43ad805a0eb42dcc5f107f720cc82d43ad805a17c421285b9071655244fc83ad105e1c9433c8671046e08a434e81d524c200ac81343ad805a17c42dc83fb13f2185401685f10b7227e41d687df07f6180c95d89ed0059180e3ef802d0be21fbc6b743fb8b720eb43ef802d0be227e41c583fb0c0631942fc86eb13c22efc1198169193249c437087f301722fa48048a7e93fb08cc0b483eb267d180e2f8860313f227f493d86eb1b6127f63ef8425071655243758a890dc21bbc6b390f91a0d0fee2dc83ad0fbe00b42f889f907f627f484087df13d927f63f78bd087f70fec01685b924f60eb43ef85f10c0627e41c58afd13db17c43f743fb805a16e41d687df0be2180c1c587ef1b490eb601685f10b7227e41fd89ed25b20eb42fa86eb1b210fee01685b90be227e430183fb13fa18bc2fa86eb1af527f611985f10dd6352c2fb8d0723de024c7168667123315f429643fb805a16e42f8860313f20e2c48c89fd07f618bc5e849fd8be22e9248cc5b9005a27b42f8860324f60e2c48c89f90c5e0fea4fcc38b13f1246666b8d7313fa0d3448c83fa93fb35dc6198cd71ae6353413587c30c7257d24fcc425036a106c9308bf705ca053a4f6c02d0be22e942dc4603884a0e2caa48825292211649c5833d13f916e601685f1084a16e441787252b8619e433887a104522bd4301846f03aa1a7668f855a8c0720bcae187a115ea08a411b879b0e4a1094b018655220657dc5d745b98c0600b42dc869d1452319234ec69d0be230122dcc9ed0c0600b434e85f1046630144fc8bab0bf22ff42dc8c1f0c6a47ba2dcc5b9182127e62f8869d180a27e453186eb0bf22a6e3178d2094c719fc54d8ab5297527e6119869d0be247bc31a8c0514c62f1437589f90c5e3fbc6214bc58c5e2ece3758db494c7298c54d4ab58dde32e463687991a15298e5318c67190e2fec645826b0f7257d2531c67f2b821bac6ba879918611a764f685f117aa20942f88233226a19d45318ab50c961a7431786ef260e305255acab50bf217d45db4ab5978a17dc5da4a6394c617e42fa8d1294c734142fb8d4893db0e14ac847d1997217dc665469d8d3a17e42fa8d0c8d3b35142fb8cfe8c0700b43e88bef1796180c12f8ab519262eca301c5f1180a298c33f86030d3a27b2602c425036a2fdc23787ad18122f325fbc4252aa608a43394bcb846656da5d7c41724c22f2c20d49958fb61b523e8c385005a17c45f78baf04661f443398da50c6a26546588cf51bb254b49de499584be26548404baf870a10945d786790ce61fd4716846f036a199c076857917ee562c2ad4baf870a10941148baf08de0e9c0da81d517ee03b433386710fea4de25fbc463243e4dba5f7c02d0be22094119867897c31ee43de8d9697b71ee43df8cb497b31b843758c54979b06d43154bcb80564a8a5d7c4250452074c2374ba78f0621025d2c82b26d12e7e3e08d8c94c732c467a8dd90872298a382c5310e092d0606c80d708c529fe21295492bd1298e5f88c5d19623754a2f8cf4944f08a433b49fd973e274e41286710cf2195491949cf893a13ba4d1cc610dda308a32fc67f0dfd16c63718dce8b4f1f0caf843fb94fe36da016c3fb13462e941fd89a313fa169c2d8865f0059169e41985a70f42570a4d1c3fb14c616c41fd8833047200b421289a31682273c3d687a10ffe30ec5f749cf9682169c5f749a38b620fec01683850b4e185667383ac8b630fec41989d30f42570c1fd8833084a274c3d087ff07160e141bd87ad0cfe08e40168c3b0c2a16c44e78ba7144e1ee44d146158cfe4c3430a897d0dd61edc4b88baf1aaa16546a54baf8b2616446bd49d387f62d244e94ba5906608e4212844321ed2e7e01582ea93a70fec4fe85a7005a298c2d88a290b4e298c2d889cf8c5e273ca2189d294c720cc11c842508864dda521c3f1248527f6aeb83fa939f1bac64d465f97b6197431789ce8cbb18bc61745b998b6317c5d295a718090fee1fd87a10b7219741fd838b070a00b432f89fd0c5e274a4fec9fd145318bc513c6eb17b927f6135912d0dd627e63178c9a93a71bac621465f87f61eb48b48c128cbb0fec01687a10b720e141c585b18dd62f3c2d8826b225a3e822d8c6eb18610fee32f865d005a16c44fc8ce115ea1c9495e83fb2b961ee4417862f188209ac3f386db12fe04dc4e949f9905e35c46698bcd0f723384617826b1451274e3c7834529ad16c632f865d084a552401689f915ea16c4317882f084a2f844e987b90fce25f44bd89551ffe1c9492f8a2717b116c64fc862f005a197432f89f915ea338421295490b621ee4af987b90fce27f4392882f084a25f44bd89551ffe497c61f8a278f122dcc397875d27c648cc84145b19aca20bcae18c4704d61bbc2d88d250f7a38ac6bf49f98cbe1974417802d084a338457a89f9144e290c5e38bd30f721f9c4be897b12aa3ffcae187251aca497c3cd879d01722f2c15395f10db22e7c5e24a43805a290c41787251aca029c5d7826b0f1e0d1417f8a6311712ebe6b280b9105e570c3ce879b005a109461a87b90fce1c944be897b12aa3ffc92f8c2d054e57c436c8c27173f40fc27184e7098e) (ReplayFast.packedGroup 6 0xea229c58108a558ce2a2942eac631f5c332881aac5f1c8c3c4562d81260b1ab15c5810af247f26d8c2111b6158a603496289d6303f408081051d6158a6035806f1d1d589e03480fd063a0342879d0f321d958963758b7eabdb1f0caf68808aa3f045c0f9951eac471ccc38056218e420b8c20c84150f5604c4a1a8716ac3f1604afd4f458d263d12b0ec5692a09586e450885d2191586639486b0ac2f04940948626ac2b0f848e9560f8ea647f27eccfd90d763ea2b06c32b0531582635d95c0ac0b1c3417554318ae650c2b01c0f300f954b60fa810310dd3fae3b887750b02206a7dec3e52a593ee69dc93549ebb3d747dc86b71f793d7635d86b91fd53d6e7958f5d03863d6a80dc2490ae6406aaffcacb13ce09ac50c55fb86861ddaafbc11f02b157d621581e89deb186c77a4f0b9e16186c78255f19136244c2c250f3a1e60d4aaf4c6bb106d577e24c856b09a957763df87bd18dd576e46289769e6f026c04c8f36a16f091c17790b6aba71c9438f928aa24707cc8918156ab9723cc43155c982060872ae2c577094a13caae0d21109aa56fe00995b98032262aadbc4fd0b0956ce3919272a8eb1c74a3a55ad8aea1d42ad3c06b00da0eda41fc3b72a8a01ac41f483b8ffa1e3a2cbc87f1076165c67355a187fa26baacac64b0c4d56360b481a0a78f03f49e3807cab1708c421595dc974b55245ea8ba4ab0f158c2c3557fa7c62ad41db557d80ca0a22aaec75d0da955663d387ab0fd61fd43555553870e00ec0a283a2874f10841d3555181260daaaa6c7fd0d55552634a84e70db155161d983b703fe0562982d30510113d363da8f4caa6b1a4c36a553384561134243552f8a961892a96c2a70589548e3069258aa1701946864e2b859e0bcc71555098f8a3192a07c31f281d41663e2905920d554160829114a9ff07640de508580d24212a7cc10506aa161c48988c6a9e3010408c81c101f606a47df807ca9af08042e18ce6a73715c49cd54d18aca17149cd54cd81460ce407754c58ad6126426954c3825650d2a50c1f902b145e61009178a93f125427c948d8b6a12caa40c70d288151d63468712a8db1d54389546385120b1aa27c0fd00f9511e42a807ca8771a4c9124813836a1eb420b45cb8f4e1e940da923d084a204a2ccc1170b32172aa1cc1b52847109420b53f5827a41922d6c7250b594fa62c885c8a7a31cbc26553c987fa06829c9c68d0e3a556294cd29900f94dfe411938aa443108c9104a7f8d1601dc03a8a7ea6fb48941719216a44b1c8491253799f8e443212ec33d04ba4e7a9bbc42d07060f8c1d1536b8aca4e4a941c3232505491641392449e8b1c6c7a253699046580a1d4c42f0751290e2138a42a11f20cc84753658e5a518a812c21720494d86211943aa19303dc86453498e3e4d82567c82b159d4b4e41092d284f31cac13c4d1f8842347a99fc7d3105653c2137c31f04dd3e5e04e8f96a15f01ac85751fb83ea47ea99ac06b27d11ab63e786aca0371b0480d8ac6a65b07cc67353078a1a011403e52f7914a215403d800710d54ae69c985012062259c00b800525714b8604c92f686d7138c303852c86b70dac1ad80eea4bf209492f52d38f9a205c1a19446941310b450452cf8faa1dbc40c52c18c0a4c0a95fc7232b994af6354917b26b14aee21687fea51b195c33b52718e5a48c291ac76124691146412845110324f64245848908a70cdc973445188a61144077525f8c9619da922c41f2a5d46be1af8486a1cb43943c451ad8d164cb28b5c09302d2181c0cf515b81b2036c3bb510381d203ac3bb50f98e461ecc7a350f78142029431550d382da4f92855c16d07b50f7e1ec82b107bd420e5ea8bfca10305841ed507f89d21d74a68507786c21d7c96d505b8f4a1e9c09a50558e461314ab0500986c21d6496d5003884a028405180dd01be46c4aa84ff18d1636663ee82a72a0d17ce6cc8d430be635da7f7c3d5055e1aac3d587a307b13f0e30293e49f7f22244284b9f8f722e7a7d0c5f90bea34627cdc6cd0f5d3e660c7818d05953e563ee86d884f31a4413c86aa9f2700ec0d895389f230e2c5d24f598fbe56324fcd3d113f13d465f7878c9e9b0e0c94647d18fa217d42fc8cba9e97191c4cd4f47884a49b27a2c7530e253d0e3ed94809c573d147cc82f11f25375e7a18fbf1e960bd47c84d0d814a34326d8c217082d36b63fb878a9b4b36947e18f5105e63e6a6d2cda505de0bd47a64da59e8e0bc47ca4d7f97aa35fa6c7c7a52af9363636b8995205535fe2ce936a9ae32654aa64d6586620cdc3894d4980ca1aa26a2c04b2871347e1c283a29a1b127c01d4d0582b2003c49c4ce7822e0562423c847072d336606b94a0999716444b84b9fa7a22e7a65ac1d503b2068a64cc3430ef5324e2be84ec991b1f149224c858b8e4bda63ec5410aad3196a7290ab248930ee3dc8f5920dd30a63ee8bd50f5d307e020807c982712741c34c11825e1eba604cbd507ad301627f85191dd92ff63ef9480828f1aac3d5868f0d220e9c0a3803a870f0e1c1c4803a97ab0e345ea4bf7842a06825f7c0d901b61dea5eac38f00752f2e3dc900289971ee42654bc580da4fd25d7c1b30c552eae3ef85a1071e1eba5d2c7df20fd2bf605e855a95eb05a41ea43a982960ea255ac8d713252a2609381290f5d29fe3e786d88313))))) (q (q (q (ReplayFast.packedGroup 6 0x3c2cb3a90f701c2037433387db013e028cb3787ab070a1b6415882b51d760c3caff566f9be2028c05087af08361a4c3fe966f15d159d606f80dd014602843d287a90f5a59c436c9677102a59d2b3bc0a101461072b3ac3bf1fd13c2e0508ea5014a3c2ab39c629157159c60518edf014a3c1478686d30dfa1a4c574566f81463b7c0528f050dfa3c3407080df265246a2b33c7cf080659aa9a7d6672cde100c9a7566f95961b7c9948af0acdb1c942ad4f0b8c523c2c55c534fa7524d3cb35c82b0fd54d3e07080df00624d3c3e9877b055a59a678686b91d99599e56f84031dd929de3948a76accb488c2ad566388460c0c19a841b041e03bab30c03b037654e2b2fc53d0c921892b2ec0a3014a4642b2dc42d04f60c4209cc38102720e6232cc7f30cb15966303926aacaf14fc2ab55a585fe569435256558af645d2b25c6010c8e19c2b24c7f30ff21e3ab22d09702b555165ec8c490dca3132a6fc7b30f6a537c60d86e11839537e3d987b50dde1ba462453b3822e08040ac534b88f24432991c0ff01fa3922962d11b0da90a5e12282968b3706d4943401b8b36006a09fc7f3027e03ba904c31f10d546be8648e0aa2d715942c2512591ea23aa883c0f9241253127f9c1ff19cd388607f93069c3b16cc2fd4cfb8fe608b4329867494e70dbc31249b78cc6475a256c7f30ff21e245b996510f361e7c81380ef0afe1792040ca73010212b42f896510fe61fe43388b730cf226dc3278653241a449267ccd03150318cc5ab49b7aca21fcc3fc867116e619e43c7864f25cd26ce02c913c907f1ecc89e45fd81d61fcc3fc9026895b17f42d987b30f6212b22fec7b30b6617f437786858de2357a2fec7b30b5734043758d06895b3fcc6b044698f661ec409d413f8c9e4b1209dc4ad1ac10206539879d0f3626cc04084e3054a1b62040c9b30f62020409d85b31ad104ee09d85b32ca504ee3f987f916e5020609b8a730d0e26cc3d889b7027e04ec04085b3191104ee3f987f916e65922040c7b1010216cc5b440818f621ed404085b31865020609b8093136629cc343813f0dbe1e843fd883f0102379435c93231bf5020609b85f101261a1427a80410102215449385fd0b5604ec234483f8fe61ec43fc834106661e2c2d98d728d0b08c4ab244698f92024c4d9813714e61a1c09f86df0be21e6c3f987b10ff211a40cf81530d0a38cc1a08333067e20643c582cd1bb633e41318c648d0b0a2c35c82cb066e3962234c093136604dc5398687027e1b7c33e85f108d20df43e484f5012626cc09b8a730d0e04fc36f867d0ff61fcc3d887f9122e25c446488d50d0a5514818885501023794199833905622dcc6f48de70622378c1778bf28d0b024c14586b9075e20fc0bd8a8103ea1a146fd91891ccd2a063428e20907f3874342c33729be58b2234c37d0f921e6c3cf910712e223541da81530bd2066c31a821906fa1f243f987b10ff20a2c48b897108d2264467c906b06c233ec3b1878a88d3232446f94e5276611a209fc7b30f621ed46b08c4f0b5604ec09e813f170a2a043d887b3194e1e6c3d087fb0fe61a14a928dc88d0b1cdc342468787d645aa342c7c10f621ecc56487b5189e0df48d788071322264c4b888d70d0a1ad4343883ea35f1ecc3d88433087233b411883fd235d2a063d987a10ff61fcc3d887f9269637124dbc5f101261b843728a81136e14b2540c7f30ff22dccb2949b781be04dc2f880932ca226dc540534b86c21e2c991c33d06861052540d6510f661fcc9378b830466066c2ef8674936f17c43d987b5027a49bc62649b38be229cc049954b026e1ecc3fd87b526965914271964b264626dc3708a7b140e04f44d949b7826e1fec99187b5150226dc09e8a0aac9717c4049964b2a965944b2080eeaca71eccb2986e50dd6356ab29c7b32c9f357c3708d66ac971e6c3cf81670bd2082c0cd56458be2418aaa5c4df0a594d2e9a580930be229ccb2881370f661fec3d887b52c8a3584627813d170a48cc0f6819b02ce552ab22d34b012617c45399651026e1e6c3cf964520c6593c27185e90336082cb25534b826e1fec3d887b526464d2c549564b8f6203bc91995c72c95593e2f8906309be138cb2881670bbe5934b2780ef2b8e5922b26c7a10ff625bab22c5f114e65944b22964caca31e6c3cf807300ee17aab26c5f10f361e843fd87f30ff21e7c831857f2c9a17a40b3964f2c921e3c1ba896f01dd593e3cd85f10f3e17a40b381372c9e1b7cb2980932ca1594e3fd87b12646270ab28c7f30f621fe407796512ca648cc088878f172d594e3fd87b103da044c1ba8b96aca31fcc3d887f902161e3c0598b96ac9f1e6c2f8879f0bd2059c09b87fb0f622b7c5c680ef246602cc0f6564da0c615fc04981370fe61ec43fc85df0336082c906912525ce48cc3c7964bac8e59263d887b52c921b7c6b9813d18c159263d887b51ad204f462b51258ff24492b23cb8d0dbe2e5ab22d55114e71ec453985b31a9929ce2d985f10f66351c5398a710dd6352c937c7f30ff249bab21c4530f1149be8a4926f24d159063f9963f847a19e2a4fc04f293d58f639095218d261c4a4d7c3f1135d188620986212a4158ee3da93aeac73174481544ab8956187c2a656378eca1a4c3ea86d4ac6b1d94369544984fe1cac35546ad90421ab4a245083a106) (q (ReplayFast.packedGroup 6 0x4f0c0cb93a892d33c743518f2891fb03744b480df0142028c3d388fc92d359ac0cb80df01ba4d8c23180270066007c0508e6b20b924be4189264920b029404f838b12de1ff42ad480b957218bc54944018146028422c8b2882eb05d405180a1136a49541c5896f20761fdc0ba94f3265238aa0bac4011016037c06e896902ea2a7435d8abd15be28cc5718c65125e2b4433f89050f5a276c9b1846293b726d450588a7142a276c52490f70f322a9a497c0a5014624ba632c0df01c2037405180a118c92a7606f80e101ba028c0508a9d18cb1dec31687ab11f92a7606f8031055a029476780a3080a3b5c35b8ad1125f1c7c38a417581be00c415680a5014620040ba892f1d863b3c2028ed70ad6126435b83290ea22af4568895f2372430c56c86ed09a905d60ba892f8d76412456f417581be00c415680a11d3224bc7448a9d02323a040ba8ec6953b037c01882ad01423a640528ecf18ca205476a861b03fa2a72632c0df00620ab44da80a11d320384052801f01463b2420c841d114e07ec3fe87ab05122a7438b8eb318ca1dd43f495fe925f037c01882ad014a3b3c2b5809f1cde028474c80a31d862004037811f125e3b5440a8ec91cea1714769866b1da23aac07c81c3214139d60508e9903f2047c0528ecf153a319427a94c511f640c40ac4c658066007c63284fb098e3b2a632c62f14a12a760528ecf093215ac0508e99035a22444438534925f028474c81f9014a3b3c24c856b0b8e186c3228e75125d25a606f8031055a037401789690f9a1f5c56f816f153a1aec35b8e891dae171c4078ed492d31e9c482c0df01ba028c05088fd9fd21072316c0e101be02940519332880b3b0c37e8ed68803037c06e80a3014225a463284010f4e1f747f4440198ca25a406f80dd0146028473e8e8708021b4c3d5862c880325a473e8e8711fa1014200815318ca202c07080df01ba029400f80a3006246a4afd8721120a1eb41e485ef1cfe5782482c0df01ba028c4824e8781c2037c8f94e7d91fa1014200815318ca25a440580df01ba028c0508e7d0f521eac2f78fe929fa02940508ab9153a171c78886191d5139f647e84050802054c63289691016037400f80310db239f43d683c90bde57849888e7f936a4d44aff8289153a171c75f4e7d81461b64632896901be0374482c0a10c5923f64b48c6501be037405280a3014218ac3d287a90f5a1b64316c2a71fd110066328969014a028420084050c561e943d486d326524cf4b0f440592d2202c07080dd0066007c3338e7f080a18042638f0114d910162028aca8bcb070c10e4405a6522bc4376852d14d910066328969014a028c05084051d363b847458ee30c361002202ce7d12d2319406f80dd005e028c05084050c5a3fa40b787ad0f4e18142f2462d814a0f04777440181be0374052802f0146028447e95e11fd205bc20087ad0c5a2ae247ec0e101be029405087dd07820f3436b8f95231e1ea431690711571101640584990ad631944b486b301ba00bc74384050a6a241486190d109b213542dd84fb02de0eac1e6937b1d95101624c856b0d66037401780a11d22241429b86fb080a05bc74688a911fe135427d8ea30c363c0a202c4990ad61acc07080df01ba00bc05180a10b761f6c26c88fd21223a34af08fe90f5a1eac20285e51f1a060c0be92430eed3a1e40584990ad631944b486b301be037401780a301423a1c74a84f509aa23f48488e8d1fd205bc3d687a729a53a56019801f098d3a4624c856b01ba00bc05090c321a213642dd816f1d1b0eac1e6937b1d32186c76a4e87893215ac019801f0a6a241486184d509ea131a73ec6b310160294019801f01423a1c74a8e910c3615c424c8535120a430c26a84f509f6131c7464c659cfa319273fc0e101ba4a3c3334e7d814a027c019801f2c16131c2ac4e75920614d2735c7f72a71319605180a1165225a457c880b147a1f14052809f012a028c0508a15149a10e473a8efb1d423b742b58e6b14320df473e8263108e45fcad58c6501ea0c746424e7d9cd63ae445395fe9cd70284a0449f788723baa4b4c0a3014225a442589f72092281c1ca8e6a9cf30a9c36c87ab07ad39ae71588a7814602844534e2b949a2bc406f80d3003e00c41bc89e7051257fc1a68eb6942b028c0508a07883e10624fbc84b1c564ea41fc8a07142a1bb4b0589f69c570284a048a1892d33aec4b493a915d202940518edb1dde38ac37e8ef69c5725a40528eef01423a7c9d48815268e3bd455c49b58146028421089b492d3100c4b4497392e644ac9c249699d761acc40580a5013e025405180a115962ba433f8e7f0e5e20543ad8af10dda39ac7538e791dc21bfc788895503fa15c44b48e2b1d9e0c94124898b01ee03e43c34e2b814a027c05182b1056a38ac98d4e6b9d762ba473f8815268e2ae4359809f0ad6126426a88f711fa21748488eb5113e39ac30d8e7d1daa0ac415a8ebf21923b9a735c09f01423a6473582b1056a3a5c8648e9c9d6b029405180a11d363b8c30d96729cff027c05186d705620ad418789e71e1639fc37e8e719ce23ad417a8ed89cff39fc77482f51d813c2e052809f014639e47158ee09d771f54349963490174d3cb338eed1be2037c0698f0b1d761f54b38880b102a1d6ca9b8af10ffa4dc49188a4d06f2279c1a68ee49d77) (ReplayFast.packedGroup 6 0x2ca2453c01f00621f7415393ab28c51f360ba8af108ca0c3c3e68acb0dbe2b7c15389cb1f291f36395827f120a4f9c458430f82ea029405180a1061e270c212841b0f5a2f34405430f804e05d43e68a4d26522bc450c8a3d00f2027c05188a713b60c3c1a689e708464c724edc0a30142276a187ca19147a037c04f80a3006245fc131830f058e38acaff48a7949a037c069809f01460d141bc88a7084610cc8bf82630e5a0c5a4edc433083a1eb487b93168f9b05d4985931e880b46a438a4175880a412420180df01ba028c050817508c6107420c87a70fee1faa299c5071ead101606f80dd014602841f49363142a1e9c3e68fe882eb1f4c3f587f70315009e013933f02e9062e1c5896e82eb05d4202890513ce14cc52689df03162b7c0ba965d15d2101401380e101460284594838b0802326420d8af90ffa1cf44ed88fd069a2bc24efc533149a05d4202890513ce062c56f965d15d2038406f809f0146277c3ba8af10e620d347e28f531dd20bcc1598f9c93bf05d4202965d0316009c39189db81c2028c0508b290716100464c8dad083514ce01380a1250d101601380a1250e276c0ba80270a66062c56f965d15d2038405280a301420abc15e8b290802326457c8f5d0e7a101435d8f0c93b705d40138533031622c439186ab13971ea487b880a916314cc56f80df01a60de4578872b04fe1b9c35884bf14d914ce06f80d3013e028ca7994fd0fea1fdc4f0837883cb028c050838b2075062e01391ed02e9009e0ba965d01c2037c013818b03ca0af415b956b0a65079634594491162037c069837903ca55ac1578e6a91631a2cb2e80e101be037405180a1142a11247f487a706e65502299d3ab0dae1f543bb41e581be034c1bc956b10960aec73e8a3d149a27dc57c418b82ea034c06f81e5004e14cc1bc8723014602840c58a33083a20a43d387ab1e11062e06f853301ba118c824817501a6037c0f280270a660de439180dd08c6062c15d86ab0f5243dc3d98f472631062e0ba80270316037c01882ad27522b7c76386bb1dd914ce0ba80270316028c0508a1508ea112454e841a83cb05d405180a103c9062e05180a103160796a2487ab2075062e15e82c101be034c0c583790e461aac3d487ab0e461ecc06f80dd0146028420e8f4708c64ea44ed418b8146028450a847508361eac571402782ea597407080df01ba028c050802708662b44299818b08923fa464c87ad06f61e9cad9936315e228f45748af915be516c3e48683170226444b886171579062e48289b50866037c06e84632092037c01882ad013e028c51e8a1913ce2b7c3e4837d0316098c15f94e51192234c1d986bb1e823d520c5c09f01460284b1682c514da065c0c581911b4a079428189c31e763d6a299c175004e2b444e589b501be00c415684332cba2414163826313be28f450c89e715be1f241be94e5116223241a588d3262a14ca4efd04915b114ce04f88b10a6639dc35d8e6e91633b9435d8ec48a6758a407080df014a025405180a10a661adc35d8ec31d9e3a647448ed705e20c742b581f90eea1df48434533ac52029405180a11e0a3b7c7528ecd1d1e0c9412482f103f2047c4ef82d5140622c4299888d0359272e06f803115a20ab4013843302ea027c05189b515b2112450f89f114920df43e48905058e272c13183971192234c1d986bb1dbe39dc1788ee495b32b4401380df01ba028c05084631fd22a7654e87a726c62b7a568c02702ea59743d980e101be037405180a10d162b447358905168e2b642318fe90f4e5504736c7231f8d2b662248a4d13964ea41588ad89cd7037c06e80a301424eac54987d51fd12d1e345965d01c2028c05082b305721aacab587fd08361e9caac954108922932568c1750d16009c06f80dd08ca118c3ea86d915a20acc571c7290d552b460ba802701be037423284630d161f54369875b120a20344da843315a21ca473a4ad9813e028c7388ad91cda0bbc7394ad985e20bcc75b4ad1813e028c51e8a1915e2279c1a68ed91ce60bcc8bf4027804e28ce05180a1083a10643d68b46804f05d40138a152cba038406f8a3315b2292454e882115a2418256cc0a3014239f44108e750ffa1062519c175004e28cc3e693a915b21a2c36c82b11cd52b6683088212cba038406f8ad1952e1dd2519c175004e597407080df1cfa1dec54e8a3310521c8c3c54a9d81be05d4b2e80e10ef600c41568a9d2cd128ce06f80e10ef62b645718a3315a21ccc21c8efc9cfb597407080df29161ddc39188291ce92a7635d8a9c9ceb1a2c3e786d92a264f9a735c0df00620b1c715c2ad14171ca49f34027804e028c050841d08321e9c3d587fd0fee1fac15f86aa804f037c0138033003e00c40508a0b055a0acc9f38c658ffa54e2505d65d147a31945058ade98cb028c0508c65083a10643d5954c98cb597457486830146028413182831432539446492290b1e10645a3c42513b743dc98c4905813e028c99248fd9f4e1aec7e9417582ea241447e8acb014602844ed8adf012629b43768af1168e319441187d50eb61b4c36b87ab056e1e2c6ebc7fd0835319606f80dd1692118a5a3c0a31e8a28f404f8a151096293457c843914160adc159830f1bae279a55ed0f715712a4e3d3941294171b5c05180a1083a505c5a349db8dc6024c53648fd91fa))) (q (ReplayFast.packedGroup 6 0x15a47958f2d1e663cd405295c508a63a247914c0983063c92044cf2f02fe05a403985650ac615a47958f2d1e6a029425295c520563b943ee86cf01123022773c1a307863c7c7348169075603142b08f311bfa068c1e383bd07823c9c79785650a2e3cac8779597109e1acc851960c9dcb158405285650ace15a47958f331e6a1294275808f23553b8e79283c31e3d3b8625092929dbf3c941e18f169dbb07cc0c08f169db706047984ed98d76135276bceb91e460414021807d109e23d473b8f350b0215ec7998f2d298a171c2e08f1702fa3cc276ac10d0f2639a475c80431d993b4e02192069da305bc78b4ecf8ad23cd2381d1ab0e053b3607f807c9d970c84793419183223c92764cf231d870b047924ec1820a44e275fc6bb10d53ae628084fd1cd2064c7984eb787863c9275ad5971e553ace2bc84aa9d5705941ec476b877e3c9229dc06d10de262c44380190a751d26206880101b6101c19d8301252a0de437d876b0efa1d2479a4ea981364fda753c6c10ae6430c86884d51d4b00645634ea3832e3c92750c105065a1404a184e9f8c4640fa74ec0c10d72227c45489511d3a1bf473a8f2c93731e0435c831f00da090c0088019000e0924790833b05d60bb420883551e32230c8618853250a01f47958e6913723ccc2ba81fd1d1d26e603b857d042e4a8c797810d0ad226e40f88f1a9d3b464c74dc5691e5d3a663c086b91d1e3a5e04d80991d2b3c84748c4111e313a3e18f806d131621b48438243049224d41768f210e96101c20886fb081a4982553c6b9090a2a9a746c2bf1e4939d635c80cd03de3cbc73f8f2b00ee15dc7478e911e4e3a349518f211cea227a748c20303f63ccc3118f189d1f12942bb87810a9a1bec2c39193126a2442746cf2f068a1e041458e8d1e3207c40fc8f1b1d1e3c5a73ace7511513a3e086817b05953a3635c80cd08223c8444f91c311511216001801109093a26105857d00ee009c74492409d1702742b1807e9d131b3c78f831f0d660d0c19e8f271e42026c124889f131622a4868891311863a2479787850ac60d547968f2505de40ac78e85df057e3a1c7344e8989ea40b47974e87a2223c5a740c74b234221aa73fc6b709fe159473f84d521863a0273fc4ff0aca39fc740c90d2a0939fe00c80090f060c8c0828e7f06aa0bb435b84ff0aca214c868807d10d639a478f82b31e3a0bbc7908fd10df647c448089092a0939fe27f85651cea231a73bcf230646041428094311e3e39dc73ec2b11e4939de79185010aca041478e804300fa216473ac9132a0939ce792850582fe060c73485051e6139be1a1881513b63262457c5651e5d17662ec817b1e3517660f881f703ea3c647998f27250205fc0c185bb0bbe39a47988f2b0a0a17648618853274917662088f21115e230c2ec8f1f05620ad478e8e6f1e45176694085df08223c84795817f1cd2060c79885050b7617642f080a100e637f47398f3523562054886846508ee103c79187af06ae1df48fa4e73a0364be4004912e92c30cbc2b484eb09da16ec2ef86b31e66200c101874f287a24cc4b04e718efe3cba737c247256939ae39383692cb5398605f855a9c73175c2ee82589c6b1dcc1664e2b9ff632a24f3c42313cd375e6f484671bd936b62f187ae9b4b1f7c2f44b47904658c257cc0ff22be561a578c56509fa162a56fc65523ad2b660ee8ad492c703cc4b14ad580b60542568d5870dfa242c4818536957b018c0a84aa7865a01fa06ec0dd062d2a760fc889904392a3607f851714f7457c2c54a6d94da1ae435d8e6094db38e435b8e34949b43642c3483f80be20fa524c4ff0a3237c2519c49f098d1d36194874c943f1f3c50cc7532a6927de859933513e3005c26949e7a076083c20a49e1845a19ca4efc22d0ce9276e3d5870b1fd1272e5da863315fd270e3e19582927f340c3178d1c916355ac15682c687df1efc49f430f84660fba013d3291162009c317830e920b0a9c16548b1814a027c8c042d187c6498a013c2d1004d229e05280a323190b46052809f0ab60284052862b0f5a028c6eb4027a652009c1688ab10de21b9452e935f154d202e05280a3014210743d6862a88031ca48d6430f804e2a343758a7a85a70a0cab542d1804e2ac43758aa281bb007c01880dc83933ee4a0d40dd86d20a22013c02701c200cc06e928f09d6582c27940dda652028c169925505a62bc416880e101be0374069809f01460284526830f15d2202c2008af90eee46c439981e51386279c1bc834d1ea607247bc440188020b4a405c2d30146028459447cd8e5a403a169c2d105a60c3e38f91a685a70b4c187934d15710c3e06f80dd0146028499090f70f5a3fa450a42d395d22bc407080df01ba028c050830f15f21ddc231873305a62ae487b87ad08390c3e990880a85a3009c07080df006602842798adf1e962ae4168932915e21b7c565965d15d21dd439890ad269a0b4e57c8a3d01be037405280a1149a118c21c8fe70c323dea168c0a1250e0b42013c9b5004d05d63d387ab0da5009e0ba80a3061e009c92a8a4c85a300cc00f840120064c7a013d32908ca0c3c013817500d201e407080df01a6029404f80a301422bc43e689e706f20d344538adf0dbe2b2cb2e8ae90eea1cc47ea8fd31f8a3de47a988fd0ad6126416882d301e600fc56a8f6f079a) (q (ReplayFast.packedGroup 6 0xd4c78f8fb91e66146c877884f10a621ec9788f270426083c78b8f190b864a74a50496986a63c7c03681ef2152026478c820d041e25a2553c32d154d3ee61a98f1f03de085410b8f171d0b3f2c79349699d0e3c9a447c70d236e153231bc5191fa90d4e79d83530883040407e83b99e3606447344353a0ba07bc0748f2505720ac47348f1d00d2406c7dc88571e6623141dc8f2706424bcc79683531e2e081c78d846727fa451c7ce8f2105da3cd412b960486a73c9415c83b91e4e0c84734901b10ae23147dc8f3310a601a47e282b11e3a417414a887b12d2110479a8f1b040a18dc94e83531df20bbc79590051e410ee682e887b1f8a07bc109820f1d0a3c5c94e8f2b12d2056479a83b9256118de0f78207040a08244478f171e324a74793843502b202640d6863710d13a160f78213041e085c78b929d1d0a3cca82ec84f20363f4a7cec3231f39406e79d8fc501d603a407e91ff21de43b4794851b0a0e3c747988f2b0ee61b3c9058f350baa25a478b4fc59cfa3c747e28f3a911f081c102888e9f8b3d4c7348043075603f403d884f10f6403c79283c31e2e43047e2500f8426083c447c88f1e2d3f9e3b58f269fab159c8424fb9842a085c1058fb91e2d3d762e384d692d33d7410489691e353f4e7a98e689ebb3d4c7ae80991f8b3c641028fb988823c6a7aece691e4e0cbc2208f1b040a082c78c8f330aea3ee40218f1d055e3d7407e8f229f73082c7998575065e01ac0f790a901fa3cee7d38f2292d33d4c10b8f330aea083c78c809903de03ac73480fb12d23cea220cfa70881223e8528f1888833ee479a8e6901f63c9c0f780e91e463f141d590bb111e11027e2ce691e4e119c19080fb1cfa3c7402190f305da0bbc7908257200a3fdc1758f2b0d661c349038f2c9f7339a407d8f271f4e3c8c3c08977118639f442990ed1e393e9e15a8f249f3b1e041ab4f5d813207bc7ae90ea9e77321479d8f2a92d303ac06b80e901c639a40618329065e0c8c7908f271e46095c9b38213041e085c78d8f171e324a7479982af1e3a010c03d90c1109e215c1d5887b127a0ab44b38ef90d6616ec2e18f2b1e62482c79489690a2639c43794f3b81324b8487585bb0b860114798920b1e513a7603b802701de4a8c19f83351e423c7c791809b04923cec07e93a31d3a3e3628c8f2e8e071584797851901fe162a1e4c0ff21090ee612b8f21049e3c74018802b07921b3c1dc87031e550f2612b8f21049e3c742dd8039006200ac7bc8f2b0b8e17147998f3123560f247bdc66b02253de62bf84f29edf084c0b74f5d80863bf27adc111227d3d5e2b184970a6d3d5615b8e7f1e453d4e15c8f249e8b13d428984ed093a3ca279dc0270d761ae479590c71e693b7619c8f2101360ccc79183411e6a01ac18d80ed01d204142b4878310de219c4a888890e961d3c37e880110063cb479986670c22188c78c929d0359139e79a87830ad20414359831b01da16ec27184e71e2e01ac0ff8c111e3e0ce43648f2125f624d43a5874f0dfa200c7968f330c8e4a82608c1ff00d60ebc4b08869219a434400a829a92c3003c00893c089cf139c4b049818f0651ea366cf17079a3c9a1dcc09b0d9e3cac03780f101b6035c06c80d3077239a40868eeb1e5e3c6c79185650f0a0c74177908706aa231c4898edd15e23cc21dcc6cf1e5603c4021850700fa213c42b83b9118a3c8c18e82ef06aa1e1479743b99e5e0ee42b285691e561b3c79a43b982223c6c79780f101ae21ec47a80430d66026c6fe8f3b1e5614041dc89651d9a16ec00b885511322604065832706523c9c79a86c70d9a304478b85c702ae3ccc1d5910d08ca088a608c3cd02de04b4608498180d2260449c8f1703e207d478c8f27079a4a0279dc1111e363cbc07880db008601a404d86cf1e6a0ca428c898112723b3478b81f71e0a1acc131884f10ae2164851893d12263cec78f86cf1e6a14643bf86f3219e25a49058f309e77091c192886a879f425403e43c9821e39a402181111e363cbc07880d903e63cec78f83c90ac615947a08f2d1e560ab4ae283ab0b7601ec84b815c879303c40878e691e5e044478d8f3b1e3e07cc021809b01b603646fe8f531e563d1415683ab00f62604427832710f63c9c0ae83c9079e16ecacb4f5382223c6c0878e6903e6026c0348f2f01e2140495c85c723be3ccc427885910a624e44898ee706523c9c79a91850efa162a7a2c0f1021e39a479781111e363cec78f803903e601a406d8dfd09da13cc27a85bb1c72477c799884f10aa214c43d892d11323b9c0ae864327da3c9c1d5880108ca2d027a0cdfd0ac615942b38f2d1e563ccc71c95c49e77026c0f9832523aa26047e583ab0ace15a47928f271e663cd4788c4772219066e2dd8f1b0c0e066c2ef8f330ace07dc3214f0d863a4ad2768c5bb0b8e3b4276bc20103ee3c5c78d81791dae39a2785c33f1bfa00d40988f0b0f5e2ff43ed82ac9e1700d419f86c70ed60ab2784c8f50ed640147fb8f2b0d66141c26b4f058bbe3cca781c56721c53c0610b88150e1a0c3277ecf2505623c72746ce8d1e393bee00b801902b222044354ef582b200544354d05921a242443f8d049ddf140435d92049dd701c408780ee9dd307d419089389dcf026c1938868811302246048ee71dcb05ec7924e89818a03342b285630ace) (ReplayFast.packedGroup 6 0x25cc1568dfd025604bc1e983cd1e4e097474a4973864a15fc795857b1e5a12642c08f331e5e030c0678115006e0084014802f1bfa1acc27f84d511ee222494d93850d8e04cc78c488786ea1dd2192c02f063600a406380ef018600dc01080351bfa4a6c19286c7055a1dd43bd837508b23b2c79146c78d8e3e6a192c037005e00a4010929b01860c6c08a8035018e04bc2d281330b423c5c2a68f191e5a0c9435986cf1e56101c4b991631e65101e9ce8fd108390c96156877b08b24e7c59440c381860c6c08a8037004200a40178035018e3c7c196832b063e0c9479a8f271e463c847978ed901de3bac734929b0822101c78c888705d64a541ae8f1d25161dd40218f331e0216942a68f2d21da3efc9c24f01819e37f48ed8f2b0a024e9a443cf1f064a3c841958f27082200dc017802900424a6c76c832d1e6a00d40638dfd0e16221c79988910b42520c2f081349123205478085a50ccd221e78f83251e420cb479a870d1e5a1bec1958f2708223c6406781150c364e1444888870a713b6678f832d1e6a15ec796857f1e5612642c08f331e5e0c94790832b1e4e033c08a84111e324e1444590c309fe3b627dcc57b0e124bd27c6c0cb040617641e08f269d4721644898978955b07dc78147038d720cb443588a912261c0a12cc6970e5e00e401a80c71bfa3a8c78b816f155a13a43ed84e304b235c2751c6b31d460a8478f4ea39d460ee41218031018e0cb47c6809b013a3c84796833104a215dc78e8eeb1cd221ac851884f21d93e3619685690772090c4c54ea3806200ac10081f303fe3ccc78d8f270afa4baa74ac3271e412d1e35986cf12ca3caa553c2af1e392a762b4832f10d125d62b295b692d313d41dc902c91db15fc0638337004e3baa028c31f03223c6c080857f03e601b429088ed0d6613b4911927f092612747968f331e524bcc475805091db0c7c08081f3048a21ac45088a5212223b449989691e66159c9c08ea9013a3c84796870d205640fc2dd86110c8125a62bf85d1284e13ac794849300a124a607d807c86a74cd42694085810a129495740858afa064478d8c9309d616ec2e885df1e623c5c0428f1f0d9e3cd401383531e5e07162b481c486a7031c18d832306a507160f9806b07721dfc28a8d050b1502160428f2f0afa064478d80c7004e071418d831f06a73bac79141c599261acc2be84eb0b76177c78b81f3038a3c9c1dc8ea925c23a52042cf2f03223c6c2be84eb0bbe3c5c0f985d70b76324c35980711bfa15a42b18f351e5a476c05281c51e4e46ac042929a838b0ebc862960c818f0d4c78f8f2f077224a473481911e36031c7998215042e084478b8f27253a0ebc0e240c79e5e24a473481911e36159c1dc83531e3e01b40f780c71e2e084c1068f271e320cac04c8fc4818f3cbc2b389291cd2064478d80c709ea0ee44ba8f2b06a63c7c0758969041e3c9c19583af153a1acc27892230b763cb404e90b492d324a473483531e3e25a418f8ec892d33c647978567125239a41dc92e10b863a8c79849299f1a031e79783b9018e159c79989291f7239a2494c3531e3e3cbc06385671e66085c79382151e2e0ebc1058f1b04224a741dc81c5968e448a063cf2f077207bc5538f1b018e3c9c109820f042e3c5c94e8f33038a3cc42e190db02b2221449486330bf507160e28ea31cd1031e79783b912d2071473480c7154e3c6c1a98f1f00da07bc1958fc581a222641118b4788ce3b2254ec3531e3e3cbc1dc80c703de0cac89b40c79e5e0ee44ba8f2b06a63c7c075809d0132031c7968f19094a083410782111e2e3c9c7998c110b76170c27585211e61071679783b906a63c7c0e280990006003c78c820d041e3c5c793940b23d507165538f1b1e5e0ee44b483531e3e07bc03f832b1e4e084c1078f171e3243bc42a81c515392a9e79783b912d20d4c78f81ef032208141048e691e323c9c04c832b00fd0ee607f8103077125a635989751e560d4c78f80eb01d225a47348aa70a3e3ca435c8f35168e25d47958f2f06a63c7c03681ef1f8a571480a89751e5612941a98f1f06560c947938f21041e085c7f24fc59e5e0d4c78f806d03de03a479684970b0a2434485890911de240c49c80510a6e0c9418f8f1d0df63c84791825106020baa553c9751e5603ac2769223255d25a635989751e5607bc0758aa712d213b4911849d1e5a3ca404e9060954f0d4c78f832b05223c9c7ea900e92d31acc5538f311f8a000c4b44aa792ea3cac1a98f1f03de03ac074851d1e522a9c0228f35210a2d1e04d809d01323c847968f192b8a4fe4386820f168e1dea830c04521093b0e03e800909a925d679789751e2e081c78d81030aca083478c809903de0d4c78f806d04263c9c195893912123b0c87a8e689d8725d478b81811d85417627b91a49d8725d478b8207042a19ca4bacf2f0aca0d4c78f81ef12ea3c6c0818ec30b8e3ccc10b82111e4e3c6494e832b075e02648574ec39e5e25d478d81030aca0d4c78f806d03de4174793820f1e3202648308ec310d2430c27f84d69d870d4c78f831f1e463cbc4ba8f1b0aca040c95c8ec2a0c30d4c35d8f1ea0bb3cbc4ba8f1b0aca040c1a98f1f06561aec60849759e5e15941a98f1f0322081410582091cd23c647998f2701fe171c4ba4ec39d8639a280dc6b30ef13f5684b90ee9f8b)))) (q (q (ReplayFast.packedGroup 6 0xa4063853b01de03c40658f1f02563c64061856f061a3cac36085e18bc23c6c0f88ea48bc303c40c887930bb33ae4a188e68861b0c3440084cd1e6a15bc0178029018e14ec07780f10a0a3c9c0658f1f00da04ac78c812f025a030c01b8dfd0bb213cc27586b30faa13d43d786931ce23e5c3a781f112be3c6c8688f5b10d626e479145d9861a20042668f350ade00bc01480c70a7603bc07880cb1e3e01b40958f19013204b406185bb20823ccc0fe861b01a224cc322430d899a3cd42b7802f0052031c29d80ef01e2032c78f806d02563c6404c812d018604542ec8f2b061a41045148f32861b133479a856f0a6200bc01480c70a7603bc07880cb1e3e04ac78c812f01860454594830d1e6517662668f3501963c7c3608eda899b031c2828f2701963c7c095812f025a030c6fe8811099a1bec2ec87af0e16276c4c78f208bb3204429d8fb90ef21df46fe80c7025604b409785051e4e13347cd8f2d005e00a407780f11e32030c08a83d10bb2118c23283631e460d5c4608889270a3ccc2f088909f7337f4063812b025a04bc2828f27099a3e6c79686b323b63b6c7954f9b8e121c342ec87ae899b20440178029018e14ec07780f10a0a3c9c0658f1f025e04b409580c3006e37f464c87770d66476c3be8f2b1db63cb4266872526f23cbc1d5856509fe161c8a082989db700bc01480c70a7603bc07880cb1e3e04ac78c80c30ad63a940f88f1b03221e4c75c88371cd13a9673995c0965301b404c8a2983fa2ca2408c02f0052031c29d80ef01e2141479380cb1e3e01b40958f19013204bc09680c3022a00dc6fe8811102a1ebc79981fd14523196796856d16530344446938494531c24266461987823c922ecc81107a23fa229dc61f0ac2141479380c30a763c941e085d88a7715840658f1f00da04ac78c8099018603444368869111a4244861853b1e6a18642bb8f2b1e5e1b04752856109aa259427e8edb1cd118660958f190132030c2b080cb1e3e01b4068888d0a763cd443490c3022a3cb49c28f330afa3cac36084991ce6135229dc1150c3114160958f19022a1414632888d0a7618662c0857b12e514ee632888d0a0a187c0958f1903f610cc0658f1f013204bc09680c3006a031c6fe86190d66476c7958f011e422ca451486fb0e1a3ccc79685710c3614ea780c1fb0186045401b82491d52227c0d6856b1142184479690b11db3153437d82da94532ca4385870d0f5e18ac7cd461998ca2234282861f02563c640fd80cb1e3e04bc0968115006e3b6478086191e5a28a48db90288c3304ac78c81fb18ca223408a861903593e6e40785e10ccd3c06282861f02563c640658f1f006e04b40978ed918ca223408a8f3307a63c642668a2980da1bec3868a291e413b666fe8ed91e6615c42b68f2b1e5a36b67bc8fb91b593b667618ed3915e3caa761c5df1ef13196282861f02563c640fd80cb1e3e01b404c812f025a030c6fe80d10ea23ccc79785650ac63cac79685df23b657123a8c5671e5d141630f8f3502563c640fd80cb1e3e01b404c80c30ea2319406888691266430c28285bb1d863cac3608ecbab721362761c5bb02563c640fd85df1e66200ca1e8f2e8a0b04ac78c8099018607ec0658f1f00da319443689350a0a3ccc35c8803018656b437d8eca8a0b319401b91d11e563c940658f1f0d8201b40958f190132030c0fd886910a6430c0bf85051d8639a2632c12d025615d42b9856f1e663cac79690412b891d4679a80cb1e3e01b409586b31da61f6c3ea8ecb1d361bec3598f351e3207ec2198099018600dc010802910da034449a888d0ea2200c7998ed918ca58aa76cc1fb022a031c8db86669d9704ac78c81fb0866032c78f812d018600d47654ed38d663cd40958f1903f610cc0658f1f025e04b406180351bfa1ebc3498ecb96523c8474d8ea896534e7417540cb9d6e032a41ec5731eaa39a428086b71079032e097812d006a37f415680cb1e56097636486d10f5d032e6fe812f025a00d415686c71e6a04ac78c80c30992032c7a98e690c3e09740fe8f330af23cb47978ed31ced187e1dc8f2e84bb37f43638f531cd23cd42b986b3013243ea065cdfd025e04b401a82ad0d8e3cd40658e691eaa3cba065c02f0052031c07780f11bfa04bc0968035055a1b1c79a85730d6604ac78c8099018643ec0178029018e03bc0fe81f11e663c6c3c992e71ced030e01a8dfd0636030c5948f351db20ab40658f17025a04bc36340cb805e0c6c01480c704ba2ca479a803501863b64156876701de3b2c79580cb022a187c0468ef902b23ccc2e28f310cd63e9c089461f8636031c12e8b291e6a00d40618ed9055a1d9c3b286b31d963cac067888511fe3cbc27f84d51eba135c24c8f330b763cb4333861f0c46496a76cc0c31f4e3c8c1908fe69da73cac15682af0d664dd478e8ed31cd13b2e12e80c31bfa3b2c7968bfd16523cd25fec037006a4ac43678709071e2ff2594cb2901853b2e0618ecb1fce0e3c12e80c3006e37f419783271e6a3c84367870b17fb2ff47bc4ecb8a620974061831b006a0ab49588e958e3e47f212ec0c304ba3cd4594c3231e7525ce79983d3a70a3cb2192c3d302bd0976061831b022a00d4192857f0b0215ec7978f2b1e663cb44b982ad075613fc12e8f170b8e45e41e9d0332989097601a80c30636) (q (ReplayFast.packedGroup 6 0xcec7918f2108823aa2476c15b01963c5c4ed898f02be03140658f1703223c6c0f98f2f07721acc6fe8f2505820afc7918f1d27ba3a6404c8f351e321b2c362905e818b0314734815b01963c5c47689db9e4e0ebc4c7cf531e3d23b60628e690ac200a401780c7131e03bc1a188ec931f024404284ab9e5e159c79940c589560314066856102be1acc0658f170186045401b90ef09ea13ac2dd815920624bdc78f86cf11db3a6c79a44ab80f203342b0815b0756032c78b81150052213c43d90a302b216ec79785630ad2159c7448f2d1e6a3ccc2558f1f075e23b47938f251e22044a476c15f0d66056c0658f170052031c1d7889f1e4e4a8c790415f82be3cba0e2d1ab1451057e01b815f09da032c78b8029005e071447680cd03e607fc78d8f2725d6263c79149b98772161a4c7ce69077213d487789618f0a4712476c03702be13cc06581c51cd20ee427684f50b763c5c08a88879faa05620e2c03702be13cc4438f330ba23cc427685bb01963c5c061811503223c6c0f981c502b23cd444288ed122625a47914887877200dc0af84ed01963c5c31a82010ace221c73481910a4219ca443c03702be13b427a84f30b76032c78b80c3022a056485990310006511a441c4111e410a6e0618ff71e42026c842415f81963c5c06181150ac215f42bb8f331e5a3cbc100809d077242cc79783b901963c5c03585610afa3ccc10080c30aee3cb404e8939109e00dc2dd85c309de3cc428e85211e524c1c734415b82b615f479980cb1e2e15841008f2f0772045406185771e5a0274857415b9e5e00dc44384ed0d6613ac06183b912c23ccc2e88f31010a39a44c7815b0a2e3c8c441903102be424442a8f1f00fa001c14d498f806e221c27589611e661744798815b2062145c42a853a92c30ee401b888709da1acc27585a10b76032c78b80c3022a37f41008567219a02644b08f191e3e04c412e488789ea221c818885513b639a44c78f1f02be3c8c29dc44121dd12ae06580351bfa15a42b38f351e664ac45fe838f1d3e12ac09a415f805e031c6fe815f0666446c74d853b1e5d263e4ed8e69110e40c442a8883212213d406189b9131e3c8c062815e93b7221c44289131e5e25a4791815f11da3b3a4c7c4f50186263c03e49b9a89e263e0038292910f13d40658f17006e031c6fe898f1e4e26e406080cd03e607e478d8f19032204c40998e69110e3c7c0ad84f313b6476c3c98a299d3a3cd20adc0cb1e2e04542dd815a93b7057c79180c3006e37f427986b323b60a6479a88a90f06470a443c0c1067e221a4dcc0cb1e2e04540ab498f81963c5c08a81ff02ad257e242898882bf032c78b806b0186045401b895f06660cd41988f1f1e4e3c840ff809b02be187c434495f81963c5c0618115005200bc06380ef1dd603c40888f2f1cd23c6c0f98157215e40c400188550a3201f2443c02f0052031c07780cb1e2e045401b8dfd040207cc0fc8f331e363c640c89203026239a412e84f309da16ec27a964521dd20467d38f1e8a77158c79a8f2d0d9e2ff4443415f90fe43440af916726f513362be85771e66186c796448f855a13cc1d585bb27050c361d782928197030c08a80371bfa04ac096812f1e320264065830d099a3cd419b83411e463c7c220806d091e14ec7958ec31e6636b4632453b8196133479a83411e3e0cf4790824901863afc06584cd1e6a0d0478f806d02563c6419e8f2104920cdc7918441061a03b404c80c3022a00dc45090d12162222443482db035a15ac37d853a891f032c2668f3506823c7c19e8f2104920cdc791844106863c9c076812b1e3204bc09680c31bfa1acc8ed8f2b1e02123c43544cd81961334791812b066a0cc48a2453b8c22153479644cd8a763cac2668f1f019603b401b82a502c613ca29dc4cd1e3e14ec734806902563c64065833f1e4e11041868099018615cc43688c51022119c7728f1a902311047ce453b8196133478f833f06723c8479381911e36119c22090b705663c72266c441061a04ac78c8099099a3ccc2ba853b1cd21ae42208810911b11043608811a7ba3a3229dc30d00da04ac78c8099018621b4848853b1e562b1c385c007215114ee186806d02563c6404c80c310d2214c06580ed0a75178628d8f308a7700dc0b190ef09ea13aa266ce9b00da1104186812b1e320264061886d118a1334793853b1cd2064478d878112ed14ee186806d02563c6404c80c310d2032c07680370a763cac7398ea68a77177c27984eb0d66141627a807e899b110474c430d819603b406c812b1e32030c014802f018203340fe81f103f63ccc78d8f272356064419f8f351cd23c7c1868f2b0a0e50c2186c0c71d39032e0958f19006e00a401780c701963c7c29d80ef01e2133479a830d1e5a1784795870b1e363d6c791850503fa3ccc2ef84eb09ea39d2282c02f0052031c29d80ef0e163c6c3c984cd1e6a3d6c79187830ad203c42828f2701963c7c0958f1901322044747470b899a3cd474d870a9023133479a80cb0d723c7a385c12b1e3207c40658f1f099a3cd435c80cb1e3e01b40958f190132030c0178029018e14ec07780f110da24d4068888d061a3cb42668f35022a00dc0d686110a9a1bec738874a8bc3133479a802f0052031c29d80ef01e2032c78f812b1e32030c36085730bc10c362668f35005e) (ReplayFast.packedGroup 6 0x3cac0998f1f0d821cbc14d8f3301a23c6401b8029005e031c04d809d07ea3c8479685790c4615340778cd90e1e5272199c1331e3e0a6c79980d11e3201fc7958037018e03b4199809b013a3c84796833d0c46153479a86670e1e1b04a4e83f4866704cc78f80cb1e2e01ac061886921a20ccc79a833d21123c82199c07f1e56030c3608298826704cc19c8f210136030c1998f230882032c78b806b067e3c9c0ff893911260f4c78d846703fe088a1e9c0cb1e2e0a6c799807f1e560f4c2e2866b1e610f4e09983331e4611040658f17067e3c9c0ff83391e42026c0618115216504ce14d8f3301a23c64099813101963c5c0618115005200bc01a80c71bfa187c1e984731e6a1b1c0d28581055a03bc1d590cd03fe3c9c40a8f0b03763362239cf2f08e639a403f8f2b1f4e39da1e9cf2f0c3e034478c81330262032c78b80c3022a00d46fe83d31cd2064478d81f308e63cd436381a5055a0eac857447380fe3d5479543d380fe3cac0658f170b8a3cc4797829b1e66187c0618115006a11cc1e9815f83e6057a239c07f1e561404001939487a701ac857886f21d60eac47f8009055a1acc4b2429b87a63c7c14d84411e750a6e0688f19053611cc1d5803507a63c7c19f82ad1bfa04cc09886c708223c8404d8f3501963c5c100807f1e56030c41e8f2e88e70a6c0658f17040201fc79585c701a23c6406181150c3e433404d88828537187c793847300fe3cac08a80cb1e2e0a6c8bc888511fe21fc1e98f1f0402171c0688f19026201ac0618035219a3b9c0098f2109b20ce435981a5055a3cd41ec92750fb2200c54f4473853601fc795811501963c5c8bc888511fe0f4c78f82010b8e030c15a84731e46134c220801321990a6e1e98f1f01963c5c100807f1e56171c06183ab1f4e3c8c792844105720ac42398e691e3a010c03e88590536421447f86b31ee911ce15c85071cd10f4e30f83d2834b034478c80370136027479081a51e590f4e0658f17040201fc79585c70186097635d815a834b15ec38681bb0a99056e90895bf09b1034603f8f2b01963c5c03580c3013207e40688f1f0bc23c8c1e984410d66056c79985c70ae221bc47f8eca82b701fc79588af02b63cd412e8f27102a00bc2f08f230d9200a4063844108e603bc0658f1703f202640d2806b0186045401b802110ce222494d81ad026a18442d08cd884bb178479180d11e3e032c78b83af04b917860ad8f3501a23c7c0658f1703f2026403f8f2b0186045430f8f2f0aca3c9464290af1e660eac1d78f111e4d11ce0ad8f3501963c5c0fc809900fe3cac03580c30ac215ec2c0886f1e5a3ccc79788ff08e50f4e0ad8f3501963c5c0fc809900fe3cac03580c31e4611043a4886f11fe0f4c2bd85811e5a3ccc79784738932171c27f84d287a73c8c22080cb1e2e07e4061809900d61d24437893710ce42c40688f1f0bc23c941d78f2707561b240ad8f35034a416c01b8021005200bc0638dfd08e63ccc1e98f210da2034478f824900fe3cac0658f170b8e07e4061803710021914308861b1db23cb21e9c07f1e56032c78b8dfd018e069482d815b1e6a3c8c36485e10756034478f83af1e4e3c942398f330b8e00bc01480ef088207e4061809900d61d24437893710ce222408a803707a6200432286110c363cb4386854c87a72fbc38683d288e700bc01480ef006e008401a938d221a39bc239929b2906224420d474981963c5c0688f1f0bc20ebc79383ab1e461b240ad8f35034a01fc7958037004200a401780c70ac215c42b580ef1e663cb440a938d0e1a1b4694d8fe88bc301fc79588af1e460974793844102b63cd40658f1703f2026403f8f2b01860454014802f219a171c2e28f331e6246ac8c2938d0e3619a43c7425d8882178412e46c98882056c79a80d11e3e032c78b807f1e560d0c79383af115e09720adc61f00fe3cac2b980d11e3e032c78b81f9013201ac061886d2122056c791888d158e1c2c734415b81963c5c0688f1f1e4a01fc795857303f2030c04c806b10da424436082bb27323c72068c61f0bc2032c78b81f9013201fc79580c301a23cd479282b91cd21adc87d40d18132032c78b81f9018601ac0ad85e101a240c408a803506820ab41d581568bc301fc7694505902a336212ec07f1e56032c78b809903f2045406190cd0b8a3cc42e38f3300d647ec0afc66b1e35056e03f8f2b115e187c35980cb1e2e07e404c807f1e56030c79282b921f639a2062c4390e9d01fe0658f1700d603146fe815f00fe3c7c0ad8f1903f2030c04c861f10da24d443388890d9e3cd436886c90d66045401b8021005200bc01a80c71ce24a6ca41825d0b4a06b43a7874b099a1bec81f88010cce25ca0adc1310266097203fc8ed1cd2057c359815b01963c5c01b83af00fe3c9c060820103f23ccc78c857d08223c8444f90a3109e43bc27a84eb0ba2178203fc037005e00a401080cb1e2e056c1d78f270186057c35980c511da39a44ed83ab018e3c942828f2308ee4a6c79783b908c601ac7548f2108223c6409a80990b42262c03f886d048a13d449a8f1d0e9213aa282c15f14521b14365857f0186110406286b311da39a47548f2101963c5c0ad83af1e4e00dc0108029005e00d46fe841129063c6427580990a0928a622080c501963c5c0ad83af1e4e3a6479a49db866a))) (q (ReplayFast.packedGroup 6 0x1d44799819101923c7c18f844100a239a415581a51e4e034479580770ad2158c79a8f2d014a46aa155c0d11e5601fc063808902de177c25540d181a23cba0aed3e5280d03460c880c91e3e0c7c0288e69088214042b295e8819306441a280511cd205741a08f351e5e032473b8f2a819303240ae81911e5e0ce4790831b08820144734851905ae0a9478e922301a103260ae83411e6a064479787830ad20ce4790809b067e3c9c18d80df00ea11040288e6900fe031c27a82d71e3a093c73f8f2b01923ccc0ad86b309c60aac0b78f1703fe3b72064c0511cd201a403f82030c6e24e401e890901910b5e02182ef048e442c03e40d1849e06440288e6902ba0ce479083411e6a0c6c07680df00ea01fc79686fd01a247fc7948065007612742518f2b0e32141c35b82a51a6105760ae8f2e85370c4c792415d80ea06441a280511cd2031c013851901de057416b8f2b1cfe3cd421e85810af60ab47998f2d07560f4c76f85c7064a531400288ff10b20a5a0aec0511cd2064403f80c707723cac367857d0aee13a479a8f331e5a0a9c0b7829b02b90ee6359856100a239a428c81911cfe3cd42bd8f2d220a430c4868ec086273e3414dc2011e2d06460c88f22852f140476642598a1a2be424b8ecd0e62213c4748536832320440c88027018e1ae435d8f351e5607f619b831283230144734819100e601d403b8f170c3e3c7c795850703fa096451783af1e4e3c9415d8f1d048a010c03e884f11ea428c14d886b1e6a033c7888f5d1e6509660c880511cd201dc795850700ea3c7c30f83ab04b23c7415d8f2483fb0144734819100ee3cac28380751e3e01cc30f8a9303fa0eac3ee83db05763c7412cc29700860f3a0fecf25032207f403b80750dae01447348f2b0a0e01cc78b80e500fe031c78884771e66118c2b88f5d1da2080440088fb1266190a0fec0511cd201d478f80771e56187c793832b115e13620c8c48f1e6a009c0288e69018e064412c8f1f0dae07f443280ef1e42187c19a809b113e3c9c86890a3109e43bc0288e690a26146c7948f31284e3a6c9788f3284b306442478f35004e031c88d82591e563cbc1dc853b154d09662b0807f09ca3cbc2b7803d04aa0aa412c456f80a239a479785190efe0ee453d41918322204229dc0511cd2141c021856100fe031c903807d1e5a213c2bc88f51e66135c7ae8edf1da106462478f3500a239a4063832d03fa2194790861f113e428c42781911e5615cc26c419180a239a47a2819083fb0cb40288e690ac2187c26c8f2b0afa15dc7978f331e5a1dfc28c8e8b0e0607f410182491e32220c79344d98a0e20da247c02700a239a406383371e5e03bc1dc85190afe15ec7958f2d220a23fc42c819180a243bc734417f9e0a3c5a064c03b093a12947948f2d0a16561a028cec91e5e263c0288f1702fe3c92042c31f0aca13fc35d8ec1121a430c868919480a30c7c22081911e3607cc0288f2b0aca13fcb04405183223c6c0f9831f00da1e1422080c9010a3cc4290848f10da23144bb8f271e4a3a6415f8f3500a23c72247c5630ace3cb4b1c8f32810b03240c88f1b03e60c7c03687850882009c03885151e063ccc0428091091e15a479a91ab12d23c9caed8910891f0c7c0368f0e8193064478d81f3063e01b4220809d0192004479684a50aee123c79885151d82243468290d10b764594435448f813a3cb404c8f1901363c84064831f0882148481592230b761acc60884111e4d11ce2b284f722b110f61a28f350b023ccc121806f0772158412782571e3a3c841778ed714050b5e7918785088215fc2bb8f351e5a10f412782571e3a0b5c790443d8aee3cb42be8f330afe3cd415683d31fa6057628c815c87a7080410186cc82bb01a404e83230ac226020adcfa707a63cc428b857d00ea01a40638dfd1e46057427985df1c723c5c29d884f10a621ec21e848f1e3202840ad80ee887b0ee419f833906823c9c7908f3503fe026c54e415d893a3ca402284a51e5a0f4c798851702b90f4ea1385190ba23ca4ae280451e5a3e9c791815d8f0a2be20adc3d31e463c941588f1d10ae231442788ab087a3c9c0ae8f17078605ec0ad81f51e35057642788ab087a3c9c1588f1d10ae231443d80db1bfa07fc0ad83ab078a0eec0ae85bb0b8a3ad20adc0f101b2056c1568ff71e823c843c993fd1e3510f606c82b11e3a0efc1568ff704863c3479043d39dfa010c078807c866701fc06385bb0b8a3c5c1e6816e8537428c47a8ac700324a1212ec4412211069678b81ff1d0d057e34686ae82b701a47fb87731e423c7404d8327008642a2099c507250903460638075299a3c8442b88c5109e2404034802701de446c1a0833f1e463cd479384410f0215bc9078f9d087a1d32065c8030c85030e7e58f1e80ff01fc79588af1e5e187c06881331e3e01fc79580cb1e2e030c0ad8f1b03e609720adc07f1e5604cc78f8eb9005e00a40ad8f3505363ccc2298f23032239a435d940e82b73cbc03f8f2b02663c7c360861f01a2032c78b80c302b607cc78d81910bb1034630f807f1e56032c78b85c51e620a6c799815f02663c7c0d28f2700fe3cac35d81331e3e034478c80c31d52220a0d2c07f1e56032c78b85bb02663c7c1d783331e6a069435d80c30266262478f4333866604cc78f807f1e56030c360898900fe) (q (ReplayFast.packedGroup 6 0x22478b80c901e201447348069215200f40028045008642bc7948f1d075601fa003c01101123c5c06480f1018a11940038855018e22649f68f1a800f032407880511cd201ec0658003000d031e23c8f24818b0314791801101123c5c06480511cd23a5c00381f9040207cc78c8f331e361e4c065884f10b2428c48980c71e563a8479a910d0756422444140c78192022478b81f31e361e4c06387851371031e06480891e2e07cc78d879304023ccc0288e690a1a145c0638f28819703240448f1703e63c6c3c982011e6603c40288e69260e43bc7948eb90a2e3cac063d4271e61001e0628f2301123c5c06480f101b601447348069127221a48548bc5109e434400385bb21de21ac27a84cf0d6613c479540c580223a5c061c0891e2e03240888f1b03e63cbc07880db00a239a403489392152213c002804521de03448598f290a023cc42dd920b1e5500460448f17019203c40288e691e4e07fc0618f3b019203c40288e6901123c5c79381ff0186031c0448f171e4e07fc0288e6900d2032407880111272213c0628f29019600f40218f1d00ff093c06480d901aa034c0288e6900fe0ab4359803b1a1a127479689871e55032e0448f171e4e07fc0288e6900d203240788011215103160288e69008a032a008cf2701123c5c0018011018a3c74065884f21460c3473e8f1e81970324078805100f639a2062c34500a2098c16380c91e4e031c0658f1b0f26026c7908ff70d6601447348013001e022478b81ff019203c48768191109e215c47a8901118a2d1c79a8781018a4a0a065c0511cd2022478b81ff019203c4233911721d9031e0448f171e4e07fc06480f101aa0144734807f0756031c78f80cb013602740078f211e5a095c0bf8f292a16064478e41c58cd63cca0c8c157212e43b20bfc0cb001e000c1d580891e2e07fc06480f100a239a4797850d25fe01f2065c0891e2e07fc06480f100a239a40348939109e3cbc0658e211e51032e0448f1703fe014473480c901e20354069807f1bfa3c941dd83c501963c7402185192109032e1278ee0818f022478b8f2703fe032407880511f9639a2044c1c502fe428c06480cb1e5e022407880511cd237f406383ab0fbe064478f836721123c841c58249065a3cd482787af1dde176c795424983223c7c0bf90a3018e0eac8448f210192032c04487df038a044478d80f100a239a403491d505263c7400882bb1272284c0f88e90838b3cbc04485650ace3c1479541919d6e031e0658811018e05fc49680c90196044478d8f2f011216ec07880d900a239a40c88f2b0baa177c79881a31e6607dca1e880107fa0aec23180831e3a3c9c21d843923a906460bf88f51e5e02242dd80511cd214042b2893a82ff213c0648f2f011203c40288e6901a23cc42ea8f2b0a0243ba068c51721dd032e06480510195022603f80c702de3b8c0688f2b0d7605fc791831f00a239a40688f2b00fe031c0b78089019203c4739883682ff01fc063816f02fe1864793417f81a23cac03f80c702de02241d5817f1e3e1aec06480f100a239a419581111e3607d4797850112bd05fe03f80c71d6e05ba068cc091e5e3cc403f80c702de02241d580c901e2036c0288e691bfa145c0688f2302223c6c0d182b507820f1c1de8f1f1e4e565c19581f50d66257a068c05101920d14065cee5022503260c8844101a23cac15580cb019215f414d8f328193034479580511cd2032c0648f1703fe3c9c15580c703f23c6405080770402071479940c982fe3cbc15580d11e5601dc0c880c91e3e0c7c0288e6900fe031c0b783ab0492213c851908905260a6479080070d66028cae2916d01de3cb4794833d04b23cd2124c17f1e5e034479580511cd206442208e2121de3ca427a819b893a13aa0bfc17f1e4e032c15580d11e5601dc0288e69018e066c78b81f904023c6479980a10389066e79782ab01a23cac0c8844100a239a42ea8f310a2e097473d417f8196034479581ff040605fa065cf2f0556034479580770322032478f831f00a239a422080c704923c8405180cb1e5201142868e21210a12144278857013a004435990a3125a231479692232b8a0a4c2bb92a301de3c9c19e83af1e6a3c9478b928302f610e40cd40cb84923c840518f2f0556034479580770322032478f831f00a239a42208069018e12740658869013a3cb42bb92a301de3c9c19e8f3505ae1acc273848509ea40aa16bc0c91e3e1ae41fa40cb84923c840518f2f01a23cac03b8191018e0c4c06584ed254603bc2758f27067a139a065c31321a2034479585771e5a027406584ef0d660b5a065c0511cd201a40c884410556032478f831f01a23cac2bb8f2d013a219c444857d1e664bcc45f8f2f0afe3cd43c1835708ca03b41248f21018e16ec0658f27064a200423183ab08220a4c78c8015099a06b2192c5bb0322032478f831f0882014473480690556034479585771e5a027443789371e5e15f4a1e8f32819706440648f1f063e11040288e6900d20aac0688f2b0aee3cb404e886f126e15f4799857f01963cd2124cf2f05560344795819101923c7c18f80511cd21104034809b04923aa497d88690d6622cc4298e211e521274189922327223cb479a86fd05b50c4e0288e69032213d412e42d7855606440648f1f063e0144734844100d21c2c4c542ab9e5e) (ReplayFast.packedGroup 6 0x37f621196209b5b10aca884d8f8136589a69ac0fd21dd2ff63d48bfc9a0b1ca4915402d8d3e00b267dc56b27b529ee3ce8a7a8cbb1cb432e4c998aca4172247c823091d11a6b298468990b181467d4c65807e580a62fc60d2c8131763ed954898b715eca404c538b824e6a625c71b28d92e7e1f39532806720045cf401f8066007a4fcc7e313f11c6641287188bb3074c2ec4c418e3a46ea4dbc7d7136d30be38d960e9827025c79b4147885e051a608c4251f25302605295a281ef03dc85c4bfd8b46363a5f7d55f2bc9007e00f900293f31ee44fc4bc5883e549a4d0c8232af1198633089a096a71caca704b478e4653725a1d40319cd2ca6815855a964338d41654afd80c241b22f2c0f50bc92be60fc95f688fb05fc33c447588ea11f43ff4ac78c4640a2553c33d0e1a487a54fc7a528192a4e391875d09c2537253dc7a30f5616c2517c729097e155a514c1db0ab5284e46b83b294230ff4922448987ca1222506c7b32671280e297916d0a59276e09b927893731f64a51838b08b252524c7c5810eed0eb634f83ac8cbb12fca29430d8cba316c4c58c5d2a760c34375935f1895262e307898988061fc24c3c7b3279925cea3c882f045a08f491a88170f3651e4392882f27d60dbc2ab855b00be04249c4465d8cba51e41198b210c6630ba32ec82f0e4a1e244c38c5d0c6a1cbc4b985f11312192c32e8c409313132c62f49738e4a20bc5068a1112e5261e4178c2f0f6218ccae18b2092ef042c34e4973926619e24b4c72b08520d94a634965915e3fdc20a495f92be373c39e8dd492bf1ccc39b8dcc9277374c6ed87311bb11c5e38b8711067a1de249bc83324c924ceb21878e925b018c26349018516411a476c2e904c122fe21281b524c122ce3e9966a915f0cfc1564891841e118a3f6c3a10f4e1fb2446d0690765220e38f9386907b052cb2c483788921226244951c8ed708ec3b5415f8e3a057a3c8c04b0966572c05447598cf61e4499887128ea306943d4925a81ab035436a474fa29e4632154c2a90ff21d643a788150ea219647578cd885531d643a782a92ba61b1a408c6ed0dd6350a3b5c37109211d663a882a900ee01cc2158815042e16040da86670eb23f0ca03876a8553205410b8751036a160433382a9221a1f7c039838b00ea0fac1ed476b902a16048c2857319311d6630296508553085c40a8751036a160433384250552461464c882f0cb248da154c74f2ba6085c40a8751036a44342c08667084a07b420881b10eb21a4c3a987170abe018c68682a907d61daa401c56525711e4e0f9821c8ed71f7c1c58815068616048cd918e8eb3085c40a8751036a10942c086672bf619649364751884a07a23a7c815042e0d0c2c091ab25460284afa91b08e9b1eac1c7838d26b24f3a3a4c8292909064634681a50e52057c9a4825100ba0c140c847198faa1954387c76d102d1c2e25f96188913209c245848908a62062381c07718251b4625384ea8d9b00d401c8a77098d1b2603191968d8f20cc9b846c18e6656a2322c7d51035190eae4909322e118de2b692b28c3f07a402d81e683d7018402e81ea825304a4a55456f87d615ba30cc3831e9a4c9a2f0c125037917660928205037916c625384ee8ae720bc91b456f854e3e4229dc7d710462062278c33706624a7a26cc7170aa20c5a03fc07f275a136437786e91b7513669d684d91b89139e38f93e089b31a7c9d685b0899f1a6c0d244cd8e420b8c211831689571c94936448f8eaa2062242d2bd22f618749ac956088f3539483394a488831d4ca1d443d8eb2468a1d2c38307c605341d2443b8862079a1e9c4e3054e1b5a1e7c6ab0ffa474a1e3c42306210f162fc8d5885571cb415543c1885a09ecb0a43bd8c662d0a1ddd3ff08290ee667f83a78c662d4a1abc0a50af24b9219cc7f50ffa1222199c41f09150c9694f854c862720cc215924e861b314c3728c5a85ef0bdc16bd14b072d0aae3da92ba85371cac357429990ea0502149c101210d09761da85c320d509668378439130a2f2c473872f29d611aa12bc433179509260a18ae0838b1c841718716834b15148df4191817e036482582ea82ff1fd42ab415b8e5a2bf206ac7ab0f460f5a068c72b04fe4f9a065c567040624e2064c34325d1031e09294fe818b10ac24640c38e522762044c103239d01fe87392d71a6a34fa028c05f1a1900f63b887790af61c5a008c53f1d2900160028f1f1f4e014400880c2800b3c940028f2f00a239a4067803d1e3a010c28c93a6807b001418f82bb1e45004600280c902223c8c1908f27063a3c841918f35063e3c7c06780891e2e014473480111e5600f44278f090666171c0e28f30807b03240888f2300223cac002831f1e3e3b5477e4011800a0c84793831d1e420c8c79a831f1e3e1dac80240058112032407880511cd2001401e807f0f26159c2b480111e663cd478f81a51e4a4d2c793407f80a201fc061c113019101fe01e8005019a022478b80c901e201447348e9b1e5e3cd42b380111e663c7c7928f111d0900f600283ab007a3c7c06680891e2e03240788051213239a201ecf2f002322bc79580511cd2159c2b48f331e6a1b3c0ad4007870a0e9a002c0050196213c45580891e2e07e478c8011000e3c7c74b80c31e4610447908efd048e3c32002c011000e3c7c74b80c31e46)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d2639387489e5f13146204f2388463c8a796c01d24b606ec92685450e3610443a7871523563cae057855a9e3b0b8c90b81c49b3b31eca218bc2902710944098bcc9acb1eb45e64ac39aca042c1bc4a9f953e104492d4a9f8e3e15140d287150d264612547d24d0f522982533c233276929862a281a5082218a2520d02b292d288600e8edf2a5e00ea384c64b0f521e8c312870909e51c1ea1794710e0e50b24f9cb1504d62d524dfc459211926a600e914e92bb192c96345e3828a08922d6c765287513ce3259290844b00746ce4189803a09ccaf186991dc501de0588ecc80eb54743cd87a5083e18942d6915480e70ff424340718e421ffa033c7290abd00ae2f187dd09e500a64178788803b01dc00e83ff13e6007603b83fd00ea01c4164801d05061ecc0148833276e4032014c07707fa01d403882c9003a0a0c9f78a40803b00a4530807706ca0ff403a807105920074015828900ee0ff40c4895c805301dc033802907e626a2014c02914c201dc03a8071003a00ac1b283fd05120b22014c067044a01dc0398071005200741fe93c91e3a08c40a8422580ee01d403883f3137d019e0338a210449297e1f98427106608fc245422580ce01dc1f9902f14c20a0c11286f1151d089603b837314ce1bbc03b837305062b0a033c5f100ee183452f8833148208fc9f78677062618d4112843300cd089652f8077047e4912033c0670449288603b83f3144124de394893694ff1c7c49b4a6f84724ed2535c26314b5298603b83fd2aa9297e1fe8076948301dc0398071047e0662497c833085623e2112c98d14dd087e392892e81830894060821e944318344d4418980ee01cc0388231031127ce30789a980ee01cc038823f034122c613194108fd710949f840e5823e03921ddc56509a5039e01f93a681cb18440d440e3813a02647b1407781ce0fac0738067135201dc2018a6a80ef039c4d489f314fe019c4d48a2101ca01c4015807701c609fc1b488b081c729fc4d480671442038c03b815d905e2a5a071c0e71352019c5108a7f00ee290407280e3005200ac1a282bb282228d417587ab0f460574470846b1ad610cc53788230776192c40d415d9352019c5108a7f00ee28d433d837d0f7e232c4b890650b5e513203bc06714be290403b807500e61b8453093b10dae29bc3978eb70be205743f54a7f80ce26a45338a7f151f1bac52f4a7f9352019c5338a21148201dc03a86e514c21a2c9d594070dae1f543f5872f1d6e29ba4f9c3f713e529c61be892a94b710c405e872d06312956060807c949f2094ac949bf85060b224d4c60d2795039e073860d2796039a0c4c14b033103f607d80fd21bd039e52780e7289a26a44df40e7949e26fc09b80e72962019c072807500e601c4014801d005627cca268151034217c43178a5b0c0a29543de907906f60df421281b51442062420d8a9f017a496c17549a9829626a2527d44d046626a631989a8937f01cc038819892bb2a3c31989be8fd71fac2fc85f714e11fae52a85f5149d039e9df895d01ca038c9d484631482019c07393a900ee01d45108a6f14be10e453f8f2a81cf4ea403b807501ce019c5108a6f14ce10e441487eb0f9e3cae7ec8a6081cf4ea43be80e700ce1b7c53040e781ce039403b80750f9e47ca794c4e70f52493273ec5f1046649a2520ce7d0c1a290273ec0711cf93c9e3d68edf1e4b0ba420d4f238e420b8c92b84190f421eac1c582170ffe20349124f2188261eba41bc41f089254dc41b4f1f87fa1daa78ec07100e6067a78dd02b24a13c6625f92a69e2f1ecca8a948293c318144f04f118ff21fcc3c44f0fa28621126e0cdc11b8652d46ea4f0d8142515a785c7f30ce127de50584c686a74b34684401393ee004c1a94f09812e027479e4f0588461052781c7df0bd64f943d68eee992b1ef464a4f018ac6161486c80aa9dfb1c9c8a44eef9eb2420a26ec4dd02e93bae0df94349dcb20949674ee38f5e3b7e2d28ede887708cc21d4edf8b4600ea76ec72d0abd3b6e33c820b0ce139fe73f87169db34f5c55e86ae9daf07142bd92249dab08f40894ed38c6635ca768c6331ae91a6e390869b05c21c4a767cff70e253b3621182e321fd0eee1dd841c826b169409a4ecba0462652764c0a328513b0e04c90e89d7f170c57c4eb98892107c20a4eb79ff64004a524e859d0a408a75ac59d0bd115262a48ea8930315a44c04bf39ba6376c36f8dc897cf2fac5f986df17cd3aa6324862898fb12e463e4ea7a0662be2752c09b063a21a249dc95f12753a864178e9d8f1e156c0858e969d370b8ca3a4e998f4e1eac36a4e978ab63a0c2ab429b84fe0a6a446c88d08d93a3e1b48e8e9d2318c46214e8f8fee2a5a734c7d7093a39a42764e8d8eca47f26acc7f70ce219e431a8d589ceb39d45934e7786d22a5a6acc219039120ee3fb883a96fb356473b8b7c9ab318cc6ac4e8b8c5e2dea744c05502a13a1e65e86ef19bd3a1664993e49cff1da48fe43bd8c5e0ef2666c631199939f603b852d148109f6138827d007539de3178b6a9ab318c46ac4b1b8c62355a58bcb1b0c5e2c5a73ac6331869268ea5d89a29ce7191ca53432b8e5e0d143c5432786560c9c7d14e719ac618cc5c34e6fa9722e0a734c663256d38e60968f6e992b1efc3dc8c948bcb07c42f24e3583e253c2578c10315e1) (q (ReplayFast.packedGroup 6 0xf8c9658bfd2cbd33663788cd90eee32fa66cc6f10fc60fac3bb88111a1e17d4a65909e8eef0fac11982a70fba009ca32860d0126068c0d082c90292050c0b28bd5200600ec8948f950daa09441a184e1236203bc33981b519b104d60d981348edf10cc3f543e78ede1db407743e3854e1f742158027091208c41f38093120a0b241b283e30f521e7434b9161286605240f643e387ce024c482835f054e0f8c3bb50a1a5be11aa84fd06f130a239c5e589b98f0211aa4cec44307ca26720c4c7d908b206244dc50838b46492a3bbc7dd0daa1ddc7ca4f339f2a129c6cc477789c21dda216c2a72ad90f8e01387dd054e241436a835f06e21d9c1f1844d01dd0f8e01382cb07aa0dc40b280ee874b0a041d243a197aa3bba13bc42d07064ddc1f18277074128ce211937c9413296c0ad93df00ca28ca4d1cf332106198450489a30dd6427c5df94430be21bac2d5863307f62d6a84fc66106ca420c3758d070dd618cc5ad83fd125d4266317825f1a4128265048a7f0dd616ac1d68f3a825304a487050018b3e4002849cc150c5e3062841d04f0cc2204484185b920dd420e4be88cb18e6340484190932426306a84bc3fd20b528261c283f1141142564198882a12718bc5378d1aa1070e1468086332b1e2d52330c661209e51447a2c6330b553cc63198d069537098c67f46619e8a420c4088f33067a2a6c2d586eb1e62198483785f504be3452330c97b1ffe25f44aa88cb036a007c212941b0c6a48f4a16942f0f5a0b3c29895ef08de485410486610c3e04dc00e906506193d167a2908315372a6c2d55091997a18bc65c508390223ccc65f90831a014226397826308f1420e21c8d2b0c5e346c12f8d0f0bea3adc4c687330c6a58cc6944f45836a3d1283ad02716b941b63a99272935f109c4d74073847e01ca75ac6471d6941a6595863318d9419e21891e0a0c318d4a3c505f86ca417641982390189416e41993409e8b10bc7a2504f9e9a34027a2c14b0466079a1d3c3a71e893cce7998c7290230cf469788111a8141066858d0719722ed41a68d6aa07331b43178c70a04f18cc6844a1194222d3a811c7670ed203ba808c767271e15dc8fe46dd8dba47f21bbc3770f19277e32b89de9fd73fac40c4fd58faa20da79ad63f01dd06260c492dc9e4f0d641b380ee86b706bc1ad46638cc603ba387c7d70cc61c3a113d4e520ca098c09b82269613117c772422795c22c2452d419f8346067c113816e99ff10c479a45ef842617ba330c20f2a7d0cf6330833c95ff2854528c3711fa928465ae85f516a125ce58a8b2b28862bfa330c23f142101d63258074891f1c94a5389330cf10cf619e86611a0229447ac848f169e33fc451c64b114625ca00ec01d1e4d3b2600e8ec89e1b00747864f03803a3c0a228c01d08a13b8e00e8ee29dbf007476f4837803a20da777c01d1ddd3c5e00e8f1695fb007457e427d803a09f24b9c01d12e524ce00e8932a01f0074898474f803a1d3a3a6c01d0e990d5e00e83568d9b00743664129803a04a2802c01d2471400e00e909ea0030074af34ba5803a2e9230cc01d0c3110f600e843c80a300740284ee1803a3b827f4c01d2a15032600e80c89fcf0074b31413f803a04fa614c01d18513f9600e96608c3b007430e4fd9803a520a2fec01d0bf93f5600e91329fa70074aa74fcb803a49ba1adc01d06b53f1600e95529f87007491a4453803a114a242c01d0909304600e8c10828f00740a34d0d803a34326bfc01d1afd185600e8614870f00741c34bd5803a2f52604c01d18113efe00e95e29f73007494d4fa7803a54e253bc01d14ed3e7600e936690cb00744324f9b803a4b9a7cbc01d25453e4e00e92ea86bb00741ae4f5d803a48327adc01d24653cf600e91aa86c700741b14c4b803a409a13bc01d04ed03be00e80ee8077007401d4661803a3d74330833d26520e9c3258f5a8cc3198419e84252612123e00e8f93084a12ac79e87a10f361e741d6845d26d22b7c2478c4b01de10448284f93803a192c2e5923a9ebb0cf47acc4210f6a12aa330cf4d067a18bc7ae8d1a867b0cf46838d0120921982410c64b29a919863758d08867b198465f833d10423d624f9c72d22a9208641087b1102d19863308f3b0cc20cf441087b11f2649c431983a713962c5432589f3069a52cca6a843322fe2caa7c9d59b0679198619e87b11042205c33047078c961c1a330c8210f6218bc68d864b22d258cc330927125a61eb40a74f8d870a0fdc5044f6f9352489219ec33d1ede3e323dec7bd0bea48627c6c63328a13dd6325924c9edf0cf44128425102e1e7c3fc87a10f3625bc22e952513a617c47b7802d2c0e02f48b4869c93a700744e94f6f803a209411996070caa03bc83e80b303da156c2a1892c902f49c444183ac867b3d3441284250c5e346c32586610b9606d48b496332856205c3d69011067a053a7b1d4fd18dd3d7600e88230e4a41d432593211eb7228c4b946dda0561b72451c7550c9613cc38488a30f4a312c20895949eb318cc59e4f558e5a40e27a9c34526b512263ec84889e9b18cc5aa4f45969e33fe3188cfe9e8302fc01290289e7b1c9441180bd02b60da4a6d930121953cee3198b5a874f18bc1d34a9b8dd62a6a244c01d089e122279bc05f22313cd639680bd062d3cce63b86eb18f13cc666286eb198d) (ReplayFast.packedGroup 6 0x432c7504f358f661a345d54efd86c61232742c0270076187425e93ce95bf18d49e8475b804e1ac425e8a7681171a3c7424057804e022c41780570fb22b7c737875a9de7351c3178d789cfb0f8c6154e6f8fb2118432b881a954b212c3928e6f1d4127f63178cde91b32a946674057811627f402b8e7d105e1834831924711b245b273ec08b13fa180412b4cf98c662c7a4feccf91dfa1ba4697805713fa39f40458ef31e6717c412b4efd80ae27f467c8e7d011636fc6938d5b0bf23bce8378bff92f63ffc402c7b9105e212ca1b872f068a20145ff90de9cfb33a43748cbe99f3015c37086ef1a6e340c3dc8e7d1a2233e4779927b18393bce2fa86ef0dc2120c74cc62f026e299c68e4e7d811639e63028256913b20bc4258725113a3a82737c72f26e533261b493608b9317243f54b09a58630f2539c36905c64d6a225c82f089527f60458977883e110ca5449059aa218c45b047d18dd236fa3afc6311a390ce641883390f1518265fe86248b2b1d7427486d28adf1c947a08ea089cb1c6c3a9878889bf0b7c188445788aa115c07743d787ae0f6c22a91cc89a31c94750448f893a5402057c55b0c4a02bc76f444b8e4a25dca1b40578ade015a12bc027105e123a0b2ccb90dde333a07ec82f286d035690e8c0e80af015c22584df1cde03542fa8d8081ab022c22580d507d60a9c3ee8e990dae03f41ed857d105e19c40be947881ab022c30480570896137c66c825713f9015e225808b00ae03543e8808b00ae112c06a8cc90c122c241ca82a707d613447438bfd02ca1b5c07e902b0afa18920b2c75d13fa0fac3ee82a71432009c5fe8a730c9a165479e40d5872a03540458609089639f43f285f1054e1f7401383eb070227f42198e791de62664473846d08d608641a28905058a021c04693d7200606746cc8f950daa0594272875f01dd3bce41788090c6a19c273ccfa117b103f615387dd1d321b5436b879d0da10356225808b054e1f7401383eb13fa10cc07e80d50326060404683db1d323cf4a3c444b8896022a5cfc3691df9212e39280288eb7403ca1b444ba0ee009c1f5860d13fa024c831890509c20dd47c991cd0341015e1f28373120a3ef402b82a70fba009c1c089fd173e0234801844b2aba03ba304c2a7004e1d6c304884b08c2117c36b857d2b8e03ba737cc170dde30da6c0cc150dde30aa66ccc250dde314212bc72f04ad332666d86ef19752f6668586ef1ac52c2666486ef19dd27f61f582a70fba009c8948e7907aa3a642bf81650ebe03bc2cad00f011a241226fc3eb054e1f741c0802709bd03f61f58e57054e1f741c080270866035404390031b323e541c584a681ab0a9c48282c9068a098c850408b8fc6022c06a89fd00fe1b843758d670dc21bac07e859493fb15bc06a49f98c662c8a4cecb8b0b5718cc6b340d581161bac06a86e10b56359a3bbc6311b4d16ae06a808b0dd61b846c587770b5617d437586e10c66120c5c5862f132f04dc11993b51b4d16ae5ec927b0b2b18cc5c544df8f6a0e0c1d290031e6503564ce80d489a316543ee84d10c721eac26f40d581161bac37785ab037e035479845ab933a16aa3cbc2192992201a3bbc7b717c1120e3f386db20f225f435187970905172691393b48b5716ac04586eb01aa39ba2d5c3eb054e172404586ef0dd6009c2d5862f19b234822e4c0270eee2c244e9452ba6261604a0c44e38c6630c226fc7b90fba3e5436a84c90e5e17244cb93e2885b18041f580932b1a08f4116842d05463e42216c601004e03bc26f906287a708f406440fd8c0227f2045c08b01fa34aa1e6c16d278903f604580fd1abe18bc12f8d9e81171b9404589f90799022e04583cd0de23d121e6c3cd0dca03f45bf825f213d0f3607e86f101162d542d5862f04be346a045c0fd0c02022c271860123961944a4c85e7079a3e52045c4e30fbe009c1539465085a0f4cabb869321a6526401d898f01160cdc2958065058d113604983eb004e0e041648ee10076129c29540fd889a03f4695cb830c66357a226c6e5089a03f45bf86e513f318cc6ad47bd8c1a20944ef8f348667110c199444d933a11322d3cb6d0c66351a226c0fd089a1bc482744d18c7216541eb83db0866054caf644918c6618bc5ba444d81fa03521f1c63316390356a3282a70fba009c1f5860d0126241416483811f7e09f49eb81a320320cd419b80d487030e3c84040fd8fc60f8c03f80fd07020dfcacf438187c61b9407e87e300fe0dfc6cd86e51a550dfe306895c81fb0f8c3f1807f13f211346c28dbb1b8e03f4215883304720f9424584331abe423c31a907b0f7a264a07ecceb1b8e2b0456284f524f608cc1f5860d012631340d181a11abe04dc0a985f520de1b6c83c8ef312f60e041bf80fd00864a6482b84d127a5113601386e51b0236fc2d3842b106608e41f2848b0922112c226837101de356c84786490c5e366a2d3c6e50b4e427e6cd8d2b8c5e356a2d3c6e519d2356c2fa876f213d0f8e2d383e32b3e208641288208b4f26741f182a71b0a1f741f587771a5617dc9fd897b0b4e42946cf45a79b8e0e2c2d350a5854e009c66ccbfd2cbe10943f594bf036a115482891cc87c71bc401383e316120cf44e9c60d13a50f8e1f186f11a0218341fd877687c733641f28313089a24bc19a802706e203bc93d82a70de2))) (q (ReplayFast.packedGroup 6 0x333c06a906f12fa232c9fa8b450b1f29ac896445f80ae31cc3788e79194905a621183fd06ca416a094c08b00ae1f8c37789a30e4e0da4a2e812902d23adc226c72f074b20bc3c541698dde015c837897d11961ee40b280d519864fd41be867f167a25c42c785931d0e2f346048bee82532824834408b8116009c1fb87b5070a40bc68f82730502051480181288117022c5ec8cd902d21f942fc8d2f1a7a57cc5e1416999b205a469786f11cf2371a0b4c0570dde3672045c0570fc605b40b486b300ae1f8c22f83a5011617244d143a58866015c1d28d81131a18cc317863516122c721d2c44d0749022e378845f011631346c0958b07c5022e378845f08661ee42dd80570fc617246e08ca51abe0df40454651990217363198b3088bf015c3f186ef08be268a2e4c0271062107c78f86150eba3f5a2cfc633162905a602b87e302d205b62f8816d04ae268a230c37d04d6539c23c95ab2a122324397863502a6234c4808eca82db17c437786f10bf2095c6af41698d66015c3f1816d134605a422f8c1b089a31ca22fc02d074e1814739416d8b761acc02b86ef0de241bc4be897b130a232c7ff88e702da0e942268d81061a28145008c0f295e5294a0d8d6b03ee18bc39f8741020256f2226d06f12f6234c7ff897d119616ec1be912d07321134a52941b191a411c1008ce711024e62226d06f12fa232c66793f5168a097c4fe43a5990218cc598825f070318bc64b416d87fa05a46268ca51abe4fd41898b8282d356841b9883a811741e49878bcb131a0804317873f1685021e34782c880af022c3ec80570f66009c043868d0e3a5044620917b02d20e3c3d7812f074905a63d9816882d710c44c341619d1e2d4a043c0570116021c14283eb0fb21ecc013816b0d4e12f45ea8af50f5e0584a8d416b8e520fac3ec80270d521eac30e81612a31021e02b808b02da20940b587d915c6021c15184591fd50b4619b82ca859312f4953408787d6009c1c082c9010e18720b6c72316061d84168882307d61f640138a3518061eac07784611d5505ae04580570fb20a9c0b5844d26be05b2226c0570d164a9a1e7c7bd0caa4b1a0b6c68b27561274a83416b82d6015c25f816c877f0b341df82c682d7015c0b5808b0fb21ecc013816d104a472c3288e6928fe0f3c13a8af51dc2167c1e59276879f51fc394875a82db05b4394805682db015c35886a90f561a3c0138af501161f640b683a588b20f7a168c45f0ec64dfa0b5c0570f661a2c5d582a718ba1ca45494135826a1b94a9e413598421ba462a408b85a2113409a86f10dca015c1688c41011612fc5d2413580ae0b446209411050605ac045844d18aa1ba425f813485a3015c0458da50b9a1b9437888bf174904d60138c2107c20a0c1d282d1079e051430e408b826a172437886e50116015c6908c4117c212fc6814be18d1a2f846204d21826a17243728da50de2340c02b84bf0dca1bc448e8d02826b172409a844d00ae3104a0882850e3a45ec25f86f10dca009c31786331a3a2d5c2a28edf17992f863ee82a7275612749af8d98826b17246d28057026a22fe25f891c826b1b943788057004e18bc3198d1d16ae1ca445f917b098a12f45ea8135007522fe02b80272c324a9c14287ab0c5e18cc30e8d1d16ae04d60b081430269172602b85cd188205ac22685c91ace1ba425f8d068b93015c2e6871d011605ac01385c90be217d42fc8d15090a0fac0498161034208cc3198b6e8b93173404588bf0dd2015c62084bf00ae5044131816b17c20ccc66286330fce1b6c5ad8985026e18bc47385c91a4122fe2e6844d00ae5044131808b02d62f846c583330c664fec36d8b8b130a04dc473816b19e218bc2e48da686670fac419823f0665113602b8c4128220a1438e917b0d1a022c3d980270fba0a9c80893ab241612745ea844d1b3117360b58da50116015c2e68d670dd23d0468345cd82d61dc45f088bf1b2e37442fa859107d61ba46a080930c1a4fec3198fe312f62e6435b9057046617340a981a0917f05ac02b88bf0dd23cbc2fa8f411a293cbe45f80571e5e3d0651784bf2b8a024c2944f2f8dd205ac69c816b290e18bc3198d2116b61dbc5e548bf80ae1ca48bd816b0c5e18cc6d38b8b046622fc13f8ae102861d6a45fc38b117d3c0e419900c9d0b3b7c3124da582d6015c01387dd054e543c9d5915b220615fc07783370fba0a9c9d5868b004e0fac1c082c515ea12749534ba5974a30726bfc2832c292e961f085a1850640ba1d0c72b206d05a61c58ee0811710b402b8ba504ea0a140b4816b0b421ecc013860501163c0c953849d07412e9621680570e5205a402b86ab02d61684302808a95eb0a1413a803a9527009c3a6d3e722f60a1401d45a18fbe0a9c9d584e92a1e009c1f58af5174a3cbcafd43db897e28bc620903f0a4905ae02b872307b645240148027090a00dc3a6882f16e605ac2d08f79097e5664ab445a1905e1c8c30085a11e6a05b46d2864f21c905ae1ba8723090a1f74ab58a93054e0aec0b580ee8903120433b45958c9a19da1edc057105e39dc02b90f90b2a35fa0b5c16b07b535fe391917b105e009c42594371d42415444e83750af63a14a08843d057605ac22b8fee8b2b1f74a02868b054e12f4a83956b0e4620bc3c790bf09ca501403287df0d1616543d980271afe) (q (ReplayFast.packedGroup 6 0x358ca218bd284b32ec41358cce82cb1c940138c7f1d42452429e900f0c9a0dba0a3c7252b9a2d2402b86331e66051c5888b2704b22c4a0a3c08b00ae051c896837d0f7e18cc35992490fce16bc4be897b130a25c4049836b1ffe234c47386a102c9051e3198b31166a2cec57d87b92be504d62f8852e8117022c16281350fc601fc1418147058a151c045859e8a8f022c16281350fc601fc1418547028f009c3949619098a051a2a3c6f1058a1ba40458b8b0de21ba42d542c5826a022c1628ce10a8d0b1602b8e6b04f60da47fb83f70589151e0458027105e227442594370ec2403c32b822d28f104d604580570fc604d430485471346172496487b30e5609fc31986610862296c1a283650c7e1b9469c8cc522aa3504a4394e28c7f022c02b87e313461cac3198661086217243df87b31a6634c4660825522aa34da304c13505da022c02b86ef0de21ba41fa85471b7632ac6b38dcb15a61ecc39585f90c662e2c2188f0322aa33c406a8dd08a8f2e7c09ac609026a1f942f88547011618fc2e492c90bea08cc1fd86a70dca426468a46a79a6634c45de8d1119824c0c1a682551a6d18fe79981348c13151c04586a70b3f182496441358a8e022c31f94df026a307460a86e118361c8c7a3859e8c7f151c045875b0b924b2431f87630dca1d0469c47638b923a647b0475b8a8e022c02b86a7084a00b44178a0d1a0234a46398d270e831a0c0948f608d4f151c0458027074e228c44e454781161bc437485470be217e412b8d668a8f1ba4377808b0a8e3124a6f8135185a1c8c7a38cf88a8f1ba4378808b00ae151c6558d670f7e0df4353862f132e41e2353c6f10dd226722a3c6e90dde022c02b882f0a8e10945068d5b19421efc1be90790c5e04dc5338d9a8a8f151c374808b004e2d8c318889d1146354a2a3c6e90dde022c02b854706fa1efc83c912d0fce04f4131897d16fe2e2451a89550cf62a92330cb570dca2d6a31fc08b0c132a043728f3a8b93015c63a86e518ed16e64178027109650dc3b090050b1f195c80745478c662cca299c75d25b5117e3db8bda859314cc77f416d980a4f54778416588be2e1a0a2c7b9100d022e04580d1011610040a281650592341c5da805718da022c60a816d04c6539446788cb117623842a38cb920820d347b882ff039e2d3c21282928a8f022c1f1c7b305a71ca436342c9811610040b281450de235b45e78057190e2a2c543808b18620b4c66a816d04c609d414294e5225a0b2446585f10bee23846a584a91aea2c2cad5847926aa0d2c1a381f70e7e45da169c14502ca1bc46188057190e022c1698a0b04c616e489642d3828a05943788c3100ae321c0458b671416098c13a828505931a2c89685f10bee18c46a58d550fb647a475a92a702c63432149c7b30e5245520b2c16501160a0c0b64255887235ac9dc84da82cb022c0b282d30fc6015c149868b004e18cc1d38a11254e0b24262859d04a90a4e2cf863305262caa0b2c1450116015c378816505a6022a149c29322590b4e34580270e520b249f38af5084a06c41c9904482cb27e42fc81650527098c50542558fb63c5a0b6ca0b011505968968633166d051604580d10289053646488d3208d0516799808b2ad60a0c045956b029a4afc13190f90e46015c0b2882f0f121cbc0a24165986a44b4645414d81160b4c799882f01164afc87c956b04c61c8c02b87890e5e05343198b3b225a2c9a0a6c723028b132c31a836f1d41022e045833d0dde1bc40a28d5f0c662e0c3178d9f104a192cb034145ab9e022e04580570fc605944d18dc10dde1bc40b68dc7194a2b14560814505da05a467580d588723adc06a898c828b015c3f1816513461bbc3788dc7194a357c045816d028a33ac21c898d0c6618bc31a8b831b3e50b491e8fd117f9051602b87e302ca268c37786f11abe022c0b68c9500ae1f8c4d186f10dde32940a28c4d249218cc09b862f170629bc6cf414587fa009c213883314be416c78f8d1f205e0e14aeb84470c2a05140a68273252a0abc2f0864904aa151c30441659e6605920b6c6ef0bee17e46a34165973e3d640b68b4901161acc02b8c9507c61f9c4be88cb02ca2f6466c93f524922e1c09b862f04664ed46d141658fce25ec7ff8293046605946079061283505963f3897b1ffe492409b93b51de6163c0b295bb1aa1163e31788051d0d0a4e14987e7130a239c4bd88d31ffe25f4465912d2492117c9fa8165039a52ba22fc37d16da2c1c4d88b4504ca3adca57941b1ad6411c2ba81010c7e4e8a1f1cc8f195231a45ff93fa85270f8c6c0416d9eb200b4377805720d225cc4e5863328863052045c08b067a1bc4377816d1abe18cc3178b832abe367a0b6d5cf011503563a0816c8117022c7c680d482db3fec4c288e71d6e15d4a578d6b03ee0a4a06ac08b0fc603545ec8cd902da17e45cf881082db015c0b68ca91a5e1bc46e383690c66163c5c3416d80ae1bbc69e8c7b0cfe1efc24181298b5e269a06ac0570fc605b404582ed0b76015c3f1812902d2117c837897d12f626144658fff11a6239c06a86610de2172467540d58252022c22f906f130a239c4bd88d31ffe25f446582ed0b761df406a85c9a8363adc2ba94af1ad607dc080832306aa230c43f85c9140a280484345c9a0ca339c64640d581160da4094816908be) (ReplayFast.packedGroup 6 0x1f8c4d1476d904a277a241c03109051d8e0818974885f040c217475d81f6200a3adc08714ed1b362118f1c8d93194c4f0438781b60e1a350c33d1a5d195e4128e6e8c7f02647844621879638e212ec7c304b9186620886208b2f04842cb45fd8ac62b422dfc7b50c3116f619189808b53027c7f3426f848a09ba241c0230d99117e0808ee8811307dc044445190163f92217c1f704410e1e07085fc858b54dc7e942558eda11420cfc19f1a3217d4685419f8bee17e46a74147828e18cc3178b2e828f31fc3188b2c800f0e143da91970d920a040034135a1de158c8c5412987ee0e1c09440d5854204d2045cab509b500b604588bf01aa00b437286eb0116015c6518ca10c1a1a84aa88c8f0cae4fec1c0897b12ba3ffc654957b24b1035616285f1033e03543b987bf005a1bac045814718563574119809307f6333c12a8d63104a44d20a3c2c50be2067c06a87730f7e00b4375808b0bea051c04983fb2aa2360c61b8cdb1de609544ae8d88858b067c06a87730f7e00b4375808b004e18340a3809307f61f9c4bd8fff20ae0b146158d5d199e44b412a82631ac620944e982a5259e0cd416342c5811618343df86eb058a554492c90631b0618d426493e8858b022c30682330f7e1bacaa8913524b2418c41286350992545c9f48d88828f0354119808b0c1a1dcc3df802d0dca1bac0a395451b72356c04983fb0c5e33a46cd825524be36fa0cfc08b0c1a067c35042838c0216fa0cfc3f70466052c93541299f8a00d4112402d828e022c02b81290ee61a9c643802d2aa23242016c057028e04a40cf80d50ee63294603845f0bea120c3178137193649e4016419f8252022c306814700ae0a0c353809307ee1a845239551033d04a6045860d028e04a416280d504664b043b9842f2aa2418ca9195452c9e1d6c2ef837d289604dc1cc88c90c5e3ffc3ae443b8fea1fdc188442f858a1d8c06a42c58252022c3508233058904a63b9842f01aa08cc02b814708be022c3068763226a418ca918825099218d40948d6d19aa352c6188d5f1aea19fc1be85bd087504a60a381290c7e17d46c88c3919ba365c33f837d087216a49824129828e1f9c4bd905727d236446c28c390cfe04a221dc23308be18349249443026e2f3ca25928108751dce45f808a8ec7022c30683fa885f022c30680570d42052c119842f03ce4a049ab42838506022a3b0cdc70dc237423aec6350c8e506c6da412986fa04a483c428385061c2a3adcceb0dc233c239fc63119351c0e5a5863319a91a86045860d01aa009c92390630972130438185e387ee10842f18d1e84270fdc11f8a5f233e084c9e440d581aa1cfc35086e5163e18cc616473f81164d7c06a86a10dd639f2350c0d5028e138e2718b2284c31cfc3729624826b0b7c13040d58116015c06a86a10dca1bac3ad8d5b190612fc385865d00ce098c422813522591d6e31988bf16fd1a860a3808b0d42359c37088bf1a551a860a3808b0c6622fc39f40d581aa4d7c04545e99066435a2c8c6330bd1035606a86eb028e022c02b860d2aa2024c83184c90e8216443f286570d4218cc3188d5d199e35443ad825586fa1ccc12a94a508f20d144c98263058e235c48045918dd6015c3ae8b6116622db45a28591123618d43388673104a0864a578b868ebb1bac31986310bd2333c6a887bf24920734a57875b92ba358a350cb610bea2db206ac1470116015c06a45bf8b3a191ca7a40d588be1834aa8874101aa18fc35086330c62321c6b68d4b19aa35541be867f0eb616f621c85bf0b8616f48e045bfa60a16fc82c40d588be1f9c4be80d516ce2cdc5c88b8316de0df433f8cca81ab18cc3188c87150e35b45458d5f19aa3554a2180d50eb725746ba4741906608fc89a473f97161b845c146a780ae32943708caa8d432d9c2fa8b6e8cc308fcab24657990217d4647463f9abe17d46c246098346048c0d045e980ae321c3758c808b93083c40645b9836200ea0a3cb9f028d167e0dc859f0c521eb46d8459f837218aa0dbc423006e00847e98fa705ba06dc077458f86de18a229dc7d701de473433285e8861f208cb188fc30a75051e0a3858f061d0e061c08c808b1f208c3928b730b710c3e0a38823004e1c9475094371eb226842c7836e828f051c187808a828f051c44e438980ae32a43708cae867f157cae2947c86730dcc16682cb0ee60d0419f8338833f052c1c4819e828f051c83b882f004e212ca1b875d201e38b48024595817251aa2b7c4251f7257ba162c3f71079051e045935f058a051c0458057004e1c94ae6884b1d42095c30091490e5e1d7429885f1192a0d141ba900f0fce2614473859508e20864a3c864d0ade432a2cac7e712fa25542ca8cef0cbe33da2cac4cb179618d42199479040a50222a3c22f0b2914ce1c28421205e111c4489044888f0e14210902f243e10521f7c06100750b160a3808b084e290c1f889af04120dcc418802701263c7c16582a50a6603ba0b2c0e905d6111c9b7414781164d7c02b8725169257340a3816517f630d460682599096095c39785f11d6d059602b87252b9a2d240a3816513562cb45b58b6116ca2c0459f837d087219fc13594432b56211c8bf83ef08f254241a385bd0e7e04847dd416580ae1c94ae68b49028e18c40b282591e6644b212cc2591e661efc92481cd295e)))) (q (q (ReplayFast.packedGroup 6 0x17f206ac39101a91a569a38a208ceb3cb432dca9f151d16a608585a88bc70b8c6fe94248b971d94527435b85c61b345038a330af60d6a2dfc72105c648944f3902307e516861918ba689b3023c76a44c38686123225dc4252921129e6868e8488f703e4780429f853e23b222ec1510345111e26184bb1821108632d956287f304dc46643f7979e4fd458643e1848210f21eac3fd047e1834049930d07a90f664b5867487ab1db48cf43c182ce4f221d1c54503890e7e3ed8fd885c3151427385a11d2d07b611981ec85031c6c482427384022d0a112c2e109b1062634986dc829f192c412925f032a19c2094cc410059001e5308129136a10841c2800707c20a9ca3090732c2a048c13982810b7e49ec0bb88af203e272a003c00702521f541c28421136a1ed41fb8f8d0bc6564452f8d1f00721a5425389e1156904a6094814f07f222ca0a7c12907f24ea400341299eb20e14ac88421029e585413983e120e60f041c28129156a26d48228125044a15041408edf1afe1ed4b2f818908ae08f41d1817707a20e7c23e43a38fc2183403f4189829e0f842109073078258540948273088e4dbc15183d502e611ea094c14f031210841e09615050226d438f85e302522c220c4c4212c2a0a041f083c1070a1f6422c94a3031204ac1ec414f800e10843da89f3070a0e8c003845d114629845698421075a20946b0862f1b42172ca92814e8747001c21087b513e62b4c0038385084226d41fb85e3074600e455a864b2105228e45180069407476440e4023804602fa48cc919140524060b6833c915f26d476f43cf8c1a0f3a156c2ad115e2402581d41100590a5e021829694331f741538a18914f2c0c453474f8076152c3a7489d913a17d42fc8d1496133f3c2d08e60960b408c94f4a6180ae298238bc5810e2d06268178421136a0e0c3da818892eb25d4319862f16f11f963f286330c622f1a581c7a921ed1cfe39f8b36960332943728ca095f71d544254a6195a600b23f2cb010c5e2c12384c64b0e123dd453087e495a71ed400384210da71c7c8aa44a78d321f543b284a70da52b463499570956b49842f080e905d629da552c71b00512a563198c88952718d43978f28950f018c02d8a42950302f425c8edc94ff10542318a77882a083c20d400787ee001a537c4391b9129ae587863317a1291e9718788910310f444040078842001a509cd0d0ab525ae5fb919e800f001c1c28a468fe312e438f85430aad1de60da85a30a9618aa3b0c0ed296d168606c80db0ef114ce19b83788a4b1f144038a131325001e3b087b514be26d47c685e314d6001c24e817f221e14cc06c80bf0ab111be69b8d430dc21a82003ca6b136a178c01b83850ec23d64537896b08de05bc2d186252cbe001c3f080ef14ee14943f885a100fe0a9436b4a77a21a3b2420a47e1811a08f40d0400794d626d42f18761006e0e144b5846f0b46189468f85a11f1a297c3da860d0cd2443c29980d9017e156400387e1054a1b5c15283371f3125ae3b08a6b1a3e3e34074896b267614ca537c60523d211bc6d894ac94d726d42f180371f1a0e1452f87610252150429980e908dd1f86302860f0fc124163a98028877b0ef44824a67ac9e35ca52fc28125dd109e2138bf294871c7c2af4a0981d2035c1bc446f837a11ba292c4b90a4924be54a8d608ed718c45ee47618e82052a23dd5291fa20b2a213c7610dca1bac6df427b8d3209ea1f8c0ef09c214b213dc543237d06666d0862f1ac105965c686331ad1052e0b283f1062620cc0cc816507e224bc189833502964c2c213876b01de193c8474165941209ec1f8842720b605941f88d1e82cb282452f847b04e605940a54a278a864642164c69305910ea638d878e85933d0c800803a82cb29fc41981650c8e19da109c55724460b220a5c3f10296084c49782bd0751066610b8a268297084c4198231029606620b2c385084e49840b285e093fb27f47634981a0561562200c401130104a605285430251284650886b90d763f7a508cfad0d6e3eda504c3f1205d084e53f821293fb3eb42808fb087e700f4389421f8e261c5405289a88427087c109419987e6109c0cc848a93f303d484d499d805a26724f0c7b5136a0e147714213805a084a180c3012ae506661d1862103310016020803f000910069cb840093bf03ec11149379b2a36cc31c8dda8ed720cc3b547ed848a586c9044401a90e3502109c21320ea1fb410989370802277c31986ed1709277e3768d60926f24dc03f49cb939618cc74549cb96362da23f6c2131da62e5a109c42707e6416c419933f0c1e1fb415e8212935f0cdc3ba49a39fbe1aec7db499d9726265e3198d6e93034b5469e49759aaa18c45b34973836a10945e68ea91dbe25767ad861e92372c5c3198b94920b333459f449189222412480c34110310c5e051809f062d230e2578edc81bb1c9c051809f01ba0c52451c421052517de45185f90bee309a451cc170bea305244ecd4b0bee341a448ce911645055621b815507692206807878c8b430fdc2d0483d81a6037c1bc4811905e39da402c64b26d9137e01c836904fa1c9c21184de8897112c6254803a0520dba3f2c7a527b11f5e9ef8d0d02b51ef6211872b0f664552331c6650cc51ede0e68f708bc70e142f141b7805e06da2b7c80b0add0dde39283768ee7) (q (ReplayFast.packedGroup 6 0x561404594671322227c465895512e22284832865f0936047456d49f38d5a34649a88cbb000e305c23c89f1a67e31ba201c7cf080641c24f0c6ad1a324d4465d87cf1a26001c60b868b01a2543c36a8bb718de0a2c1be8439208e022c46a8d1511965394131826b2ad6343a045c7c501160eca356c6ad067926d678d948a800b001403e49839f72107203dc00500f5094e3d7825302623fa24bcc057005123e67ce81e891231ec4ae1488184a2001c1444831952a1cfc59c43a38e3e0e8c1704707904a1c1a39fc4250a8a4974b19859f0f521cfa3f7c42522a90ea621187b30d9a1a3474d82e326ca09ec1628fb90686495c4f383a91ffa1fba3efc7d12c223fb22f9c19f0be51f462b189788f3315f464990352a1915c643d88f50b8e15c44f88ef8808b011403e8e2101f63e02143c06900de3bb213cc27900760a1c3ad438f8fbe0e3a124c23304910cfe4128a2f0e5212fc19f8293010e34142ca8c412232497c8148676867f4d7c19f4777906628c219fca2f0e5212fc19f476b8e3a3c0a3abc68d07e51d5602e89828e2f1a2c0438d9889cf1a3427346a98d521aac0328eee8d332e1c628813d1ac516fe21194a2899b1c6c21e878880ef0e2c910852b24ae115426685bf06ce01da266c699036226a413e80b709990e3e1c790aa8d4f18bc6d4453f8e3e036c29f8e968caf318436f8c568b231f0ca33452b871611649104031806200ea227c71f249a15143814073889e14ac32b8a5100e5139639280b30d39118605d84c11db90e2601f93c686d703a4075877a846f43dcb2f80ee82931cb41388fe9223e09f2014c22f005202f40a4802d06d23b32014c149005a1c7c117869f105e4ca437082571096402401484e50be21cbc3ab90050c6a132c1c48bed28861d520f0c229046e0782112d0fd21dd078638f87f703c2156c052853f11010526016933d045e052405e843104490a8634990232ae1052634f86a7045e16ac016836b0be208cc33c87f7261249640a487f10b2226a401d82a104a24a7c88682c485430dac2f885ab005a08bc11986790fee05243f89309104a496438b80930b2200ec4d4891d20c615f415081e90422199caa8846085431c7c5618551058e0a84381436b805a4cf4117836b017a10c401682258466052457081e9024a26a4218871f27be08943eb475f851209448b7473f8e3e156c38891bf01663b221b5c69f06d61a9e377877286d708bc1198007005a1c7c34f87f1226a024ca9187f7104a4cf40a487170d4e0dacb1586670422085c7d347178e3e1514324864d0ab602cc0778e7f0f5226a40d9925a88c326a4230917504c11c0e38b87108d030b8c766827b1f260b122d5c6ef045e1a7c3a0958b0ee516460d8814303cd083e107821703d2154431444e38e3e595a089c09102250d6e1ad8ecc88c33f3c94f82e9007505260a495b4822702cc1b8811287ef08e405e95f50e5a3aba1b1c42b07fa23e200ec1b5247a187c00e426186c63042112c271044909060648f9d253d08be003869f0ebe1bac370802d045e1c2412085ad04c109061fb8591005a1d7c11787090dd60904b1b828b08c22c343198bce88c3539c46488d3084f555c21985ca87ef00b43af822f0e121bac448422f8d3e1d7c11786eb0dc2009c01687e317b61c0c1fb84e30b560df4230842305c616a413d826329ca232446995a70d02109c13e839307c11a06176837d08722c2ca8484792b56211c0f9872f064615d4080943b07ea421a230c6eb048211844188b9888c31b8437586810ed610e41be94e7288623242f88631116611846bd468188720df44de8b79161a539c135879911922c2ca8484792b56211c34088d3069607cc2ba93a3076509863bb82608b570fdc375875f1121138e1fb875f0dd61cfa1fbc7030ebe1bac013802d0a8a1b342c884e307ee3b445cc43f78dd616ac74a872f294a11e44c8826b11960fda2d5c6e10dd61a7c2d582608b231a7c3af86eb0b222cda381c75f0dd608bc381475f805a0a043e886e10dde009c0168b570ebe151436684d0906318c46da47d18c1a095a2d4c42305c64d84266827b013e02ec7dc82c50ec216a233ad4a51526506a1d4c2e314fd0d8e17482c484831bac3708362845f1bbc117869f28ba1d043b9422f845e090401643639b4e18c45c5422f805a1b84375822f0fa22d24768422f805a1bac1178975106600b41b983a8845f1c7c363879d0f3e08bc890924d09ce0d8c56f45478e5a4cf481b87a10f3a23b2120c833083e443c3cd87a10e3e11248218eb92a4a547440c91f90e1a09042ad85571d2612321b1c741113908be20f84ab0f3e4ca441883630a8e597c33a822f1df9241616e80ee86ef23a488e43638a8e4ca43928377209a3a5c29e83628d9b15140e286cd0f5219d2476c2e324423b5c944861487c30b8ca1d876914fd08be11783e0919b00dc0de47d1971e1f445cc48b39ffe234c12e48af8d2630a23aac71b000e3164014c7550051228e38d932e8d4f1b8437595450d4e510c5f447e180ae2c023e8c71b20d91a5e3c194f887b308fc1fe8833012618341ec446f8fc611bc37787d089bf209494640318062137a06ac69701a9151e419854686ef20c41bb44819066120223bc47715fd186620586188b2f01ac2cb42558faa0952057c0d3015d1db600391608dbb040c55645fd892e) (ReplayFast.packedGroup 6 0xe92060c0c12c0d0f7e3d9876a878f35a439f86a6874b53b41d68dbc84631dc41a08ff707e5086e3e487c1196d069e5fc8c2482db195c6274133904a4e2a071c71b074903061fe823101c60f1c1fd80e301820dcc27a813326160af49ba816d0eb6183c03f416d836208c421583fb031a079a099c3fd034d038e10d80c107fa05b2060c0c101c608c41fe83731d5a3e2404981890efe0f1c7c540c181c60ff406081331dda086e985821a8267030411883fd06e6024c0c48133078f0c4c1afd025055104ce1fe81a71fba1dfc7ef40c18266038c1fe81bf06e20d7c1b98465078e030426483df056e28421efc6b71ded0306aef88fb113203021e3c231078e1accaef88f712060f7c1f6cf3d013e0aa21efc56b09323c544c786fb0a6d0f1e56e91851e29086e1ef823107fa10ac2be8a51042e085424581a10fea509c2ab413382660f7c1fe8fdb034f15f401383c682670f7c23281bf0182226c48983fd1fc2040c8b540e384620ff40df846507da43bc42a889901820ff411883df1f0e0ff411880e307da43bc428885d037e4aa409981a70b02294404f8f3e834f08c41fe8f8a826706fc1fe823101c60fb4877885110ba4aa40998f851e7e15f404f8a50826743bc42788f5093204ca071c07907be08c41fe842b037e119407581ef042e084410a8f15091606843fa8557284e0fb487788551132086c7c1846521de215444c821b109e23d4429806906be0dcc0d38f6701c63da47b28a9d2bbe406c7b541a788ca43bc42a88990436213c14a81a71ee50fb607d80ff1f110f7e1fe80a50af20f1e528821706250ede2c0867687671c7c74b434f882257d219cc42b0f664cda195c2171f2d06264c58d3f00ae1dcc016941104c61ecc38e8c771e622d6c5348a651e0633140c485f1113a12a46a08439000e09fc6108bbf06fa11e4ad58b0b108e15d419181f7069645da0c4c98b1a7e015c3b9802d2822098c63b87bf0fce25f446594e50311071634693650f66108c36682e3244a071451382c51f72595492b88ed13ce0f847fe88ae85f31c749b84189800e308200dc01b0d5904be4f685e2803704bc65d801b1a1e1ecc73682f9031204bc65d882d003653b468741899a2a345c0c486e51a2104be00d8d0f069e34540c48d11025e1b9468b412f825e412468c42bf8a560ea2097c01b1a1e0624688812f0e6e0d3c68a412f8312270c400801b1a1e0afc23c8c6f0656345402b8d17025e10cc9dd834d176e298c1f6827f2b6104be15f847918de015c68b87d30716006c68783390d1a2d643d98a59282231041ef828504ea1284097803a86730afc23c8c6f0656015c68b87d31002006c68781890ee253cc1f687f725ba09fc7cf432b857e11e46378339057e11e47b142bf8312270c00d8d0f04c60afc1958807277626444aa83b31a2a28d4a08867b0e02344a1d9c345031234441a69543176e344c39584231ef90cae00d8d0f0f660cac5db872b08460ecc2558d148767062468886e513b2345a195c32b087231bc21982630036343c0c48d1105da0edc68a86e507650ede1c59411146a3f443d191288673015c68b42bf8312270c00d8d0f059e0afc9dd832b886610e4637838b082a109417c42bf859e098c1a282ef176e1cac1e3401b857e344c0c48d110d3e0cf468c873d00362edc135802d1a2e100c63784790dbe32ec68a841f07fe0ce481081932b11006e00d8cbb0312344436f945d1a29006e15f8d130312344434f833d1a321cf44e1867d14ae294c1958c6f08720df423c94a51702099c1368991119625c483286170b5e047424d801a86570624688832b03120edc6884403831234440168d17076f53f420142bf8312344415f832b8dc2345a15fc69f067a346415f8cbb076e1c6ca7e882918de10e421f8bb704d611e4195917e887f33248448748876f06242018d10857f062468882bf1a2e0edc201c6df1a290ede3d8871b1f8d0afe0c486e11a210626201818926a232ea0c4c40313e20edc68a82bf067a346468781890e5e1acc52b8a53087e1ab60038c16887f52944cc88e71326235c4c888cb087211e41be9065191a11ac236826704da411c0f9932d022e0d2443e8efb1071100e15f83b71a2a343c3758d16876f2e7c15f833d1a32343c0c4872f176e001c60b826b076e31bc23c8cbb0b564d4468b43b780ae0ece99f8d16857f1c5c1d9869f0d661bd40688bb7069e34541d98d1726a232ec637868b0d662b8c4a788591296428c1a68007182e098ca728b0b119e346445d93a91fea0bfc15f82b10576227c6328ec4876731bc3d981890e5e001c5058c1704c600b43b2871d1a3211e43638cba869f1c8c3d98f4705f32d443198cfc8313100c0c48d15185e40ac5a386ad1a2e343c01481891a2a286420141898d5a345c0c486eb1a1d0626a87840328ea1a4c3568d170312001c60b8bb724a231bc81594970faa3464174837d2bba0b3c5818c411b1a098c15882b31fd20a2c1cb8115119e232445d88d305f20ecc1db834f0f0210fc4438ef68313100c39080d10efa1ab468b84030ee61f7415381888d5b100c4da8d0f0d5a34643e78693000e305c9a894890daa32ec81582a723fa30bc63787211a2a2c645db4403880600b468b44039a26001c60b86b326a232ec3568d1913c2343c33f84031a2a1ccc4f9826d267e31bc1be87c50872))) (q (ReplayFast.packedGroup 6 0x3ea410c80831d8e043c24380831d8e043c7d28467064207d40048f490b9e025c4fc84d9147d020e0fa80091e92025c00185cf01e201a401f8929109e215449c8899064e17942098f7680133ec4083810b02123b1c7d28f7f08ce07d400480831f6500262e886371f59000e14b80d301b6000c06c85d71efe3e6c7d280091d8e11ec7d985cf1f6231944b1885905da0bd417889131f1e3e8c85e921f1f6e1c3404885ed8ac63eba2ebc0091d8e00fc00185cf1252214442c885d1226173c7d880f101ae28e405485851ebe158c34a43778cf63d7a004c0030b9e3ec407880d7020e04347a48f7f00123eac2eb81bf0396070c7af8f770cf617847d786110ac60ddc7f645d7820e3d247d880091f56043c7d285cf01e235144318913205900260048fad021e3e9400185cf1f62036c719849d0a3e324c27585d723b61e142f640099f6215940868f7f020e3d2423d8fb30006173c3b1890d1216430c481885d14723d7c356800909a61c062e286f582e63db2356c1071e9204347bf8a391ebe03c406b80a90d5a06fc0e186110d9717847bb45eda5b6062223dc6cb0bda3d2423d8fad021a3dfc7d885650b9e03c42c2890b10ba28e40c68f5e8d9717b47a4847b0d963eb2006cfa51f1e003486e90c88da33d24365cec71f62159437a46ad81e2035c51c80a919f61ab22f6c5cf020e04247638f7f21e23ec423d8fad0aca173c0788859122617b42c346378b76174c3ae8f6c8bdb042c7d285e38f0a3ec223dc47b052f0a5c7a444ed82160b2a23dce3301b6000ca1385d10b9e3ec4078847b1f4a043c763870325563edc27695c52b2e3ebc40795870efa17b2276c0a7000638cc8ed855914863aca23dc0031f62029c71980db0ba2173c1a2878508f614847bd447ba4fa1b440c486cb25b502462e78fb101e2258463240039f6a000c7d682971e9202447bf83ef821a11ea048c09700de3ec42b385cf01e213b41f78fb10ace0244763810f1f4a0c8418e8fa91f461adc485890310ba178c7d784990c6e1c022f1c0f101b21c348648f8f243e0bb420885e301590fbe1f78fb68e07185c48643ef87de3e94087847a8deb173c0788e7b0c2f173c4298c6489db022488e43ef812e01bc7d885670b9e03c419187832c3a1b7448589091efe21740658ec3021a3ea47bb8ec7007e185a14bc10b020e0b2a006cec7052e3e3a001cfb11f6a159c00184ed1f5e0fbc7a481071d8e1adc48688530aa200321f7cfb51f62159c1f7886312261ada1f7cfb5000613b47d784a501a60244763810f021a3e947bf8323063a3edc7d1870d207e432451c8f8f1ebe585c12883ee8bc7070c7bb44ed9f62159c2e786b7121a242c429890310ba13b47d2810b021e3d246328ec689db173c7d88e3306420c8c18e8fa91f6e3e8c37a8f4921923e3c12887031f5601946328ec7021a13b42f18f7e8e073fb430d870188223dda276c0db01a6127428f803b09da40d43628a888deb173c0838d351d8d00367108faa80073ec47da8567001a3d2408381090d6e3b1c7bf8fb10b9e03c400146b78b9e3ec40788584800701a4486890910a60224001807c801b3ec47da85670b9e03c404b800d1eda01ac1009014801b3ec47da85670b9e00347bf810d01ce3b1a23dcec7012300fc7d885670b9e4e9a006c0971f623ed42b385cf01b21adc2dd86f511d202240348001001a3b1c0878fa501223ebc23d853705da0bd417886fb1f1e487c7d1409180d23b1c048902a8deb173c7d880f122391ade7da81f7012e3ec42b385cf01e2405410c85cf00d23b1c0488a530baa19ca2e7cfb10b9e14547d946ad9ebe1a5633d8fae8b9f13d47d880db1c661a5428c850b1d8e3eac0878107021a127490594271f4a3d247bf84ed0baa173c7da878503ee3db403586ad06420c8c18e8fa91f6e3e8c20691da8d5b3ec42b3809701e22102353c1cb213a4cb234acfb109fe3eb233ec1811ed919ee0df81c31eee04947e4465792c6432417682f11f1e2a9c7d1461781560bc42088fa28bc728e47af444f8a8a1c7c22787030f3e18a4514910e8b5f1f2421c873727750f1e0da82e3078d14ae0038c2a855b3b7c5d7803a836706cc2d2925a853b0a7415644dba9b2064434681a505d2131434a44a984c62c0a24dc34d1615122e0438af50eb510fe807883a8613108c4c3429b8f663d5213cd1550612156a0e2c1c5017a10c4395827f062e09e40a194bc838b12f4347829a82cb27b40e24033806605921e3cf2328590e9616f82e9075900ce01992d108660f1c67994390fd61eb465691690872374a019d2d1006620bc5cf873f074900ce1e38cf31b9e10fc5f5834d08d6237c7ff848b1ba635a43178da90e7e097c6e6803309b5122e41283a50e0e4b4221fc425087e20948058d6922d21a9a21fcdd325a210941e38cf30e7e06d412f895f23c200cc3cb43c7887e51741e3443f887e0592222c72d0b2a1f5a21fc43f20be0f1a21fcdcf078e0ccc6568433088a11246e987c5087e36f42458dcd09b626444aa849b059e588c33d9448893725a41e3448b8e560b8c3ab443f889211141e3843f0e420b8c1f9879d206e0f1a21fcdcf0892374c1998cad0f8a10cc1e384291b9a257c33f84db28ce2644167894112aa197c2988365115a098c35284af2285100e0dd874e878f0f1c0b243fb883e28c21e3c3c71066) (q (ReplayFast.packedGroup 6 0x34e28f80d28097012c08fc0f91f61012e0258fb3031a06fc76391c91f61012e0df811f1eda012c0b98ec68097012c288823a823f012c0df831d0b7617142e18fad1f6a047c0e98296823f15f402584af014e06fc7198f7703f2047c054885b10c20a5444c81a90f2618447bf88db03be1b4cace431d809606fc95681bf2062226457c87931eee074c7bf42979efe46643c9423b98ca03cc84542258246001c56a4221863603ba101c8f510f6134c00b815882ef040c09ac551026a3eba0b7c103007e471a0a6c103044904b69008af88213442476341079d4e3262078c37d029a4192072c1f9093a488c2778c931f5e16ec7da8af90c363c4a06bc0071579034e031913d0142049430e849d0e52034c0ec874d2cc9034e031913d0e52001c76c40cf8b76170c275857d1f69023e71088591226215449385fb0fa216ec04740b395f23db2048cf0f0ab1023e8158fae811b063476340839f260b2a030c0f9149a02a2024c17d1ed900362b485671f6e114c7da400180020a5a004c06903ee159c752885321e1000e1828880800300247da800d1efe3ec42b385cf01e2025c2c2890b1212243c42e8899000610bc0548001009200fc0448f8f1d8e0af47d283470159000e0308f5f001a3dfc00180d7037e070c36540619f6200247da800d1efe159c2e780f1008e072c022d5d10151003606b80d901b63d7402240038012000c3d686271f6200247da85670006103c7d4841304063e8c0068f49020e042c0848ec71f4a3dfc6c784671132277a006c003081e3ea42098fa300123ed41018fb10ace03c40068fa5021e3b1c03486171dcd003600184131f46026c2078fa9064e00247da820301e20184763810d1efe0034233822280c33ec40048fb50ace173c01f83c8808b3d2400483ef1f6900360048fb51f62159c2e780f12be1002600185cf01e200240308f7f00a200347d580831d8e011442a8899043a0a5c0068fab0b9e01840418ec7008a213c474808d1efe000c7d880d7038602447bb8faf026206f43088fec810702340308f7f0006041c7a480830386072c7bb8f5f02620e147444083801a3eac7d881071e92043c7d28003001201847bf80510b9e351442d8863052a244cb0e8fb70106188420785051eda03947bb4083821e023403085cf011e020a046c1bf001a3eac7d8808d1d8e47240598f48811b06fc0068fab000600240308f7f00a2173c7d880f1021e041c7d28f491a8a21844318899122658747db835f1f52119c110400d801a023476340839f4a3dfc7d48487222501460fa81f31f5218847b6400d80c23dfc06b807900a23db40f9800d10aa216444c8913287e020c7d7809109da3d22048c1cb06ed020e7d885630d6d014603c806900c23dfc00480030b9e3ec407880d70c4204b40b78fa9071a020c7af81a30082509c03e8fad109e1594368810b00a23e947d7809d08bd020e001800901ae04b40b783830c423ea40308f7f02ee3ecc04181bf1579020e0fa91891f6101860308fab01a6036c06c8f9b1f4a035c7ae8f49021a3b1c2e78c6510a2217401f800301e2034c4b190c90152020c7c781bf1eee01940e38fb9070a241c7af406181a6036c06c8f9b1f4a035c7ae8f49021a3b1c00187a70f5a173c7d880f11c6602447bb91c912c6071c17682f51ebe3e3c093806115fa1db4249869f2685024606b80d901b63d747a480d31f363e940868ec70b9e258c041c0030f561e9c3d68e3305e20242004c0031f6216ec0048fab01063b1c710884f10aa216447a887b11d222644898c991f5a177c7b6823b15f23ea47bb8ff303fe04c47af80cf1efe176430886231fda3eba067d43f0fa206fca1a8fae810700247d585bb0006173c7d880f1021e041c08680831f4a3d247bf8fad012e177c7b6806b03e61a9c2de8f5f1f6e0154067885f10c221fc44c8af90f263ddc0df83852889033e00187a71f6238cc6a291e3037e070c17682f11eee18647d1408380123eac0838f4900963ec42dd8c9911ee240c42e86ac801316ec7d88009019e03342b285631f5a3ebc2ef8f6d0106127400180d300b23ee2041c0030f561e9c3d685cf1f6203c406d80d701b2034c7198ec701063dfc7ae8f9b1e923e9401f8785110e4f1c08f82f11eee02467908fa281073b1c006884f10aa21ec44c896715f250fc08a8eeb1eed003676385cf21e100262dd80031f6200240068fb30ba2174c7d68f6d01063b1c9b590310121020e7d680030b9e03c4087810d1f4a3dfc0f98013063a10347d1400d801a17c400187a70f5a034c02c80830bd612747dc4083821a3dfc0838f4900b216ec00185cf1f62034c2ef8fad02e63d7c0e58047220e3ebc24f8fb8801b17c400485bb00063ec4763800d1efe0c947b683cb025a177c8f38fad00c64dac44c847b03e2020a23dd5c9037e05460038150864b17c40068f7f0b9e08ec818885521e108ee2dd8091000500362dd80030b9e036c06b80d91eba3d24632884f11ea21ec0068f6d01232be4041c40f1eed00362dd80030f56173c7d880db0796177c7d6823b077653145a0910d09263ebc20693f3064900262dd80030f561e9c3d685cf1f62036c06c80d31c663ea40048f4901063dfc0868f9b1d8e3e94190809103f607fc7bb8f6d0bbe3eb4632884f11ea53147d7825300190246763803f012e173c07890848107) (ReplayFast.packedGroup 6 0x3ec40048f5f1d8e010407f806309d603ac2b0851922be0232031cfb11d8e03fc0048f5f0082000427a851d00fa213c42a8859004e21ec44c891300c602342b0856901de0b447db408d804e00042c58ec10efe3e940fe8fb680c73ecc0048f5f00963ed433994d7040e3db2025c0091ebe085410582111eda3dfc7bb81c10f2500be7d880091ebe3eac017804b03de018c7638e2101fe215444c808d0ace3ed433582111efe3ddc0e0821c811b3ec40468ec680c707bc7d58fb100123d7c290902b1f5e02742b181931efe0604081847f1eda3d240358f0f037e1e4c8bb84df112a226c48189131eae162437d87350efa440c7db404b805e3eac7d8804b0cd63ed42b3808d03263b1a025cfab00123d7c2db8fb11efe040c01780091ebe3eac027804b1f6a159c0fb808d1d8e1484815847f1e9206047b6951f00b706fc787404b805e3eac7d8804b1eda0604763805500b63eba02ace2121fa1f42025c57d1f623dfc08180091ebe3eac027800100d607cca8f81bf039607047a48f771e7203bc18d803f1f5e00d42868f0f1d8d00fe2be95c51d3e188cb1b8666806b02742b19014805f00247af8fab009e3ec47d985b50a1200bc7b68117007e3dfc33981f30afa190c0e08f77042219e44128034807f00247af8fab1f623ecc28485b5007e08cc48e902b012100be01781791f563ec47d9850900123d7c2da803f9d8e14bc047402f9f563ec47d9850900123d7c2da804f0ce615f410a802f0cf21fdc41281e7006b199c30886231e9e3eba017c6731efe3eac7d88fb30a1200247af85b5034600bc48e8b4e805f00247af81c11eee530c04840098002012c004803f1f56031c7d6802f1eda048c7d881731d8e018c0468f490ace158c04f945915aa3ed47d781710bbe129413b896a805f3ec40178ec700aa04947bb80c71f5a00fc7d58e33011a38842b4884f1f6e21ec8ee85bb15f100be02a8093018e3eb4004803f00960614339857d024a049c01b8021005e00d47198c9309d60b247a5903f012101e62878fb280ab054c02580d700f201547634079801201e40d040d78096000406b8fb50cda3ec40c28ec700c63d24a2c82ab15b1035e06b8f7700123ecc75f903110aa041c0c28ec6820f00fc7d580f39c423ec206bc03f1f56035c7da80f3030a3b1c7d88567011903ce0048153009603ca06bc1530012012c10894350bc23ebc30880d701e7068402ac05502a1035e01f8fab030a3ec43ef8ec6818f012c06b8f49018e08947b640c78002012c06b8f4928b21cb40048fb3007e3eac27c84c90b8a031c00d8fb10aae149c0838f77030a0494a1a91ee818f00247d985c502a6035c7a484c9007e3eac2f386470ca6031c7bb81071f61035e7d880091f6600fc7d584f90aca03e404685851d8e24340b990c329a23db201fc03f1f61033e2818fb2807f00fc7d680091f66159427e80d7121a242442980cf1f5e15447a48c651d8e05cc0c28f6d1efe17140f9820281af00fc7d680091f6613f42b280f301ae3b1a079c03f1f5a00247d981850ec63dfa06bc0ff0b09033e0048fb309fa430c42994c50b8a1c047b68ec702e231947bf81771e91018e0048fb30a2e319442c891310aa2264428885d01e6012c2c285670ad2158c7da8fb71f5e50d405286571eee3e942f2800d1efd00fe02580d7093a018c0048fb30096000408a8123024a3db47bb81f9007e3d24a2c8fb101ca033c0ac8885122604d476381850ce6131c0688c92826b3ec40048fb301fe145c18e40e589ea147c76380ff026900fe0918f6d024a3ddc0fc809900d600bc24e80091f66000471980e509ea147c7638fb101e6319401f884f038621ec7bf8ebf15f23ed42dd820b0afa47740778fb7063646d2072c1231eda04947bb81f9022a00247d980cf02b221fc818889710aa17947bf81851d8e146c6324009809638cc0d580090c1a03947d5806301ae44f40938729165259943458f4281cb3ec430681ab031a3b1c04685670ac63ed4b1c8fae80133ec4000804b28b206ac0c68ec700123eac8a1808d0ace3ed402dc60d2c710026004804b00b606ac24e851d01ae045409181251eda3ddc4fb80e4801300040259459031a3b1c71990bf060a050c1858fa51f463ed43378eb11f623dfc28c8008835706347638fad1f6227f42b280ff0b0a042448641438cd20c2a046cea31c41012e0a18fab1f62012c7a481dd1efe07647bb81f1037e040c10e889710a63884763889b12262254444889303c638cc255808d1f6619e4339847d0a121d8c41285851f5a15a47db902518b63ea47d191b30df606ac308903e811b050c7d58fb100963d240ee8f7f03b23ddc0f881bf0206087444b88531c4202320a1c04b1e9207747bf81d91eee07c40df8fb10206087444b88530286074c76389fd21e1074e7d881431f5a15940258f4903ba3dfc0df8103031a3ecc27e81d28287012c7a481dd00b6027c24e81df1d8e063428f86790ce61fd464981430e9a44f20efc04b1e9207747bf81d91eee07c40df8fb10206087444b885303be43c218ec551052f17b42c241df8a323ec2025c04b037e034a08fcfb11d8e145c4fe85d51f65034e7638fb1007f00fc28c823a8097012c0c28f7e80973ec40258fab023e06347d980a7037e086433c87f703d2034c7d684fd0aca074e37a81a983e61e4c2e282031125))))) (q (q (q (ReplayFast.packedGroup 6 0x643d58fb909e2014c02e82c280330b9c20e9257066a1d5442282c2801f02a47a48fb3014a00047d8800f1f6a15e410880ef0aa20c6c7d58509003206fca1a8021006e04c405f8ac724420bb479e83351f6e3e942b4869680333ec47d980a91e92003c7da85790aa23eac28480091ebe16d4027821100020294077802b1eda045c8b8887110f222ac47a88f329a23eb474f84b30032022637d831b05ce0b6c7d1402b801e3ed40548f49298632d40548f49001e3ed4a6181d51efe076c09585790aa23eac1088001014a03bc7d88fb300a6154c0158ac705ce098479e821e805714240048f5f0b6a013c24984a509663eb4477890d0ec5003e7d880a91e923ecc0048f5f0056034c0ea8f7f03ee040c10e889710fe535c7b6820d001e01162a88faa801f040c0fb821d112e249443a8893014a14c40048f5f000214248b8800b001e0114110808881a700ac0548f491f62011c7d980091ebe15447d585b50a12024c5a7402b81523d247d8804700a63ecc2b380a500123d7c00081bf0aa23eac02785b50a12034c2c2890d218621fc477892518a6535c25984b70bfe3eb47b68493045e15dc0158bd507ad034e7d88fb3008e00247af856702063dfc0bc8f6d0b8618c413940479d8e03fc02340b38396005a054c0091ebe074400b40618afa12942a680a500123d7c00091d100c2012c108820b112a3ddc7bf888922a1018634980ef0cce2c147cb8ee4808f3ecc0048f5f1d8e01047d885170ace4e52022cfaf00123d7c2bb8fad0b82387200bc0171f6200247af804701a63ecc05480b3008a08ec76340459f62005c0698fb3015202cc0308059008a147c91181890a9e44f49f382bd0f0a3e92022cfb11f5a159400b80d31f6602a405980f900123d7c0238044816713f40598fac8153034c7d98fb10a2a00247af80471f623ebc07c80a910c6244c2b1858481a73ec407c80091ebe011c06991831d8d034e0048f5f03263dfc0c080d6802f3ec40048f5f008e3eac8e48d451d8e217c43a80170a123ecc06985b70281005e7d88fab23923b1c0048f5f008e029c00b8fb3020e3eb429081271301041e6a2885f11de430c091849508e61b7c25a40d380123d7c08b867c802f351442f887501f216d48b880170f2101867d880f900123d7c02380d31f6601847d585090b6a35143c8885f002e0a62030c0d31f661df47d880091ebe011c0838faf0ac614540304107823e1df47d880091ebe011c05981071f6a159c0304107823e02cc0698fb1001204947bf816f1d8e147c083819c824b047c059800106ae0494763851f20ee488a092c0091ebe011c11d411f81a63ecc3be8fb100123d7c0238fad09fa159403040d39f6203e40048f5f008e034c08f85bb03263dfc0c08f6d024a4cb2091c5650245049e07c80091ebe011c2e88fb501ce04961ee887c823f034c3be8fb101f200247af8047023e3eb4290902b1f5e158c054886312261622091c4f700c1047e7d885650efa00247af804709fe018208ac51d2055039e0048f5f0b7617549d98f6c819716ec0528001012e039c27a851d0a463eb476382871f6203fc63285650212213c48688f509a6135c00b8a11024a15ec7b685d31f6a04547bf80cb227d039e2dd80091ebe039c05996390baa3ed47b6820119ce21f4818885d10aa319476381930245039e7d880e7023e3b1a08ac0091ebe072c0b740e7822a039a065c0c90636032c7d440e79f5a15940734125a6d640c42b280a500123d7c000875d1fe63be47bf8fa91f6a0d5c79e83351f6e44547d2411f8aa23d2407c8115093e3eb42b285bb00123d7c08f8fb3024a05e47bf8a3921b21d8a092c5bb1f5a029400480011eda179c9f2819d0af20d5c18d801325c207fc7bb8fa904822b1a08fc0091ebe064c0c08f7f1eda28e40f9820310b504562dd8fad00123d7c27e89fd1f6615440c98f491efe060451c8f6d10be21fc99640b389ea02ccb1c8fb30a2a3ec2059c4f5205616ec911849f014a00247af8fb5023e3ddc08a854f0aa201647d88f49008e071c07c80a9098e217c3a6887f02c602ca08fc4f5205616ec9118577093e02942a785511f623d2407c8567024a3db408f812b00b21d342634125812e00247af8001022e08048598ce7063621f4786885d024728e47bf41159d8e13d481585bb00123d7c0208f770aa23ec408f8f4901f23db40e3812d0151041e2ef902a81af3db40f9847e818f20a49a2408f9f6200bc7d684ff0036023c0488fb50b02192450886d7127d02462e085c70cfa3eca047cfb10aca13fc031849f1f5e128c013800115ae023c3be877f0f0a3edc7d28337057a03bc1168f7f02060244a2486ab282214cc3fe910304aa26ba048c4ff0aca01fc3598585202e577a047c063093e009c7d881890e4a095c07e85830ab6064c1b4900f121e21147bf81ef113206fcae4406380b23ec4263869f00c6023c2c18189121a03f44a682bd16061be2047c059098e009c0008fb10efe1e147db8fa5066e0af407789f7282208b426f836a80c7016426387291f62000471980ed00c606243bf87851f6e3e942bd8581057a12044fb941106f209e43b84063905e1e2412b8193076d00be7d88001005e127403180590a3e131c4e7902b09d6540406892510f321ca442591270e323edc74b917b15ae00b47da82ad0efe24da031c02f093a) (q (ReplayFast.packedGroup 6 0x158c7d8400b801e3ed410c801900563edc00b8fa903ea3ed40028faf013a00247af800100163b1c02080fb125200bc42a83271132012c764400b80123d7c7da802b1f6e000400b8fa9007e002c02383271d9208447bb81c1023208547b681f5001e3ecc10c8fb10c8606a47d580131f59002e0078fb31f6a08640048f5f00d6002c0378f6d1f5a004c7d585b50091011e7da802b1f6e160400b8fa903ea00147d7809d00123d7c000886d118a008c7a4809f00a6011c0df81c1017e3ddc176821101de0cdc8a38fa4808f07d40028faf013a45da015c02b00463d22017c069005d00ae0078fb5043200ac00cc0191f6100ae00b8fa9065e07d40028faf013a00247af802b1d8e01a402080fb005f429c494402b805e3eac00b8fa9065e003c7da82190012004c7d6806f1f6200147d7809d020600aca9640138a3e004a017c00f1f6600247af85b5005e01ac0058f6d008e01260028faf092e00247af804f096623ac47888e910ee14d40a08611037e0704a498f76808f003c03c402f801e3ecc287800f1f66005c7d4802f007f040c7d8402f800a3ebc04e81f5065e125c0048f5f0b6a013c43488ef0965005e0078fb3000a3ebc0048f5f1f62008c0818f49002e3b1c02080550a2e24a47d588590057244c18e4017801e3ecc7d880011f6a008c7a4809f1e7a3edc10c80190206005c7d680051f5e12643bf92852186243457840178002027c79e8fb7042e00147d7857d002e03bc7cb831b066a3e8c7d2961d0f0624442fe89351f561d2c24e851f233900667d9800909ea142427e8fab1f5a004e8f2819c801f3ed40078fad002613fc7d84017800a000481282171f2e4d4a009c0091ebe3ed40158ec7008203ec03e88591226213c14a800f1f5a3ec40118f49002e3db40f98013005d005e7da801900463d2402f809f1f62183400b801b001e3eb40028faf0ad612640048f5f00563b1c02080fb00fa213c47a84d50f8e2164489806f0be202740008e33042a00bc0f8805103ea3ddc7d4812b25023cf41e88fb709421af401d8243106a046c08e891f0b3100be04f80051f5e15ac24c88f509aa01bc04e800112720c6c07785811f6e1ce42c3402b8032005c306808e804700240598f5e80333eac0028faf001e3eb42b580091ebe3ec408180550b0a3b1c485890f10ba226451c8f491e1e06fc0c087931ed9005e0078fad000a3ebc0048f5f0b76174ca6280491ed9004e10891511eed003e2e8802e800b00247af80191efe00140598f48800b003c3028fb100323dfc0098fb50ace00147d68103001e00ac81585850a4205347634013800a3eb400c8f7f1f62040c00780091ebe58e42e8801309ea14847bb8ec71c6a184403040138ba2084401f400580323dfc7d880091ebe00147bb809903e207040098083008e005c0528001063603bc10b8fa9065e0c9c1908fb71f4a1c34181802305d5020e0048019000a45ca009c56500de040c8bb4005808e154c0078e33000a076c33487fe800b005c00080a5008e0844077831b0c463ec40028fab09ee159400c8f7f0206530ca1a8f6d004207cc00980bf0b7606dc22d8666808f3ec40028fab09ee159400c8f7f02063ed42c2890d029a430c0238ec6802f3ec40028fab09ee159400c8f7f020600247af85790a7a3ed400b81f7043a16140df81c112123ddc2b894931ed90126819932c802f00147d5800f112e224c42980171c423b1c0248fad0a4240aa024c0051f56225c4298e211d8e430c7da804781223262015c0051f5613d427b902b1f5900660028fab001e02940008fb100563b1c03480ff1c42213c14a804500323eb42bb84a5008e03bc1ab8f0d03de08247da8f771f52159c761832f064e223c7db4047814a003c7d8802b00323eb42bb817d1eda00147d58ec71c42214c006c0e91f623b1c07f80690002020c7d481ff059600344328ee71f4500660078049001e01140028fab00563b1c710884f10f63be400c404580123d7c08b80488057064c00740178b7600147d5800f11ea21ec64c8fad0ba2039c7da4005801e00247af85511e92032c08a8fad1f62005c07c81cb1efe064c76389fd000a213c0be8f6d0ae200663358fb4801f01140548f49005600647da800f1eee3ecc0048f5f0aa23ec47d585090b6a011c2fd85bb005d011e0048f5f0232248c490887310f645c4a6b81c11eda05e47bf404581523d2400c8fb51f6600247af8fad0b8215447d88fab19324494a4f402b80323ed40238fb0803302a47a48fb300123d7c01580190b6a0112015c0a91e9200247af804f008900660048f5f001e3ddc0548f4900563dfc044888b10a621d4022800106ae00640048f5f001e3ddc08c80a91e923ecc8b881bf019a03cc76340cd814a014c42282dd0a823ee481d408980020d5c00c861100123d7c0078f7702323ecc05281ad019a07e40fd8f6d1f523cf419a8fb71f4a05e47d88ec70f062a3200cc00f1eee02a47a48fb300123d7c00085511f56013c2da802b1efe0d5c00c903f1f5a3ec4a4f88eb11e623d442c94d11c423db401bc1791d8d00ae08c81c112da454200cc6fb00123d7c7d980a91e9215447d585b5009e347c0078f7702320294000831b05ce3e8c00c814110e222ac8d9808905b23ea4121824705da3cf47c79475286500660048f5f001e3ddc0e08f7f01523d240df80a50a86) (ReplayFast.packedGroup 6 0x43e402940558e4620bca5393291265012e003804b047a08cc02387231022014e1b78e968097014cab580470e4620bc02a804b12650156417962e80a708b411e882f2c5e4ca47e1404b81be03843bd4047905e2a5c1b4805302221ecc346882f221e59749e790552c5e078425e84cd008e0824102804a80a71a34417965d28f205741b493cf20aa58bc1ba84bd099a3cf487c8211008e012e3868982808b20bc018c045009600c2028c7ff0f421052025c7250a8a229c3a884cf0e2a100c0dc8f2b0879011e3928e9c806300c43928045008e012c2684047836a011c7a3404f82163d42025c725008a58ec1b78623008e1ffc29e80a50c9a10fa023c7fb0f42106a022c0450a8a1c94023840b0c461ffc3da836e808f1c9402285450a7a028c023864d201e03f2023c62706de1e7c9d740458e4a156c0188725008a4e1c74b8725008a1ffc085883a808b1c942ad879f179a00c439291011d2d00c63928423006201142cf882f06d2011c18c8311016a3b243c64047808a1c94211882f0ffe28341558031008e0c142ad404786d21e8421180dd0e4a0c5478280b51e7a1e32022c03108461c94311853d008a011c02587fe808f108c3d083691b624e7420d8f97016a011a025c369008a1504052872504fa01262118319087602ec16f803a808b00c429e80a508460e4c6d8835d01f900c69a3804529b24d1c31285a32cda02ec018404788461c9418a83192bb20b7c7f440458d9a001c1b74041836a1ccc360865f059e14c46b2841a807f131425e87290f6610949c381b51f7215bc119882520a2106c3b0820f1f2d00e6215834f062900de811943a805f30c40118bf480571ecc1d04023805a1c2401691211872151401593fb12f63ffc01184e70e5e318c9f1873f0c6a136a015c023186217e45178188804b0e2cafc87ea804725e46264019807200941444017aa8a05b2009c0b70629003e21c93ba801b192c279834327b1002e413941c80131eec10d400581b20cdc962400180263b1c00084f500123d7c0208fb101fe01f442c8913000a0a5a000cfb1000a3ebc0008fab00260154763400180263b1c007849d000216ec2758fb10ac2002c7d98517002d002e007849d000216ec2759501139e002c7bf804502fa003c2be8fb51f6215843598f6d001a08040098ec701fe3edc03480051f5e02747d1935306524e044338935120656b431c8538801b003c2be8fb51eda08040098ec701fe3edc03480051f5e0274006884f10a60a5454e8fa908224e147bb400d80263b1c07f8009252e3d7a000cfb100123d7c0098ec70082003c0058f7f000a3ebc2b180ff0a3201f442c891300023db4103808c8003004c763851900123d7c02080ff00fa213c43d8853004e003c0058f7f0002339c57c82011eee3ed42be800d1e19004e7d880131f66145400780190a3e12740028faf1f62158c031401980263ecc7d880051f5e00247af8fab009e125c28485b5096623ac47888e9124e3d5c37d802d0bfd004e00581931efd003e7d680131f66002c7bf800f000a3ebc2b58fb109fa00dc00bc0091ebe01049d3401380163dfc0be800f9f5a002c7bf8f6d001e171c009400f801e3db40028faf1f5a005ca62800b1efe064c067401780123d7c08b80051f5e12642b5800111ee23ec48190310a6e3be457c8ff31f6a3ddc7d480a11e7a10449a9400f9eda3eb40028faf00123d7c7638041002e27f400794c4802f3db47d685c70b8a3ed47d9800b0cd63dfa009cfb50b8a19ac7d9400f91f623fc818885914aa339a005c00b0c6a0864007806b00d23db476381810ce5003e0058fb1020600147d7856d03ee02740048f5f001e07348bb400f80463d2400c8fab00be005c04f800b1f62040c0028faf0ada07dc719802b1eda00bc007803f1f6e0c8c1948fa51f46011c749877d037e1624af5821c801f3ec47d6801313fa13f40074013800a3ebc24c885321863ec408180091ebe0eec0098c1f1d8d00fe24e915d2a021f6c36285db1f721eba017c0231e9200647d5805f013e002c7d8810303ee18d40028faf00123d7c0008897121a0874111901d037e07041a480bf1eee3e9418183070256524c25393a10c4900ae0058fb1020607dc0048f5f005e3e9401f877d008e3edc015887f112e0a32015c0091ebe045c00c8fab002e00ac00540478636008c7a480191f560004719832f06523ea47d183030aaa11d41bc403f80123d7c08b80191f56005c0118f4900163ec408180051f5e15b40fb8589121a2444487887f126a2264996815729ae3be410e82230b760eac7d98fad037e119421a920b139e3a4c7d4857f0ec21acc7db935310021d1a017c0091ebe045c00c8fab002e002c7d88103000a3ebc2b681f7013a16847db85e30b12243443f802ba65a3be42dd848f1f5900660118f4900163ec40028faf0ada07dc02a8ec70a1612bc0818585121e226402d821c802f002c7d88103000a3ebc2b680091ebe13d400b8fad00323eac027849700aa1614763890d0a4223bca468fb28033005c7d680231e9203947d8401789ea008c7a4800b1f62040c0028faf093200ac7d580191f6617041dd90c3002d00ae0028faf0932002c7d881030ada01542c28ec7121a004c86183ba803313d40118f491f62040c2918109002f243418e40138122002a007c1811f65002e0028faf0016))) (q (ReplayFast.packedGroup 6 0x2e4be8079007204542d5805b001600ac14d882705da27742148abf08920b8c028402b92fa016c00580390b5625ec7ff8095005628ac55f8acd0f7e0b8c08e809d086602f41ad409d900e516c397963d07e900ae015805a801710a401c85ab12aa027404d92532a8648fc1fa872f00162b34419898680b700e42d5897d12aa027404d805b24a6550c91f83f50e5e033c0058acc819f255404d954307ea1ca49af814b2982232c45b80cf0236271a067c09701360bf202dc05b150a18bc55480390c66033c4dd405b8072016c4e886330c5e267c06789d4823753944e2405b807216ac085811b12fa22dc04d809705fa098c01c85ab00b61cfc08ec9b10c6629e202dc77d0d1a282c02d411b87c62a82085c62f0c621c7c53c87b31e0626aa02dc833001a016a03cc03900ae042c50e8039012e026c03c89c90222291403a88b909520bf203cc039005a025408c8079148904660148038822b015c01c4113800e271201cc98b0071044604b809b2ab5041e1a68097013648b445d88e508e222e482981cd0739040e8a694e481f7001c4fd40c3800e286a058c0950d9900e654880b10186041c01c88b511ba030c04e809b001a2bdc0228aef24a61cfc57340398186040c4f280391496025c04d922d15de011c564942101f5040e06184230222040c55b4111817a02540da905120ce18fc60982290a7a2412081c0c30205042e00389ee81871ec441587cd007210944ec882b0f62027404b809b01861c948878817157e275c53c8a45158a18bc9168aa1116a003446e922e807300e4084c60f157500e601c89c10c662a42058c633138100e6085803915ce180c3cf8a910c5e2adc1fb924c8073042c0848433047220cc04e809b0892110c57b8a3b0f8a51a4577872706da00e4058867707da4132085c9e502162b9c0848833012e026c0038a17022222d417d834506c504460888ac9008e2bbc04e809b11ba494c2248af68223025c04d921a8217279404b809b07be2b240038333142e556c51d410981f641741b289e502122bdc189905d068a027404b809b07ca0dcc51d8aef06fa0bdc17d826b116a2b2446e83df24a62b9a084c00d020f2adc081c62f152103ee0038a1681f3385c70887831c3103ce16288cd083103a641383711b59039e600813d16610396b238b84806300c4533813b00521b946ad40e18dd600ca06fcfc301de206419a878c81bb08ac1e040d7836209ec44189a90e3e0b142e4871280e310c40384075a0a612a4a72406f82ca01d403740d5a87642249b04075904e01d2035c75300d5034e3df956e819f1cfc01640138862004a066c6fb0059032e9af8716819308d408940bf808a196a05bc27101a902d60178c6080231d9c00840b389ea084a054d347094d02963e58154814722dca3a82cf1fe9023e2548b0a80bf0234041933f00be023c02b9074811f023c26284bd07160714048827509050246212896f0b72498202fc083011a023c1ca872901221a3c05190f92c32017c05290bf0ab902960bf8a968147020c04680910e52551c358868b011e1dc4200868f0f464cfc1c587b304fe0a1405180a51f9a009c02b82af007600cc1c78a7b134502961f282bb0562009c02b803b1a86331c01987c111fa4eec1e685b08147062405283e501450296a3980a380ae0266663834d178102469538082811f4cfc02b8c41008e59740b2871d0d1a12f42628d09011e1c5c3178d230e7e0b82047d65d0d1a0e2c3d98f351dde2bd414f408d81060226044906918f200b4512848b036640e2044d069105653b2041cd01010618bc0228d1a810734049658d01011231cc0418cbf0b363d32044cd01011218d41d587731a5a18cc5678b548113413c0418cbf07561dcc696808908660ffc18940899a02020c65f82390296306c350906b1322232c90993b52595020e82780830d4231cc21c8189000e306c0448d2728b616bc4c88999069a232c47382271775022604187732cce34b2041c083209e20ac3d88d01084a0e2c3178d1b0fd6443c3e695f88107015c696407dacba01e64f683a880eb10a4224812e80df071415f406b8f9e20a450f871b28ed01a63b2800b8faa002a033c42b104e36b4246820b07cd018e031826b069a0bfc03381d10739019e46588e1039e3dc2031c26b117222ec82988e50f6e0e72006c00d100a192c41286450e324c841e9925e801b003492f403180ae04ea006c821104a00c400680630c9652cc1bf807e80c708f400693210c96209403180c9068615fc33883cf029e064c48040638412116c27987a5046d003603a864b104a011c0068111061214cc501400d8c96209400686290c4a1e9440d8409146100363258825001a2074031845b029e2c82031c825032619c2006c0470af600343848774801b2094184800d0f4a56543d187a70682011c9fc864b05261ca40eb94d900c61d5479b86ae80c74c843258067098a129c13a953080c31b94374818880bf0114401405b889e0e8a02ac3330b55014e3198d56809f001c611404b9a921aaa023c04b009e497c26f94792652011c391882f0895013e87c80532ad6011c391882f00aa013c4089055017d0156029804b105e51e402387232ad6156c2bc90e480a7012ca3c80470e46014c022869c80a71c8c41790bf0f1d012e417872300aa1e3c088804b008e0c04335800702c2) (q (ReplayFast.packedGroup 6 0x3f45d88073058209ac03740fb8cca17bcb18400b801645f207ac00b22ed03ce00595bc819f002c36e40c3801616f2058c00b0b2d027600595808137002c9ee409780164e0204ac00b10dd0206005886880f3002c843405580aa395a039c2bb20e101be49585130a163af201acb770c66354a010c05f004200d40378db32c020622037c05f15f61c9402f8021006a011c19e9601157226844118b7313963d6c80284e509be312a01ccd510c662dd201ac035007201a657d802c807325e46cf40358f661ca402387ef12e9008602f80210f7a017c0108035067a1bac551882508461cb48aa87a10f3654941e7403580be01bc010803514c6368436f85ad006500d602f806f1a46008403c8daf006a368401c80730cfe355c3198b7b017a01a4a7284bb193901ce6d780351b4219fc6ab863316f602f403494e5193a0b7c2df81b1088901a6467894511861a9201cc06f1a462ae413180391396296c19889d2807301bc1318cff139500d60e289ca8043017c03780210072348c672803527264d7c6d780330e6200cc6d7868300d2255437f8531145d01a65ef834d11c211ac21991cb067d014e16b8ff4806b01bc5ef8ce5069a2acc03c8da104d6014c64e94e728be1b7c46788cb086610dc21a80331176254c42488e105fe3dc407a8a4f0e5e1d943c38daf0cfe00d437f40538dbe26fc019403980be008403c8053007201a403e86eb005a1d943728d9a80d301a422c813280d31bac016807d19be325c1a686e51b3658dc14580670866293a033d1bd2aad00e603c877d14ba0cf465e87b3069a015c0168061160631c438e868d1a3a098c13a828522fe1f543b28e8d1d7610cc40f949b007240aa029cbb90dd601f45eb402180be01e4037802107720ce419e402180be008419c8053005a1ecc41382f880a7014c5bd402180be00840338aa300e5019e1ea805e8043033c2d58c9d17be2ae441394e70dbe233c01989530faa01a46d78449083e3f54a8e8bc510321604108872f08ee56a403382cf004101e6003806f188a306400386eb0dca30f49af8c3e80df580419e872913b210941d3405f80f201bc692805f07b6368a03cc0791b6e01bc3058d2480f301bc69280791b4601f625f812880f300b437586e11b6a0a046d5406f80de262c6db406f800e311c03786f100ae00b437486ef1b6a327c38d8dab1b465304896406f8be20f144c48db680bf017c4bc8db680bf017c5be882f1121017e02f8bb31b6d017e3d88b7d1056205a02dc05b05e60bd471d405b9c460bc471240558102384a01cc5dd1fb100860de802101e500ae5cb8b930e662e6a011c76f2775002e01c8057005600e402a86e50de20fd402f806f001616b49af89cc8017002c037805f0056298c4f4400b8072002c02d802300de2c0c131805f00aa26440158439294a1cbc3c08e9b22fe044a037c05f00aa00e4005805b00461b941fa86eb132200ac4eb85ad287653a4566405f80aa00e4005805b00461b941fa86eb11c200ac1a68d6b08d610cc02f85cb1599017e01c800b0046238402d8055069a11ac2198d6b012e026c91688b90dca0fd401580750b96030a02dc0550046238401580390016025400389eb023228ac38e8a63138e0d342358433160604a4378917b04c6288c08384471349015602d805500b6011c51b405b804626444be88e10072002c7fd85f100b6506c31a9355043219ca02dc0390056016c1fa86e100de017c57d8acc80bf002c015846500fa00ac03c805f15f627a203cc02b15f6030a02fc03900be2c0a037c03900b60fd4370802b000e2b140178a632822278c02fc26300bd016e01c802311aa00ac02d8af3000e58dc017828b084d016e015871b088257344f480c30222011c5664055807200a4515402380560254011805500b629e4023806e80b725e401c4055804600e4317805b00aa25e4550405b804618bc0e280550c6626b202ac0b10055008e011809d00aa01e404b800b116e026c9168275050a18bc015809500b62abc2a28edf0c662f344de405b8c5e43e431980451359015601188b70016025c04d89d1245a011c5454023916e025c04d805b00aa016c45b800b0072025c04d8079284248b400389ff008a008a03cc62f13aa00ac319873f133d016e45b800b012e026c53c89d70c5e48b45508045158901564e8942101f500ae0168038801701e401581230016016a015c055007201e4091802a819f1f641f28836813b2c0c01c4055807201e402b85ab001600b402a810b1541017e04b809b0205015603c877d0072015c2d586f10dca0fd40038055005a025c04d941104c60344067811500be02744e6411580721b949af83f480ab046c502400b807201e408a85ab00aa107c005811f1589002e01c800b0dca0fd2005c039023a01e408a85ab00aa002c04a8125084216743ed812714161a2c14280871e2d049e01c8a2b159a1efc1be87e7005a1bc42f886930ee644eca7a8ad12ace054c31a872f051655fa092c03900f2045402a81230de20f643b9412380f2107c08fc0390f66404c38e802c823b01e420f8039022a16ac0038a05141e1ecc809411b80721f8c05a86f1025212fc4fa40cf80f200e401686e500d20fd204ec07511720bf202acb4900f1002e03c800b07c60154022805b8072016c4bb85aa80b72a843178a7880ab00e4015c0551589) (ReplayFast.packedGroup 6 0x660528055000a1ecc3f987b10ff20064523807e8033029400c805500361ecc3d8807f14da0da401986ef17c502963ce879b0daa25243fc879d000a0154815871100b20adc1578dfb1bc62ca40168059000a01548158df30f661ec441f91f71bde379c35186fd1b85016602c8055000a1fe481580a51651016602a801b0a32037200cc055003600143d9879d0f361ed4176805900320af454182af2a0e13bc0598aed1be102ce27d85071bdd016606d805901130b0472a405981b6022402c8055003602cc6fa80dd8a0e397a06dc08900b2015400d80a1149202ce02a80050ff202ca050c055000a1fe405080b3a056029641f855681430b04729805509fe006a02cc055003600143d987f91c1602847038b290ab6382424f8501098e01646ee40a180aa142c00d4089814e015400287f901122ca404140998a2602362858df48107006c3d987f91cbe142c28c8e5b010637c2044c0550036141c053805500361ecc3fc84fb09fe39746fa8083a82a120c02c8a1280ab5934002809300aa03ac06d80ed0c1a0fc448c8f0a80ab18347e58c5f0e821fcc02a8edb1e4d01563d087fb14124764044404f9e0e3852002c083000900262858e50800b00240028375004e0d843ce907f190a03ba002c04f001220f4504800520321962002c79d0f360012027c009009e1fcc04c964d190a0d64793870f08c5013e02a80090f3a1e6c3d087f3056a0aec4ca86d9009e13a479396312442440a02ac35906ce00243f980550c8a009c3314055801202641b383590142393c3d087fb014a105c05980dd001202643fd87a107c225bc046805481bb1ecc3d88a6f19d902ce3d88cd7087235da046c0090f3a55c4881808c80ab16ec3d987b5003612c4728941501662af4302805481671fec3d0896f0fe606bc793864f2c0d02963d080b281431e8405080a50167488401640a58f621e843fd8cb3191232dc1f08cb10e663964317948f23d23272050c7f30f6200c43228a3d0cc500160768004813300243d082a72ae901ae3b8806192763962004c0090f661ec4013806b00c201fa046c36706b204fa035c7b1001201ac3d9807f0c021e843fd8093190a10b462f954b0d860226432841480d700243d987b100d5020e30285e880c3181c04980dd2a962942004c027190a0024807838701122132004cc850012043c03087f30f620b040418e5300021aec01984cd005902262bf8f1081071754256400986e6020c1a2808906ea009c3d8809900660024788872f01420294303808d09590296371801a81431ecc3d88ced194e003c6e440999e221e74016862d0d9210f2046c1670f361e843fd879f1b624caa044c02706ea26dc78887f90fe62dcc3cd879f061e037c29d80fb0c0e4574059801a810701843d0957480c30adc03082b50c0e006c6f585191ca901860138fca809f1fec3fc8317107900fe3198072804710e41be8399119623842368633087223544708991208e0294235941b294a0cb4080863d01e9006e4c5801b005a008c041801b0052015c00d40238036015c0238023031200fc1a6801b000e02243df871d0d1a59743d9803116060184025826304ea02343f3804f133202648bf8c250cea424a04cc01b006210e469b8d0b0be618cc31787db16be0284010404f88ca239c468804e811b11944be89851196239c027d4e5034e54aa01fc01b000e008c0448189006200fc5814041a80201f201fc26304fe2e745e184790f022c2a011c007004625f4465869f011a59740208c0b29ca098c0af807327ea18bc59e803f1979010638e87b30d8d008e346801b0e3a012c34f8007011a1efc3f3917b004601d44c98041074e0f7c8484041806259748908edf24ce067a011c71d0f661b1c605401b809e409c5ae842501fa331c07481890206350c00d808300460d4c0da83c724f2419c69d8137043201044ab895b20a6239c832846d0ede31e2011c01b0106409c5ae83ad0e7e0d4a00dd02716ba040c6a180fd198e03a40c481c501320d4c12f873f003634ec3e195030e66008c63c4103884a0a4c19e40fda0ea0306419842b0182425a074c04506a5035e0f5828881530e4479240a18ef23ee47714069814206c44d484250f661c7435780d7097a0ba42088c10806303a40188069104a00b42d6816b0fc601fc41295fc806301a40748031001a2004010802d0de21bbc07e8d9e80d722f403f4031805a03a407e862f00ae00b403480a9000e01ac4bc8c811792357c615834d0fc601a401896370b960a2c219806681fb1ecc38e87ee81d3015c117800d0922011c0068975005a4e4c00686f1074d031e11785cc818b182422e40a98152209c1fd40a9818a08e426f80c50472209c0638449103a195405440c7904e08e421580c72616423c32a881501d203ba062c41f0892285406240c7866e130a062c489001a16ac24840a995fe031204dd4d9015101f6a52941b0aea10e41be88e711a2096c235846d29ca411c08081f7013501ce0358073267e335a039c05700d501be212826080d7262c66b806b19aa01bc3788cb880df01cc66b806f283e1e8c78c407380fa01be0378cd70052333a037c06f2c163342037c06b19aa1b7c667406b808e01ac4c58cd680d7333c03586e119a101ae0358cd7050200b2035c0c70f9e01ac0038cd3181a53f4633837d0fd232e40238ccf173e)))) (q (q (ReplayFast.packedGroup 6 0x238c4bf87e70bea3202004c399000b23244658fff11c226e440340038dce1bc401940018006024c00480050002000c3d9879d0f361ec403f82b90da9001600d80050032140c72940198036001401e850f1ca1001600080030f661e743cd87b1000a010c004807f0daa0ae472b40058032010c0008949000a1fe43f9878b0f661ec403f40198032000c3fc8521284e58e42ab40199e16000c3f981930ced00060018001032e0062021c093000500f600187b31365000600187b31caa000400d850b09fe39444d98e52800313d40028e411caa041400480030f661ec43c280190a42148c7298e510aca02142c58001121a0acc8618e2708e61a8c35980891b89006601380030ff61fcc3fc86791db619c40868ec91e7a0142001c00300130014b24400380b6010c02c817b032a061c10c83fd07d6015400c803d003600243d987f30f6a57f47858635009e000c018822f0d3207240738c80809f00149918e0f01f23834886804e8007000c02a803d0032010c02c8187032a1e14002932321de21544938e171cca16cc2ff405b807a006c02183eb07fa01cc3d987f30f6218ccafe8b4d00522d1202cc03d00b1015601e805500b3006c3f9913480ab010c1fe800500120b1c02a80091c6e001400c9323007a43bc42c89130b190156001804304321ec400c803d0036015402c83eb196501663d987b1000600f400d80190432010c02a8dc50f6a02d413183ab29ca036c46781950d6a2514ad7852e80ab1ecc018805701b6037c35c8ceb1b8e584c6524043800a00241654019803201540214019803200f4297801a80ab06546f54043807a010c6fa80091bca01b4001831f1bc2033c6fc801900360014165852f07d60ff40c18ddf03e6030c6fd910d1bda375c1d78c6a8087000c3c28df4803337d400187850ff600143fc8043007a37d400181050032377403280550012379418f835511822174463891300b20c54a7c80ab2c3a158c81e8dfb1be61acc9fc4059979e18cc05640558f660bb417888811bcd010e0218df50aa237cc2b180030012379418f803d0f0a53e2021c551003201943d987f90f6a0bb43af801904c612bc6fa8003001200143d987b10f6a0b2c3c2802d07d602d46ea8dc514e232ca01ec009000a0b1c27a87b3007a010c6f78df51506127427f8df08087023401ec519007a026472e403d8a3213d406e87b3001238dc00187f9093a20fc54196651c1638a435987ec8033002400c4003800a39246f48519000600143f98e41031e061c33c4003800a384402c801b0fe657f402180050006380c7088e491bd24c8c01e884f10f61ecc3da8055006208bc34c8b611902072c70f8e41032a05ec1fe8e4b1c3601cca6b81c880ab00147248de9264600f442a892700a9000e0028e111c9237a4991803d10aa249c001805900ab006c00285ff00a9016600d80050b6601563068e4a8007006c3f995fd0005010e00283eb1c81000e0028de91c924c8c01e884f2146002471887b31c820fac11782c700ba010c372889f000638ea021c7b30f621ed405a8d5f027a2e0a01ed0ef000a388472187b309ea1404722849d107e24b403d4009808600143d987b10f6a00247248017011200f4059805504d60bbc6e28e3d069a3fdc1f28cec80ab0014021803d05621fec3fc805b00d60c4201ece550013010c004805500c201ac3d9879b0fe61ec402c809f00fe02241f5803d053a0f3a030c05500860184035c3eb1fed0186004800500861fec3fc831100b71ecc3d8808917cd01560048005059900f67fb80050f3a1ec43fc82310e260152004c05b0086001415880a11c820ac40448519049e1e1403082ed007a00241828e4f1c0a0c841c440618f661fe43da957d2866157a004c4590f621ecc23487b50ff6104403082e301ae0022030c7b100d500f615887b101120a8c3ce87f9014a0fcc01e8060814b1feca4840a1849e010c3d087fb12c9016e02d82b11bd5016e02180890f621ecc0028de91bea1e146e28aeb0f6a005c08287fb0ff20b346f1805b128e09ac18c83110aa23fdc6f983bf0786158c6f68ddf064207fc03c40438086001405082b11c81010e0218005014237a4724851900361acc71292a510ae0a9c49e80e0808700140508de91c92146400d80ff0d661fec3fc877f1c9a1b3c7228529014a0ac471292a500862144903885d1c8e1544701831901ca016405540e58e1a3f42052c0051c82028635980a1014a1e043c28e670d9e397c283801b0a52001499180b30086477c90388511cc621742a891ae814b1acc05080a5054e036e27a80db01c31bdc37980df8fe657f411740db929e216469a40b39c520ac472a40a58f66006c04c85070a32397c72e913d0d9e20fc0328e671c16029471440a18f6637d43c280a10036026427f8def1be220fc89e86cf1bba01946fd8de3014b0c8c07b40a1814218346fb40a1804e1fcc2f8852d09c23b6c62f82a501dd02263ce87f90062015c01682311d9d020e36f80e080b7378c3518dee80b3001402d8e031bfe0bbc70040559276393471782ef1c7d006600282c6801318cc072400580aa001402c80090036020c00c857f033602646f740098582395402a80050032020c160857f0336002400d408380b201540448df11cbe0af405080828113015402c801b09fe02246fa401980b2006415b82b51bd5) (q (ReplayFast.packedGroup 6 0x45ec2288edf017d00164c58004802f1b9c00d40058002009c00240118e363d1a002c011005a00d40088007008600146718d9f1556310c00b8bdd04d6015c3778c9b0042510c58584792a1256ac1a3834b0402170c2ba80f2802f0014558801700ee00140218d9f00520042002c0110086001c01a80570dd61bc43728cdf192e30f40108d9b0f7e0df421c8693000a2f5c1a6952b00ce003c47188df05161cbc4bf88d71ffe26543f3825d1af100160088057006a1bc40108801007a098c0218007002200c402f805b00221ee402b86eb192e30f421c800529c9016e0088043006a1bac66f4043806a0044021805919c5010e008804300b6015c64d405b80220166378804fa726006a021c011008600c402f40438756004438e868d0096005c0e28007006a06fc21c80431556310c5ee8075011e238c4c9834b08da5294a0d821903ee1cbc2ba809d24a22264212804f04c6057c034855103d1013e3c99508808710e400887bf002e071400386e50086023c5d08c3f2a56003c50588e10e5e098c05140438022005c0e28007069a2e8403a89930f02529201ac011005a000484a8016802300040088db3004f1c947a3801680232ae400b80111b420714394802728aa00d425e8fb922f6024201ac027002e00446d09455038a00d43d5868f0d22024201ac011254e3682013c0111b424e4c0088da10d1a005c0e28bdf0e5200d455c80270d5e138c131804f19ca41f402a8c9d0936010a02ac4250716115c20a942305ce06bc077404f802e109400887771b41009e00080111b4212f4262801b0d1a005c0e28bdf006a2ae401388b100aa000c0038275188a0e7c7f88c9d0936013a02ac01128223682027c83319c9004600880378dda006a008c059004e1fd400b8425009e22dc55c801120fa595c01b93df17be290c05380b900aa339491687f1059e3ee40378a7708ae203202ac001004e1fd47818016806f005c008803727be2f7a01bc0591f9e005c01387f50022595c55c803700de02e45214037804e1fd400b801120fa016402788b71572185467286df0abe00cc0539521059e48b2008c059004e005c2128ab9098212e436f8fb900de00cc008805d00c20e9420880550e5e3a542a8803711f1015600080350982016436f8033157212e47dc801700de016c5ef805d00c20e941648d7d0f86004421988071332239c02a80c90c2901863498017084a106c8df81b11ff2343202ec04f1282016425786df0066016c5ef8011002e2ae426084b900de10cc7dc80270fea109434f803504c62204352952114ee1d643b480ef13320324473805480b7004400b8ab9098212e40378425017a0b8cb1e8681055247ba02cc017009e255401a8daf075a19fc39986ff0a62056a027c001009e2f7c376801b11c2005c01383ad0fea3c0c02ac0270fea2ae400b8ce5069a11ac3f884330b2a01ba027c007188a020c4708035002e10c405e872d009e0c5467f834506ca0aec1318ce5161611aca658c9c809f1cb400b80bd0dda006c04188e1006a0b3c17180b71b5e19fcb1189571286157c3968017017a2ae425784c109721a9401d82630362296ca379067068a53ec6724043800e311201bc425200e16e4828403580be2094013c001002e205ca768da0802f005c4c589ca802f015c01b83bd004e011c00b803100be051c4ba808f069a1b943f280d1006900e60808078806f00dc01c8057139500e61f48037806e04244e5403780020b4c013c22f0071005e003891a80170eac11788d900160eac11780311ce1002e1d58801005a002c38d8017068a009c01b828b01c61cbc3a9847904c6010cb16801a806f0df41a28439089a1492013c3ab005a08bc02780070016005c1a28c49105e228a00bc7bf001e1cbc552400b875608bc003804f087200b43df8017277a003c6b588e111c6237c465897f11ae3ffc7fd80270e7600dc0698201001500de58e86310cea30f2005c4390f7e0df458590652aae034cad388b3048a013408b800a804f0eac1178007002e35ac471897f1ff6235c47088cb11be1efc007872f277a013c21c802d0fc62e0c5608dbb016a50ec1be8b0b0272555c0698be5116609a4132832d0402002e77d800a802f013c21c802d0df6005c7fd8eb7131a52bc4bd8781064607dc2ba810111a601443a54017875608bc00384390f7e17c400b8027000a1e041a68145160e2e8c4cc906511ce07342364027875608bc6954017868a001c02783ab005a08bc3f180171b76035405a4017875600b41a28027000e10e440087bf0fc600143c081451332239c236821926c2098c33994e51e4637f400b8211168200da028c951126a025404b806d0761013e3598439005a1efc3f18007009e003c6b5872f11c6235c35c9557154a005a027c345000e1b941d5822f0fc6455c5c180b506fa10e43df804f0d7203c40e6888c809f1ba400d84390dca1efc9768bcb277626444c989990be20d1446588d711ce11b410c80070fc6455c05a906501a6024c1fc4043960608bc3f184f50dd211bc03f8ca104b233a200cc02d084a010c00c843308320b9c3728ca11002109420b84190efa28b4378801b009e316c4098380809f109426e81751f7213844ae401998d22eb41a687b900324eea021c1b5070100f62d4802c80331bc400d802d0efa1f8463487b90e5e1e04568846b191e) (ReplayFast.packedGroup 6 0x1f141be803d073620ccb25802e8043001c02180308007023c00680470e5200d4001935f0d164f9c01292a7010e45ec02580231b320084036809b0c9a1924af0954110161e9c24581bb080e260ca208d70808718cc042403f807e00f201cc08f001a01043198038806b00a43198088804b1a2c9af872901a24a9c9f3808722f6008c8158b29230e02bc74140238c8e008a001c8bf0006006a011c59d13361f6c03f8624803b1cb4034401983720056396827d1e4e0122007c99d002a00d4012806b0f8a006403b80230086007400281b504be0eb4022800900e20d342d7800f277a00cc397863526be48f431487a514810096011801d004a0012011c06100d6006400e8005000e0c3403a8077002a00d402c825f00ae276c011406180c2007400281b508620e2c3f5841b08aa0b7c4b9853d20ce41447ce401d8c5e01d2004c009003900ae004802a812700245354033801200ca048c0091061023e00489ca811b00246a6408980122e5a042c009186501de0048cf480eb00246b7407180123752035c009196101860048ae880b3002457240578012364a027c009191101360048bd0808700245f84041801235da01ec009169900e60048b9a806b00246ec403180122c92017c00916e100b60048b38805300246b9401982d2002441980191726009e00483ad29da007200cc009132d0056004800d25b100463138004801300540178057002a002401c800b88c2092403b4009805a00242a380148013002402b800b018d002600a802f001225e402b8010801300540b4803112f2005432e8d63004e333c5cf8d5f00ae3204005837d087210c40048137011100560168031002a1c74346804b003218bc0028029004301343fb802080531a340238a0b006900660188019002a011c6ba80590059006600a801907c601ca00cc02d002a011c0148018806b1cfc1d1401980ae41bc4c288e7002a597401387b90032098c13a86db225a010c5d480352a563dc400d81cd086604a42238b2c805300540238029009e015c01ac6f1190d00a62f8802700ea10e4471899308da506c10c86350ce500663858040802b009c018897900322f246b18a75007a333c02b8c81005a002c1be8439037e00d483785f10052357c1a6952b0dca4ef400a88e2805335640354019803200a403080570c66009c4bc8f6116610186013813d026e015c4bc8b310072002c049860d0cc100a62fc801b005225e43a0800b00c2173404985f1000e0fac0628a87005901862fa8979010a169a014c5f900361d0400585f9003617d44bc86330b4e1a1c5984027800e25e401380291cf900be32e827f00e100a602b802d0e3a1a340258029004e001c48d912109ce06449c9872f0bee010426582750c6a026a014c027006200a2013c007011a001c030802f00b225e42958027000e0236066830c80c320bc0304077950201dc0a493de811302f40f6407799fe08cc05e843103d21cb48f78a810ab61f5c563870d0d3501560f28a7300ed014638f8425031641f4b2b80548053001c73a40158f7e25fc83788d7087200b437d9047076a005423688df1ffe05142ba832d0b860804046401592fe41bc3df843911ae0ed42e182012b4e411c1d5802d0df601440078101063e022477d863b002a482445088a5206205640148121122a256200ac5c304020054126815921b6256443e8633108501464bf906f0f7e10e446b83b50b860804823802d0df60cb42ba80511ad6237c046c08d0c8224c443f90d11de902362ba832d0b860804309895904963a043758efb10d61a24454408981e618c407a40518aea0cb40808051232500263dc8008810b015c119822d047a08fc117800b145a00b401c82a10fc210f4552401d833224bc12f801d001a372200ecd87018233b43e1801d086610e43f58ca6803b10940da8acb010a18d4a16923d0f5a105c19d80890a923d6c00e4089a85e14c4a1682cf036a001c6e1858f28d23712042cacb084a06d40608ced000e313c40489911332232c4aa88e708da08640f3813720ca0e64653879506f61fac20d82cf010a115c2a48ea90e0a370a042c425036a4142040c41b20a20caa038c05700810006000807080ff0004129407d80021aa203dc0012ba901e60008f0280df00047e0406d80021b1a035c0010ae501a6000915480cf00047a3406580024bf2030c0012b85017e00094ce80bb0004918405b80021ffa026c0010d1a59748a981a50816094476f925a808744b46434041960600e60148010806b10e44bd89851ffe234c473807d294a506c0698d6b08da1d0c3a28201069603d2008c03d0036001c008800b0ca1004600880730033009c0164011837e00c40088a011802314461584390bf253dc86a898d179626140fb857511ce35ac080832301e900460008031005a00e42128041006a25ec4c28fff11a6010c654801900223292021c0310086358c013c73f004d010e7b0912d009a0df43df95a711ce52bc75b8439131a30ec03e8d6b208e15d419181f70d7e0a3c08080810162269a020c0010bf215cc3424039800200e42fc8fc10d0900e61768031006a25ec4c28fff11a6239c0218c8114ea358c1be8c8d00fa35aca5294af28360104823820105221d0c01c4043805a0f1c013403d800220cc9b8871f005900d68378e2a804f18bc00240218d1a1c74025965d010e))) (q (ReplayFast.packedGroup 5 0x1cdc03c8073069a16bc9dd86df009e10cc004838b082e06c42428016800b00640058005001b01e400f4005884a004c00280a9001e00443d6800d082e106c01d833b12b90046012802c800b000421280050f521eac3d18064800b004c2128011000a00b43d68081082d0046009842500b6000400a80111c5a19b430f801b083600847dc401b884a41440108f971f4d00560098001084a1eb420d904524c20b941d28f5b001207a42a886ae8027006c015400f802a008c0164001884a0074000400b884a01a2000c169005e06bc0d8800b082200c4007800100aa1c8400f86c3101a004a018c06f0062002c0e28009005e104400c872d017a33fc2ad82630c5e157c2988041095e4d72005c00b1e0a0b7c01780190c5e00bc0d8806f038a00240148445006d002e017801902d20e2c209800b0b260104039804f0c263d4c9de400b838a0e14005802f08260e2c1bd801902d2002401a89930072003c519872f0c5e010403994a5009d00e633f8cff04c60e5c464862f122e01043e2804e806b0e14005802f08260dec8298a9b072d00ae01580048027004c7b7400580320012018c0310c5e00a2018c019005f08cc83340058c520012016c62b000900ae29e8004804b151400240238a960012010c5410009006e3248004803306d400240158b460012006c5a50009002e00580b500de000a005c003001a002c00d400d801a1bb4004400d838a000e047800d0e5a449c00186cd001d000e047800d02d2000c01f872d224e0024011803505da008401c873300ba009400c8015009e1f141be84792a0610e4045826d04ce0c7c1a8946704de0b5200ac0b708460e2c01580151e96105c20d808d08660b3c2c8402b8b46017a00ac1b903761cb400a803b0a7a02ec2ad40198006003401280b70e5a017401c8023006a1ccc0478169007e449c004863300622644ac2802b005a1f0c1c5802f1e962a6403d81bb003100c639689550dda56a400d82cf18fa11847dc803b037640ea015c025001a00e401180350e6605a401f88072b0a10cc846802c804b000c0048023010600d2011cb9f001b008400180090126023c0068039008a00d4011838b066600fc1a68063004a00ac376808300360a0c01787c3277610cca7740258042000c00480230126023c0228035066600fc1a6826b001a1c7c2a2853f20960ecc2ad84af01b2029c20295a5059e1e5417b4023811e011401a802100060024049826b0072008c38f809100da126c01f40238072023c0228035001e1ccc0018009004a008c01b4025801e00e40478045006a1ccc00180090042013c23c80730e8200da011c0210072023c319802d08f2) (q (ReplayFast.packedGroup 2 0x34004826b0936013c1c5800f086610541678ff500a622e43ca8943075a56bc028400f80020134004826b069a11ac470894111960eb453e8050801b003c019807900e6019c0148007010a002c0208001009a003434593e704c609d424d804f071601f4065400f8002013403380290016010400684250f82) (ReplayFast.packedGroup 1 0x4c5800300020014317800680031fd4000871f004d001e0058001084a01340208007010a019c014807900e6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40937 : (runProg 6 (evenMask 217) (s40937,get4 s40937 0) p40937).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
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
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h64 h76 h84 h93 h102 h104 h106 h112 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u48 := (R u112 Z2454 112)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s40937 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3211,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u7 Z723 7),Z4289,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u76 Z1439 76),Z5321,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u112 Z2273 112),Z6054,(R u112 Z2273 112),(R u112 Z2273 112)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z3427,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u84 Z904 84),(R Z4572 u106 106),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1646,(R Z5467 u106 106),Z1646,Z1646⟩,⟨(R u57 Z2516 57),Z6735,(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R u7 Z342 7),Z3661,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1103,(R Z4927 u106 106),Z1103,Z1103⟩,⟨Z1825,(R Z5666 u106 106),Z1825,Z1825⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6858 u104 104),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u76 Z581 76),Z3861,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u57 Z1245 57),Z5043,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u71 Z2023 71),Z5802,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u52 Z2885 52),(R Z7418 u104 104),(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u126 Z3291 126),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z782 u48 48),Z4322,(R Z782 u48 48),(R Z782 u48 48)⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5360,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨Z2334,Z6346,Z2334,Z2334⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3500,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z947 84),Z4627,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u65 Z1694 65),Z5494,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u52 Z2564 52),Z6770,(R u52 Z2564 52),(R u52 Z2564 52)⟩⟩,⟨⟨(R u1 Z402 1),Z3725,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u7 Z1137 7),Z4948,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1853,Z5684,Z1853,Z1853⟩,⟨(R u126 Z2807 126),Z6889,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u76 Z597 76),Z4058,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1336,Z5200,Z1336,Z1336⟩,⟨(R u121 Z2125 121),Z5826,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2953 121),(R Z7547 u104 104),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3326,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u112 Z804 112),Z4422,(R u112 Z804 112),(R u112 Z804 112)⟩,⟨(R Z1574 u29 29),Z5393,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R Z2423 u48 48),(R Z6494 u28 28),(R Z2423 u48 48),(R Z2423 u48 48)⟩⟩,⟨⟨(R u7 Z304 7),Z3546,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z1013 84),Z4681,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u102 Z1751 102),Z5593,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2632,Z6805,Z2632,Z2632⟩⟩,⟨⟨(R Z462 u12 12),Z3776,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u71 Z1174 71),Z4982,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u102 Z1902 102),Z5706,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2840,Z6939,Z2840,Z2840⟩⟩,⟨⟨Z653,Z4115,Z653,Z653⟩,⟨Z1373,Z5256,Z1373,Z1373⟩,⟨Z2194,Z5857,Z2194,Z2194⟩,⟨(R u57 Z3029 57),Z7636,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3376,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z859,Z4494,Z859,Z859⟩,⟨Z1598,Z5415,Z1598,Z1598⟩,⟨Z2443,Z6650,Z2443,Z2443⟩⟩,⟨⟨(R u71 Z326 71),Z3615,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1056,Z4707,Z1056,Z1056⟩,⟨Z1797,Z5628,Z1797,Z1797⟩,⟨(R u52 Z2668 52),Z6823,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u76 Z522 76),Z3822,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u84 Z1215 84),(R Z5015 u106 106),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z1977,(R Z5777 u106 106),Z1977,Z1977⟩,⟨Z2859,(R Z7153 u104 104),Z2859,Z2859⟩⟩,⟨⟨Z692,Z4242,Z692,Z692⟩,⟨(R u84 Z1422 84),Z5291,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2234,Z5970,Z2234,Z2234⟩,⟨Z3069,(R (R Z7754 u28 28) u104 104),Z3069,Z3069⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z3234 u61 61) u64 64),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z739 71),Z4295,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u93 Z1476 93),Z5325,(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨(R u76 Z2278 76),Z6074,(R u76 Z2278 76),(R u76 Z2278 76)⟩⟩,⟨⟨(R u76 Z182 76),Z3443,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z915,(R Z4578 u106 106),Z915,Z915⟩,⟨Z1654,(R Z5471 u106 106),Z1654,Z1654⟩,⟨Z2530,Z6751,Z2530,Z2530⟩⟩,⟨⟨(R u71 Z362 71),Z3689,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1116,Z4932,Z1116,Z1116⟩,⟨Z1829,(R Z5670 u106 106),Z1829,Z1829⟩,⟨Z2757,Z6865,Z2757,Z2757⟩⟩,⟨⟨(R u76 Z585 76),Z3868,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u121 Z1271 121),Z5047,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2054 u38 38) u48 48),Z5806,(R (R Z2054 u38 38) u48 48),(R (R Z2054 u38 38) u48 48)⟩,⟨(R (R Z2925 u104 104) u116 116),(R (R Z7448 u28 28) u104 104),(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u126 Z3301 126),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u112 Z788 112),Z4338,(R u112 Z788 112),(R u112 Z788 112)⟩,⟨(R u126 Z1541 126),(R Z5374 u106 106),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6382 u104 104),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩⟩,⟨⟨(R Z269 u38 38),Z3506,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z958,Z4635,Z958,Z958⟩,⟨(R u65 Z1701 65),Z5498,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2607 u116 116),Z6776,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u65 Z422 65),Z3732,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1145 7),Z4953,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z1867 u104 104) u116 116),Z5694,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u126 (R u102 Z2815 102) 126),Z6893,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨Z621,Z4074,Z621,Z621⟩,⟨Z1340,(R Z5212 u106 106),Z1340,Z1340⟩,⟨(R u46 Z2137 46),Z5830,(R u46 Z2137 46),(R u46 Z2137 46)⟩,⟨(R u121 Z2961 121),(R Z7588 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3335,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u1 Z823 1),Z4452,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u93 Z1583 93),Z5403,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u112 Z2429 112),(R Z6514 u104 104),(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨(R u7 Z310 7),Z3563,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R u84 Z1020 84) u116 116),Z4687,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1765,Z5597,Z1765,Z1765⟩,⟨Z2655,Z6809,Z2655,Z2655⟩⟩,⟨⟨(R u76 Z477 76),Z3787,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1191,Z4987,Z1191,Z1191⟩,⟨Z1911,(R Z5757 u106 106),Z1911,Z1911⟩,⟨Z2847,(R Z6961 u28 28),Z2847,Z2847⟩⟩,⟨⟨(R u46 Z661 46),Z4203,(R u46 Z661 46),(R u46 Z661 46)⟩,⟨Z1378,(R Z5271 u106 106),Z1378,Z1378⟩,⟨Z2210,Z5862,Z2210,Z2210⟩,⟨(R u57 Z3033 57),(R Z7668 u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3385,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z881,Z4503,Z881,Z881⟩,⟨(R (R Z1627 u28 28) u30 30),Z5437,(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨(R u112 Z2486 112),Z6713,(R u112 Z2486 112),(R u112 Z2486 112)⟩⟩,⟨⟨(R u71 Z330 71),Z3620,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u93 Z1067 93),Z4716,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z1808,Z5638,Z1808,Z1808⟩,⟨(R u52 Z2674 52),Z6838,(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨(R u76 Z529 76),Z3827,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u84 Z1221 84),(R Z5019 u106 106),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u7 Z1987 7),(R Z5781 u106 106),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2864,(R Z7197 u104 104),Z2864,Z2864⟩⟩,⟨⟨(R Z702 u110 110),Z4251,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1427,Z5304,Z1427,Z1427⟩,⟨Z2238,Z5986,Z2238,Z2238⟩,⟨(R Z3118 u116 116),(R Z7798 u104 104),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3255,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z746 71),Z4300,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u93 Z1487 93),Z5348,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2295,Z6126,Z2295,Z2295⟩⟩,⟨⟨(R u84 Z186 84),Z3449,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z935,(R Z4583 u106 106),Z935,Z935⟩,⟨Z1658,Z5478,Z1658,Z1658⟩,⟨(R u121 Z2542 121),Z6758,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z368 71),Z3694,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1124,Z4937,Z1124,Z1124⟩,⟨Z1833,Z5675,Z1833,Z1833⟩,⟨(R Z2766 u125 125),Z6871,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u76 Z589 76),Z3882,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5051,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u57 Z2086 57),Z5811,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2939 57),Z7503,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u126 Z3305 126),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u76 Z796 76),Z4351,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u126 Z1546 126),(R Z5379 u106 106),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6406,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩⟩,⟨⟨Z287,Z3522,Z287,Z287⟩,⟨(R u84 Z998 84),Z4640,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1726,Z5504,Z1726,Z1726⟩,⟨(R Z2612 u116 116),(R Z6788 u104 104),(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u65 Z430 65),Z3753,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1158 71),Z4960,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1871,Z5698,Z1871,Z1871⟩,⟨Z2826,Z6897,Z2826,Z2826⟩⟩,⟨⟨(R u93 Z631 93),Z4099,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R Z1362 u28 28),(R Z5237 u106 106),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u46 Z2147 46),Z5834,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7592 u28 28) u104 104),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3352,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z843 65),(R Z4476 u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1588,Z5407,Z1588,Z1588⟩,⟨(R u112 Z2433 112),(R Z6538 u28 28),(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨(R u7 Z317 7),Z3570,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1027,Z4696,Z1027,Z1027⟩,⟨Z1779,(R Z5612 u106 106),Z1779,Z1779⟩,⟨Z2659,(R Z6813 u104 104),Z2659,Z2659⟩⟩,⟨⟨(R Z491 u106 106),Z3800,(R Z491 u106 106),(R Z491 u106 106)⟩,⟨Z1202,Z4993,Z1202,Z1202⟩,⟨(R u102 Z1957 102),(R Z5762 u106 106),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2851,Z6988,Z2851,Z2851⟩⟩,⟨⟨(R u46 Z670 46),(R Z4215 u106 106),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1386,(R Z5275 u106 106),Z1386,Z1386⟩,⟨Z2220,Z5867,Z2220,Z2220⟩,⟨(R u121 Z3047 121),(R Z7713 u104 104),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3412,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z891 84),(R Z4554 u106 106),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5446,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u112 (R (R Z2501 u104 104) u110 110) 112),Z6719,(R u112 (R (R Z2501 u104 104) u110 110) 112),(R u112 (R (R Z2501 u104 104) u110 110) 112)⟩⟩,⟨⟨Z334,Z3637,Z334,Z334⟩,⟨Z1079,Z4724,Z1079,Z1079⟩,⟨Z1816,Z5644,Z1816,Z1816⟩,⟨(R u52 Z2683 52),(R (R Z6843 u28 28) u104 104),(R u52 Z2683 52),(R u52 Z2683 52)⟩⟩,⟨⟨(R u76 Z573 76),Z3835,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u84 Z1225 84),Z5027,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u7 Z1995 7),(R Z5785 u106 106),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2872,(R Z7273 u104 104),Z2872,Z2872⟩⟩,⟨⟨(R u7 Z707 7),Z4264,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u84 Z1431 84),Z5308,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2242,Z6002,Z2242,Z2242⟩,⟨(R Z3123 u116 116),Z7839,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3259 u125 125),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z758,Z4308,Z758,Z758⟩,⟨(R (R u93 Z1497 93) u125 125),Z5355,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R u46 Z2304 46),Z6166,(R u46 Z2304 46),(R u46 Z2304 46)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3472,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z942 u20 20),Z4610,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u1 Z1672 1),Z5484,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2550 121),Z6766,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u1 Z392 1),Z3708,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1128,Z4943,Z1128,Z1128⟩,⟨(R u52 Z1837 52),Z5679,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R Z2771 u125 125),Z6885,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u76 Z593 76),Z3886,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5055,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2099 57),Z5816,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7516,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3319,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u112 Z800 112),Z4362,(R u112 Z800 112),(R u112 Z800 112)⟩,⟨Z1560,Z5387,Z1560,Z1560⟩,⟨Z2413,Z6446,Z2413,Z2413⟩⟩,⟨⟨(R u102 Z291 102),Z3530,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u84 Z1004 84),Z4644,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u102 Z1739 102),(R Z5588 u106 106),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R u52 Z2620 52),Z6797,(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨Z446,Z3763,Z446,Z446⟩,⟨(R u71 Z1167 71),Z4964,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z1895 u38 38),Z5702,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨Z2832,(R Z6922 u28 28),Z2832,Z2832⟩⟩,⟨⟨(R u93 Z641 93),Z4106,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R Z1366 u28 28),Z5250,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2160 u58 58),Z5853,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u57 Z3019 57),Z7612,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3359,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z851 65),Z4480,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u93 Z1592 93),Z5411,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2438,(R Z6566 u28 28),Z2438,Z2438⟩⟩,⟨⟨(R u71 Z321 71),Z3579,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1047 u29 29),Z4700,(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨Z1791,(R Z5616 u106 106),Z1791,Z1791⟩,⟨(R Z2663 u116 116),Z6818,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R Z515 u12 12),Z3806,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u84 Z1209 84),Z4998,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R (R u102 Z1972 102) u104 104) u110 110),(R Z5767 u106 106),(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R (R u102 Z1972 102) u104 104) u110 110)⟩,⟨Z2855,(R Z7058 u28 28),Z2855,Z2855⟩⟩,⟨⟨Z683,Z4235,Z683,Z683⟩,⟨Z1390,Z5287,Z1390,Z1390⟩,⟨Z2228,Z5871,Z2228,Z2228⟩,⟨(R u121 Z3057 121),(R Z7734 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩⟩,⟨⟨⟨Z141,Z3420,Z141,Z141⟩,⟨Z897,(R Z4567 u106 106),Z897,Z897⟩,⟨Z1638,Z5452,Z1638,Z1638⟩,⟨(R u112 (R (R Z2506 u104 104) u110 110) 112),Z6725,(R u112 (R (R Z2506 u104 104) u110 110) 112),(R u112 (R (R Z2506 u104 104) u110 110) 112)⟩⟩,⟨⟨(R u7 Z338 7),Z3645,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z4732,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1820,Z5650,Z1820,Z1820⟩,⟨(R u52 (R Z2692 u20 20) 52),Z6849,(R u52 (R Z2692 u20 20) 52),(R u52 (R Z2692 u20 20) 52)⟩⟩,⟨⟨(R u76 Z577 76),Z3854,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1232,Z5033,Z1232,Z1232⟩,⟨(R u71 Z2018 71),Z5790,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2876,Z7352,Z2876,Z2876⟩⟩,⟨⟨(R u7 Z716 7),(R Z4274 u106 106),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u84 Z1435 84),Z5315,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2256,Z6018,Z2256,Z2256⟩,(R u126 Z3204 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3231,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z725 7),Z4290,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u84 (R u76 Z1440 76) 84),Z5322,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R u112 Z2274 112),Z6058,(R u112 Z2274 112),(R u112 Z2274 112)⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),Z3428,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u84 Z905 84),(R Z4574 u106 106),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1650,(R Z5468 u106 106),Z1650,Z1650⟩,⟨(R u57 Z2518 57),Z6741,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 Z343 7),Z3663,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1105,Z4928,Z1105,Z1105⟩,⟨(R u52 Z1826 52),(R Z5667 u106 106),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6860,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u76 Z582 76),Z3862,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u121 Z1265 121),Z5044,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2051 u38 38) u48 48),Z5803,(R (R Z2051 u38 38) u48 48),(R (R Z2051 u38 38) u48 48)⟩,⟨Z2888,(R Z7444 u28 28),Z2888,Z2888⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u126 Z3292 126),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z783 u12 12) u48 48),Z4323,(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5361,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2336,Z6354,Z2336,Z2336⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3501,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z948 84),Z4628,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u65 Z1695 65),Z5495,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u52 Z2576 52),Z6771,(R u52 Z2576 52),(R u52 Z2576 52)⟩⟩,⟨⟨(R u65 Z415 65),Z3726,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1139 7),Z4949,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1859,Z5685,Z1859,Z1859⟩,⟨(R u126 Z2809 126),Z6890,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u76 Z598 76),Z4062,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1337,Z5202,Z1337,Z1337⟩,⟨(R u121 Z2126 121),Z5827,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2955 121),(R Z7568 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3327,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z811,(R Z4430 u106 106),Z811,Z811⟩,⟨(R u93 Z1580 93),Z5394,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2426 u48 48),Z6502,(R Z2426 u48 48),(R Z2426 u48 48)⟩⟩,⟨⟨(R u7 Z305 7),Z3547,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u84 Z1017 84),Z4682,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1754,Z5594,Z1754,Z1754⟩,⟨Z2639,Z6806,Z2639,Z2639⟩⟩,⟨⟨(R u76 Z467 76),Z3778,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u71 Z1175 71),Z4983,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u102 Z1903 102),Z5707,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨Z2842,Z6950,Z2842,Z2842⟩⟩,⟨⟨Z654,Z4116,Z654,Z654⟩,⟨Z1375,Z5257,Z1375,Z1375⟩,⟨Z2196,Z5858,Z2196,Z2196⟩,⟨(R u57 Z3030 57),Z7639,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3380,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z864,Z4495,Z864,Z864⟩,⟨Z1604,Z5416,Z1604,Z1604⟩,⟨Z2444,(R Z6654 u104 104),Z2444,Z2444⟩⟩,⟨⟨(R u71 Z327 71),Z3616,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u93 Z1058 93),Z4708,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z1799,Z5629,Z1799,Z1799⟩,⟨(R u52 Z2669 52),Z6826,(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨(R u76 Z523 76),Z3823,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1217,(R Z5016 u106 106),Z1217,Z1217⟩,⟨(R u7 Z1981 7),(R Z5778 u106 106),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2860,Z7182,Z2860,Z2860⟩⟩,⟨⟨Z695,Z4243,Z695,Z695⟩,⟨(R u76 Z1423 76),Z5298,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2235,Z5974,Z2235,Z2235⟩,⟨Z3071,(R Z7765 u28 28),Z3071,Z3071⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3245,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u71 Z740 71),Z4296,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u93 Z1481 93),Z5340,(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨(R u112 Z2285 112),(R Z6082 u104 104),(R u112 Z2285 112),(R u112 Z2285 112)⟩⟩,⟨⟨(R u84 Z183 84),Z3445,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z917,(R Z4579 u106 106),Z917,Z917⟩,⟨Z1655,(R Z5472 u106 106),Z1655,Z1655⟩,⟨(R u121 Z2535 121),Z6752,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z363 71),Z3690,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1119,Z4933,Z1119,Z1119⟩,⟨(R u52 Z1830 52),(R Z5671 u106 106),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨Z2758,Z6866,Z2758,Z2758⟩⟩,⟨⟨(R u76 Z586 76),Z3875,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5048,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R Z2055 u48 48),Z5808,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R Z2926 u116 116),(R Z7452 u28 28),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u126 (R u112 Z3302 112) 126),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u76 Z790 76),Z4347,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u126 Z1542 126),(R Z5376 u106 106),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6386,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩⟩,⟨⟨(R Z270 u38 38),Z3517,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z961,Z4637,Z961,Z961⟩,⟨(R u65 Z1703 65),Z5500,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2608 u116 116),Z6780,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u65 Z424 65),Z3738,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1146 7),Z4954,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z1868 u116 116),Z5695,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u126 Z2816 126),Z6894,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R Z623 u29 29),(R Z4083 u106 106),(R Z623 u29 29),(R Z623 u29 29)⟩,⟨Z1341,Z5214,Z1341,Z1341⟩,⟨Z2140,Z5831,Z2140,Z2140⟩,⟨(R u121 Z2962 121),(R Z7589 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3339,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u1 Z825 1),Z4463,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1584,Z5404,Z1584,Z1584⟩,⟨(R u112 Z2430 112),Z6518,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨(R u7 Z314 7),Z3564,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R u84 Z1021 84) u116 116),Z4688,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1767,(R Z5608 u106 106),Z1767,Z1767⟩,⟨Z2656,Z6810,Z2656,Z2656⟩⟩,⟨⟨(R u76 Z478 76),Z3793,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1196,Z4988,Z1196,Z1196⟩,⟨Z1914,(R Z5758 u106 106),Z1914,Z1914⟩,⟨Z2848,Z6973,Z2848,Z2848⟩⟩,⟨⟨Z663,Z4204,Z663,Z663⟩,⟨Z1379,(R Z5272 u106 106),Z1379,Z1379⟩,⟨Z2212,Z5863,Z2212,Z2212⟩,⟨(R u57 Z3034 57),(R Z7690 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3386,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z882,Z4506,Z882,Z882⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5440,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u112 Z2487 112),Z6715,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨(R u71 Z331 71),Z3632,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1072,Z4721,Z1072,Z1072⟩,⟨Z1813,Z5640,Z1813,Z1813⟩,⟨(R u52 Z2677 52),(R Z6839 u28 28),(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨Z531,Z3829,Z531,Z531⟩,⟨Z1222,(R Z5020 u106 106),Z1222,Z1222⟩,⟨(R u7 Z1990 7),(R Z5782 u106 106),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2865,Z7201,Z2865,Z2865⟩⟩,⟨⟨(R Z703 u110 110),Z4255,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u84 (R u76 Z1428 76) 84),Z5305,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨Z2239,(R Z5990 u28 28),Z2239,Z2239⟩,⟨(R Z3119 u116 116),Z7822,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3256,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z748 71),Z4303,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u93 Z1490 93),Z5350,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u46 Z2296 46),(R Z6130 u28 28),(R u46 Z2296 46),(R u46 Z2296 46)⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),Z3469,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨(R Z938 u20 20),(R Z4584 u106 106),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1659,Z5479,Z1659,Z1659⟩,⟨(R u121 Z2544 121),(R Z6759 u104 104),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R Z386 u104 104),Z3696,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1125,Z4939,Z1125,Z1125⟩,⟨(R u52 Z1834 52),Z5676,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R Z2767 u125 125),(R Z6874 u104 104),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u76 Z590 76),Z3883,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5052,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u57 Z2089 57),Z5812,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2941 57),Z7506,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u126 (R u112 Z3306 112) 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u112 (R u76 Z797 76) 112),Z4352,(R u112 (R u76 Z797 76) 112),(R u112 (R u76 Z797 76) 112)⟩,⟨Z1553,(R Z5380 u106 106),Z1553,Z1553⟩,⟨(R u62 (R u46 Z2367 46) 62),(R Z6410 u28 28),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩⟩,⟨⟨(R u102 Z288 102),Z3524,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u84 Z999 84),Z4641,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1734 u38 38),Z5506,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2613,Z6793,Z2613,Z2613⟩⟩,⟨⟨(R u65 Z431 65),Z3754,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1161 71),Z4961,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1885,Z5699,Z1885,Z1885⟩,⟨Z2827,Z6898,Z2827,Z2827⟩⟩,⟨⟨Z632,Z4100,Z632,Z632⟩,⟨(R Z1363 u28 28),Z5239,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u46 Z2149 46),Z5835,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7593 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3353,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z845 65),Z4477,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1589,Z5408,Z1589,Z1589⟩,⟨(R u112 Z2434 112),(R Z6542 u28 28),(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨(R u71 Z318 71),Z3572,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1030,Z4697,Z1030,Z1030⟩,⟨Z1787,(R Z5613 u106 106),Z1787,Z1787⟩,⟨(R Z2660 u116 116),Z6814,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z493,Z3801,Z493,Z493⟩,⟨(R Z1203 u20 20),Z4994,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u102 Z1960 102),(R Z5763 u106 106),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2852,Z6991,Z2852,Z2852⟩⟩,⟨⟨Z679,Z4222,Z679,Z679⟩,⟨Z1387,(R Z5276 u106 106),Z1387,Z1387⟩,⟨Z2222,Z5868,Z2222,Z2222⟩,⟨(R u121 Z3048 121),Z7717,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3413,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z892 84),(R Z4556 u106 106),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1633,Z5448,Z1633,Z1633⟩,⟨(R u112 (R (R Z2502 u104 104) u110 110) 112),Z6720,(R u112 (R (R Z2502 u104 104) u110 110) 112),(R u112 (R (R Z2502 u104 104) u110 110) 112)⟩⟩,⟨⟨(R u7 Z335 7),Z3641,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1082,Z4727,Z1082,Z1082⟩,⟨Z1817,Z5645,Z1817,Z1817⟩,⟨(R u52 (R Z2689 u20 20) 52),(R Z6844 u28 28),(R u52 (R Z2689 u20 20) 52),(R u52 (R Z2689 u20 20) 52)⟩⟩,⟨⟨(R u76 Z574 76),Z3837,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u84 Z1226 84),Z5028,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u7 Z1996 7),(R Z5786 u106 106),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2873,(R Z7297 u28 28),Z2873,Z2873⟩⟩,⟨⟨(R u7 Z710 7),Z4266,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u76 Z1432 76),Z5310,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2244,Z6006,Z2244,Z2244⟩,⟨(R u126 Z3200 126),(R Z7845 u104 104),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3260 u125 125),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z779 u12 12),Z4311,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R (R u93 Z1498 93) u125 125),Z5357,(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨Z2310,Z6190,Z2310,Z2310⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3475,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z943,Z4612,Z943,Z943⟩,⟨(R u1 Z1677 1),Z5485,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u121 Z2551 121),Z6767,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u1 Z395 1),Z3716,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1129,Z4944,Z1129,Z1129⟩,⟨(R u52 Z1838 52),Z5681,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u126 Z2800 126),Z6886,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u76 Z594 76),Z3955,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5056,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2105,Z5823,Z2105,Z2105⟩,⟨(R u121 Z2949 121),Z7518,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3321,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u76 Z801 76),Z4363,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1562,Z5388,Z1562,Z1562⟩,⟨Z2415,Z6450,Z2415,Z2415⟩⟩,⟨⟨(R u102 Z292 102),Z3531,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u84 Z1007 84),Z4675,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1741,Z5589,Z1741,Z1741⟩,⟨(R u52 Z2623 52),Z6799,(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨Z450,Z3767,Z450,Z450⟩,⟨(R u71 Z1169 71),Z4965,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1897,Z5703,Z1897,Z1897⟩,⟨Z2834,Z6925,Z2834,Z2834⟩⟩,⟨⟨(R u93 Z644 93),Z4107,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1369,Z5252,Z1369,Z1369⟩,⟨Z2189,Z5854,Z2189,Z2189⟩,⟨(R u57 Z3020 57),(R Z7613 u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3372,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z853 65),Z4482,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u93 Z1594 93),Z5412,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2439,Z6602,Z2439,Z2439⟩⟩,⟨⟨(R u71 Z322 71),Z3611,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1049 u29 29),Z4702,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1793,Z5619,Z1793,Z1793⟩,⟨(R Z2664 u116 116),(R Z6819 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R Z517 u12 12),Z3809,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1210,Z4999,Z1210,Z1210⟩,⟨(R (R (R u102 Z1974 102) u104 104) u110 110),(R Z5774 u106 106),(R (R (R u102 Z1974 102) u104 104) u110 110),(R (R (R u102 Z1974 102) u104 104) u110 110)⟩,⟨Z2856,Z7061,Z2856,Z2856⟩⟩,⟨⟨Z686,Z4236,Z686,Z686⟩,⟨Z1391,Z5288,Z1391,Z1391⟩,⟨Z2230,Z5872,Z2230,Z2230⟩,⟨(R u121 Z3058 121),(R Z7748 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3422,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u84 Z901 84),(R Z4568 u106 106),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1640,Z5453,Z1640,Z1640⟩,⟨Z2507,(R Z6726 u104 104),Z2507,Z2507⟩⟩,⟨⟨(R u7 Z339 7),Z3647,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z4922,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u52 Z1821 52),Z5652,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z2719,Z6850,Z2719,Z2719⟩⟩,⟨⟨(R u76 Z578 76),Z3858,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1235,Z5034,Z1235,Z1235⟩,⟨(R u71 Z2019 71),Z5793,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2877,Z7369,Z2877,Z2877⟩⟩,⟨⟨(R u7 Z719 7),(R Z4275 u106 106),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u76 Z1436 76),(R Z5317 u106 106),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R (R Z2264 u12 12) u48 48),Z6026,(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,(R u126 Z3206 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3232 u61 61) u64 64),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z733 71),Z4291,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u93 Z1474 93),Z5323,(R u93 Z1474 93),(R u93 Z1474 93)⟩,⟨(R u112 (R u76 Z2275 76) 112),(R Z6062 u28 28),(R u112 (R u76 Z2275 76) 112),(R u112 (R u76 Z2275 76) 112)⟩⟩,⟨⟨(R u84 Z179 84),Z3430,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z906 84),(R Z4575 u106 106),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1652,(R Z5469 u106 106),Z1652,Z1652⟩,⟨(R u57 Z2521 57),(R Z6743 u104 104),(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u7 Z344 7),Z3665,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1108,Z4929,Z1108,Z1108⟩,⟨Z1827,(R Z5668 u106 106),Z1827,Z1827⟩,⟨(R (R Z2744 u54 54) u61 61),Z6863,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u76 Z583 76),Z3864,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u121 (R u93 Z1268 93) 121),Z5045,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R (R Z2052 u38 38) u48 48),Z5804,(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨(R u52 Z2897 52),(R Z7446 u28 28),(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u126 (R u112 Z3293 112) 126),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z784 u12 12) u48 48),Z4324,(R (R Z784 u12 12) u48 48),(R (R Z784 u12 12) u48 48)⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5362,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6358,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3503,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z950 84),Z4631,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u65 Z1698 65),Z5496,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6772,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u65 Z418 65),Z3727,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1141 7),Z4950,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z1865 u104 104) u116 116),Z5686,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u126 (R u102 Z2812 102) 126),(R Z6891 u28 28),(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨Z599,Z4063,Z599,Z599⟩,⟨Z1338,Z5204,Z1338,Z1338⟩,⟨(R u121 Z2128 121),Z5828,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2956 121),(R Z7578 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3328,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u1 Z814 1),Z4447,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u93 Z1581 93),Z5395,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2427,Z6506,Z2427,Z2427⟩⟩,⟨⟨(R u7 Z306 7),Z3550,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R u84 Z1018 84) u116 116),Z4683,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u102 Z1757 102),Z5595,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2651,Z6807,Z2651,Z2651⟩⟩,⟨⟨(R u76 Z469 76),Z3780,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1182,Z4985,Z1182,Z1182⟩,⟨(R u102 Z1905 102),(R Z5753 u106 106),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2843,Z6953,Z2843,Z2843⟩⟩,⟨⟨(R u46 Z656 46),Z4191,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1376,(R Z5268 u106 106),Z1376,Z1376⟩,⟨Z2198,Z5860,Z2198,Z2198⟩,⟨(R u57 Z3031 57),Z7642,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3382,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z869,Z4501,Z869,Z869⟩,⟨Z1606,Z5417,Z1606,Z1606⟩,⟨Z2446,(R Z6674 u104 104),Z2446,Z2446⟩⟩,⟨⟨(R u71 Z328 71),Z3617,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u93 Z1060 93),Z4713,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z1803,Z5630,Z1803,Z1803⟩,⟨(R u52 Z2671 52),Z6832,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨(R u76 Z525 76),Z3824,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u84 Z1219 84),(R Z5017 u106 106),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u7 Z1984 7),(R Z5779 u106 106),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2862,Z7195,Z2862,Z2862⟩⟩,⟨⟨(R Z700 u110 110),Z4247,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u84 Z1425 84),Z5300,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2236,Z5978,Z2236,Z2236⟩,⟨(R u52 Z3079 52),(R Z7777 u104 104),(R u52 Z3079 52),(R u52 Z3079 52)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3246,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u71 Z742 71),Z4298,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u93 Z1484 93),(R Z5342 u106 106),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u112 (R u76 Z2286 76) 112),Z6102,(R u112 (R u76 Z2286 76) 112),(R u112 (R u76 Z2286 76) 112)⟩⟩,⟨⟨(R u84 (R u76 Z184 76) 84),Z3446,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨Z928,(R Z4580 u106 106),Z928,Z928⟩,⟨Z1656,Z5473,Z1656,Z1656⟩,⟨(R u121 Z2538 121),Z6756,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u71 Z365 71),Z3691,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1121,Z4934,Z1121,Z1121⟩,⟨Z1831,Z5672,Z1831,Z1831⟩,⟨Z2761,Z6868,Z2761,Z2761⟩⟩,⟨⟨(R u76 Z587 76),Z3880,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u121 Z1276 121),Z5049,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2056 u38 38) u48 48),Z5809,(R (R Z2056 u38 38) u48 48),(R (R Z2056 u38 38) u48 48)⟩,⟨(R Z2928 u104 104),(R Z7469 u104 104),(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u126 Z3303 126),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u112 (R u76 Z791 76) 112),Z4348,(R u112 (R u76 Z791 76) 112),(R u112 (R u76 Z791 76) 112)⟩,⟨(R u126 Z1544 126),(R Z5377 u106 106),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2347 u125 125),Z6390,(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨(R Z271 u38 38),Z3519,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z969,Z4638,Z969,Z969⟩,⟨(R u65 Z1704 65),Z5501,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2610 u116 116),(R Z6783 u28 28),(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u65 Z427 65),Z3750,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1148 7),(R Z4956 u106 106),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z1869 u104 104) u116 116),Z5696,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u126 (R u102 Z2818 102) 126),Z6895,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R Z625 u29 29),Z4091,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1355,Z5216,Z1355,Z1355⟩,⟨(R u46 Z2141 46),Z5832,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u121 Z2963 121),(R Z7590 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3341,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u1 Z827 1),Z4464,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1585,Z5405,Z1585,Z1585⟩,⟨(R u112 Z2431 112),Z6530,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨(R u7 Z315 7),Z3566,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R u84 Z1022 84) u116 116),Z4691,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1770,(R Z5609 u106 106),Z1770,Z1770⟩,⟨Z2657,Z6811,Z2657,Z2657⟩⟩,⟨⟨(R u76 Z480 76),Z3795,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1197,Z4989,Z1197,Z1197⟩,⟨Z1923,(R Z5759 u106 106),Z1923,Z1923⟩,⟨Z2849,Z6978,Z2849,Z2849⟩⟩,⟨⟨(R u46 Z665 46),Z4207,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1384,(R Z5273 u106 106),Z1384,Z1384⟩,⟨Z2213,Z5864,Z2213,Z2213⟩,⟨(R u121 Z3045 121),(R Z7696 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3388,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z884,Z4508,Z884,Z884⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5444 u106 106),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u112 Z2490 112),Z6717,(R u112 Z2490 112),(R u112 Z2490 112)⟩⟩,⟨⟨(R u71 Z332 71),Z3633,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1076,Z4722,Z1076,Z1076⟩,⟨Z1814,Z5641,Z1814,Z1814⟩,⟨(R u52 Z2678 52),(R Z6841 u28 28),(R u52 Z2678 52),(R u52 Z2678 52)⟩⟩,⟨⟨Z535,Z3830,Z535,Z535⟩,⟨Z1223,Z5023,Z1223,Z1223⟩,⟨(R u7 Z1992 7),(R Z5783 u106 106),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2868,(R Z7217 u28 28),Z2868,Z2868⟩⟩,⟨⟨(R Z704 u110 110),Z4262,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u84 Z1429 84),Z5306,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2240,Z5994,Z2240,Z2240⟩,⟨Z3120,(R Z7823 u104 104),Z3120,Z3120⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3257,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z749 71),Z4304,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R u93 Z1495 93) u125 125),(R Z5353 u106 106),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨(R u46 Z2297 46),Z6134,(R u46 Z2297 46),(R u46 Z2297 46)⟩⟩,⟨⟨Z194,Z3470,Z194,Z194⟩,⟨(R Z940 u20 20),(R Z4586 u106 106),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u1 Z1663 1),Z5480,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2547 121),Z6761,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z387,Z3699,Z387,Z387⟩,⟨Z1126,Z4940,Z1126,Z1126⟩,⟨(R u52 Z1835 52),Z5677,(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R Z2769 u125 125),(R Z6875 u104 104),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u76 Z591 76),Z3884,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1288,Z5053,Z1288,Z1288⟩,⟨(R u57 Z2095 57),Z5814,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2946 57),Z7508,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3317,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z798,Z4358,Z798,Z798⟩,⟨Z1558,(R Z5381 u106 106),Z1558,Z1558⟩,⟨Z2401,Z6422,Z2401,Z2401⟩⟩,⟨⟨(R u102 Z289 102),Z3527,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u84 Z1001 84),Z4642,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1735 u38 38),Z5507,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u52 Z2617 52),Z6794,(R u52 Z2617 52),(R u52 Z2617 52)⟩⟩,⟨⟨Z436,Z3756,Z436,Z436⟩,⟨(R u71 Z1163 71),Z4962,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z1893 u38 38),Z5700,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2829,Z6900,Z2829,Z2829⟩⟩,⟨⟨(R u93 Z635 93),Z4103,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R Z1364 u28 28),(R Z5248 u106 106),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2151,Z5836,Z2151,Z2151⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7594 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3355,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z847 65),Z4478,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u93 Z1590 93),Z5409,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u112 Z2435 112),(R (R Z6550 u28 28) u104 104),(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨(R u71 Z319 71),Z3574,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1044 u29 29),Z4698,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1788,(R Z5614 u106 106),Z1788,Z1788⟩,⟨(R Z2661 u116 116),Z6815,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z512,Z3803,Z512,Z512⟩,⟨(R Z1205 u20 20),Z4996,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u102 Z1969 102),(R Z5765 u106 106),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2853,(R Z6994 u28 28),Z2853,Z2853⟩⟩,⟨⟨Z680,Z4223,Z680,Z680⟩,⟨Z1388,Z5277,Z1388,Z1388⟩,⟨Z2224,Z5869,Z2224,Z2224⟩,⟨(R u121 Z3055 121),Z7722,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3415,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z894 84),(R Z4565 u106 106),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1634,Z5449,Z1634,Z1634⟩,⟨(R u112 (R Z2503 u110 110) 112),Z6722,(R u112 (R Z2503 u110 110) 112),(R u112 (R Z2503 u110 110) 112)⟩⟩,⟨⟨(R u7 Z336 7),Z3642,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1088,Z4730,Z1088,Z1088⟩,⟨Z1818,Z5648,Z1818,Z1818⟩,⟨(R u52 (R Z2690 u20 20) 52),(R Z6845 u28 28),(R u52 (R Z2690 u20 20) 52),(R u52 (R Z2690 u20 20) 52)⟩⟩,⟨⟨(R u76 Z575 76),Z3840,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u84 Z1227 84),Z5030,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u7 Z1997 7),(R Z5787 u106 106),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2874,Z7300,Z2874,Z2874⟩⟩,⟨⟨(R u7 Z713 7),Z4267,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1433,Z5311,Z1433,Z1433⟩,⟨Z2245,(R Z6010 u104 104),Z2245,Z2245⟩,(R u126 Z3201 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3261 u125 125),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z780 u12 12) u48 48),Z4319,(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5358,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R Z2321 u61 61),Z6230,(R Z2321 u61 61),(R Z2321 u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3491,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z944 84),Z4616,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u65 Z1689 65),Z5486,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2556,Z6768,Z2556,Z2556⟩⟩,⟨⟨(R u1 Z396 1),Z3719,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u7 Z1132 7),Z4946,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1846,Z5682,Z1846,Z1846⟩,⟨(R u126 Z2803 126),Z6887,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u76 Z595 76),Z4054,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5196,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2121 121),Z5824,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2951 121),Z7521,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩⟩,⟨⟨⟨Z35,Z3322,Z35,Z35⟩,⟨(R u112 (R u76 Z802 76) 112),Z4364,(R u112 (R u76 Z802 76) 112),(R u112 (R u76 Z802 76) 112)⟩,⟨Z1563,Z5391,Z1563,Z1563⟩,⟨Z2418,(R Z6474 u104 104),Z2418,Z2418⟩⟩,⟨⟨(R u102 Z293 102),Z3534,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u84 Z1008 84),Z4676,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u102 Z1744 102),Z5590,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2625,(R Z6801 u104 104),Z2625,Z2625⟩⟩,⟨⟨Z459,Z3774,Z459,Z459⟩,⟨(R u71 Z1171 71),Z4979,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u102 Z1899 102),Z5704,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2836,Z6926,Z2836,Z2836⟩⟩,⟨⟨Z647,Z4111,Z647,Z647⟩,⟨Z1370,Z5253,Z1370,Z1370⟩,⟨Z2190,Z5855,Z2190,Z2190⟩,⟨(R u57 Z3021 57),Z7622,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3373,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z854 65),Z4484,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u93 Z1595 93),Z5413,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2440,(R Z6610 u104 104),Z2440,Z2440⟩⟩,⟨⟨(R u71 Z324 71),Z3613,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u93 Z1051 93),Z4703,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1794,Z5622,Z1794,Z1794⟩,⟨Z2665,Z6820,Z2665,Z2665⟩⟩,⟨⟨(R Z518 u12 12),Z3818,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1212,Z5000,Z1212,Z1212⟩,⟨(R (R u102 Z1975 102) u110 110),(R Z5775 u106 106),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨Z2857,Z7075,Z2857,Z2857⟩⟩,⟨⟨Z689,Z4239,Z689,Z689⟩,⟨Z1392,Z5289,Z1392,Z1392⟩,⟨Z2232,Z5954,Z2232,Z2232⟩,⟨(R u121 Z3059 121),(R (R Z7749 u28 28) u104 104),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3424,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u84 Z902 84),(R Z4570 u106 106),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1641,(R Z5464 u106 106),Z1641,Z1641⟩,⟨(R u57 Z2509 57),Z6728,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z340 7),Z3649,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z4924,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1823,(R Z5663 u106 106),Z1823,Z1823⟩,⟨Z2735,Z6855,Z2735,Z2735⟩⟩,⟨⟨(R u76 Z579 76),Z3859,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u57 Z1239 57),Z5035,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u71 Z2021 71),Z5794,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2878,(R Z7378 u104 104),Z2878,Z2878⟩⟩,⟨⟨(R u7 Z720 7),Z4282,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u84 (R u76 Z1437 76) 84),Z5318,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R Z2266 u12 12),Z6030,(R Z2266 u12 12),(R Z2266 u12 12)⟩,(R u126 Z3208 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3233 u61 61) u64 64),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z736 71),Z4292,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u93 Z1475 93),Z5324,(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨(R u76 Z2277 76),Z6070,(R u76 Z2277 76),(R u76 Z2277 76)⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),Z3441,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z909,(R Z4577 u106 106),Z909,Z909⟩,⟨Z1653,(R Z5470 u106 106),Z1653,Z1653⟩,⟨(R u57 Z2522 57),Z6748,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u71 Z361 71),Z3670,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1114,Z4931,Z1114,Z1114⟩,⟨(R u52 Z1828 52),(R Z5669 u106 106),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2755,(R Z6864 u104 104),Z2755,Z2755⟩⟩,⟨⟨(R u76 Z584 76),Z3866,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u121 Z1270 121),Z5046,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2053 u38 38),Z5805,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7447 u28 28),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u126 Z3294 126),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u76 Z785 76),(R Z4331 u106 106),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u126 Z1539 126),(R Z5373 u106 106),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6362 u28 28),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩⟩,⟨⟨Z247,Z3505,Z247,Z247⟩,⟨(R u84 Z952 84),Z4632,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u65 Z1700 65),Z5497,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2596,Z6773,Z2596,Z2596⟩⟩,⟨⟨(R u65 Z421 65),Z3729,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1143 7),Z4951,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z1866 u104 104),Z5693,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u126 Z2813 126),Z6892,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R Z620 u29 29),Z4070,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1339,Z5207,Z1339,Z1339⟩,⟨(R Z2131 u106 106),Z5829,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2957 121),Z7587,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3333,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u1 Z817 1),Z4451,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u93 Z1582 93),Z5396,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u112 Z2428 112),Z6510,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨(R u7 Z309 7),Z3551,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R u84 Z1019 84) u116 116),Z4686,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R Z1762 u106 106),Z5596,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2652,(R Z6808 u28 28),Z2652,Z2652⟩⟩,⟨⟨Z472,Z3783,Z472,Z472⟩,⟨Z1184,Z4986,Z1184,Z1184⟩,⟨Z1908,(R Z5755 u106 106),Z1908,Z1908⟩,⟨Z2846,Z6955,Z2846,Z2846⟩⟩,⟨⟨Z657,Z4195,Z657,Z657⟩,⟨Z1377,(R Z5269 u106 106),Z1377,Z1377⟩,⟨Z2207,Z5861,Z2207,Z2207⟩,⟨(R u57 Z3032 57),(R Z7645 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩⟩,⟨⟨⟨Z88,Z3384,Z88,Z88⟩,⟨Z873,Z4502,Z873,Z873⟩,⟨Z1614,(R Z5433 u106 106),Z1614,Z1614⟩,⟨Z2453,(R Z6686 u104 104),Z2453,Z2453⟩⟩,⟨⟨(R u71 Z329 71),Z3619,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u93 Z1064 93),Z4715,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z1805,Z5631,Z1805,Z1805⟩,⟨(R u52 Z2672 52),Z6836,(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨(R u76 Z526 76),Z3825,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u84 Z1220 84),(R Z5018 u106 106),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u7 Z1986 7),(R Z5780 u106 106),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2863,Z7196,Z2863,Z2863⟩⟩,⟨⟨(R Z701 u110 110),Z4248,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u76 Z1426 76),Z5301,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2237,Z5982,Z2237,Z2237⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7786,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3254,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z745 71),Z4299,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u93 Z1485 93),Z5346,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u112 (R u76 Z2287 76) 112),Z6118,(R u112 (R u76 Z2287 76) 112),(R u112 (R u76 Z2287 76) 112)⟩⟩,⟨⟨(R u76 Z185 76),Z3447,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z932,(R Z4582 u106 106),Z932,Z932⟩,⟨Z1657,Z5475,Z1657,Z1657⟩,⟨(R u121 Z2541 121),Z6757,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z366 71),Z3692,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1123,Z4935,Z1123,Z1123⟩,⟨(R u52 Z1832 52),Z5674,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨Z2764,(R Z6869 u104 104),Z2764,Z2764⟩⟩,⟨⟨(R u76 Z588 76),Z3881,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u121 Z1277 121),Z5050,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2083,Z5810,Z2083,Z2083⟩,⟨(R (R Z2930 u104 104) u116 116),(R Z7491 u28 28),(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u126 (R u112 Z3304 112) 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u112 Z794 112),Z4350,(R u112 Z794 112),(R u112 Z794 112)⟩,⟨(R u126 Z1545 126),(R Z5378 u106 106),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z6398,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩⟩,⟨⟨(R u102 Z286 102),Z3521,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u84 Z997 84),Z4639,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1712,Z5502,Z1712,Z1712⟩,⟨Z2611,Z6786,Z2611,Z2611⟩⟩,⟨⟨(R u65 Z428 65),Z3752,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1149 7),Z4958,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z1870 u104 104) u116 116),Z5697,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨Z2825,(R Z6896 u104 104),Z2825,Z2825⟩⟩,⟨⟨(R u93 Z628 93),Z4098,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1358,Z5221,Z1358,Z1358⟩,⟨(R u46 Z2143 46),Z5833,(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7591 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3351,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z840 65),(R Z4474 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1586,Z5406,Z1586,Z1586⟩,⟨(R u112 Z2432 112),(R Z6534 u28 28),(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨(R u7 Z316 7),Z3568,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1023,Z4695,Z1023,Z1023⟩,⟨Z1773,(R Z5611 u106 106),Z1773,Z1773⟩,⟨Z2658,Z6812,Z2658,Z2658⟩⟩,⟨⟨Z483,Z3799,Z483,Z483⟩,⟨Z1198,(R Z4992 u106 106),Z1198,Z1198⟩,⟨(R u102 Z1956 102),(R Z5760 u106 106),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2850,Z6983,Z2850,Z2850⟩⟩,⟨⟨(R u46 Z667 46),(R Z4214 u106 106),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1385,(R Z5274 u106 106),Z1385,Z1385⟩,⟨Z2217,Z5866,Z2217,Z2217⟩,⟨(R u121 Z3046 121),Z7698,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3390,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z887 u20 20),Z4510,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5445,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u112 Z2499 112),Z6718,(R u112 Z2499 112),(R u112 Z2499 112)⟩⟩,⟨⟨(R u71 Z333 71),Z3635,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1077,Z4723,Z1077,Z1077⟩,⟨Z1815,Z5642,Z1815,Z1815⟩,⟨(R u52 Z2680 52),(R Z6842 u28 28),(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨Z545,Z3833,Z545,Z545⟩,⟨Z1224,Z5026,Z1224,Z1224⟩,⟨(R u7 Z1993 7),(R Z5784 u106 106),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2869,Z7247,Z2869,Z2869⟩⟩,⟨⟨Z705,Z4263,Z705,Z705⟩,⟨(R u76 Z1430 76),Z5307,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2241,Z5998,Z2241,Z2241⟩,⟨(R Z3121 u116 116),Z7829,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3258 u125 125),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z751 71),Z4307,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R u93 Z1496 93) u125 125),Z5354,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R u46 Z2300 46),(R Z6150 u104 104),(R u46 Z2300 46),(R u46 Z2300 46)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3471,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z941 u20 20),Z4603,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u1 Z1666 1),Z5482,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2548 121),Z6765,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u1 Z389 1),Z3706,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1127,(R Z4942 u106 106),Z1127,Z1127⟩,⟨Z1836,Z5678,Z1836,Z1836⟩,⟨(R Z2770 u125 125),Z6884,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u76 Z592 76),Z3885,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5054,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2097 57),Z5815,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z2947 57),Z7513,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3318,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u112 Z799 112),Z4359,(R u112 Z799 112),(R u112 Z799 112)⟩,⟨Z1559,Z5384,Z1559,Z1559⟩,⟨Z2412,(R Z6430 u104 104),Z2412,Z2412⟩⟩,⟨⟨Z290,Z3528,Z290,Z290⟩,⟨(R u84 Z1002 84),Z4643,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1738 u38 38),Z5508,(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨(R u52 Z2619 52),Z6795,(R u52 Z2619 52),(R u52 Z2619 52)⟩⟩,⟨⟨Z440,Z3757,Z440,Z440⟩,⟨(R u71 Z1165 71),Z4963,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z1894 u38 38),Z5701,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2830,Z6920,Z2830,Z2830⟩⟩,⟨⟨(R u93 Z637 93),Z4104,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R Z1365 u28 28),Z5249,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u46 Z2154 46),Z5837,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3018,(R Z7596 u28 28),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3357,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z849 65),Z4479,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u93 Z1591 93),Z5410,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u112 Z2437 112),(R Z6554 u28 28),(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨(R u71 Z320 71),Z3575,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1046,Z4699,Z1046,Z1046⟩,⟨Z1790,(R Z5615 u106 106),Z1790,Z1790⟩,⟨(R Z2662 u116 116),Z6817,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R Z514 u12 12),Z3805,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1207 u20 20),Z4997,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u110 110),(R Z5766 u106 106),(R (R (R u102 Z1971 102) u104 104) u110 110),(R (R (R u102 Z1971 102) u104 104) u110 110)⟩,⟨Z2854,(R Z7017 u104 104),Z2854,Z2854⟩⟩,⟨⟨Z681,Z4231,Z681,Z681⟩,⟨Z1389,Z5286,Z1389,Z1389⟩,⟨Z2226,Z5870,Z2226,Z2226⟩,⟨(R u121 Z3056 121),Z7729,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3417,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z895,(R Z4566 u106 106),Z895,Z895⟩,⟨Z1637,Z5451,Z1637,Z1637⟩,⟨(R u112 (R (R Z2504 u104 104) u110 110) 112),Z6724,(R u112 (R (R Z2504 u104 104) u110 110) 112),(R u112 (R (R Z2504 u104 104) u110 110) 112)⟩⟩,⟨⟨(R u7 Z337 7),Z3644,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1097 u30 30),Z4731,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1819,Z5649,Z1819,Z1819⟩,⟨(R u52 (R Z2691 u20 20) 52),(R Z6847 u28 28),(R u52 (R Z2691 u20 20) 52),(R u52 (R Z2691 u20 20) 52)⟩⟩,⟨⟨(R u76 Z576 76),Z3841,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1228,Z5031,Z1228,Z1228⟩,⟨(R u71 Z2016 71),(R Z5788 u106 106),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2875,(R Z7322 u28 28),Z2875,Z2875⟩⟩,⟨⟨(R u7 Z714 7),Z4268,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u84 (R u76 Z1434 76) 84),Z5312,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨Z2250,Z6014,Z2250,Z2250⟩,(R u126 Z3203 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3263 u125 125),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z781 u12 12) u48 48),Z4320,(R (R Z781 u12 12) u48 48),(R (R Z781 u12 12) u48 48)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5359,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2332,Z6306,Z2332,Z2332⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3498,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z945 84),Z4619,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u65 Z1692 65),Z5487,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2560,(R Z6769 u28 28),Z2560,Z2560⟩⟩,⟨⟨(R u1 Z398 1),Z3722,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1135 7),Z4947,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1848,Z5683,Z1848,Z1848⟩,⟨(R u126 (R u102 Z2806 102) 126),Z6888,(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨(R u76 Z596 76),Z4055,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1322,(R Z5198 u106 106),Z1322,Z1322⟩,⟨(R u121 Z2123 121),Z5825,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2952 121),(R Z7530 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3323,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u112 (R u76 Z803 76) 112),Z4421,(R u112 (R u76 Z803 76) 112),(R u112 (R u76 Z803 76) 112)⟩,⟨Z1572,Z5392,Z1572,Z1572⟩,⟨Z2420,Z6490,Z2420,Z2420⟩⟩,⟨⟨Z294,Z3545,Z294,Z294⟩,⟨(R u84 Z1010 84),Z4679,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u102 Z1750 102),Z5592,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2626,Z6803,Z2626,Z2626⟩⟩,⟨⟨Z460,Z3775,Z460,Z460⟩,⟨(R u71 Z1172 71),(R Z4981 u106 106),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u102 Z1900 102),Z5705,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2839,(R Z6936 u28 28),Z2839,Z2839⟩⟩,⟨⟨Z652,Z4114,Z652,Z652⟩,⟨Z1372,Z5255,Z1372,Z1372⟩,⟨Z2193,Z5856,Z2193,Z2193⟩,⟨(R u57 Z3022 57),Z7634,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3375,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u65 Z856 65),Z4490,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1597,Z5414,Z1597,Z1597⟩,⟨Z2441,(R Z6634 u104 104),Z2441,Z2441⟩⟩,⟨⟨(R u71 Z325 71),Z3614,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u93 Z1054 93),Z4704,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1796,Z5626,Z1796,Z1796⟩,⟨(R u52 Z2667 52),Z6822,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨Z519,Z3821,Z519,Z519⟩,⟨(R u84 Z1213 84),Z5001,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R (R u102 Z1976 102) u104 104) u110 110),(R Z5776 u106 106),(R (R (R u102 Z1976 102) u104 104) u110 110),(R (R (R u102 Z1976 102) u104 104) u110 110)⟩,⟨Z2858,(R Z7097 u28 28),Z2858,Z2858⟩⟩,⟨⟨Z690,Z4240,Z690,Z690⟩,⟨Z1393,Z5290,Z1393,Z1393⟩,⟨Z2233,Z5962,Z2233,Z2233⟩,⟨(R u121 Z3060 121),(R Z7753 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3425,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z903 84),(R Z4571 u106 106),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1643,(R Z5465 u106 106),Z1643,Z1643⟩,⟨(R u57 Z2512 57),Z6730,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 Z341 7),Z3651,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z4925,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u52 Z1824 52),(R Z5664 u106 106),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6856,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u76 Z580 76),Z3860,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u57 Z1244 57),Z5042,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u71 Z2022 71),Z5795,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u52 Z2884 52),(R Z7413 u28 28),(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R u7 Z722 7),Z4283,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u84 Z1438 84),Z5319,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R Z2268 u12 12) u48 48),Z6046,(R (R Z2268 u12 12) u48 48),(R (R Z2268 u12 12) u48 48)⟩,(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40937 ok40937)
